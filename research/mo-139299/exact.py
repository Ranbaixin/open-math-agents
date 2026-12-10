#!/usr/bin/env python3
"""Exact finite tests, using only Python integers and fractions. Coefficients ascend."""
from fractions import Fraction as F
from math import comb, gcd, isqrt
import argparse
import json


def primitive(a):
    while a and a[-1] == 0:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [x // d for x in a]


def neg_rem(a, b):
    # Scale each step by a positive integer, including for a negative leading term.
    while len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] if b[-1] > 0 else -a[-1]
        a = [v * abs(b[-1]) for v in a]
        for i, v in enumerate(b):
            a[i + shift] -= c * v
        a = primitive(a)
    return [-v for v in a]


def variation(values):
    s = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(s, s[1:]))


def odd_roots(a):
    """Number of distinct odd-multiplicity roots in (0,1), endpoints stripped."""
    total, sign = 0, 1
    while len(a) > 1:
        chain = [a, primitive([i * a[i] for i in range(1, len(a))])]
        while True:
            rem = neg_rem(chain[-2], chain[-1])
            if not rem:
                break
            chain.append(rem)
        distinct = variation(p[0] for p in chain) - variation(sum(p) for p in chain)
        if distinct < 0 or len(chain[-1]) >= len(a):
            raise ArithmeticError("invalid Sturm chain")
        total += sign * distinct
        # Last nonzero polynomial is a scalar times gcd(a,a'). Each multiplicity drops by 1.
        a, sign = chain[-1], -sign
    return total


def nonnegative(poly):
    a = primitive(list(poly))
    if not a:
        return True
    while not a[0]:
        a = a[1:]
    if a[0] < 0:
        return False
    while sum(a) == 0:
        # Exact division by 1-t, positive on the open interval.
        for i in range(1, len(a)):
            a[i] += a[i-1]
        a.pop()
    return odd_roots(a) == 0


def gap(n, m):
    if n < 2 or m < 0:
        raise ValueError("require n >= 2 and m >= 0")
    k = n - 1
    p = [comb(k+j-1, j) for j in range(m+1)]
    c, d = comb(k+m, m)**2, n**m
    a = [0]*(2*m+1)
    for i, v in enumerate(p):
        a[2*i] += c*comb(m, i)*k**i
        for j, w in enumerate(p):
            a[i+j] -= d*v*w
    if sum(a) != 0:
        raise ArithmeticError("the diagonal must be an equality")
    return a


def wins(n, m):
    if n < 1 or m < 0:
        raise ValueError("require n >= 1 and m >= 0")
    return n == 1 or nonnegative(gap(n, m))


def cutoff(n):
    if n < 1:
        raise ValueError("dimension must be positive")
    if n == 1:
        return None
    lo, hi = 0, 1
    while wins(n, hi):
        lo, hi = hi, 2*hi
    while lo+1 < hi:
        mid = (lo+hi)//2
        if wins(n, mid):
            lo = mid
        else:
            hi = mid
    return hi


def root_sign(r):
    # Compare r exp(2(1-r)) with 1. The remaining terms have ratio at most x/49.
    x = 2*(1-r)
    term = acc = F(1)
    for j in range(1, 48):
        term *= x/j
        acc += term
    high = acc + (term*x/48)/(1-x/49)
    if r*acc > 1:
        return 1
    if r*high < 1:
        return -1
    raise ArithmeticError("increase the series length")


def constant_box():
    lo, hi = F(0), F(1, 2)
    for _ in range(54):
        mid = (lo + hi)/2
        if root_sign(mid) < 0:
            lo = mid
        else:
            hi = mid
    scale = 10**12
    def display(x):
        return f"{x//scale}.{x%scale:012d}"
    def scaled_floor(r):
        return isqrt(int(scale**2/(r*(1-r))))
    return {"r": [display(int(lo*scale)), display(int(hi*scale)+1)],
            "C": [display(scaled_floor(hi)), display(scaled_floor(lo)+1)]}


def require(test):
    if not test:
        raise ArithmeticError("cross-check failed")


def multiply(a, b):
    p = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            p[i+j] += v*w
    return p


def cross_check():
    require(nonnegative([0]) and not nonnegative([-1]) and wins(1, 50))
    for i in range(1, 7):
        for j in range(1, 7):
            a = [0, 1, -2, 1]
            for v in [2]*i + [3]*j:
                a = multiply(a, [1, -v])
            require(nonnegative(a) == (i % 2 == j % 2 == 0))
    for n in range(2, 13):
        values = [wins(n, m) for m in range(15)]
        require(values == [m < cutoff(n) for m in range(15)])
        for m in range(15):
            a = gap(n, m)
            for t in [F(0), F(1, 4), F(2, 3), F(1)]:
                # Complete homogeneous sum for (1,t,...,t) by adjoining one variable at a time.
                v = [F(1)]*(m+1)
                for _ in range(n-1):
                    for j in range(1, m+1):
                        v[j] += t*v[j-1]
                d = comb(n+m-1, m)**2 * (1+(n-1)*t*t)**m - n**m * v[m]**2
                require(d == sum(coef*t**j for j, coef in enumerate(a)))
                require(not values[m] or d >= 0)
    require(cutoff(2) == 5 and not wins(3, 5))
    return {"enclosure": constant_box(), "cutoffs":
            {str(n): cutoff(n) for n in list(range(2, 21)) + [25, 36, 49, 64, 81, 100]}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", nargs="?", type=int)
    p.add_argument("m", nargs="?", type=int)
    args = p.parse_args()
    out = (cross_check() if args.n is None else cutoff(args.n) if args.m is None
           else wins(args.n, args.m))
    print(json.dumps(out, ensure_ascii=False, indent=2))
