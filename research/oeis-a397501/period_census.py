#!/usr/bin/env python3
"""Enumerate quarter-weight masks below the proven cutoff for each period."""

import argparse
import json
from math import comb


def cutoff(period: int) -> int:
    logarithm_ceiling = (12 * period - 1).bit_length()
    return period**2 * (period + 1) * logarithm_ceiling


def reflection_groups(period: int) -> list[tuple[int, ...]]:
    groups = []
    for index in range(period):
        partner = (1 - index) % period
        if index <= partner:
            groups.append((index,) if index == partner else (index, partner))
    return groups


def mask_weights(groups: list[tuple[int, ...]], masses: list[int]) -> dict[int, int]:
    options = {0: 0}
    for group in groups:
        partial = (0, 0)
        choices = [partial]
        for index in group:
            partial = (partial[0] + masses[index], partial[1] | (1 << index))
            choices.append(partial)
        options = {
            total + delta: mask | added
            for total, mask in options.items()
            for delta, added in choices
        }
    return options


def exact_weight(n: int, period: int, residues: list[int]) -> int:
    return sum(comb(n, k) for k in range(n + 1) if k % period in residues)


def census(period: int) -> dict:
    masses = [0] * period
    masses[0] += 1
    masses[1 % period] += 1
    groups = reflection_groups(period)
    split = len(groups) // 2
    bound = cutoff(period)
    solutions = []

    for m in range(bound):
        n = 2 * m + 1
        if m <= 6:
            expected = [0] * period
            for k in range(n + 1):
                expected[(k - m) % period] += comb(n, k)
            assert masses == expected
        if m > 0:
            assert all(masses[i] == masses[(1 - i) % period] for i in range(period))
            target = 1 << (2 * m - 1)
            left = mask_weights(groups[:split], masses)
            right = mask_weights(groups[split:], masses)
            for weight, mask in right.items():
                if target - weight in left:
                    mask |= left[target - weight]
                    residues = sorted((i + m) % period for i in range(period) if mask >> i & 1)
                    assert exact_weight(n, period, residues) == target
                    solutions.append({"row": n, "residues": residues})
                    break
        masses = [
            2 * masses[i] + masses[i - 1] + masses[(i + 1) % period]
            for i in range(period)
        ]

    return {"period": period, "first_excluded_m": bound, "exceptional_rows": solutions}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_period", type=int)
    args = parser.parse_args()
    if args.max_period < 1:
        parser.error("max_period must be positive")
    for period in range(1, args.max_period + 1):
        print(json.dumps(census(period)), flush=True)


if __name__ == "__main__":
    main()
