import OMAReductions.R_OeisA160324_conjecture1_R1_H2_R1
import Mathlib

-- Step OeisA160324.conjecture1.R1.H2.R1.H2: hypothesis H2 of reduction OeisA160324.conjecture1.R1.H2.R1
-- Credit: @Ranbaixin
-- SPDX-License-Identifier: Apache-2.0

/-!
# Every nontrivial square divisor suffices in A160324

If d > 1 and d² divides 6n+1 then n is a sum of a square, a pentagonal
number and a hexagonal number with nonnegative indices. The final step
uses no bound on n or exclusions among the nonsquarefree integers.

The imported reduction supplies the three-square core and the conversion
to the counting function. For large d we construct a rotation close to a
dilation. Two exceptional factors use a change of seed. In the bounded
range we check a finite set of quaternion cones, then use direct integral
similarities and midpoint subdivisions for the residual cases. The table
entries are untrusted data. Membership, Gram identities, wall inequalities,
residues and completeness are checked in the kernel.

Portions of Left to Solve, Copyright 2026 Guillaume Baud and contributors.
The imported three-square argument follows @andrewleber, PR 149814,
reductions/OeisA240088.conjecture.R3.lean at cef037bb1b4cf87acedae8425e93ea875ca145c5,
following Ankeny via OeisA261876.conjecture_1.R1.H1, PR 103928 and PR 102187.
The conversion to the official sum is due to @perturbedmuffin
(R2, blob 3d8f8b5a28c5348d46169e1f30167b2754cd6969) via @vubui, PR 195310,
commit a72e493bdb076db33b5cb802b2ab11c46bb42120, which also inspired the
similarity certificates. The imported H1, H2 and conditional main are
not used to prove the unconditional multiplier theorem.
-/

namespace SquareTransfer

/- ## A signed seed for every smaller argument -/
namespace Seed

open OMA.R_OeisA160324_conjecture1_R1_H2_R1.Seed (exists_aux_two three_squares_core)

theorem three_squares_two_mod_four (k : ℕ) (hk : k % 4 = 2) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs4 : s ^ 2 % 4 = 1 := by
    have h4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rcases h4 with h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 4 = k % 4 := by
    rw [← hsm, Nat.mul_mod, hs4]
    simp
  have hm4 : m % 4 = 2 := hmk.trans hk
  obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m hm4
  obtain ⟨x, y, z, hxyz⟩ := three_squares_core m Q b c (by omega) hQ0 hm hQm hQ hb
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩

end Seed

open OMA.R_OeisA160324_conjecture1_R1_H2_R1 (of_quadrant)

/- ## The scalar and its three-square remainder -/

/-- The four residue pairs of d and a used below only require a constant-size
interval immediately below the square root of 2d. -/
theorem scalar_residue (d : ℕ) (hd : d^2%6 = 1) :
    ∃ k : ℕ, k < 12 ∧ ∀ a r : ℕ, a%12 = k → a^2+r = 2*d →
      r%8 = 6 ∧
      ((d%12 = 1 ∧ a%12 = 6 ∧ r%3 = 2) ∨ (d%12 = 7 ∧ a%12 = 0 ∧ r%3 = 2) ∨
       (d%12 = 5 ∧ a%12 = 2 ∧ r%3 = 0) ∨ (d%12 = 11 ∧ a%12 = 4 ∧ r%3 = 0)) := by
  have hh : d%12 = 1 ∨ d%12 = 7 ∨ d%12 = 5 ∨ d%12 = 11 := by
    have h0 : ∀ i : Fin 12, i.val^2%6 = 1 → i.val = 1 ∨ i.val = 7 ∨ i.val = 5 ∨ i.val = 11 :=
      by decide +kernel
    exact h0 ⟨d%12,by omega⟩ (by
      change (d%12)^2%6 = 1
      rw [Nat.pow_mod, Nat.mod_mod_of_dvd d (by decide : 6 ∣ 12), ← Nat.pow_mod]
      exact hd)
  have hs (a : ℕ) : a^2%24 = (a%12)^2%24 := by
    have f : ∀ i : Fin 24, i.val^2%24 = (i.val%12)^2%24 := by decide +kernel
    rw [Nat.pow_mod, f ⟨a%24,by omega⟩, Nat.mod_mod_of_dvd a (by decide : 12 ∣ 24)]
  rcases hh with h|h|h|h
  · exact ⟨6,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩
  · exact ⟨0,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩
  · exact ⟨2,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩
  · exact ⟨4,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩

/-- Uniform existence of a suitable scalar, including the explicit threshold. -/
theorem choose_scalar (d : ℕ) (hd : d^2%6 = 1) (hbig : 1843200 ≤ d) :
    ∃ a r : ℕ, a^2+r = 2*d ∧ 40*r < d ∧ r%8 = 6 ∧
      ((d%12 = 1 ∧ a%12 = 6 ∧ r%3 = 2) ∨ (d%12 = 7 ∧ a%12 = 0 ∧ r%3 = 2) ∨
       (d%12 = 5 ∧ a%12 = 2 ∧ r%3 = 0) ∨ (d%12 = 11 ∧ a%12 = 4 ∧ r%3 = 0)) := by
  obtain ⟨k,hk,hres⟩ := scalar_residue d hd
  let s := (2*d).sqrt
  have hs : 1920 ≤ s := Nat.le_sqrt'.mpr (by omega)
  let a := s - (s+12-k)%12
  have ha : a ≤ s ∧ s ≤ a+11 ∧ a%12 = k := by
    dsimp only [a]
    omega
  have hlow : s^2 + 121 ≤ a^2+22*s := by
    have hh := (sq_le_sq₀ (show (0:ℤ) ≤ s-11 by omega)
      (show (0:ℤ) ≤ a by omega)).mpr (show (s:ℤ)-11 ≤ a by omega)
    exact_mod_cast (show (s:ℤ)^2 + 121 ≤ (a:ℤ)^2+22*s by nlinarith only [hh])
  have hsq : s^2 ≤ 2*d := Nat.sqrt_le' _
  have hhi : 2*d < (s+1)^2 := Nat.lt_succ_sqrt' _
  have he : a^2 + (2*d-a^2) = 2*d := Nat.add_sub_of_le ((Nat.pow_le_pow_left ha.1 2).trans hsq)
  exact ⟨a, 2*d-a^2, he, by
    nlinarith only [hlow,hhi,he,hsq,Nat.mul_le_mul_right s hs], hres _ _ ha.2.2 he⟩

/-- Remove the common power of 3 without changing u² + 2v² or either parity. -/
theorem primitive_pair (u v : ℤ) (hv : v%2 = 1) :
    ∃ i j : ℤ, i^2+2*j^2 = u^2+2*v^2 ∧ i%2 = u%2 ∧ j%2 = 1 ∧
      (i%3 ≠ 0 ∨ j%3 ≠ 0) := by
  by_cases h : u%3 = 0 ∧ v%3 = 0
  · obtain ⟨i,j,he,hi,hj,hij⟩ := primitive_pair (u/3) (v/3) (by omega)
    have h9 : 9*(i^2+2*j^2) = u^2+2*v^2 :=
      by nlinarith only [he, congrArg (fun x : ℤ => x^2) (show 3*(u/3) = u by omega),
        congrArg (fun x : ℤ => x^2) (show 3*(v/3) = v by omega)]
    exact if hh : (2*i-j)%3 ≠ 0 then
      ⟨i+4*j, 2*i-j, by linarith only [h9], by omega, by omega, Or.inr hh⟩
    else
      ⟨i-4*j, 2*i+j, by linarith only [h9], by omega, by omega, by omega⟩
  · exact ⟨u,v,rfl,rfl,hv,by omega⟩
termination_by v.natAbs
decreasing_by omega

theorem square_three (x : ℤ) : x^2%3 = if x%3 = 0 then 0 else 1 := by
  have hsmall : ∀ a : Fin 3, (a.val : ℤ)^2%3 = if a.val = 0 then 0 else 1 := by decide
  exact ((Int.mod_modEq x 3).pow 2).eq.symm.trans (by
    simpa [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (3:ℤ) ≠ 0)),
      show (x%3).toNat = 0 ↔ x%3 = 0 by omega] using hsmall ⟨(x%3).toNat, by omega⟩)

/-- In a triple of norm 6 mod 8 and 0 or 2 mod 3, the even entry
can be made prime to 3. The second component of the binary norm is odd. -/
theorem fix_even (b c e : ℤ) (hb : b%2 = 1) (hc : c%2 = 1) (he : e%4 = 2)
    (hm : (b^2+c^2+e^2)%3 ≠ 1) :
    ∃ B C E : ℤ, B^2+C^2+E^2 = b^2+c^2+e^2 ∧
      B%2 = 1 ∧ C%2 = 1 ∧ E%4 = 2 ∧ E%3 ≠ 0 := by
  by_cases h : e%3 = 0
  · obtain ⟨w,hw,hw2,hw3⟩ : ∃ w : ℤ, w%2 = 1 ∧ w^2 = c^2 ∧ (b-w)%3 = 0 := by
      have hb2 := square_three b
      have hc2 := square_three c
      have he2 := square_three e
      have hi : b%3 = 0 ↔ c%3 = 0 := by omega
      exact if hh : (b-c)%3 = 0 then ⟨c,hc,rfl,hh⟩ else
        ⟨-c,by omega,neg_sq c,by
          rw [Int.sub_emod] at hh
          rw [sub_neg_eq_add, Int.add_emod]
          have hb3 : 0 ≤ b%3 ∧ b%3 < 3 := by omega
          have hc3 : 0 ≤ c%3 ∧ c%3 < 3 := by omega
          generalize b%3 = B, c%3 = C at hb3 hc3 hi hh ⊢
          obtain ⟨hB,HB⟩ := hb3
          obtain ⟨hC,HC⟩ := hc3
          interval_cases B <;> interval_cases C <;> first | decide | exact absurd (by decide) hh | exact absurd hi (by decide)⟩
    obtain ⟨i,j,hij,hi,hj,hprim⟩ := primitive_pair ((b-w)/2) (e/2) (by omega)
    have hj3 : j%3 ≠ 0 := by
      have h1 := square_three i
      have h2 := square_three j
      have h3 := square_three ((b-w)/2)
      have h4 := square_three (e/2)
      omega
    exact ⟨(b+w)/2+i, (b+w)/2-i, 2*j, by
      nlinarith only [hij,hw2,
        congrArg (fun x : ℤ => x^2) (show 2*((b+w)/2) = b+w by omega),
        congrArg (fun x : ℤ => x^2) (show 2*((b-w)/2) = b-w by omega),
        congrArg (fun x : ℤ => x^2) (show 2*(e/2) = e by omega)], by omega, by omega, by omega, by omega⟩
  · exact ⟨b,c,e,rfl,hb,hc,he,h⟩

/-- The two odd entries of a sum of three squares congruent to 6 mod 8
each contribute 1. The last entry contributes 4. -/
theorem square_eight (x : ℤ) :
    (x%2 = 1 ∧ x^2%8 = 1) ∨ (x%4 = 2 ∧ x^2%8 = 4) ∨ (x%4 = 0 ∧ x^2%8 = 0) := by
  have h : ∀ a : Fin 8,
      (a.val%2 = 1 ∧ a.val^2%8 = 1) ∨ (a.val%4 = 2 ∧ a.val^2%8 = 4) ∨
        (a.val%4 = 0 ∧ a.val^2%8 = 0) := by decide +kernel
  have he : (((x%8).toNat^2 : ℕ) : ℤ)%8 = x^2%8 := by
    simpa [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0))] using
      ((Int.mod_modEq x 8).pow 2).eq
  have h0 := h ⟨(x%8).toNat,by omega⟩
  dsimp only at h0
  omega

theorem order_squares (x y z : ℤ) (h : (x^2+y^2+z^2)%8 = 6) :
    ∃ b c e : ℤ, b^2+c^2+e^2 = x^2+y^2+z^2 ∧ b%2 = 1 ∧ c%2 = 1 ∧ e%4 = 2 := by
  have hx := square_eight x
  have hy := square_eight y
  have hz := square_eight z
  exact if he : x%4 = 2 then ⟨y,z,x,by ring,by omega,by omega,he⟩
    else if he' : y%4 = 2 then ⟨x,z,y,by ring,by omega,by omega,he'⟩
    else ⟨x,y,z,rfl,by omega,by omega,by omega⟩

theorem normalize_norm (x y z : ℤ) (hx : x%2 = 1) (hy : y%2 = 1)
    (hz : z%4 = 2) (hz3 : z%3 ≠ 0) (hr : (x^2+y^2+z^2)%3 ≠ 1) :
    ∃ b c e : ℤ, b^2+c^2+e^2 = x^2+y^2+z^2 ∧ b%6 = 1 ∧ e%12 = 2 ∧
      (((x^2+y^2+z^2)%3 = 0 ∧ c%6 = 1) ∨ ((x^2+y^2+z^2)%3 = 2 ∧ c%12 = 3)) := by
  have odd_sign (w : ℤ) (hw : w%2 = 1) :
      ∃ W : ℤ, W^2 = w^2 ∧ (W%6 = 1 ∨ W%12 = 3) :=
    if h : w%6 = 1 ∨ w%12 = 3 then ⟨w,rfl,h⟩ else ⟨-w,neg_sq w,by omega⟩
  obtain ⟨e,he,he2⟩ : ∃ e : ℤ, e%12 = 2 ∧ e^2 = z^2 :=
    if h : z%12 = 2 then ⟨z,h,rfl⟩ else
      ⟨-z,by
        have h0 : z%12 = 2 ∨ z%12 = 6 ∨ z%12 = 10 := by omega
        rcases h0 with H|H|H <;> omega,neg_sq z⟩
  obtain ⟨X,hX,hXr⟩ := odd_sign x hx
  obtain ⟨Y,hY,hYr⟩ := odd_sign y hy
  have h3X := square_three X
  have h3Y := square_three Y
  have h3Z := square_three z
  exact if h1 : X%6 = 1 then
    ⟨X,Y,e,by omega,h1,he,by omega⟩
  else ⟨Y,X,e,by omega,by omega,he,by omega⟩

theorem in_table (d a r b c e : ℤ) (hb : b%6 = 1) (he : e%12 = 2)
    (hc : (r%3 = 0 ∧ c%6 = 1) ∨ (r%3 = 2 ∧ c%12 = 3))
    (hd : (d%12 = 1 ∧ a%12 = 6 ∧ r%3 = 2) ∨ (d%12 = 7 ∧ a%12 = 0 ∧ r%3 = 2) ∨
       (d%12 = 5 ∧ a%12 = 2 ∧ r%3 = 0) ∨ (d%12 = 11 ∧ a%12 = 4 ∧ r%3 = 0)) :
    (d%12,a%12,b%12,c%12,e%12) ∈
      [(1,6,1,3,2),(1,6,7,3,2),(7,0,1,3,2),(7,0,7,3,2),
      (5,2,1,1,2),(5,2,1,7,2),(5,2,7,1,2),(5,2,7,7,2),
      (11,4,1,1,2),(11,4,1,7,2),(11,4,7,1,2),(11,4,7,7,2)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, he, and_true]
  have h1 : b%12 = 1 ∨ b%12 = 7 := by omega
  have h2 : c%12 = 1 ∨ c%12 = 7 ∨ c%12 = 3 := by omega
  rcases hd with h|h|h|h <;> norm_num [h.1,h.2.1] <;> omega

/- ## A reusable distance bound and the two linear inequalities -/

theorem rotation_norm (a b c e d x y z : ℤ)
    (hd : a^2 + b^2 + c^2 + e^2 = 2*d) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    A^2 + B^2 + C^2 = d^2 * (x^2 + y^2 + z^2) := by
  linear_combination ((b^2+c^2+e^2)*(x^2+y^2+z^2) - (b*x+c*y+e*z)^2) * hd

theorem rotation_distance (a b c e d x y z : ℤ)
    (hd : a^2 + b^2 + c^2 + e^2 = 2*d) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    (A-d*x)^2 + (B-d*y)^2 + (C-d*z)^2 =
      2*d*((b^2+c^2+e^2)*(x^2+y^2+z^2) - (b*x+c*y+e*z)^2) := by
  linear_combination ((b^2+c^2+e^2)*(x^2+y^2+z^2) - (b*x+c*y+e*z)^2) * hd

/-- A strict margin for a linear inequality transfers across a near-dilation. -/
theorem line_margin (d r N L T i j k U V W : ℤ)
    (hd : 0 < d) (hL : 0 < L)
    (hmargin : 2*r*(i^2+j^2+k^2)*N < d*L^2)
    (herr : U^2+V^2+W^2 ≤ 2*d*r*N) (hT : T - d*L = i*U + j*V + k*W) :
    0 < T := by
  have hc : (T - d*L)^2 ≤ (i^2+j^2+k^2)*(U^2+V^2+W^2) := by
    nlinarith only [congrArg (fun t : ℤ => t^2) hT,
      sq_nonneg (i*V-j*U), sq_nonneg (i*W-k*U), sq_nonneg (j*W-k*V)]
  have he : (T-d*L)^2 < (d*L)^2 := by
    nlinarith only [hc, mul_le_mul_of_nonneg_left herr (show 0 ≤ i^2+j^2+k^2 by positivity),
      mul_lt_mul_of_pos_left hmargin hd]
  nlinarith only [he, mul_pos hd hL]

/-- The same integer rotation works simultaneously for all linear forms
whose positive value dominates the displacement bound. -/
theorem rotation_transfer (d a b c e x y z : ℤ)
    (hd : 0 < d) (hq : a^2 + b^2 + c^2 + e^2 = 2*d) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    A^2+B^2+C^2 = d^2*(x^2+y^2+z^2) ∧
      ∀ i j k : ℤ, 0 < i*x+j*y+k*z →
        2*(b^2+c^2+e^2)*(i^2+j^2+k^2)*(x^2+y^2+z^2) < d*(i*x+j*y+k*z)^2 →
        0 < i*A+j*B+k*C := by
  intro A B C
  have herr : (A-d*x)^2+(B-d*y)^2+(C-d*z)^2 ≤ 2*d*(b^2+c^2+e^2)*(x^2+y^2+z^2) :=
    (rotation_distance a b c e d x y z hq).trans_le (by
      nlinarith only [mul_nonneg hd.le (sq_nonneg (b*x+c*y+e*z))])
  exact ⟨rotation_norm a b c e d x y z hq, fun i j k hL hmargin =>
    line_margin d _ _ _ _ i j k _ _ _ hd hL hmargin herr (by ring)⟩

/-- Two prescribed half-spaces for the cubic lattice of A160324. -/
theorem rotate_in_cone (d a b c e x y z : ℤ)
    (hd : 0 < d) (hq : a^2 + b^2 + c^2 + e^2 = 2*d)
    (hr : 40*(b^2+c^2+e^2) < d)
    (hY : 0 < x+z) (hV : 0 < x+2*y-z)
    (hy : x^2+y^2+z^2 ≤ 10*(x+z)^2)
    (hv : 3*(x^2+y^2+z^2) ≤ 10*(x+2*y-z)^2) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    0 < A+C ∧ 0 < A+2*B-C ∧ A^2+B^2+C^2 = d^2*(x^2+y^2+z^2) := by
  intro A B C
  have base := rotation_transfer d a b c e x y z hd hq
  have H := base.2
  have hr0 : 0 ≤ b^2+c^2+e^2 := by positivity
  have hy' := H 1 0 1 (by simpa using hY) (by
    nlinarith only [mul_le_mul_of_nonneg_left hy hr0, mul_lt_mul_of_pos_right hr (sq_pos_of_pos hY)])
  have hv' := H 1 2 (-1) (by linarith only [hV]) (by
    nlinarith only [mul_le_mul_of_nonneg_left hv hr0, mul_lt_mul_of_pos_right hr (sq_pos_of_pos hV)])
  exact ⟨by simpa only [one_mul, zero_mul, add_zero] using hy',
    by simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using hv', base.1⟩

/-- Choose an order and signs with uniform distance from both walls. -/
theorem choose_in_cone (P : ℤ → ℤ → ℤ → Prop) (s t u : ℤ)
    (hs : 0 < s) (hst : t ≤ s) (htu : u ≤ t) (hu : 0 ≤ u)
    (h : P s t u ∨ (P t s u ∧ (P s u t ∨ P s t (-u) ∨ P s u (-t)))) :
    ∃ x y z : ℤ, P x y z ∧ x^2+y^2+z^2 = s^2+t^2+u^2 ∧
      0 < x+z ∧ 0 < x+2*y-z ∧ x^2+y^2+z^2 ≤ 10*(x+z)^2 ∧
      3*(x^2+y^2+z^2) ≤ 10*(x+2*y-z)^2 := by
  have hn : s^2+t^2+u^2 ≤ 3*s^2 := by
    nlinarith [sq_le_sq₀ (hu.trans htu) hs.le |>.mpr hst, sq_le_sq₀ hu hs.le |>.mpr (htu.trans hst)]
  have large : 3*(t+u) ≥ s → s^2+t^2+u^2 ≤ 10*(t+u)^2 :=
    fun hh => by nlinarith only [mul_nonneg (hu.trans htu) hu,
      (sq_le_sq₀ hs.le (hs.le.trans hh)).mpr hh]
  have small : 3*(t+u) ≤ s → ∀ w : ℤ, 2*s ≤ 3*w →
      3*(s^2+t^2+u^2) ≤ 10*w^2 :=
    fun h1 w h2 => by nlinarith only [mul_nonneg (hu.trans htu) hu, sq_nonneg s,
      (sq_le_sq₀ (show 0 ≤ 3*(t+u) by omega) hs.le).mpr h1,
      (sq_le_sq₀ (show 0 ≤ 2*s by omega) (show 0 ≤ 3*w by omega)).mpr h2]
  have fit : ∀ w : ℤ, s ≤ w → 3*(s^2+t^2+u^2) ≤ 10*w^2 :=
    fun w hw => by nlinarith only [hn, sq_nonneg s, (sq_le_sq₀ hs.le (hs.le.trans hw)).mpr hw]
  exact h.elim
    (fun hp => ⟨s,t,u,hp,rfl,by omega,by omega,
      by nlinarith only [fit (s+u) (by omega), sq_nonneg (s+u)], fit _ (by omega)⟩)
    (fun h' => if ht : 3*(t+u) ≥ s then
      ⟨t,s,u,h'.1,by ring,by omega,by omega,by linarith only [large ht],
        by linarith only [fit (t+2*s-u) (by omega)]⟩
    else
      let ok := small (by omega)
      h'.2.elim
        (fun hp => ⟨s,u,t,hp,by ring,by omega,by omega,
          by nlinarith only [ok (s+t) (by omega), sq_nonneg (s+t)],
          by linarith only [ok (s+2*u-t) (by omega)]⟩)
        (fun h'' => h''.elim
          (fun hp => ⟨s,t,-u,hp,by ring,by omega,by omega,
            by nlinarith only [ok (s-u) (by omega), sq_nonneg (s-u)],
            by linarith only [ok (s+2*t+u) (by omega)]⟩)
          (fun hp => ⟨s,u,-t,hp,by ring,by omega,by omega,
            by nlinarith only [ok (s-t) (by omega), sq_nonneg (s-t)],
            by linarith only [ok (s+2*u+t) (by omega)]⟩)))

/- ## The full modular calculation and its lift -/

set_option maxHeartbeats 90000000 in
theorem residue_test :
    let valid := fun (d a x y z b c e : ℤ) =>
      let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
      let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
      let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9
    let works := fun (d a b c e x y z : ℤ) =>
      ∃ p ∈ [(b,c,e),(b,e,c),(c,b,e),(c,e,b),(e,b,c),(e,c,b)],
        ∃ i ∈ [1,-1], ∃ j ∈ [1,-1], ∃ k ∈ [1,-1],
          valid d a x y z (i*p.1) (j*p.2.1) (k*p.2.2)
    ∀ q ∈ ([(1,6,1,3,2),(1,6,7,3,2),(7,0,1,3,2),(7,0,7,3,2),
      (5,2,1,1,2),(5,2,1,7,2),(5,2,7,1,2),(5,2,7,7,2),
      (11,4,1,1,2),(11,4,1,7,2),(11,4,7,1,2),(11,4,7,7,2)] : List (ℤ × ℤ × ℤ × ℤ × ℤ)),
    ∀ x y z : Fin 12, (x.val^2+y.val^2+z.val^2)%12 = 2 →
      let G := works q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      G x.val y.val z.val ∨ (G y.val x.val z.val ∧
        (G x.val z.val y.val ∨ G x.val y.val (-z.val : ℤ) ∨ G x.val z.val (-y.val : ℤ))) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  iterate 11 (refine ⟨?_, ?_⟩; · as_aux_lemma => decide +kernel)
  decide +kernel

/-- The sign and permutation search may be run on any representatives modulo 12. -/
theorem lift_signs (d a b c e x y z X Y Z : ℤ)
    (hx : X ≡ x [ZMOD 12]) (hy : Y ≡ y [ZMOD 12]) (hz : Z ≡ z [ZMOD 12]) :
    let valid := fun (D S X' Y' Z' B C E : ℤ) =>
      let U := (D-C^2-E^2)*X' + (B*C-S*E)*Y' + (B*E+S*C)*Z'
      let V := (B*C+S*E)*X' + (D-B^2-E^2)*Y' + (C*E-S*B)*Z'
      let W := (B*E-S*C)*X' + (C*E+S*B)*Y' + (D-B^2-C^2)*Z'
      (U+W)%6 = 5 ∧ (U-V-W)%6 = 0 ∧ (U+2*V-W)%12 = 9
    (∃ p ∈ [(b%12,c%12,e%12),(b%12,e%12,c%12),(c%12,b%12,e%12),
        (c%12,e%12,b%12),(e%12,b%12,c%12),(e%12,c%12,b%12)],
      ∃ i ∈ [1,-1], ∃ j ∈ [1,-1], ∃ k ∈ [1,-1],
        valid (d%12) (a%12) X Y Z (i*p.1) (j*p.2.1) (k*p.2.2)) →
    ∃ B C E : ℤ, B^2+C^2+E^2 = b^2+c^2+e^2 ∧ valid d a x y z B C E := by
  rintro valid ⟨p,hp,i,hi,j,hj,k,hk,h⟩
  obtain ⟨⟨u,v,w⟩, hmem, heq⟩ := List.mem_map.mp
    (show p ∈ [(b,c,e),(b,e,c),(c,b,e),(c,e,b),(e,b,c),(e,c,b)].map
      (fun q => (q.1%12,q.2.1%12,q.2.2%12)) from hp)
  have hnorm : (i*u)^2+(j*v)^2+(k*w)^2 = b^2+c^2+e^2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem hi hj hk
    simp only [mul_pow, show i^2 = 1 by rcases hi with rfl | rfl <;> norm_num,
      show j^2 = 1 by rcases hj with rfl | rfl <;> norm_num,
      show k^2 = 1 by rcases hk with rfl | rfl <;> norm_num, one_mul]
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 <;> simp only [h0.1,h0.2.1,h0.2.2] <;> ring
  have pass (U V W U' V' W' : ℤ)
      (hu : U ≡ U' [ZMOD 12]) (hv : V ≡ V' [ZMOD 12]) (hw : W ≡ W' [ZMOD 12])
      (h0 : (U+W)%6 = 5 ∧ (U-V-W)%6 = 0 ∧ (U+2*V-W)%12 = 9) :
      (U'+W')%6 = 5 ∧ (U'-V'-W')%6 = 0 ∧ (U'+2*V'-W')%12 = 9 :=
    ⟨((hu.add hw).of_dvd (by decide : (6:ℤ) ∣ 12)).eq.symm.trans h0.1,
      (((hu.sub hv).sub hw).of_dvd (by decide : (6:ℤ) ∣ 12)).eq.symm.trans h0.2.1,
      ((hu.add (hv.mul_left 2)).sub hw).eq.symm.trans h0.2.2⟩
  subst p
  refine ⟨i*u,j*v,k*w,hnorm,pass _ _ _ _ _ _ ?_ ?_ ?_ h⟩ <;>
    gcongr <;> first | assumption | exact Int.mod_modEq _ _

/-- Quaternion criterion. The inequalities only involve its squared lengths. -/
theorem cubic_multiplier (d a b c e s t u : ℤ)
    (hd : 0 < d) (hnorm : a^2+b^2+c^2+e^2 = 2*d)
    (hr : 40*(b^2+c^2+e^2) < d)
    (hq : (d%12,a%12,b%12,c%12,e%12) ∈
      [(1,6,1,3,2),(1,6,7,3,2),(7,0,1,3,2),(7,0,7,3,2),
      (5,2,1,1,2),(5,2,1,7,2),(5,2,7,1,2),(5,2,7,7,2),
      (11,4,1,1,2),(11,4,1,7,2),(11,4,7,1,2),(11,4,7,7,2)])
    (hs : 0 < s) (hst : t ≤ s) (htu : u ≤ t) (hu : 0 ≤ u)
    (hn : (s^2+t^2+u^2)%12 = 2) :
    ∃ A B C : ℤ, A^2+B^2+C^2 = d^2*(s^2+t^2+u^2) ∧
      0 < A+C ∧ 0 < A+2*B-C ∧ (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧
        (A+2*B-C)%12 = 9 := by
  let R (x : ℤ) : Fin 12 := ⟨(x%12).toNat, by omega⟩
  have hm (x : ℤ) : ((R x).val : ℤ) ≡ x [ZMOD 12] := by
    change (((x%12).toNat : ℤ) % 12) = x%12
    omega
  have hn' : ((R s).val^2+(R t).val^2+(R u).val^2)%12 = 2 := by
    exact_mod_cast (((((hm s).pow 2).add ((hm t).pow 2)).add ((hm u).pow 2)).eq.trans hn)
  have h0 := residue_test _ hq (R s) (R t) (R u) hn'
  obtain ⟨x,y,z,⟨i,j,k,hijk,htest⟩,heq,hY,hV,hy,hv⟩ :=
    choose_in_cone (fun x y z => ∃ i j k : ℤ,
      i^2+j^2+k^2 = b^2+c^2+e^2 ∧
      let A := (d-j^2-k^2)*x + (i*j-a*k)*y + (i*k+a*j)*z
      let B := (i*j+a*k)*x + (d-i^2-k^2)*y + (j*k-a*i)*z
      let C := (i*k-a*j)*x + (j*k+a*i)*y + (d-i^2-j^2)*z
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9)
      s t u hs hst htu hu (h0.imp
        (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm t) (hm u))
        (And.imp (lift_signs d a b c e _ _ _ _ _ _ (hm t) (hm s) (hm u))
          (Or.imp (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm u) (hm t))
            (Or.imp (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm t) (hm u).neg)
              (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm u) (hm t).neg)))))
  have hout := rotate_in_cone d a i j k x y z hd (by linarith only [hijk,hnorm])
    (by linarith only [hijk,hr]) hY hV hy hv
  exact ⟨_, _, _, hout.2.2.trans (congrArg (fun N => d^2*N) heq), hout.1, hout.2.1, htest⟩

/- ## The uniform theorem and the two remaining hypotheses -/

/-- For a given remainder, put its three-square representation in the required classes. -/
theorem quaternion_entries (d a r : ℕ) (hr8 : r%8 = 6)
    (hd : (d%12 = 1 ∧ a%12 = 6 ∧ r%3 = 2) ∨ (d%12 = 7 ∧ a%12 = 0 ∧ r%3 = 2) ∨
       (d%12 = 5 ∧ a%12 = 2 ∧ r%3 = 0) ∨ (d%12 = 11 ∧ a%12 = 4 ∧ r%3 = 0)) :
    ∃ b c e : ℤ, b^2+c^2+e^2 = r ∧
    ((d:ℤ)%12,(a:ℤ)%12,b%12,c%12,e%12) ∈
      [(1,6,1,3,2),(1,6,7,3,2),(7,0,1,3,2),(7,0,7,3,2),
      (5,2,1,1,2),(5,2,1,7,2),(5,2,7,1,2),(5,2,7,7,2),
      (11,4,1,1,2),(11,4,1,7,2),(11,4,7,1,2),(11,4,7,7,2)] := by
  obtain ⟨x,y,z,h⟩ := Seed.three_squares_two_mod_four r (by omega)
  have he : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = r := by exact_mod_cast h
  obtain ⟨i,j,k,he',hi,hj,hk⟩ := order_squares x y z (by omega)
  obtain ⟨u,v,w,huv,hu,hv,hw,hw3⟩ := fix_even i j k hi hj hk (by omega)
  obtain ⟨b,c,e,hq,hb,he0,hc⟩ := normalize_norm u v w hu hv hw hw3 (by omega)
  exact ⟨b,c,e,by omega,in_table d a r b c e hb he0 (by omega) (by exact_mod_cast hd)⟩

theorem seed_ordered (m : ℕ) (hm : m%6 = 1) :
    ∃ s t u : ℤ, 0 < s ∧ t ≤ s ∧ u ≤ t ∧ 0 ≤ u ∧ s^2+t^2+u^2 = 2*(m:ℤ) := by
  obtain ⟨x,y,z,h⟩ := Seed.three_squares_two_mod_four (2*m) (by omega)
  have hp : 0 < x ∨ 0 < y ∨ 0 < z := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0.1, Nat.eq_zero_of_le_zero h0.2.1,
      Nat.eq_zero_of_le_zero h0.2.2] at h
    omega
  have hh : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = 2*(m:ℤ) := by exact_mod_cast h
  exact if h1 : y ≤ x ∧ z ≤ x then
      if h2 : z ≤ y then ⟨x,y,z,by omega,by omega,by omega,by omega,hh⟩
      else ⟨x,z,y,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
    else if h2 : z ≤ y then
      if h3 : z ≤ x then ⟨y,x,z,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
      else ⟨y,z,x,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
    else if h3 : y ≤ x then ⟨z,x,y,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
    else ⟨z,y,x,by omega,by omega,by omega,by omega,by linarith only [hh]⟩

theorem from_cubic (n : ℕ) (A B C : ℤ) (hn : A^2+B^2+C^2 = 12*(n:ℤ)+2)
    (hy : 0 < A+C) (hz : 0 < A+2*B-C)
    (h1 : (A+C)%6 = 5) (h2 : (A-B-C)%6 = 0) (h3 : (A+2*B-C)%12 = 9) :
    0 < OeisA160324.a n := by
  let x := (A-B-C)/6
  let y := (A+C+1)/6
  let z := (A+2*B-C+3)/12
  apply of_quadrant (x:=x) (y:=y) (z:=z) (by omega) (by omega)
  linarith only [hn, congrArg (fun t : ℤ => t^2) (show 6*x = A-B-C by omega),
    congrArg (fun t : ℤ => t^2) (show 6*y-1 = A+C by omega),
    congrArg (fun t : ℤ => t^2) (show 3*(4*z-1) = A+2*B-C by omega)]

theorem square_quotient (d n : ℕ) (h : d^2 ∣ 6*n+1) :
    ∃ m : ℕ, d^2%6 = 1 ∧ m%6 = 1 ∧ 6*n+1 = d^2*m := by
  obtain ⟨m,hm⟩ := h
  have test : ∀ i j : Fin 6, (i.val^2%6*(j.val%6))%6 = 1 →
      i.val^2%6 = 1 ∧ j.val = 1 := by decide +kernel
  have hr : (d^2*m)%6 = 1 := by omega
  rw [Nat.mul_mod, Nat.pow_mod] at hr
  have h0 := test ⟨d%6,by omega⟩ ⟨m%6,by omega⟩ (by simpa only [Nat.mod_mod] using hr)
  exact ⟨m, (Nat.pow_mod d 2 6).trans h0.1, h0.2, hm⟩

/-- A sufficient test for every multiplier, including those below the uniform bound. -/
theorem multiplier_test (d a r n : ℕ) (he : a^2+r = 2*d)
    (hr : 40*r < d) (hr8 : r%8 = 6)
    (hd : (d%12 = 1 ∧ a%12 = 6 ∧ r%3 = 2) ∨ (d%12 = 7 ∧ a%12 = 0 ∧ r%3 = 2) ∨
       (d%12 = 5 ∧ a%12 = 2 ∧ r%3 = 0) ∨ (d%12 = 11 ∧ a%12 = 4 ∧ r%3 = 0))
    (h : d^2 ∣ 6*n+1) : 0 < OeisA160324.a n := by
  obtain ⟨m,_,hm,hdiv⟩ := square_quotient d n h
  obtain ⟨s,t,u,hs,hst,htu,hu,hn⟩ := seed_ordered m hm
  obtain ⟨b,c,e,hq,hclass⟩ := quaternion_entries d a r hr8 hd
  have ha : (a:ℤ)^2+r = 2*(d:ℤ) := by exact_mod_cast he
  obtain ⟨A,B,C,hrot,hy,hz,h1,h2,h3⟩ :=
    cubic_multiplier d a b c e s t u (by omega) (by linarith only [hq,ha])
      (by omega) hclass hs hst htu hu (by omega)
  have hh : 6*(n:ℤ)+1 = (d:ℤ)^2*m := by exact_mod_cast hdiv
  exact from_cubic n A B C (by linear_combination hrot + (d:ℤ)^2 * hn - 2 * hh) hy hz h1 h2 h3

/-- All sufficiently large square multipliers work. No restriction on the quotient. -/
theorem large_multiplier (d n : ℕ) (hbig : 1843200 ≤ d) (h : d^2 ∣ 6*n+1) :
    0 < OeisA160324.a n := by
  obtain ⟨_,hd,_,_⟩ := square_quotient d n h
  obtain ⟨a,r,he,hr,h8,hres⟩ := choose_scalar d hd hbig
  exact multiplier_test d a r n he hr h8 hres h

/- Begin generated sectors. See experiments/sectors.py. -/
set_option maxHeartbeats 6000000 in
private theorem tag_exists (p q r : ℤ) (h : (p^2+q^2+r^2)%12 = 2)
    (hp : p%3 ≠ 0) (hq : q%3 ≠ 0) (hr : r%3 = 0) :
    ∃ t ∈ ([(1,1,0),(1,1,6),(1,2,3),(1,2,9),(1,4,3),(1,4,9),
      (1,5,0),(1,5,6),(1,7,0),(1,7,6),(1,8,3),(1,8,9),
      (1,10,3),(1,10,9),(1,11,0),(1,11,6),(2,1,3),(2,1,9),
      (2,5,3),(2,5,9),(2,7,3),(2,7,9),(2,11,3),(2,11,9),
      (4,1,3),(4,1,9),(4,5,3),(4,5,9),(4,7,3),(4,7,9),
      (4,11,3),(4,11,9),(5,1,0),(5,1,6),(5,2,3),(5,2,9),
      (5,4,3),(5,4,9),(5,5,0),(5,5,6),(5,7,0),(5,7,6),
      (5,8,3),(5,8,9),(5,10,3),(5,10,9),(5,11,0),(5,11,6)] : List (ℤ × ℤ × ℤ)), ((p%12 = t.1 ∧ q%12 = t.2.1 ∧ r%12 = t.2.2) ∨
      (p%12 = (t.1+6)%12 ∧ q%12 = (t.2.1+6)%12 ∧ r%12 = (t.2.2+6)%12)) := by
  have small : ∀ a b c : Fin 12, ((a.val:ℤ)^2+(b.val:ℤ)^2+(c.val:ℤ)^2)%12 = 2 →
      (a.val:ℤ)%3 ≠ 0 → (b.val:ℤ)%3 ≠ 0 → (c.val:ℤ)%3 = 0 →
      ∃ t ∈ ([(1,1,0),(1,1,6),(1,2,3),(1,2,9),(1,4,3),(1,4,9),
      (1,5,0),(1,5,6),(1,7,0),(1,7,6),(1,8,3),(1,8,9),
      (1,10,3),(1,10,9),(1,11,0),(1,11,6),(2,1,3),(2,1,9),
      (2,5,3),(2,5,9),(2,7,3),(2,7,9),(2,11,3),(2,11,9),
      (4,1,3),(4,1,9),(4,5,3),(4,5,9),(4,7,3),(4,7,9),
      (4,11,3),(4,11,9),(5,1,0),(5,1,6),(5,2,3),(5,2,9),
      (5,4,3),(5,4,9),(5,5,0),(5,5,6),(5,7,0),(5,7,6),
      (5,8,3),(5,8,9),(5,10,3),(5,10,9),(5,11,0),(5,11,6)] : List (ℤ × ℤ × ℤ)), (((a.val:ℤ)%12 = t.1 ∧ (b.val:ℤ)%12 = t.2.1 ∧ (c.val:ℤ)%12 = t.2.2) ∨
      ((a.val:ℤ)%12 = (t.1+6)%12 ∧ (b.val:ℤ)%12 = (t.2.1+6)%12 ∧ (c.val:ℤ)%12 = (t.2.2+6)%12)) := by
    decide +kernel
  let f (x : ℤ) : Fin 12 := ⟨(x%12).toNat,by omega⟩
  have hf (x : ℤ) : ((f x).val:ℤ) = x%12 := by dsimp [f]; omega
  have hm (x : ℤ) : ((f x).val:ℤ) ≡ x [ZMOD 12] := by rw [hf]; exact Int.mod_modEq _ _
  have ht := small (f p) (f q) (f r)
    (((((hm p).pow 2).add ((hm q).pow 2)).add ((hm r).pow 2)).eq.trans h)
    (by rw [hf]; omega) (by rw [hf]; omega) (by rw [hf]; omega)
  simpa only [hf,Int.emod_emod] using ht

private theorem sector5_0 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 1 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 7 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ -p+7*r ∧ 0 ≤ 7*p-10*q+r
  · exact Or.inl ⟨3*p+4*r, -5*q, -4*p+3*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -3*p-4*q+5*r ∧ 0 ≤ 11*p-2*q+5*r
  · exact Or.inl ⟨5*r, 4*p-3*q, -3*p-4*q, by ring, by omega⟩
  by_cases k2 : 0 ≤ 4*p-5*q-3*r ∧ 0 ≤ 2*p-5*q+11*r
  · exact Or.inl ⟨-5*q, 3*p+4*r, 4*p-3*r, by ring, by omega⟩
  exact Or.inr (by omega)

private theorem sector5_1 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 1 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 7 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p-4*q+5*r ∧ 0 ≤ 5*p+10*q+5*r
  · exact Or.inl ⟨5*r, 4*p+3*q, 3*p-4*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 5*q-5*r ∧ 0 ≤ 10*p+5*q+5*r
  · exact Or.inl ⟨5*q, 5*p, -5*r, by ring, by omega⟩
  omega

private theorem sector5_2 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 2 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 8 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-3*q+4*r ∧ 0 ≤ 5*p+11*q+2*r
  · exact Or.inl ⟨5*p, 4*q+3*r, -3*q+4*r, by ring, by omega⟩
  omega

private theorem sector5_3 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 2 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 8 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-3*q+4*r ∧ 0 ≤ 5*p+11*q+2*r
  · exact Or.inl ⟨5*p, 4*q+3*r, -3*q+4*r, by ring, by omega⟩
  omega

private theorem sector5_4 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 4 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 10 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+7*q ∧ 0 ≤ 7*p-q+10*r
  · exact Or.inl ⟨4*p+3*q, 5*r, -3*p+4*q, by ring, by omega⟩
  omega

private theorem sector5_5 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 4 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 10 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+7*q ∧ 0 ≤ 7*p-q+10*r
  · exact Or.inl ⟨4*p+3*q, 5*r, -3*p+4*q, by ring, by omega⟩
  omega

private theorem sector5_6 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 5 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 11 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ q+7*r ∧ 0 ≤ 10*p+7*q-r
  · exact Or.inl ⟨4*q+3*r, 5*p, -3*q+4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -5*p-4*q+3*r ∧ 0 ≤ -5*p+10*q+5*r
  · exact Or.inl ⟨-5*p, 3*q+4*r, -4*q+3*r, by ring, by omega⟩
  omega

private theorem sector5_7 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 5 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 11 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p+4*q+5*r ∧ 0 ≤ 5*p-10*q+5*r
  · exact Or.inl ⟨5*r, 4*p-3*q, 3*p+4*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 7*q-r ∧ 0 ≤ 10*p+q+7*r
  · exact Or.inl ⟨4*q+3*r, 5*p, 3*q-4*r, by ring, by omega⟩
  omega

private theorem sector5_8 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 7 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 1 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ -q+7*r ∧ 0 ≤ 10*p-7*q-r
  · exact Or.inl ⟨-4*q+3*r, 5*p, 3*q+4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 4*p-5*q+3*r ∧ 0 ≤ -2*p+5*q+11*r
  · exact Or.inl ⟨4*p+3*r, -3*p+4*r, -5*q, by ring, by omega⟩
  by_cases k2 : 0 ≤ 5*q-5*r ∧ 0 ≤ 10*p+5*q+5*r
  · exact Or.inl ⟨5*q, 5*p, -5*r, by ring, by omega⟩
  omega

private theorem sector5_9 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 7 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 1 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p-4*q+5*r ∧ 0 ≤ 5*p+10*q+5*r
  · exact Or.inl ⟨5*r, 4*p+3*q, 3*p-4*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 5*p-5*r ∧ 0 ≤ 5*p+10*q+5*r
  · exact Or.inl ⟨5*p, 5*q, -5*r, by ring, by omega⟩
  omega

private theorem sector5_10 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 8 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 2 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p-5*q+4*r ∧ 0 ≤ 11*p+5*q-2*r
  · exact Or.inl ⟨3*p+4*r, 4*p-3*r, -5*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 7*q+r ∧ 0 ≤ 10*p+q-7*r
  · exact Or.inl ⟨4*q-3*r, 5*p, 3*q+4*r, by ring, by omega⟩
  by_cases k2 : 0 ≤ -4*p-3*q+5*r ∧ 0 ≤ 10*p-5*q+5*r
  · exact Or.inl ⟨5*r, 3*p-4*q, -4*p-3*q, by ring, by omega⟩
  omega

private theorem sector5_11 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 8 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 2 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ q+7*r ∧ 0 ≤ 10*p+7*q-r
  · exact Or.inl ⟨4*q+3*r, 5*p, -3*q+4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 7*q+r ∧ 0 ≤ -10*p-q+7*r
  · exact Or.inl ⟨3*q+4*r, -5*p, 4*q-3*r, by ring, by omega⟩
  omega

private theorem sector5_12 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 10 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 4 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ -q+7*r ∧ 0 ≤ 10*p-7*q-r
  · exact Or.inl ⟨-4*q+3*r, 5*p, 3*q+4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 4*p-5*q+3*r ∧ 0 ≤ -2*p+5*q+11*r
  · exact Or.inl ⟨4*p+3*r, -3*p+4*r, -5*q, by ring, by omega⟩
  by_cases k2 : 0 ≤ 5*q+5*r ∧ 0 ≤ 10*p+5*q-5*r
  · exact Or.inl ⟨5*q, 5*p, 5*r, by ring, by omega⟩
  omega

private theorem sector5_13 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 10 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 4 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p+q ∧ 0 ≤ p-7*q+10*r
  · exact Or.inl ⟨4*p-3*q, 5*r, 3*p+4*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 5*q-5*r ∧ 0 ≤ 10*p+5*q+5*r
  · exact Or.inl ⟨5*q, 5*p, -5*r, by ring, by omega⟩
  omega

private theorem sector5_14 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 11 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 5 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p+5*q-3*r ∧ 0 ≤ 2*p+5*q+11*r
  · exact Or.inl ⟨5*q, 3*p+4*r, 4*p-3*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -4*p+3*q+5*r ∧ 0 ≤ -2*p-11*q+5*r
  · exact Or.inl ⟨5*r, -3*p-4*q, -4*p+3*q, by ring, by omega⟩
  omega

private theorem sector5_15 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 11 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 5 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ q+7*r ∧ 0 ≤ 10*p+7*q-r
  · exact Or.inl ⟨4*q+3*r, 5*p, -3*q+4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -7*p+r ∧ 0 ≤ p+10*q+7*r
  · exact Or.inl ⟨-3*p+4*r, 5*q, -4*p-3*r, by ring, by omega⟩
  omega

private theorem sector5_16 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 1 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 7 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-5*q ∧ 0 ≤ 5*p+5*q+10*r
  · exact Or.inl ⟨5*p, 5*r, -5*q, by ring, by omega⟩
  omega

private theorem sector5_17 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 1 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 7 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-5*q ∧ 0 ≤ 5*p+5*q+10*r
  · exact Or.inl ⟨5*p, 5*r, -5*q, by ring, by omega⟩
  omega

private theorem sector5_18 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 5 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 11 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p+r ∧ 0 ≤ -p+10*q+7*r
  · exact Or.inl ⟨3*p+4*r, 5*q, 4*p-3*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ p+7*r ∧ 0 ≤ 7*p-10*q-r
  · exact Or.inl ⟨4*p+3*r, -5*q, -3*p+4*r, by ring, by omega⟩
  omega

private theorem sector5_19 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 5 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 11 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-4*q+3*r ∧ 0 ≤ 5*p+10*q+5*r
  · exact Or.inl ⟨5*p, 3*q+4*r, -4*q+3*r, by ring, by omega⟩
  omega

private theorem sector5_20 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 7 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 1 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+7*r ∧ 0 ≤ 7*p+10*q-r
  · exact Or.inl ⟨4*p+3*r, 5*q, -3*p+4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 3*p+5*q+4*r ∧ 0 ≤ -5*p-5*q+10*r
  · exact Or.inl ⟨3*p+4*r, -4*p+3*r, 5*q, by ring, by omega⟩
  omega

private theorem sector5_21 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 7 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 1 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p+4*q+3*r ∧ 0 ≤ 5*p-10*q+5*r
  · exact Or.inl ⟨5*p, -3*q+4*r, 4*q+3*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 5*p+4*q-3*r ∧ 0 ≤ -5*p+10*q+5*r
  · exact Or.inl ⟨4*q-3*r, 3*q+4*r, 5*p, by ring, by omega⟩
  omega

private theorem sector5_22 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 11 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 5 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p+5*q ∧ 0 ≤ 5*p-5*q+10*r
  · exact Or.inl ⟨5*p, 5*r, 5*q, by ring, by omega⟩
  omega

private theorem sector5_23 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 11 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 5 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-4*q+3*r ∧ 0 ≤ 5*p+10*q+5*r
  · exact Or.inl ⟨5*p, 3*q+4*r, -4*q+3*r, by ring, by omega⟩
  omega

private theorem sector5_24 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 1 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 7 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+7*q ∧ 0 ≤ 7*p-q+10*r
  · exact Or.inl ⟨4*p+3*q, 5*r, -3*p+4*q, by ring, by omega⟩
  omega

private theorem sector5_25 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 1 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 7 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+7*q ∧ 0 ≤ 7*p-q+10*r
  · exact Or.inl ⟨4*p+3*q, 5*r, -3*p+4*q, by ring, by omega⟩
  omega

private theorem sector5_26 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 5 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 11 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-3*q+4*r ∧ 0 ≤ 5*p+11*q+2*r
  · exact Or.inl ⟨5*p, 4*q+3*r, -3*q+4*r, by ring, by omega⟩
  omega

private theorem sector5_27 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 5 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 11 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-3*q+4*r ∧ 0 ≤ 5*p+11*q+2*r
  · exact Or.inl ⟨5*p, 4*q+3*r, -3*q+4*r, by ring, by omega⟩
  omega

private theorem sector5_28 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 7 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 1 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p-4*q+5*r ∧ 0 ≤ 5*p+10*q+5*r
  · exact Or.inl ⟨5*r, 4*p+3*q, 3*p-4*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 5*p-5*r ∧ 0 ≤ 5*p+10*q+5*r
  · exact Or.inl ⟨5*p, 5*q, -5*r, by ring, by omega⟩
  omega

private theorem sector5_29 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 7 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 1 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p+q ∧ 0 ≤ p-7*q+10*r
  · exact Or.inl ⟨4*p-3*q, 5*r, 3*p+4*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 5*p+5*r ∧ 0 ≤ 5*p+10*q-5*r
  · exact Or.inl ⟨5*p, 5*q, 5*r, by ring, by omega⟩
  omega

private theorem sector5_30 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 11 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 5 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p-5*q+4*r ∧ 0 ≤ 11*p+5*q-2*r
  · exact Or.inl ⟨3*p+4*r, 4*p-3*r, -5*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 5*p+5*r ∧ 0 ≤ -5*p+10*q+5*r
  · exact Or.inl ⟨5*r, 5*q, 5*p, by ring, by omega⟩
  omega

private theorem sector5_31 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 11 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 5 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p-5*q+4*r ∧ 0 ≤ 11*p+5*q-2*r
  · exact Or.inl ⟨3*p+4*r, 4*p-3*r, -5*q, by ring, by omega⟩
  by_cases k1 : 0 ≤ 3*p+4*q+5*r ∧ 0 ≤ -5*p+10*q-5*r
  · exact Or.inl ⟨3*p+4*q, -4*p+3*q, 5*r, by ring, by omega⟩
  by_cases k2 : 0 ≤ -5*p-4*q+3*r ∧ 0 ≤ 5*p+2*q+11*r
  · exact Or.inl ⟨-4*q+3*r, 3*q+4*r, -5*p, by ring, by omega⟩
  omega

private theorem sector5_32 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 1 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 7 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*q+5*r ∧ 0 ≤ 10*p-5*q+5*r
  · exact Or.inl ⟨5*r, 5*p, 5*q, by ring, by omega⟩
  omega

private theorem sector5_33 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 1 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 7 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p-r ∧ 0 ≤ p+10*q+7*r
  · exact Or.inl ⟨4*p+3*r, 5*q, 3*p-4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -5*p+5*r ∧ 0 ≤ 5*p-10*q+5*r
  · exact Or.inl ⟨5*r, -5*q, -5*p, by ring, by omega⟩
  omega

private theorem sector5_34 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 2 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 8 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*q+r ∧ 0 ≤ 10*p-q+7*r
  · exact Or.inl ⟨3*q+4*r, 5*p, 4*q-3*r, by ring, by omega⟩
  omega

private theorem sector5_35 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 2 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 8 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ q+7*r ∧ 0 ≤ 10*p-7*q+r
  · exact Or.inl ⟨-3*q+4*r, 5*p, 4*q+3*r, by ring, by omega⟩
  omega

private theorem sector5_36 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 4 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 10 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*q+5*r ∧ 0 ≤ 10*p-5*q+5*r
  · exact Or.inl ⟨5*r, 5*p, 5*q, by ring, by omega⟩
  omega

private theorem sector5_37 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 4 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 10 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p+3*q+5*r ∧ 0 ≤ 10*p-5*q-5*r
  · exact Or.inl ⟨4*p+3*q, 3*p-4*q, 5*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -3*p+5*q+4*r ∧ 0 ≤ 11*p+5*q+2*r
  · exact Or.inl ⟨5*q, 4*p+3*r, -3*p+4*r, by ring, by omega⟩
  omega

private theorem sector5_38 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 5 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 11 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*q+r ∧ 0 ≤ 10*p-q+7*r
  · exact Or.inl ⟨3*q+4*r, 5*p, 4*q-3*r, by ring, by omega⟩
  omega

private theorem sector5_39 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 5 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 11 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ q+7*r ∧ 0 ≤ 10*p-7*q+r
  · exact Or.inl ⟨-3*q+4*r, 5*p, 4*q+3*r, by ring, by omega⟩
  omega

private theorem sector5_40 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 7 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 1 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+7*r ∧ 0 ≤ 7*p+10*q-r
  · exact Or.inl ⟨4*p+3*r, 5*q, -3*p+4*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -4*p-5*q+3*r ∧ 0 ≤ 2*p+5*q+11*r
  · exact Or.inl ⟨-4*p+3*r, 3*p+4*r, -5*q, by ring, by omega⟩
  omega

private theorem sector5_41 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 7 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 1 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*q+5*r ∧ 0 ≤ 10*p-5*q+5*r
  · exact Or.inl ⟨5*r, 5*p, 5*q, by ring, by omega⟩
  omega

private theorem sector5_42 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 8 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 2 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ q+7*r ∧ 0 ≤ 10*p-7*q+r
  · exact Or.inl ⟨-3*q+4*r, 5*p, 4*q+3*r, by ring, by omega⟩
  omega

private theorem sector5_43 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 8 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 2 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*q+r ∧ 0 ≤ 10*p-q+7*r
  · exact Or.inl ⟨3*q+4*r, 5*p, 4*q-3*r, by ring, by omega⟩
  omega

private theorem sector5_44 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 10 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 4 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*p-5*q ∧ 0 ≤ 5*p+5*q+10*r
  · exact Or.inl ⟨5*p, 5*r, -5*q, by ring, by omega⟩
  omega

private theorem sector5_45 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 10 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 4 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 5*q+5*r ∧ 0 ≤ 10*p-5*q+5*r
  · exact Or.inl ⟨5*r, 5*p, 5*q, by ring, by omega⟩
  omega

private theorem sector5_46 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 11 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 5 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ q+7*r ∧ 0 ≤ 10*p-7*q+r
  · exact Or.inl ⟨-3*q+4*r, 5*p, 4*q+3*r, by ring, by omega⟩
  omega

private theorem sector5_47 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 11 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 5 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*q+r ∧ 0 ≤ 10*p-q+7*r
  · exact Or.inl ⟨3*q+4*r, 5*p, 4*q-3*r, by ring, by omega⟩
  omega

set_option maxHeartbeats 5000000 in
theorem sectors5 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p^2+q^2+r^2)%12 = 2) (hp3 : p%3 ≠ 0) (hq3 : q%3 ≠ 0) (hr3 : r%3 = 0) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  obtain ⟨t,ht,he⟩ := tag_exists p q r h hp3 hq3 hr3
  have go : ∀ t ∈ ([(1,1,0),(1,1,6),(1,2,3),(1,2,9),(1,4,3),(1,4,9),
      (1,5,0),(1,5,6),(1,7,0),(1,7,6),(1,8,3),(1,8,9),
      (1,10,3),(1,10,9),(1,11,0),(1,11,6),(2,1,3),(2,1,9),
      (2,5,3),(2,5,9),(2,7,3),(2,7,9),(2,11,3),(2,11,9),
      (4,1,3),(4,1,9),(4,5,3),(4,5,9),(4,7,3),(4,7,9),
      (4,11,3),(4,11,9),(5,1,0),(5,1,6),(5,2,3),(5,2,9),
      (5,4,3),(5,4,9),(5,5,0),(5,5,6),(5,7,0),(5,7,6),
      (5,8,3),(5,8,9),(5,10,3),(5,10,9),(5,11,0),(5,11,6)] : List (ℤ × ℤ × ℤ)), ((p%12 = t.1 ∧ q%12 = t.2.1 ∧ r%12 = t.2.2) ∨
      (p%12 = (t.1+6)%12 ∧ q%12 = (t.2.1+6)%12 ∧ r%12 = (t.2.2+6)%12)) →
    (∃ A B C : ℤ, A^2+B^2+C^2 = 5^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 1 ∧ q%3 = 1 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨sector5_0 p q r hp hq hr,
      sector5_1 p q r hp hq hr,
      sector5_2 p q r hp hq hr,
      sector5_3 p q r hp hq hr,
      sector5_4 p q r hp hq hr,
      sector5_5 p q r hp hq hr,
      sector5_6 p q r hp hq hr,
      sector5_7 p q r hp hq hr,
      sector5_8 p q r hp hq hr,
      sector5_9 p q r hp hq hr,
      sector5_10 p q r hp hq hr,
      sector5_11 p q r hp hq hr,
      sector5_12 p q r hp hq hr,
      sector5_13 p q r hp hq hr,
      sector5_14 p q r hp hq hr,
      sector5_15 p q r hp hq hr,
      sector5_16 p q r hp hq hr,
      sector5_17 p q r hp hq hr,
      sector5_18 p q r hp hq hr,
      sector5_19 p q r hp hq hr,
      sector5_20 p q r hp hq hr,
      sector5_21 p q r hp hq hr,
      sector5_22 p q r hp hq hr,
      sector5_23 p q r hp hq hr,
      sector5_24 p q r hp hq hr,
      sector5_25 p q r hp hq hr,
      sector5_26 p q r hp hq hr,
      sector5_27 p q r hp hq hr,
      sector5_28 p q r hp hq hr,
      sector5_29 p q r hp hq hr,
      sector5_30 p q r hp hq hr,
      sector5_31 p q r hp hq hr,
      sector5_32 p q r hp hq hr,
      sector5_33 p q r hp hq hr,
      sector5_34 p q r hp hq hr,
      sector5_35 p q r hp hq hr,
      sector5_36 p q r hp hq hr,
      sector5_37 p q r hp hq hr,
      sector5_38 p q r hp hq hr,
      sector5_39 p q r hp hq hr,
      sector5_40 p q r hp hq hr,
      sector5_41 p q r hp hq hr,
      sector5_42 p q r hp hq hr,
      sector5_43 p q r hp hq hr,
      sector5_44 p q r hp hq hr,
      sector5_45 p q r hp hq hr,
      sector5_46 p q r hp hq hr,
      sector5_47 p q r hp hq hr⟩
  exact go t ht he

private theorem sector11_0 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 1 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 7 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 26*p-5*q+5*r
  · exact Or.inl ⟨6*p+9*q+2*r, 7*p-6*q+6*r, -6*p+2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_1 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 1 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 7 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+4*q+15*r ∧ 0 ≤ 25*p-10*q+r
  · exact Or.inl ⟨7*p+6*q+6*r, 6*p-9*q+2*r, -6*p-2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_2 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 2 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 8 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p-q+15*r ∧ 0 ≤ 10*p+25*q-r
  · exact Or.inl ⟨-2*p+6*q+9*r, 9*p+6*q-2*r, 6*p-7*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -13*p+3*q+8*r ∧ 0 ≤ 13*p+19*q+14*r
  · exact Or.inl ⟨-6*p+9*q+2*r, 6*p+2*q+9*r, -7*p-6*q+6*r, by ring, by omega⟩
  omega

private theorem sector11_3 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 2 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 8 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 15*p+q-4*r ∧ 0 ≤ p+25*q+10*r
  · exact Or.inl ⟨6*p+7*q-6*r, 2*p+6*q+9*r, 9*p-6*q+2*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -13*p+3*q+8*r ∧ 0 ≤ 13*p+19*q+14*r
  · exact Or.inl ⟨-6*p+9*q+2*r, 6*p+2*q+9*r, -7*p-6*q+6*r, by ring, by omega⟩
  omega

private theorem sector11_4 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 4 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 10 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 26*p-5*q+5*r
  · exact Or.inl ⟨6*p+9*q+2*r, 7*p-6*q+6*r, -6*p+2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_5 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 4 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 10 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 15*p-q+4*r ∧ 0 ≤ -p+25*q+10*r
  · exact Or.inl ⟨9*p+6*q-2*r, -2*p+6*q+9*r, 6*p-7*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 3*p-13*q-8*r ∧ 0 ≤ 11*p-11*q+22*r
  · exact Or.inl ⟨9*p-6*q-2*r, -2*p-6*q+9*r, -6*p-7*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_6 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 5 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 11 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p-4*q+15*r ∧ 0 ≤ -p+26*q+7*r
  · exact Or.inl ⟨-6*p+2*q+9*r, 6*p+9*q+2*r, 7*p-6*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 4*p-q-15*r ∧ 0 ≤ 26*p-q+7*r
  · exact Or.inl ⟨6*p-7*q-6*r, 9*p+6*q+2*r, -2*p+6*q-9*r, by ring, by omega⟩
  omega

private theorem sector11_7 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 5 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 11 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p-q+15*r ∧ 0 ≤ 10*p+25*q-r
  · exact Or.inl ⟨-2*p+6*q+9*r, 9*p+6*q-2*r, 6*p-7*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -8*p-13*q+3*r ∧ 0 ≤ -14*p+13*q+19*r
  · exact Or.inl ⟨-2*p-6*q+9*r, -9*p+6*q+2*r, -6*p-7*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_8 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 7 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 1 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 13*p-8*q+3*r ∧ 0 ≤ 11*p+22*q+11*r
  · exact Or.inl ⟨6*p-2*q+9*r, 6*p+9*q-2*r, 7*p-6*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_9 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 7 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 1 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 26*p-5*q+5*r
  · exact Or.inl ⟨6*p+9*q+2*r, 7*p-6*q+6*r, -6*p+2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_10 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 8 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 2 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p-7*q+12*r ∧ 0 ≤ -p+23*q+14*r
  · exact Or.inl ⟨9*p+2*q+6*r, -6*p+6*q+7*r, -2*p-9*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 3*p+13*q-8*r ∧ 0 ≤ 11*p+11*q+22*r
  · exact Or.inl ⟨9*p+6*q-2*r, -2*p+6*q+9*r, -6*p+7*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_11 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 8 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 2 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p-q+15*r ∧ 0 ≤ 10*p+25*q-r
  · exact Or.inl ⟨-2*p+6*q+9*r, 9*p+6*q-2*r, 6*p-7*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -15*p+q+4*r ∧ 0 ≤ 7*p+q+26*r
  · exact Or.inl ⟨-6*p+7*q+6*r, 2*p-6*q+9*r, -9*p-6*q-2*r, by ring, by omega⟩
  omega

private theorem sector11_12 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 10 ∧ r%12 = 3) ∨
         (p%12 = 7 ∧ q%12 = 4 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ -p+15*q+4*r ∧ 0 ≤ 25*p-q+10*r
  · exact Or.inl ⟨6*p+9*q-2*r, 6*p-2*q+9*r, -7*p+6*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 4*p+q-15*r ∧ 0 ≤ 26*p+q+7*r
  · exact Or.inl ⟨6*p+7*q-6*r, 9*p-6*q+2*r, -2*p-6*q-9*r, by ring, by omega⟩
  omega

private theorem sector11_13 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 10 ∧ r%12 = 9) ∨
         (p%12 = 7 ∧ q%12 = 4 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 26*p-5*q+5*r
  · exact Or.inl ⟨6*p+9*q+2*r, 7*p-6*q+6*r, -6*p+2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_14 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 11 ∧ r%12 = 0) ∨
         (p%12 = 7 ∧ q%12 = 5 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p-q+15*r ∧ 0 ≤ 10*p+25*q-r
  · exact Or.inl ⟨-2*p+6*q+9*r, 9*p+6*q-2*r, 6*p-7*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -8*p-13*q+3*r ∧ 0 ≤ -14*p+13*q+19*r
  · exact Or.inl ⟨-2*p-6*q+9*r, -9*p+6*q+2*r, -6*p-7*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_15 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 1 ∧ q%12 = 11 ∧ r%12 = 6) ∨
         (p%12 = 7 ∧ q%12 = 5 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 13*p+8*q-3*r ∧ 0 ≤ 13*p-14*q+19*r
  · exact Or.inl ⟨7*p+6*q+6*r, 6*p-9*q+2*r, 6*p+2*q-9*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 8*p-3*q+13*r ∧ 0 ≤ -14*p+19*q+13*r
  · exact Or.inl ⟨6*p+6*q+7*r, -9*p+2*q+6*r, 2*p-9*q+6*r, by ring, by omega⟩
  omega

private theorem sector11_16 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 1 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 7 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*p-11*q ∧ 0 ≤ 5*p+5*q+26*r
  · exact Or.inl ⟨2*p-9*q+6*r, 6*p+6*q+7*r, 9*p-2*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_17 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 1 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 7 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*p-11*q ∧ 0 ≤ 5*p+5*q+26*r
  · exact Or.inl ⟨2*p-9*q+6*r, 6*p+6*q+7*r, 9*p-2*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_18 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 5 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 11 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*p+11*q ∧ 0 ≤ 11*p-11*q+22*r
  · exact Or.inl ⟨11*p, 11*r, 11*q, by ring, by omega⟩
  omega

private theorem sector11_19 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 5 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 11 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p+12*q+7*r ∧ 0 ≤ 23*p-14*q+r
  · exact Or.inl ⟨9*p+6*q-2*r, 6*p-7*q+6*r, -2*p+6*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_20 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 7 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 1 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*p-11*q ∧ 0 ≤ 11*p+11*q+22*r
  · exact Or.inl ⟨11*p, 11*r, -11*q, by ring, by omega⟩
  omega

private theorem sector11_21 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 7 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 1 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*p-11*q ∧ 0 ≤ 11*p+11*q+22*r
  · exact Or.inl ⟨11*p, 11*r, -11*q, by ring, by omega⟩
  omega

private theorem sector11_22 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 11 ∧ r%12 = 3) ∨
         (p%12 = 8 ∧ q%12 = 5 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p+13*q+8*r ∧ 0 ≤ 19*p-13*q+14*r
  · exact Or.inl ⟨9*p+6*q+2*r, 2*p-6*q+9*r, -6*p+7*q+6*r, by ring, by omega⟩
  omega

private theorem sector11_23 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 2 ∧ q%12 = 11 ∧ r%12 = 9) ∨
         (p%12 = 8 ∧ q%12 = 5 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p+13*q+8*r ∧ 0 ≤ 19*p-13*q+14*r
  · exact Or.inl ⟨9*p+6*q+2*r, 2*p-6*q+9*r, -6*p+7*q+6*r, by ring, by omega⟩
  omega

private theorem sector11_24 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 1 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 7 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+4*q+15*r ∧ 0 ≤ 25*p-10*q+r
  · exact Or.inl ⟨7*p+6*q+6*r, 6*p-9*q+2*r, -6*p-2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_25 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 1 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 7 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 13*p-8*q+3*r ∧ 0 ≤ 11*p+22*q+11*r
  · exact Or.inl ⟨6*p-2*q+9*r, 6*p+9*q-2*r, 7*p-6*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_26 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 5 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 11 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p-7*q+12*r ∧ 0 ≤ -p+23*q+14*r
  · exact Or.inl ⟨9*p+2*q+6*r, -6*p+6*q+7*r, -2*p-9*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ p-4*q+15*r ∧ 0 ≤ 25*p+10*q+r
  · exact Or.inl ⟨7*p-6*q+6*r, 6*p+9*q+2*r, -6*p+2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_27 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 5 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 11 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p-7*q+12*r ∧ 0 ≤ -p+23*q+14*r
  · exact Or.inl ⟨9*p+2*q+6*r, -6*p+6*q+7*r, -2*p-9*q+6*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 3*p-8*q+13*r ∧ 0 ≤ 19*p-14*q-13*r
  · exact Or.inl ⟨9*p-2*q+6*r, 2*p-9*q-6*r, -6*p-6*q+7*r, by ring, by omega⟩
  omega

private theorem sector11_28 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 7 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 1 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p+4*q+15*r ∧ 0 ≤ 25*p-10*q+r
  · exact Or.inl ⟨7*p+6*q+6*r, 6*p-9*q+2*r, -6*p-2*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_29 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 7 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 1 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 13*p-8*q+3*r ∧ 0 ≤ 11*p+22*q+11*r
  · exact Or.inl ⟨6*p-2*q+9*r, 6*p+9*q-2*r, 7*p-6*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_30 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 11 ∧ r%12 = 3) ∨
         (p%12 = 10 ∧ q%12 = 5 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ p-4*q+15*r ∧ 0 ≤ 25*p+10*q+r
  · exact Or.inl ⟨7*p-6*q+6*r, 6*p+9*q+2*r, -6*p+2*q+9*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -3*p+13*q-8*r ∧ 0 ≤ 19*p+13*q+14*r
  · exact Or.inl ⟨6*p+7*q-6*r, 2*p+6*q+9*r, -9*p+6*q-2*r, by ring, by omega⟩
  omega

private theorem sector11_31 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 4 ∧ q%12 = 11 ∧ r%12 = 9) ∨
         (p%12 = 10 ∧ q%12 = 5 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 13*p+8*q-3*r ∧ 0 ≤ 13*p-14*q+19*r
  · exact Or.inl ⟨7*p+6*q+6*r, 6*p-9*q+2*r, 6*p+2*q-9*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ 11*p+11*r ∧ 0 ≤ -11*p+22*q+11*r
  · exact Or.inl ⟨11*r, 11*q, 11*p, by ring, by omega⟩
  omega

private theorem sector11_32 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 1 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 7 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 8*p+13*q+3*r ∧ 0 ≤ 14*p-13*q+19*r
  · exact Or.inl ⟨2*p+6*q+9*r, 9*p-6*q+2*r, 6*p+7*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_33 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 1 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 7 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 22*p-11*q+11*r
  · exact Or.inl ⟨11*r, 11*p, 11*q, by ring, by omega⟩
  omega

private theorem sector11_34 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 2 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 8 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*p+11*q ∧ 0 ≤ 5*p-5*q+26*r
  · exact Or.inl ⟨2*p+9*q+6*r, 6*p-6*q+7*r, 9*p+2*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_35 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 2 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 8 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*p+11*q ∧ 0 ≤ 5*p-5*q+26*r
  · exact Or.inl ⟨2*p+9*q+6*r, 6*p-6*q+7*r, 9*p+2*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_36 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 4 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 10 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p+15*q+r ∧ 0 ≤ 26*p-7*q+r
  · exact Or.inl ⟨6*p+6*q+7*r, 9*p-2*q-6*r, -2*p+9*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_37 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 4 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 10 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 22*p-11*q+11*r
  · exact Or.inl ⟨11*r, 11*p, 11*q, by ring, by omega⟩
  omega

private theorem sector11_38 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 5 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 11 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p+12*q+7*r ∧ 0 ≤ 23*p-14*q+r
  · exact Or.inl ⟨9*p+6*q-2*r, 6*p-7*q+6*r, -2*p+6*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_39 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 5 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 11 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p-12*q+7*r ∧ 0 ≤ p+14*q+23*r
  · exact Or.inl ⟨-2*p-6*q+9*r, 6*p+7*q+6*r, 9*p-6*q-2*r, by ring, by omega⟩
  exact Or.inr (by omega)

private theorem sector11_40 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 7 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 1 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 22*p-11*q+11*r
  · exact Or.inl ⟨11*r, 11*p, 11*q, by ring, by omega⟩
  omega

private theorem sector11_41 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 7 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 1 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 8*p+13*q+3*r ∧ 0 ≤ 14*p-13*q+19*r
  · exact Or.inl ⟨2*p+6*q+9*r, 9*p-6*q+2*r, 6*p+7*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_42 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 8 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 2 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p+13*q+8*r ∧ 0 ≤ 19*p-13*q+14*r
  · exact Or.inl ⟨9*p+6*q+2*r, 2*p-6*q+9*r, -6*p+7*q+6*r, by ring, by omega⟩
  omega

private theorem sector11_43 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 8 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 2 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 3*p+13*q+8*r ∧ 0 ≤ 19*p-13*q+14*r
  · exact Or.inl ⟨9*p+6*q+2*r, 2*p-6*q+9*r, -6*p+7*q+6*r, by ring, by omega⟩
  omega

private theorem sector11_44 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 10 ∧ r%12 = 3) ∨
         (p%12 = 11 ∧ q%12 = 4 ∧ r%12 = 9)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 11*q+11*r ∧ 0 ≤ 22*p-11*q+11*r
  · exact Or.inl ⟨11*r, 11*p, 11*q, by ring, by omega⟩
  omega

private theorem sector11_45 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 10 ∧ r%12 = 9) ∨
         (p%12 = 11 ∧ q%12 = 4 ∧ r%12 = 3)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p+15*q+r ∧ 0 ≤ 26*p-7*q+r
  · exact Or.inl ⟨6*p+6*q+7*r, 9*p-2*q-6*r, -2*p+9*q-6*r, by ring, by omega⟩
  omega

private theorem sector11_46 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 11 ∧ r%12 = 0) ∨
         (p%12 = 11 ∧ q%12 = 5 ∧ r%12 = 6)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 7*p+12*q+7*r ∧ 0 ≤ 23*p-14*q+r
  · exact Or.inl ⟨9*p+6*q-2*r, 6*p-7*q+6*r, -2*p+6*q+9*r, by ring, by omega⟩
  omega

private theorem sector11_47 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p%12 = 5 ∧ q%12 = 11 ∧ r%12 = 6) ∨
         (p%12 = 11 ∧ q%12 = 5 ∧ r%12 = 0)) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  by_cases k0 : 0 ≤ 4*p+15*q-r ∧ 0 ≤ 10*p-q+25*r
  · exact Or.inl ⟨-2*p+9*q+6*r, 9*p-2*q+6*r, 6*p+6*q-7*r, by ring, by omega⟩
  by_cases k1 : 0 ≤ -11*p+11*r ∧ 0 ≤ 5*p-26*q+5*r
  · exact Or.inl ⟨-9*p-6*q+2*r, 6*p-7*q+6*r, -2*p+6*q+9*r, by ring, by omega⟩
  omega

set_option maxHeartbeats 5000000 in
theorem sectors11 (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : (p^2+q^2+r^2)%12 = 2) (hp3 : p%3 ≠ 0) (hq3 : q%3 ≠ 0) (hr3 : r%3 = 0) :
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
  obtain ⟨t,ht,he⟩ := tag_exists p q r h hp3 hq3 hr3
  have go : ∀ t ∈ ([(1,1,0),(1,1,6),(1,2,3),(1,2,9),(1,4,3),(1,4,9),
      (1,5,0),(1,5,6),(1,7,0),(1,7,6),(1,8,3),(1,8,9),
      (1,10,3),(1,10,9),(1,11,0),(1,11,6),(2,1,3),(2,1,9),
      (2,5,3),(2,5,9),(2,7,3),(2,7,9),(2,11,3),(2,11,9),
      (4,1,3),(4,1,9),(4,5,3),(4,5,9),(4,7,3),(4,7,9),
      (4,11,3),(4,11,9),(5,1,0),(5,1,6),(5,2,3),(5,2,9),
      (5,4,3),(5,4,9),(5,5,0),(5,5,6),(5,7,0),(5,7,6),
      (5,8,3),(5,8,9),(5,10,3),(5,10,9),(5,11,0),(5,11,6)] : List (ℤ × ℤ × ℤ)), ((p%12 = t.1 ∧ q%12 = t.2.1 ∧ r%12 = t.2.2) ∨
      (p%12 = (t.1+6)%12 ∧ q%12 = (t.2.1+6)%12 ∧ r%12 = (t.2.2+6)%12)) →
    (∃ A B C : ℤ, A^2+B^2+C^2 = 11^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
      (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨
    (p%3 = 2 ∧ q%3 = 2 ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) := by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨sector11_0 p q r hp hq hr,
      sector11_1 p q r hp hq hr,
      sector11_2 p q r hp hq hr,
      sector11_3 p q r hp hq hr,
      sector11_4 p q r hp hq hr,
      sector11_5 p q r hp hq hr,
      sector11_6 p q r hp hq hr,
      sector11_7 p q r hp hq hr,
      sector11_8 p q r hp hq hr,
      sector11_9 p q r hp hq hr,
      sector11_10 p q r hp hq hr,
      sector11_11 p q r hp hq hr,
      sector11_12 p q r hp hq hr,
      sector11_13 p q r hp hq hr,
      sector11_14 p q r hp hq hr,
      sector11_15 p q r hp hq hr,
      sector11_16 p q r hp hq hr,
      sector11_17 p q r hp hq hr,
      sector11_18 p q r hp hq hr,
      sector11_19 p q r hp hq hr,
      sector11_20 p q r hp hq hr,
      sector11_21 p q r hp hq hr,
      sector11_22 p q r hp hq hr,
      sector11_23 p q r hp hq hr,
      sector11_24 p q r hp hq hr,
      sector11_25 p q r hp hq hr,
      sector11_26 p q r hp hq hr,
      sector11_27 p q r hp hq hr,
      sector11_28 p q r hp hq hr,
      sector11_29 p q r hp hq hr,
      sector11_30 p q r hp hq hr,
      sector11_31 p q r hp hq hr,
      sector11_32 p q r hp hq hr,
      sector11_33 p q r hp hq hr,
      sector11_34 p q r hp hq hr,
      sector11_35 p q r hp hq hr,
      sector11_36 p q r hp hq hr,
      sector11_37 p q r hp hq hr,
      sector11_38 p q r hp hq hr,
      sector11_39 p q r hp hq hr,
      sector11_40 p q r hp hq hr,
      sector11_41 p q r hp hq hr,
      sector11_42 p q r hp hq hr,
      sector11_43 p q r hp hq hr,
      sector11_44 p q r hp hq hr,
      sector11_45 p q r hp hq hr,
      sector11_46 p q r hp hq hr,
      sector11_47 p q r hp hq hr⟩
  exact go t ht he

/- End generated sectors. -/

/- ## Replacing the representation while holding p + q fixed -/

/-- A nonzero binary norm has a representation primitive at three.
There is no odd-coordinate hypothesis here. -/
theorem primitive_binary (u v : ℤ) (hpos : 0 < u^2+2*v^2) :
    ∃ i j : ℤ, i^2+2*j^2 = u^2+2*v^2 ∧ i%2 = u%2 ∧
      (i%3 ≠ 0 ∨ j%3 ≠ 0) := by
  by_cases h : u%3 = 0 ∧ v%3 = 0
  · have h9 : 9*((u/3)^2+2*(v/3)^2) = u^2+2*v^2 := by
      nlinarith only [congrArg (fun x : ℤ => x^2) (show 3*(u/3) = u by omega),
        congrArg (fun x : ℤ => x^2) (show 3*(v/3) = v by omega)]
    obtain ⟨i,j,he,hi,hij⟩ := primitive_binary (u/3) (v/3) (by omega)
    exact if hh : (2*i-j)%3 ≠ 0 then
      ⟨i+4*j, 2*i-j, by linarith only [he,h9], by omega, Or.inr hh⟩
    else
      ⟨i-4*j, 2*i+j, by linarith only [he,h9], by omega, by omega⟩
  · exact ⟨u,v,rfl,rfl,by omega⟩
termination_by (u^2+2*v^2).toNat
decreasing_by omega

/-- Two rational linear cuts imply the curved inequality needed after descent. -/
theorem narrow_bound (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h1 : 10*r ≤ 7*(p+q)) (h2 : 5*r ≤ 8*q) : r^2 ≤ 2*p*q := by
  by_cases h : 7*p ≤ 9*q
  · have h3 : (7*(p-q))^2 ≤ (2*q)^2 :=
      (sq_le_sq₀ (by omega) (by omega)).mpr (by omega)
    have h4 : (10*r)^2 ≤ (7*(p+q))^2 := (sq_le_sq₀ (by omega) (by omega)).mpr h1
    nlinarith only [h3,h4,mul_nonneg hq (sub_nonneg.mpr hp)]
  · have h3 : (5*r)^2 ≤ (8*q)^2 := (sq_le_sq₀ (by omega) (by omega)).mpr h2
    nlinarith only [h3,mul_nonneg hq (show 0 ≤ 7*p-9*q by omega),sq_nonneg q]

private theorem arrange (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x^2+y^2+z^2)%12 = 2) :
    ∃ p q r : ℤ, q ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p%3 ≠ 0 ∧ q%3 ≠ 0 ∧ r%3 = 0 ∧
      p^2+q^2+r^2 = x^2+y^2+z^2 ∧
      ∀ P : ℤ → Prop, P p → P q → P r → P x ∧ P y ∧ P z := by
  have h3 : (x^2+y^2+z^2)%3 = 2 := by omega
  have hset : (x%3 ≠ 0 ∧ y%3 ≠ 0 ∧ z%3 = 0) ∨
      (x%3 ≠ 0 ∧ z%3 ≠ 0 ∧ y%3 = 0) ∨ (y%3 ≠ 0 ∧ z%3 ≠ 0 ∧ x%3 = 0) := by
    have ex := square_three x
    have ey := square_three y
    have ez := square_three z
    split_ifs at ex ey ez <;> omega
  rcases hset with a|a|a
  · exact if hxy : y ≤ x then ⟨x,y,z,hxy,hy,hz,a.1,a.2.1,a.2.2,rfl,fun _ a b c => ⟨a,b,c⟩⟩
    else ⟨y,x,z,by omega,hx,hz,a.2.1,a.1,a.2.2,by ring,fun _ a b c => ⟨b,a,c⟩⟩
  · exact if hxz : z ≤ x then ⟨x,z,y,hxz,hz,hy,a.1,a.2.1,a.2.2,by ring,fun _ a b c => ⟨a,c,b⟩⟩
    else ⟨z,x,y,by omega,hx,hy,a.2.1,a.1,a.2.2,by ring,fun _ a b c => ⟨b,c,a⟩⟩
  · exact if hyz : z ≤ y then ⟨y,z,x,hyz,hz,hx,a.1,a.2.1,a.2.2,by ring,fun _ a b c => ⟨c,a,b⟩⟩
    else ⟨z,y,x,by omega,hy,hx,a.2.1,a.1,a.2.2,by ring,fun _ a b c => ⟨c,b,a⟩⟩

/-- If every missed point has the same two nonzero residues and satisfies
the two cuts, then a miss forces a diagonal representation. -/
theorem change_seed (d e : ℤ)
    (cover : ∀ p q r : ℤ, q ≤ p → 0 ≤ q → 0 ≤ r → (p^2+q^2+r^2)%12 = 2 →
      p%3 ≠ 0 → q%3 ≠ 0 → r%3 = 0 → (∃ A B C : ℤ, A^2+B^2+C^2 = d^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) ∨ (p%3 = e ∧ q%3 = e ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q))
    (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x^2+y^2+z^2)%12 = 2) (hmiss : ¬(∃ A B C : ℤ, A^2+B^2+C^2 = d^2*(x^2+y^2+z^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9)) :
    ∃ k : ℤ, 0 ≤ k ∧ x^2+y^2+z^2 = 2*k^2 ∧ (z = 0 ∨ z = k) := by
  let Allowed (e t : ℤ) : Prop := t%3 = 0 ∨ t%3 = e
  let N := x^2+y^2+z^2
  have restrict (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
      (hp3 : p%3 ≠ 0) (hq3 : q%3 ≠ 0) (hr3 : r%3 = 0) (hn : p^2+q^2+r^2 = N) :
      (p%3 = e ∧ q%3 = e ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) :=
    (cover p q r hp hq hr (by rw [hn]; exact h) hp3 hq3 hr3).resolve_left (by rw [hn]; exact hmiss)
  have allPts (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hn : a^2+b^2+c^2 = N) : Allowed e a ∧ Allowed e b ∧ Allowed e c := by
    obtain ⟨p,q,r,hp,hq,hr,hp3,hq3,hr3,hv,ht⟩ := arrange a b c ha hb hc (by rw [hn]; exact h)
    obtain ⟨h1,h2,_,_⟩ := restrict p q r hp hq hr hp3 hq3 hr3 (hv.trans hn)
    exact ht (Allowed e) (Or.inr h1) (Or.inr h2) (Or.inl hr3)
  obtain ⟨p,q,r,hp,hq,hr,hp3,hq3,hr3,hn,hperm⟩ := arrange x y z hx hy hz h
  obtain ⟨hp',hq',h1,h2⟩ := restrict p q r hp hq hr hp3 hq3 hr3 hn
  have hb := narrow_bound p q r hp hq hr h1 h2
  by_cases hzero : p = q ∧ r = 0
  · exact ⟨p,by omega,by rw [← hn,hzero.1,hzero.2]; ring,
      (hperm (fun v => v = 0 ∨ v = p) (Or.inr rfl) (Or.inr hzero.1.symm) (Or.inl hzero.2)).2.2⟩
  have hpos : 0 < (p-q)^2+2*r^2 := by
    rcases not_and_or.mp hzero with hne|hne
    · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),sq_nonneg r]
    · nlinarith only [sq_nonneg (p-q),sq_pos_of_ne_zero hne]
  obtain ⟨i,j,hi,hpar,hprim⟩ := primitive_binary (p-q) r hpos
  have hi3 : i%3 ≠ 0 := by
    have hx3 := square_three (p-q)
    have hr' := square_three r
    have hj3 := square_three j
    have hi' := square_three i
    split_ifs at hx3 hr' hj3 hi' <;> omega
  have hsize : |i| ≤ p+q := by
    apply (sq_le_sq₀ (abs_nonneg _) (by omega : 0 ≤ p+q)).mp
    rw [sq_abs]
    nlinarith only [hi,hb,sq_nonneg j]
  rw [abs_le] at hsize
  let a := (p+q+i)/2
  let b := (p+q-i)/2
  have ha : 2*a = p+q+i := by unfold a; omega
  have hbb : 2*b = p+q-i := by unfold b; omega
  have ha2 : (2*a)^2 = (p+q+i)^2 := congrArg (·^2) ha
  have hb2 : (2*b)^2 = (p+q-i)^2 := congrArg (·^2) hbb
  have hnew : a^2+b^2+|j|^2 = N := by
    rw [sq_abs]
    change _ = x^2+y^2+z^2
    linarith only [ha2,hb2,hi,hn]
  obtain ⟨hA,hB,_⟩ := allPts a b |j| (by omega) (by omega) (abs_nonneg _) hnew
  unfold Allowed at hA hB
  omega
/- ## An off-diagonal representation of twice any admissible nontrivial square -/

/-- A half-turn about (x,y,z) applied to (1,1,0), scaled by p.
The third component is positive and is not divisible by p. -/
theorem prime_off_axis (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    ∃ X Y Z : ℤ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 < Z ∧ Z ≠ p ∧
      X^2+Y^2+Z^2 = 2*(p:ℤ)^2 := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨a,b,c,h⟩ := Seed.three_squares_two_mod_four (2*p) (by omega)
  have ns (w : ℕ) : w^2 ≠ 2*p := by
    intro hf
    have hd := hp.dvd_of_dvd_pow (show p ∣ w^2 from hf.symm ▸ dvd_mul_left p 2)
    have hw := Nat.le_of_dvd (by by_contra! h0; simp [show w = 0 by omega] at hf; omega : 0 < w) hd
    nlinarith
  obtain ⟨x,y,z,hs,hz,ht⟩ : ∃ x y z : ℕ, 0 < x+y ∧ 0 < z ∧ x^2+y^2+z^2 = 2*p := by
    by_cases hc : c = 0
    · subst c
      simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero] at h
      have ha : 0 < a := by
        by_contra! ha
        exact ns b (by simpa [show a = 0 by omega] using h)
      have hb : 0 < b := by
        by_contra! hb
        exact ns a (by simpa [show b = 0 by omega] using h)
      exact ⟨a,0,b,by omega,hb,by simpa using h⟩
    · exact ⟨a,b,c,by
        by_contra! hab
        exact ns c (by simpa [show a = 0 by omega,show b = 0 by omega] using h),by omega,h⟩
  have hz' : z < p := by nlinarith
  have hs' : x+y < p := by
    have hh : (x+y)^2 ≤ 4*p := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    nlinarith
  have hne : z*(x+y) ≠ p := by
    intro he
    rcases hp.dvd_mul.mp (dvd_of_eq he.symm) with hd|hd
    · exact (not_le.mpr hz') (Nat.le_of_dvd hz hd)
    · exact (not_le.mpr hs') (Nat.le_of_dvd hs hd)
  have hn : (x:ℤ)^2+y^2+z^2 = 2*(p:ℤ) := by exact_mod_cast ht
  refine ⟨|(x:ℤ)*(x+y)-p|, |(y:ℤ)*(x+y)-p|, (z:ℤ)*(x+y),
    abs_nonneg _, abs_nonneg _, by exact_mod_cast Nat.mul_pos hz hs, by exact_mod_cast hne, ?_⟩
  simp only [sq_abs]
  linear_combination ((x:ℤ)+y)^2 * hn

/-- The off-axis property survives rescaling by every positive integer. -/
theorem square_off_axis (k : ℕ) (hk : 1 < k) (h6 : k^2%6 = 1) :
    ∃ X Y Z : ℤ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 < Z ∧ Z ≠ k ∧
      X^2+Y^2+Z^2 = 2*(k:ℤ)^2 := by
  obtain ⟨p,hp,j,hj⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hl : 5 ≤ p := by
    have lo := hp.two_le
    by_contra! h0
    rw [hj, mul_pow] at h6
    have hh : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hh with rfl|rfl|rfl <;> norm_num at h6 <;> omega
  obtain ⟨X,Y,Z,hX,hY,hZ,hn,he⟩ := prime_off_axis p hp hl
  have hj0 : (0:ℤ) < j := by
    by_contra! h0
    simp [show j = 0 by omega] at hj
    omega
  have hcast : (k:ℤ) = p*(j:ℤ) := by exact_mod_cast hj
  refine ⟨X*j,Y*j,Z*j, by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [hcast]
    exact fun h => hn (mul_right_cancel₀ hj0.ne' h)
  · rw [hcast]
    linear_combination (j:ℤ)^2 * he

/-- The two exceptions to the angular test work for EVERY quotient. -/
theorem special_multiplier (d n : ℕ) (hd : d = 5 ∨ d = 11) (h : d^2 ∣ 6*n+1) :
    0 < OeisA160324.a n := by
  obtain ⟨m,_,hm,he⟩ := square_quotient d n h
  by_cases hunit : m = 1
  · subst m
    rcases hd with rfl|rfl
    · have hn : n = 4 := by norm_num at he; omega
      subst n
      exact of_quadrant (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by norm_num)
    · have hn : n = 20 := by norm_num at he; omega
      subst n
      exact of_quadrant (x:=2) (y:=1) (z:=3) (by decide) (by decide) (by norm_num)
  by_cases hit : (∃ A B C : ℤ, A^2+B^2+C^2 = (d:ℤ)^2*(2*m) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9)
  · obtain ⟨A,B,C,hN,h1,h2,h3,h4,h5⟩ := hit
    have hh : 6*(n:ℤ)+1 = (d:ℤ)^2*m := by exact_mod_cast he
    exact from_cubic n A B C (by linear_combination hN - 2 * hh) h1 h2 h3 h4 h5
  have diagonal (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (hv : x^2+y^2+z^2 = 2*m) : ∃ k : ℤ, 0 ≤ k ∧ (m:ℤ) = k^2 ∧ (z = 0 ∨ z = k) := by
    have hh : ¬ (∃ A B C : ℤ, A^2+B^2+C^2 = (d:ℤ)^2*(x^2+y^2+z^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C)%6 = 5 ∧ (A-B-C)%6 = 0 ∧ (A+2*B-C)%12 = 9) := by rwa [hv]
    have hall : ∃ k : ℤ, 0 ≤ k ∧ x^2+y^2+z^2 = 2*k^2 ∧ (z = 0 ∨ z = k) := by
      rcases hd with rfl|rfl
      · exact change_seed 5 1 sectors5 x y z hx hy hz (by omega) hh
      · exact change_seed 11 2 sectors11 x y z hx hy hz (by omega) hh
    obtain ⟨k,hk,heq,hz'⟩ := hall
    exact ⟨k,hk,by omega,hz'⟩
  obtain ⟨s,t,u,hs,hst,htu,hu,hn⟩ := seed_ordered m hm
  obtain ⟨k,hk,hk2,_⟩ := diagonal s t u hs.le (by omega) hu hn
  have hkn : (k.toNat:ℤ) = k := by omega
  have hkm : m = k.toNat^2 := by exact_mod_cast (hk2.trans (congrArg (·^2) hkn.symm))
  have hlow : 1 < k.toNat := by
    by_contra! hh
    interval_cases k.toNat <;> simp_all
  obtain ⟨X,Y,Z,hX,hY,hZ,hnZ,hv⟩ := square_off_axis k.toNat hlow (hkm ▸ hm)
  rw [hkn] at hnZ hv
  obtain ⟨l,hl,hl2,hZ'⟩ := diagonal X Y Z hX hY hZ.le (by rw [hv,hk2])
  have hlk := (sq_eq_sq₀ hl hk).mp (hl2.symm.trans hk2)
  omega

/- ## A finite certificate for linear inequalities on a cone -/

/-- Each ray records the values of all walls, for every candidate witness.
Four-way subdivision at the midpoints preserves the conclusion. Multiply
each ray by two to work with integers. The predicate, the candidates, the
number of inequalities and the depth of subdivision are arbitrary. -/
theorem interpolate {α β : Type} (P : α → Prop) (k : ℕ) (X Y Z : α → β → ℤ) :
    let R := α → β → ℤ
    let leaf (X Y Z : R) := ∃ m, P m ∧ ∀ i, 0 ≤ X m i ∧ 0 ≤ Y m i ∧ 0 ≤ Z m i
    let step (C : R → R → R → Prop) (X Y Z : R) := C X Y Z ∨
      (C (X+X) (X+Y) (Z+X) ∧ C (Y+Y) (X+Y) (Y+Z) ∧
       C (Z+Z) (Z+X) (Y+Z) ∧ C (Y+Z) (Z+X) (X+Y))
    (step^[k] leaf) X Y Z → ∀ a b c : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ∃ m, P m ∧ ∀ i, 0 ≤ a*X m i+b*Y m i+c*Z m i := by
  intro R leaf step cert a b c ha hb hc
  induction k generalizing X Y Z a b c with
  | zero =>
    obtain ⟨m,hm,hv⟩ := cert
    exact ⟨m,hm,fun i => add_nonneg (add_nonneg (mul_nonneg ha (hv i).1)
      (mul_nonneg hb (hv i).2.1)) (mul_nonneg hc (hv i).2.2)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at cert
    rcases cert with hv|⟨h1,h2,h3,h4⟩
    · exact ih X Y Z hv a b c ha hb hc
    by_cases h : b+c ≤ a
    · obtain ⟨m,hm,hw⟩ := ih _ _ _ h1 (a-b-c) (2*b) (2*c) (by omega) (by omega) (by omega)
      refine ⟨m,hm,fun i => ?_⟩
      have hi := hw i
      change 0 ≤ (a-b-c)*(X m i+X m i)+(2*b)*(X m i+Y m i)+
        (2*c)*(Z m i+X m i) at hi
      linarith only [hi]
    by_cases g : a+c ≤ b
    · obtain ⟨m,hm,hw⟩ := ih _ _ _ h2 (b-a-c) (2*a) (2*c) (by omega) (by omega) (by omega)
      refine ⟨m,hm,fun i => ?_⟩
      have hi := hw i
      change 0 ≤ (b-a-c)*(Y m i+Y m i)+(2*a)*(X m i+Y m i)+
        (2*c)*(Y m i+Z m i) at hi
      linarith only [hi]
    by_cases f : a+b ≤ c
    · obtain ⟨m,hm,hw⟩ := ih _ _ _ h3 (c-a-b) (2*a) (2*b) (by omega) (by omega) (by omega)
      refine ⟨m,hm,fun i => ?_⟩
      have hi := hw i
      change 0 ≤ (c-a-b)*(Z m i+Z m i)+(2*a)*(Z m i+X m i)+
        (2*b)*(Y m i+Z m i) at hi
      linarith only [hi]
    obtain ⟨m,hm,hw⟩ := ih _ _ _ h4 (b+c-a) (c+a-b) (a+b-c) (by omega) (by omega) (by omega)
    refine ⟨m,hm,fun i => ?_⟩
    have hi := hw i
    change 0 ≤ (b+c-a)*(Y m i+Z m i)+(c+a-b)*(Z m i+X m i)+
        (a+b-c)*(X m i+Y m i) at hi
    linarith only [hi]


end SquareTransfer

namespace SquareTransfer

/- Packed sets of residue classes. All calculations below are natural-number
operations evaluated by the kernel. A set is used only through its membership lemma. -/

def tab (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n ||| tab f n

theorem tab_bit (f : ℕ → ℕ) (n k : ℕ) :
    (tab f n).testBit k = true ↔ ∃ i < n, (f i).testBit k = true := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = n
      · exact .inl (e ▸ h)
      · exact .inr ⟨i, by omega, h⟩

def gather {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| gather f xs

theorem gather_bit {α : Type} (f : α → ℕ) (xs : List α) (k : ℕ) :
    (gather f xs).testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih => simp [gather, Nat.testBit_or, ih]

def low (w : ℕ) := (1 <<< w) - 1

theorem low_bit (w j : ℕ) : (low w).testBit j = true ↔ j < w := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem single_bit (i j : ℕ) : (1 <<< i : ℕ).testBit j = true ↔ i = j := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

def pack (w n : ℕ) (f : ℕ → ℕ) :=
  tab (fun i => (f i &&& low w) <<< (w*i)) n

theorem pack_bit (w n : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i < n) (hj : j < w) :
    (pack w n f).testBit (w*i+j) = true ↔ (f i).testBit j = true := by
  simp only [pack, tab_bit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_and, low_bit]
  constructor
  · rintro ⟨k,_,hk,h,h'⟩
    have eq : k = i := by
      rcases lt_trichotomy k i with a|a|a
      · have b := Nat.mul_le_mul_left w (show k+1 ≤ i by omega)
        rw [Nat.mul_add, Nat.mul_one] at b
        omega
      · exact a
      · have b := Nat.mul_le_mul_left w (show i+1 ≤ k by omega)
        rw [Nat.mul_add, Nat.mul_one] at b
        omega
    subst k
    simpa using h
  · intro h
    exact ⟨i, hi, by omega, by simpa using h, by omega⟩

def fetch (w i t : ℕ) := (t >>> (w*i)) &&& low w

theorem fetch_pack (w n : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i < n) (hj : j < w) :
    (fetch w i (pack w n f)).testBit j = true ↔ (f i).testBit j = true := by
  simp only [fetch, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, low_bit]
  rw [pack_bit w n f i j hi hj, and_iff_left hj]

def flags (n : ℕ) (f : ℕ → Bool) :=
  tab (fun i => if f i then 1 <<< i else 0) n

theorem flags_bit (n : ℕ) (f : ℕ → Bool) (j : ℕ) (hj : j < n) :
    (flags n f).testBit j = true ↔ f j = true := by
  simp only [flags, tab_bit]
  constructor
  · rintro ⟨i,_,h⟩
    split at h
    · obtain rfl := (single_bit i j).mp h
      assumption
    · simp at h
  · intro h
    exact ⟨j,hj,by rw [if_pos h, single_bit]⟩

end SquareTransfer

namespace SquareTransfer

abbrev Vec := ℤ × ℤ × ℤ
abbrev Mat := Vec × Vec × Vec

def dot (x y : Vec) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def norm3 (x : Vec) := dot x x
def mulV (m : Mat) (x : Vec) : Vec := (dot m.1 x, dot m.2.1 x, dot m.2.2 x)
def tr (m : Mat) : Mat :=
  ((m.1.1,m.2.1.1,m.2.2.1),(m.1.2.1,m.2.1.2.1,m.2.2.2.1),(m.1.2.2,m.2.1.2.2,m.2.2.2.2))
def comp (m n : Mat) : Mat := (mulV (tr n) m.1, mulV (tr n) m.2.1, mulV (tr n) m.2.2)
def gram (d : ℤ) (m : Mat) : Bool :=
  let x := (tr m).1
  let y := (tr m).2.1
  let z := (tr m).2.2
  dot x x == d*d && dot y y == d*d && dot z z == d*d &&
    dot x y == 0 && dot x z == 0 && dot y z == 0

theorem norm_mul (d : ℤ) (m : Mat) (h : gram d m = true) (v : Vec) :
    norm3 (mulV m v) = d^2 * norm3 v := by
  simp only [gram, Bool.and_eq_true, beq_iff_eq, dot, tr] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  simp only [norm3, mulV, dot]
  linear_combination v.1^2*h₁ + v.2.1^2*h₂ + v.2.2^2*h₃ + 2*v.1*v.2.1*h₄ +
    2*v.1*v.2.2*h₅ + 2*v.2.1*v.2.2*h₆

theorem comp_mul (m n : Mat) (v : Vec) : mulV (comp m n) v = mulV m (mulV n v) := by
  ext <;> simp only [mulV, comp, tr, dot] <;> ring

def mix (x : Vec) (k : ℤ) (y : Vec) : Vec :=
  (x.1+k*y.1,x.2.1+k*y.2.1,x.2.2+k*y.2.2)
def left (m : Mat) := mix m.1 1 m.2.2
def middle (m : Mat) := mix (mix m.1 (-1) m.2.1) (-1) m.2.2
def right (m : Mat) := mix (mix m.1 2 m.2.1) (-1) m.2.2
def wall (m : Mat) (i : Bool) := if i then right m else left m

def key (p : ℕ) (v : Vec) :=
  ((v.1%p).toNat*p+(v.2.1%p).toNat)*p+(v.2.2%p).toNat
def digit (p i : ℕ) : Vec := ((i/p/p:ℕ),(i/p%p:ℕ),(i%p:ℕ))

def eqV (p : ℤ) (u v : Vec) :=
  u.1 ≡ v.1 [ZMOD p] ∧ u.2.1 ≡ v.2.1 [ZMOD p] ∧ u.2.2 ≡ v.2.2 [ZMOD p]

theorem key3 (v : Vec) : key 3 v < 27 ∧ eqV 3 (digit 3 (key 3 v)) v := by
  simp only [key, eqV, digit, Int.ModEq]
  norm_num
  omega

theorem key4 (v : Vec) : key 4 v < 64 ∧ eqV 4 (digit 4 (key 4 v)) v := by
  simp only [key, eqV, digit, Int.ModEq]
  norm_num
  omega

theorem dot_congr {p : ℤ} {x y z w : Vec} (h : eqV p x y) (g : eqV p z w) :
    dot x z ≡ dot y w [ZMOD p] :=
  ((h.1.mul g.1).add (h.2.1.mul g.2.1)).add (h.2.2.mul g.2.2)

def pos (v : Vec) := 64 * key 3 v + key 4 v

def target4 := flags 64 fun j => norm3 (digit 4 j) % 4 == 2
def target := pack 64 27 fun i => if norm3 (digit 3 i) % 3 = 2 then target4 else 0

theorem target_bit (v : Vec) (hv : norm3 v % 12 = 2) : target.testBit (pos v) = true := by
  have h3 : norm3 (digit 3 (key 3 v)) % 3 = norm3 v % 3 :=
    dot_congr (key3 v).2 (key3 v).2
  have h4 : norm3 (digit 4 (key 4 v)) % 4 = norm3 v % 4 :=
    dot_congr (key4 v).2 (key4 v).2
  rw [target, pos, pack_bit _ _ _ _ _ (key3 v).1 (key4 v).1, if_pos (by omega), target4,
    flags_bit _ _ _ (key4 v).1, beq_iff_eq]
  omega

def band3 (u : Vec) (c : ℤ) := pack 64 27 fun i =>
  if dot u (digit 3 i) % 3 = c then low 64 else 0
def bank3 (c : ℤ) := pack 1728 27 fun i => band3 (digit 3 i) c
def band4 (u : Vec) :=
  let b := flags 64 fun j => dot u (digit 4 j) % 4 == 1
  pack 64 27 fun _ => b
def bank4 := pack 1728 64 fun i => band4 (digit 4 i)
def select3 (u : Vec) (c : ℤ) := fetch 1728 (key 3 u) (bank3 c)
def select4 (u : Vec) := fetch 1728 (key 4 u) bank4
def hits (m : Mat) := select3 (left m) 2 &&& select3 (middle m) 0 &&& select4 (right m)

theorem pos_lt (v : Vec) : pos v < 1728 := by
  unfold pos
  have := (key3 v).1
  have := (key4 v).1
  omega

theorem select3_bit (u v : Vec) (c : ℤ) (h : (select3 u c).testBit (pos v) = true) :
    dot u v % 3 = c := by
  rw [select3, bank3, fetch_pack _ _ _ _ _ (key3 u).1 (pos_lt v), band3, pos,
    pack_bit _ _ _ _ _ (key3 v).1 (key4 v).1] at h
  split at h
  · exact (show dot (digit 3 (key 3 u)) (digit 3 (key 3 v)) % 3 = dot u v % 3 from
      dot_congr (key3 u).2 (key3 v).2).symm.trans (by assumption)
  · simp at h

theorem select4_bit (u v : Vec) (h : (select4 u).testBit (pos v) = true) :
    dot u v % 4 = 1 := by
  simp only [select4, bank4, fetch_pack _ _ _ _ _ (key4 u).1 (pos_lt v), band4] at h
  rw [pos, pack_bit _ _ _ _ _ (key3 v).1 (key4 v).1,
    flags_bit _ _ _ (key4 v).1, beq_iff_eq] at h
  exact (show dot (digit 4 (key 4 u)) (digit 4 (key 4 v)) % 4 = dot u v % 4 from
    dot_congr (key4 u).2 (key4 v).2).symm.trans h

def passes (m : Mat) (v : Vec) :=
  dot (left m) v % 3 = 2 ∧ dot (middle m) v % 3 = 0 ∧ dot (right m) v % 4 = 1

theorem hits_bit (m : Mat) (v : Vec) (h : (hits m).testBit (pos v) = true) :
    passes m v := by
  simp only [hits, Nat.testBit_and, Bool.and_eq_true] at h
  exact ⟨select3_bit _ _ _ h.1.1, select3_bit _ _ _ h.1.2, select4_bit _ _ h.2⟩

def full (x : ℕ) := (x &&& target) == target

theorem full_bit (x : ℕ) (v : Vec) (hv : norm3 v % 12 = 2) (hx : full x = true) :
    x.testBit (pos v) = true := by
  have h := target_bit v hv
  rw [full, beq_iff_eq] at hx
  rw [← hx, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

end SquareTransfer

namespace SquareTransfer

abbrev Ray := Mat → Bool → ℤ
def ray (x : Vec) : Ray := fun m i => dot (wall m i) x
def rx := ray (1,0,0)
def ry := ray (1,1,0)
def rz := ray (1,1,1)
def lineOK (m : Mat) (X : Ray) := decide (0 ≤ X m false) && decide (0 ≤ X m true)
def rowDigits (d b w : ℕ) : Vec := ((w/b/b%b:ℕ) - (d:ℤ), (w/b%b:ℕ) - (d:ℤ), (w%b:ℕ) - (d:ℤ))
def unpack (d w : ℕ) : Mat :=
  let b := 2*d+1
  let k := b*b*b
  (rowDigits d b (w/k/k),rowDigits d b (w/k),rowDigits d b w)

def leafTest (d : ℕ) (xs : List ℕ) (X Y Z : Ray) := full (gather (fun w =>
  let m := unpack d w
  if gram d m && lineOK m X && lineOK m Y && lineOK m Z then hits m else 0) xs)

def direct := gather fun p : ℕ × List ℕ => if leafTest p.1 p.2 rx ry rz then 1 <<< p.1 else 0

def divide {α : Type} (f : α → Ray → Ray → Ray → Bool)
    (p : α × α × α × α) (X Y Z : Ray) :=
  f p.1 (X+X) (X+Y) (Z+X) && f p.2.1 (Y+Y) (X+Y) (Y+Z) &&
    f p.2.2.1 (Z+Z) (Z+X) (Y+Z) && f p.2.2.2 (Y+Z) (Z+X) (X+Y)

end SquareTransfer

namespace SquareTransfer

/- Direct certificates. Each entry stores the nine signed coordinates of
one matrix as digits with offset d in base 2d+1. -/

def seven : (List ℕ × List ℕ × List ℕ × List ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ) := (
    (
    [37162268444,37161559680,37161890542,37161937582,27324811150,27917191288,20423010944,25409149494,34225721026,35135608576,26641678294,25867082176,34292823950,34065477148,34908261774,27188138230,35090024536,34908551938,37161937792,34976563854],
    [37162268444,37161559680,37161890542,37161937582,26505003574,27917191288,20423010944,19147261042,20423010930,34908261774,27962734348,34065477148,27188138230,26641678294,34111586230,35087616088,35135608576,25867082176,19306729792,35090024536,26641677580],
    [37162268444,37161559680,37161937582,26641677580,27962734348,20423010944,19147261042,27917191288,20423010930,34065477148,19306729792,25340846240,34224520704,27188138230,26641678294,34292822424,34294051288,34908260600,34290130700,35135608576,34976565020,27962733526],
    [37162268444,37161559680,37161890542,37161937582,27324811150,27917191288,20423010944,14679396760,35135608576,26641678294,25867082176,34065477148,34908261774,27962734348,27188138230,34225721026,19306729792,35087616088,35090024536,20423010930,34976563854,34224520704]),
    (
    [37162268444,37161937792,19301770012,27188138230,27185557880,15091597048,34973264270,11947784824,14542722754,37161890332,20423010944,27917191288,4381508398,26505003574,25867082176,25409146880,20423010930,19306729792,23769115510,35133158326],
    [37162268444,37161937792,19301770012,27188138230,37161890332,34973264270,19306729792,14542722754,20423010944,25404428630,34908260600,27917191288,35133158326,34111059886,25340843634,20423010930,25912624438,27962733526,34976563854,34904588686,35087616088,23769115510,23905816504],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,4381508398,27188138230,34111058488,34973264270,11947784824,19301770012,26505003574,34908261774,27956903254,20423010944,37161937582,20423010930,23769115510],
    [37162268444,37161937792,19301770012,27188138230,15091597048,34973264270,11947784824,27322225134,34908260600,35133158326,4381508398,20423010944,34908261774,27962733526,25912624438,20423010930,37161937582,19147261042,27917191288,23769115510]),
    (
    [37162268444,37161937792,20417720512,27962733526,19306729792,20423010944,19301770012,27324811150,24926400310,35133158326,11947784824,23905816504,37162268430,20423010930,25340846240,25340843634,25404428630,34973264270,37161937582,27316016974,27953844598,35135607298],
    [37162268444,37161559680,37161937582,20417720512,27324811150,37161937792,20423010944,19301770012,19306729792,27962733526,20423010930,25404428630,25340846240,12585612448,23905816504,25340843634,24926400310,35133158326,35135607298,27188138230,25409149494],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,12585612448,19301770012,34111058488,34973264270,19306729792,25340846240,25409146880,20423010944,34111059886,19142301262,27324811150,11947784824,35135607298,34908260600,27324812224],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,12585612448,19301770012,34111058488,34973264270,19306729792,25340846240,25409146880,20423010944,34111059886,27324811150,34908260600,11947784824,24926403064,35135607298]),
    (
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,19301770012,27188138230,34973264270,27324811150,11947784824,34111058488,34908260600,34111059886,34908261774,20423010944,37161937582,20423010930,23769115510,35135607298],
    [37162268444,37161559680,37161937582,20417720512,27324811150,37161937792,20423010944,19301770012,19306729792,27962733526,20423010930,14542722754,25404428630,25340843634,27188138230,23905816504,35133158326,34225721848,34290130700,35135607298,25340846240,25409149494],
    [37162268444,37161937792,19301770012,27188138230,37161890332,34973264270,19306729792,14542722754,20423010944,25404428630,34908260600,27917191288,35133158326,34111059886,25340843634,20423010930,25912624438,27962733526,34976563854,34904588686,35087616088,23769115510,23905816504],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,19301770012,27188138230,34973264270,27324811150,34111058488,34908260600,34111059886,34908261774,20423010944,19306729792,20423010930,35087616088,25404428630,23769115510,35135607298,25340843634]))

def nineteen : List ℕ × List ℕ × List ℕ × List ℕ := (
    [206052400483916,206052312573120,206052357654838,73678556331016,137797132904080,185996023126216,106973283966042,104432750971360,138571219279978,135158046136840,206052357656320,183294037124942,185503456539478,159964369870080,185433385994878,206052400483878,186038249237758,158761015856716,185503760158240,138500430839680],
    [206052400483916,206052357656320,104431080695116,185433083443816,206052355400716,106973283966080,185994627848220,206052400483878,74347153710760,104432750971360,104297368432198,25435815931816,183786683299678,137902694001280,157009482832458,185503760139238,185502025789318,138571219279978,158655454730278,159965189627338,74276779547338],
    [206052400483916,206052357656320,106971570862240,106973283966080,104432750971360,104431080695116,206052355400716,185996023126216,135052081529342,138500430794842,74347153710760,73678556331016,183857057463100,185996406333416,138571219279978,137902694030542,106973283966042,104299038708442,157113162273340,159964369824938,159964369870080,186038629496060,158761015856716,159922965888616],
    [206052400483916,206052357656320,104431080695116,185433083443816,206052355400716,106973283966080,138500430794842,206052400483878,74347153710760,104432750971360,73678556331016,185996023126216,138571219279978,137797132904080,137902694001280,185503760158240,106973283966042,158761015811878,158655454730278,185996406333416,137902694030542,159964369870080])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem cut7 : divide (divide (leafTest 7)) seven rx ry rz = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem cut19 : divide (leafTest 19) nineteen rx ry rz = true := by
  decide +kernel

def block0 := direct [
  (13,[7484389625492,7484382972976,3948955623064,7172185514416,7484389192576,5220469664680,7234832964826,3940446619288,7254255205480,3818021744992,7484389192330,7484385609828,7254320313510,7158998854276,7242688367252,3860637998760,3807948812278,3936572414422,7234928860708,3948969869910,3869936090486]),
  (17,[77689726487204,77689701706032,73701062235920,58024547629480,66473042711800,39439962724032,67024048777026,77689723143232,38921571817720,58388687737170,77689701704842,40502480254670,39951000567704,73200681821152,60212083636290,56822357839444,73171269590752,72671678504704]),
  (23,[1107224942004572,1107224832160896,711697332811746,891601562463496,1081959811589360,991351459301778,1086484308719310,571222843257216,559818433440192,989842183721222,994819887380152,1084996800884670,571222843257170,696045956382856,981046403840440,1086486221145800,994822294998558,991347683649392,640274238356990,902075464710544]),
  (25,[2311281369935300,2311281204122800,1853959301177662,1871555409900362,1180902653000794,1868178299529962,1839461320203594,1864659061865662,2095898608028162,1864095983841694,1189526479122800,1172950776015464,1188752242459198,2093057108225394,2265636599397664,1853254106186974,1730927235555672,2311281251346498]),
  (29,[8589580951256276,8589580605810480,8589580593895076,4403689535191920,4282631403643480,7320383113658176,4332741877609440,7269007461924760,4384623933985000,4382936712641720,4382177463036200,8589580951256218,7415781061164098,7414093839818500,7414107791146040,8589580605807058,7464710134738962,8589580858426098,8589580858423780,7415781061024900]),
  (31,[15509736755061884,15509736274473472,14492618162186230,14541628654503544,14462348848704046,14571878115224566,13099976945896936,13005934415129176,7818876072530176,12367325541854182,7939046243773890,11397836361662152,9413090191534942,11221526359018952,7939046243773952,7814999615393218,14572628386249048,13301287498224760]),
  (35,[45525624842235020,45525623965355520,27100245392983672,26894004562212592,44289957367535096,44325826624561216,26957291286417212,44287417876606072,45525623940296780,42207838266899032,32697715806364252,23242642712795520,26712079091031582,32515813098357068,29682747207013446,29652777162823638,42450678440025724,45525624842234950,42452268245612512,45525623965350550,44289979860713272]),
  (37,[74584122874804724,74584121719713712,65856438854484384,65737906692795700,58410925136864308,25906352871421940,38007488803711872,37388479526369824,72742016698242150,58937740512895040,74584121688489412,74584122806461872,72579756152463712,65856438854249990,72742044082927312,50023169224804650,49841259321139474,38036321323242150,37535845737307462,37549016147463712,74584122098552074,25814143610523808]),
  (41,[185814111097262084,185814109174917552,181633834939200832,180982633067271870,181636419276979326,162973449908980158,147405857090689470,168445821829271572,93483693689748096,147209773909288520,94582867225011230,85523317790687042,103533809458503090,67499741768851994,147644597107344340,148419444090587810,181636419277030520]),
  (43,[283903098348770732,283903095913630336,271454467373930710,271452907946636206,271454564387345212,202206379368126334,280541671489222636,142790937369157792,203322527326401286,201942730283838054,270094795039067662,173006873203136170,280692539707679070,280961333068660630,283903095856991596,271454467373901916,267145267348056746,144394487060485376,144394487060485290]),
  (47,[626932311396343484,626932307608465152,600827587295980204,601656771512764064,626932307527862972,318407253830985984,357946307269435686,600827773847279788,436401232321989424,494639554770784816,599989861043510924,541964370331021230,539410939664614830,493801428229246604,599142942393745590,539450634636997004,434991259092781996,276608391300245900]),
  (49,[908903528718421796,908903524059050800,682050457266133144,746153956675597544,571287155470915778,682050332550296178,791113350896889578,565289929201374754,836225247155370520,791847641121512554,671261097059882368,836225139459832920,791205214410332554,666719285504650568,833988297236691154,908903523963951796,791113175943797284,832835924342532810,746176323882242014,679374651671054794]),
  (53,[1829868288468213812,1829868281585927856,927740640805539640,1797443395600766594,1796771289357061472,1793565732780140466,1829868285246355456,1696909575333192424,1692371759454206728,919309888271148192,927740879218313478,1829868287453875204,923794070562472120,1407548380685217750,1797419383966859526,1745274951436404018]),
  (55,[2546514243887300060,2546514235613138560,2456442379365781046,2458050947245217422,2458088355454640566,2318192435600664664,2322308074479015136,2318193171941939256,2456442255920581462,2458088217868126102,2312274915736310104,1704442817112407872,1696007256959842392,1059187273524691736,2321424978809480472,2319846681557680096,2546514235462686940]),
  (59,[4765341648220158956,4765341636488088960,2170664507104142080,3975218270448053094,3975298442419597372,2392893235401365280,2170743992538946950,4043401592720865280,4686980949746756944,4682846926120322648,4765341636488074918,4686981426680174104,4686901913518166104,2653310256452752480,3956214600925581808,2653230723301013694,4083851080231046728]),
  (61,[6417664081424288084,6417664067575723312,4288754294203917152,5490076204327156642,5490077879971084952,3818530228052355538,5594703702597117472,5564036924770790416,3247912608090277232,6365237191743316258,5571045690178572436,5116611659159532692,5570796366782201812,4751269778020858368,5127173260045098400,5116300004954263146,5485007974037854272,5751977990370558562]),
  (65,[11318291571847809380,11318291552851448880,11155423548999375486,10537886519761080676,11318291552559180020,10640239273597471348,11318291562549697636,10900566170535419118,11155424147864107182,10559567788153669936,6995328174167670462,5723864828187553482,10900566170534909648,11318291557558951156,11144912027520379842,11318291569271501296,10559569044638147886,11318291562549712242,11318291571222842176]),
  (67,[14838583091275381004,14838583069186143232,14408618181338259580,14408619601471053128,14838583068856434892,7501628959531973504,14411912844360143560,14411911239098809564,9042787479399809440,14385955696983286780,14385737773027620220,11082312404679534400,11134930352775814984,14408836105431697420,11069262772341365520,11131831168265030944]),
  (71,[24917425278190329884,24917425248708484992,21999933014445236118,21957434648934962850,24917425248293227292,12589249817717937792,10809326221808177884,14317436866936237278,7299915823386373160,17791463346098224578,20359324622041348192,14317437378151778610,20334800866728873784,20582247881463734118,24917425278190329742,21957434648936378776,20437206976396735936,21999762300416211856,14306509244294429406,21889711128237348136]),
  (77,[51473306796254799764,51473306752097101872,42880582138970233686,42880583616918552304,51473306751523601252,48876971248131394340,45501548368864079464,25985455974431217264,25821018183035947872,48834260194845281128,45502876461595122626,41938304551972106178,29966629476816095728,42913863573973256144,42743019148071226218,45373411841148948760,41938302873273584240,45449962254346217800,48782671896559860626,21970775987311407546,45501545206311950728,21949504528058443626]),
  (79,[64745003913538102076,64745003863364481280,48174455949931723614,48013621021433193010,64745003862729346876,32677589784582629120,60757871479117122264,59364777070569378526,46532272449344156790,43590031029458307708,60676177603988358568,60674949610255851664,59346906562476325410,43334737509871517008,39915839870098049234,60747784960153148920]),
  (83,[100727025038586079052,100727024974415567616,98372750722988812422,98242343326001553030,88779099504555301566,99451843719210262208,98372750658818273430,88505433785864870118,49534219572831626886,99582339914428189048,98371974427423471278,76094809199821835790,99509454972758993896,88823261743924627854,88432026633479315886,61697643167543347958,61340680522685296396]),
  (85,[124650282390596541620,124650282318343507120,117338419958061906022,117340420126266822694,99928655865940617512,117476826959872761574,124650282383576251524,118800688716141283044,118647681059429587844,124650282317493442180,62871330931358747120,62836227968856245784,117510434380214199792,91753264800757407112,106508657861536225738,112413607012896250912]),
  (89,[188131911658005092036,188131911567145867440,132748691461293705104,135904955487972337280,169444037703071670738,86375894360392473678,179651947349941402984,94326534634617023582,179911934336951179144,132703042672043981150,161448082396516472564,132749224537445919230,179654307686390603860,94801788785669219358,169300365029822760688,94853498332004641982,132748698231217856248,171479339047623357232,132062462751828538240]),
  (91,[229546981807024511084,229546981705524525952,123247088863305156904,123247092788955892092,122761759926282096592,206945953438091863240,182964723244393538734,206535816323592957264,227155337294111093840,204269462824155363102,182964712486547270110,227154889037768934736,204516897053488016270,204761627388100176862,204762979487710446166,204762986788223955884,93059190658328452662,182506736769326810490,227155339737110265280,206945943706399290456]),
  (95,[337413083043179228540,337413082917409175040,244328159913418005064,243599406146074684784,221750766625330947368,291901247901085168456,301936321208281473366,302526703967508801446,319758781391351925104,320090871745959426424,222922307682192380608,291086581723636807208,291898358106440883688,271938072133658017136,272574578557844357776,291827664517379549168,242751701676197164914]),
  (97,[406627266219765837284,406627266080232738352,204876264217519096240,179690080440394074570,203841650639323692352,204611815680012561040,313416744476684940058,179694377012030505520,406627266174030874212,339723212037696612352,388230390702245460570,406627266080232700522,406627266184100275834,406627266184100301040,355058426851642208272,204537152335833843662,354921206857012097920]),
  (101,[583973757062523466484,583973756891852045232,578490228418844362278,397847694344646433242,396304627355359381892,294142676022142981872,561133009881242495236,292714936536001706016,351790683702627015210,339876663764024936032,501324302881763009080,397397027974804894192,583973757062523466282,294142675332514735024,500575093234901905792,577922001612673900720,578490228418844362480]),
  (103,[696117929489445549212,696117929301247363456,682925198932767601804,682925213994813542200,696117929299420153756,350579134559995542656,289837162749963364312,682990654170947339340,411190821932726056000,288589262005742196856,682928660516084347036,682342410954105391756,682274123214536638656,682928660516085898510,424675261168292078392,348893658328852850098,682928675576058163612,423365366684841984000,409229835171109083544,411194283516044352706]),
  (107,[979343343801059856044,979343343573490968192,447384090806209262272,743839819150790877532,490823715279368940192,970426068563923269832,901338716078940351002,970595165338125428072,493085380452743948544,902896132450506879222,979343343573490922182,538698140297976752262,901944402162518646472,538701711164759119072,902896132450512110152,970426065202466355352,574912461042771014022,408428477548582868442,490802578221673846442]),
  (115,[1868816969266069803980,1868816968940036788480,1377649373191715515558,1373211208541417793178,1868816968937201665420,940471760406833828480,1177784857868141188342,1377658489585023168574,1375912660837475103274,1723940152662799034664,1665062539806483546934,1377415346158228742734,696618208439465194318,1464472967524907423784,1315586756638332154464,1182834145764168589024,1377415390325258718844,1724778860554637469838]),
  (119,[2539051974714821879516,2539051974328172257920,2326235000036336861574,2329073861912983668438,2328546008151474793710,1851484109567866922750,1850776608811334258838,1979227710381907964034,2158216543462740387494,1297901476389957157310,1849991645165684820258,1297901501825418963666,1277488248332012868480,1272209738629954004160,2326056813270312696438,1974888880771544371494,2329073104031504951888,1253854032457085900048,1974925782999198572620,2329073104031511081150,1253854007169064808092,2329073861912987983624]),
  (121,[2948233874243206146884,2948233873823041481392,2826447241082828234782,2826867197987525217982,2829057879592318742992,2826467006629332025534,2499984587874548575070,2466136557854674555060,2498618318044834340702,2948233873819568987092,1483210272754317556592,1434089149558066340212,2829059530128007144090,2826847490044076950536,2402922220001972159714,2500018012048560528850]),
  (127,[4549977302555368493564,4549977302020486531072,4479733993346877505750,4480292675168684020598,4479734001284548010710,4479719743505049493294,4373030731062838446048,4374426259164566495696,4374133768354672628104,4480292684108731867510,4476646992046828425430,4373007567528605755864,4369384970592909636064,4369361875464314583544,2288362310347342935810,2609454416760999987664,2288362310347342936064,2279493231411645187072,2279423396144434968322,2609880570386560341544,2609894867371791489310,4479733993346875141624]),
  (133,[6883151115273247854452,6883151114599857271216,4802417384212256177760,4794611283033429617332,6466440257391822630580,6466402578259642696180,4372851372489892181364,6474920960062046481248,6473404959190832245876,4389138177559146619936,6883151114594794112836,6464860631768646083472,3460898340170830432496,3448080913373460757792,4802391408649364191648,4787646549696437959280,6883151115273247854186,3447984541743405346438,4372766594438021848586,6883151114599857200194,2529562885868100756352,2523298729468947371536]),
  (137,[8978502325383741992324,8978502324603068936112,4513723257695555870224,8915469162608776590882,8911649284533628475682,8978502325105687802224,7942294843206577897312,7931790178491934686112,4497487697547299908612,8910701222267416682622,8915469149704524242622,8978502325202559593092,7931866162631782212292,7921361497734791992324,8914503837702602543874,8910711590250386399982]),
  (139,[10224894266038565505836,10224894265199352538240,10079894002391183855518,10081991954628656805598,10079894076679149103880,10074096483143090142238,8972624441774193453640,8980601038068777631840,8978497425958314637000,10224894265193314957036,5139917193489718895360,10076181229020669344998,10074083303713028699740,6236827372870922820520,8292875135571168039580,10081991927469399370780,8988462569894195467936]),
  (145,[14937917227631229951140,14937917226595026702640,10589910296057959936648,10572124337469321770388,14110190725602676564468,6064846401727700542904,11584987643847544443508,12895161246601645112328,14839315314265792541406,14120158871083424572468,14125794026474754167488,6052695598480368285364,14104555569854035606528,8944372035249883640456,11614043914033511817048,7477660160800748218456,8741196841769232575826]),
  (149,[19068381932109807785396,19068381930922902452400,18939748829541684305384,18945745256551060175368,19068381930914936555396,9581995005025452207600,18945750972871217055584,9326027835454129804240,18935495900119638683464,18941492328605522436568,18567588866347015221508,18434736953789127283784,18945750925808206435784,18567594478447290803908,18547084401140809963784,18419303041039432654184,8048428592010365459714,12646555411903630199114]),
  (151,[21491484109290909211484,21491484108022347029632,14633062882037703471160,6960067114077071088664,13212104284394692723320,20793682086215870895112,20768358679840175610472,18317649315333084255582,17823809051751430411870,10763620847846913543616,20780594767352394306376,10654430735819151226822,14600578283911328851752,20780511191753800805296,18284632585496143428592,17821967476442270298382,10798909872997631756672,18304175446386485978310])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem block0_ok : block0 = 3613602907562986983223086501658845357556244480 := by
  decide +kernel

def block1 := direct [
  (155,[27173445987126811857260,27173445985681456805760,26828477732501990034652,26831843663400763147712,27173445985672131837740,13652219087198237045760,26828477871575897230876,11025623427538897030552,16272108148987633641712,16253876019890916023032,26818347539015818611644,25414764924560378191292,16239257509054993678492,26814959856915456511806,19772622577781348364992,13608461977634670955850,25428141937990918452592,16214480144720247913744,26831843663400766545846,15226338341705440416376,11025656001074041385466,16253631718411805304026]),
  (157,[30486325350817382149844,30486325349276530073392,28763625284214215958368,27988197013630548252010,15267550502433096935392,29725621288915703987096,15315711183869023167344,29725621399977333201400,30486325349266715629732,28745102697504578860120,27951292517805579724218,22287138285562587419858,29714578261494149225448,16476526377891553599648,19960701323117842811178,27988197013630562452864,29725597953672684516580,10660340083945065666056,27980834869665328949846,27988103228386549002784,14147012086353619295786]),
  (161,[38207612244940750010084,38207612243193764504112,37973627415101441500112,37961871960995827152088,38207612243182913558132,19192478204744770190832,20139557495859944614840,37979459662447583518840,34214707574879196963448,18243986035565088644202,34451672428223190938980,30504065800448898763252,34144338629338570998992,37961853848412255559280,34381248723490877720624,34451672064237819204436,16348396290423687874360]),
  (163,[42684009403666040151692,42684009401808028427776,40095806358425310992566,38008920916334033839174,40067065472373306901148,22216345853075075322790,30060223933850786794822,30053871139261740742990,40071863067229199229214,20621654413985931201100,40038177827808091542396,37951365518890175745948,38008759532354582066470,29971973655919376345500,42684009403666040151366,21439854440447835594810,22190439075370476656710,30034031066351424531850,21374489034290179297978,40100545312169260047376,38004138080175490294350]),
  (167,[53058452401594060168604,53058452399497065397632,49892567571630773219190,49923001160822342870654,49892787591958430285358,35724995527781459461494,48495002222135385686344,38808399820700386422256,49879309748682485915958,35828380977361329926118,38756872263362485304200,53058452399484508430492,28859057489824117352070,46582619123469674909896,49892788063927836122344,49923000690836908188254,28826704674170351437960,49849096648272071818854]),
  (169,[59041347205828012237316,59041347203602640908720,55914235734866749885528,55938859594199714185040,59041347203589472916116,29651232493644039789680,29564535765571864287418,29625324623576020856040,50555968815679975481242,29626201878930403688920,59041347205172345370816,50494922165891529651058,50382063342677872952880,53509247876694859201284,50494560943098575835538,42183638659620368024244,59041347205172345451938,50555969346865565626242]),
  (173,[72834817655139848170772,72834817652638865883696,72834817652624409218276,36574757933128103650416,36574757892878580719624,36501748051143775560808,36470262081284148036192,36470262040282884744016,36569821011262777285240,36438748179759087259160,36570002567088093353768,72834817655139848170426,71184705377532477421002,71153296481476589138116,71184705636755292946840,72834817652638865763634,72834817655026034194468,71153296481476601660322,72834817655021688910564]),
  (175,[80750450526238582567100,80750450523589915129600,79843400884318558872302,79848554620599554983606,79848636900801827979502,78466183564005860275096,78426988499845632909472,78461127452730812235768,79843400845016483662894,79848636856444581541294,78426801499372742657464,78479348629398072561072,78466370966439588105568,40432495555662995769250,79848554894378715258796,47452624089747347141296,45613620292539119517694,79809172596849502322572,35472723200905726952296,80750450523574779763900,47311906236626887333096]),
  (181,[109285114395792859320884,109285114392658801450672,98140711209290246903170,98221049028659314439674,109285114392641486082052,54868250213913967546352,104511226032837535971520,51248929733674215576754,51220056475979278961794,104425090639393388991604,104424816089683214219572,104498175017034393041716,108692073359603024972232,108692182953194128932472,108702121652214584085464,87459264111777363799320,72943633232448093773542,58484247956231841527594,104425090639393400543386]),
  (191,[177101251936937643449084,177101251932838500682752,104607897568298852455640,104300432214986468543104,130377843665575998453158,164954088868393804502776,165143005721028139110904,88897280445778753139712,104518035352347766664262,160353396040296172413510,177101251932817039055612,73123799328983703687532,58295396413270078520384,119412690414488282957442,177101251936937643448702,130536624162368889019960,130416560933104442239206,104608465721078274609222,165171691417806946254398]),
  (197,[233788838093912257824884,233788838089128670264752,232645605117788857341990,233788838089104387938372,117338136257828651142384,145624255889621115715096,170898400280433240799264,117335029296287773372192,216645225304904819123954,117338136238595327380832,216751477307171487443236,233788838093912257824490,229119781100948249285764,117041827842514522282502,232645605117788857342384,232561588554459281542384,216561207793052002360290,233788838093865295870802,117338136257828651141990]),
  (199,[255983216169889206727196,255983216164858200803200,253455485648533826311180,253455486210673688022296,255983216164832919207196,128472580311026019036800,253461942158060760758296,253461941552595629330380,145167559278005783809600,218793013179821944629280,253372011360251160583180,253455727745100464967196,253371769263691128083980,249550137983831789104648,249549637650950232410224,218510034579362356951144]),
  (203,[306066518691075864020012,306066518685519313174656,176152024517458288987024,176152024777265908142780,175954565826393278596960,250819365851591438178522,212006464036733478275226,212191232696000831595868,211710244729656359213948,251046350447547295562166,292658190129643641071706,292568902124851641352456,254722313038066613853568,94834967830743428902950,268474869588685066590256,176050617388349470161760,292658190129643666802800,176049226514069085677486,255107339765944486948806,306066518685519313009414,212200459736597971798110]),
  (209,[397564544275150247208356,397564544268723893421360,380655376417360664179214,372992615098877920161088,199493622473830885440240,390091644688582878850964,380491747451460765848128,278789429170164724162338,397564544268693145141556,372737774767103488697560,397564544275150247207938,389992254242482654974040,380438241438016496935698,372738683473878624376890,389991648201279643713714,389937234047916125367688,389992253361033518136628,390091773989372875765768,380655507209238362445088]),
  (211,[433061576244240703691084,433061576237501384864512,334065609565432854452272,333603879647508462058776,398244922701264512122192,398487972589375336665712,379922317742529226326502,379796405643664562972134,312977919133244342846032,398372117987913070261840,433061576237469444785932,397935491127233566580704,100366268471929027540432,380057694046356226981446,342221677156276987287672,398372119333176721094368]),
  (215,[512615008074988863833180,512615008067587040407680,488828346784666458909926,469964320034530657106886,244947656429124684531664,245237071659526796658424,489048853614364165877046,364310892656576524835408,363745715685892705406864,364310764454940349913104,363800970591071653161928,469997396052077518247966,489015930428425149560332,349730673021685323647586,363800969098778062929868,269051938465543250285586,488672556316994764094888,488828346784666475831692,488551559424205891788006,512615008074988863832750,363798469166599560953606,488551431222540923128396]),
  (223,[711674898824533680226172,711674898815650626551296,705235431869251965101836,705235430868753320671960,711674898815610792030076,357031093067573093474816,328326990715193418877288,705434953783939687607136,628857586796983014715708,705363798036470061498172,705234825609533618962156,327683030676487251075852,705434954142146518263532,582634810252527817072444,705234825609533611895638,576059540795680977133836,417585049163473612073320,385433771651104988203846]),
  (227,[834881928920223718881164,834881928910516028969472,827655614643744694154622,827413384085981603938302,752741521150402785291894,834881928910473263608652,827655083426844912847564,654128989826550084346936,831086948023265871379712,415134987122947168687614,473001839890994291576560,418816643236241003873664,422482682867099705843260,831329179118803973282872,495367759999237336177144,418816643236241003873210,417898185704721191601722,473916269100007438004752,421697159976931381490872,473916304591841342349302,655034561098473826995386]),
  (229,[903318332805303914079476,903318332795161554293680,903318332795117264302276,453134644874850321620720,452153852350625256308176,453099745491903764016840,452153852516275601067040,451896240458019499876360,571309902849511523974976,453134644711857363736440,570363373982103350839240,903318332805303914079018,903318332804954624391218,903318332804943020082180,903318332797823969694976,903318332795161554083458,903318332797823969492218,887556492196652678004900,887814590516983252264162,887556493408913294735560]),
  (233,[1055326132819905930005252,1055326132808847525418416,1050743270963363565319826,1050665930426016542241054,1037188988391731314824340,1037188989894316303242328,1050937450895460563701470,888059155814490290735786,1037518930416952602841144,1036937633156778082216916,1050860110358967837674514,888735885504328446126174,1055326132808800064236436,1037518931914165569154936,1050743850958419205405170,1050937202301051118385454]),
  (235,[1139532942972477593141420,1139532942960936991841920,1091248956094074902456854,1091556831194522758925294,1134720199567765180735792,571580377059317642481920,570374532958789440437920,1134843349609702423263632,498911309116556754116552,788320028907049653216328,789464297986732006277808,571580377059317642481450,644137364858474580405006,1139532942972477593140950,1091556176141142105191832,1091248960266934650645232,586102189560543019581852,1134534689846919083481726,642570367995157175375452,1134843219149196242808358]),
  (239,[1326068776854156778453436,1326068776841601326979840,847958375065415910598000,846740161510572053154224,1270886736354023660601390,1254559379730389796208264,813137382254511990797704,1271140771419326317071750,1298460677731962960830384,1298737806878012253883168,814702007253803116756720,1253703597530337138957032,1254558079072556426323888,1270747978716882818023278,1271186766557180278764134,1254513243373138432010864,846734629556602441332990]),
  (241,[1429138647168087587138084,1429138647154998617231152,716787719572890419884432,715312872936753846035620,1334354871345864087050340,1334354874487172469351136,1376339207337917820915298,1375308054473780805173070,1429138647166332505524900,1429138647161525862403312,1375601799865075065492898,1163594875493743316030990,1335092281960054887466144,1333620511022596054381220,716787722753554482102030,716043049748884778798350,1072024931283308221917872,823306305079543978490370]),
  (247,[1782411138275010800318684,1782411138260211557517952,1652083691813406562611806,1653394055638033234499320,1782411138260151641310172,893905289187236782861184,1653391760780222640576460,1782411138275010800318190,1689437004273493429092784,1174793415357872909340514,892110327861149107701952,1688390549105349090550688,1653219646429631703674598,742329661699844696498588,1172515827778820138228320,1261372669371356532695126,611703762993982957168204,893905289187236782860690,1259460199564931361181960,1687951525142578291546968]),
  (251,[2059111890821826058741484,2059111890805790599938432,991631048146567965278056,1847252144586880186646140,1030584452458634274198816,909676671522787638409550,1154737651983973198035292,2059111890805790599685926,2050998372715272904940560,1032625181519009328885770,991632021546459145942238,2050834469782347657794490,988384302931015630014784,1854146103827534942048526,2051160656041227431015070,1073585751909043383301158,1645325372804780135392864,1152293674784807483071292,2050998371424099930689296,1153435004103160398744344,1645155924769723865011422]),
  (253,[2211276875865668717155412,2211276875848984919550256,1748257677178011655266400,1106734193022016640020192,1231014490548829625578162,2141666634941003566063600,1475497297190124985272706,1746884805926694986978656,1998619059248646527950858,2211276875848984919293714,1108908489658438564159350,986526928317201764247250,986529783582355188367256,1747782120670612842397750,1475498249680928586208456,1928764380944817212403000,1928767234307836559394506,1747775734572326745075400]),
  (257,[2545910964369361623737444,2545910964351318242463792,2536321790415462327554430,1867687771720541403710692,1433696031456477373331044,1870152332956668144836192,1434702953347684706038672,1273889860729429337673544,1434988971083689045746930,2230369216254718434707344,2545910964369216564244672,2545910964369225306027712,2388717112749716620095712,2387255001219164364968992,2387874407153433226237482,1276661927764089944104430,1274504797662141772673480,1276661927691630952040392,1276643308011090944994712]),
  (263,[3132443866936887289502492,3132443866916639699630976,3108441514091523593292750,3108847934739744552469806,3108171080473467193563630,3108171850697259606509814,2694184989652610727317752,1567703700365572572721778,1676860168145407663744626,2626261073807134478542976,2694184983003978496197400,1463542110620036653659160,2692375672072058046757720,3108443311115259641973772,2628863997354222446462968,2692654323856342549111424,2690121287408088520752376,1820515256370712061796448]),
  (271,[4100137103522702968077884,4100137103499186718350592,3950399525629622203039622,3948893852169049670243926,3541769903661436978814768,3366111451588575503733160,3543275891502941903763544,3369765329314213227734320,3949060876054623744793014,3950399526195549512627782,3422516910856606372740592,3421020448292788574608368,3541769912129965724136280,3538435575044055162238248,2100796143835310493342870,2008037028405906788025670,2644055067259122503965294,2638956310106921463835794,2826352819053568228530760,3948899081295453203133040]),
  (275,[4677029553077120998388300,4677029553051819270700800,4677029553051727264114700,2344879055771937420700800,4508682584980932555840652,2340646477711599062200800,4506897211693116841525084,3207436087340110890266958,4507328943568531555022694,4508683368532658738515288,3207450359173553815160188,4506897211693116896060382,4508682590043190127051984,3211159636645642969509088,4507328950664642924299804,4507328943568531500262588,3109206248399127297832288,2463517056447407516051994,4505537863562128402205788,2223275142187267722892784,4507323241931338994721488,4508682592060901978268752,4508683375612577056638904,3211158860657647158623754,3104497662739097567921654,2769371514302908999754536]),
  (277,[4991664817637185935574964,4991664817610951695978672,4901382189296492425926310,4901905432712285034875110,4902811180947815610173920,4901386397729192425967590,4633723474369497146154340,4633594182384832609863460,2498091043945460210464672,3690206011161784802508730,2502575888888359003091910,2358382180699595730032644,2358377972266895764343170,2069927200428845799378610,2502575888888359003092464,2498074853169493066808422,4901386397729192391615784,4902812115744567497648074]),
  (281,[5677925444336244350226884,5677925444308062609335472,5171503847384000858407502,5175518949236459451020152,5175518951019138219443022,5677925444307962318125652,2846524340751970697027952,2841495209101081542898176,2846524337923730078223272,2845632980492422392077610,4456547962592587019001416,5496665187328781016216290,3088212836709684765454552,5176089618182366922292926,5355348950888806088849666,5173215874112892563135512,5677925444331192330401344,5677925444331249435356224,5176089618182366821122952,5497952259137152800234280,3815233452957193817414888,5677925444324128781883786]),
  (283,[6051518779293823682380652,6051518779264625753862016,6008376526265721848043772,6008376522508108602647912,6051518779264522580648236,3033761705683902753053696,2798677300079250307988056,5499014891361541419896280,5496459434720822490049836,3268698176130010476301690,6009205482323883455428396,6008373735151366317766492,4715448607713770881581176,6008373735151366303804222,2579368471287622998638876,2794220085702765611728252,4720582862662308865203136,3477510013836227743706796,2798674508964894763748506,3482343360055264556904880,2798677296029141912944376]),
  (287,[6864877478659073605273724,6864877478627755367219712,3225766746746121463331264,3655933307392658683526464,3225758214775429285136366,5803515317295256303534744,5596123979194228454062144,6553825664688468427101064,3222800174056484082909064,5483368982657221080195510,6088539982532409765398910,6556647020551774258789768,5803515299151978733763634,6556647030819635539591984,5474142043746922301579048,6091934543732611952508844,3441390347693147006835650,2699188635399477544663564,6553825674992122020706866]),
  (295,[8788601018784394416598940,8788601018748466133165440,8729824850013424280559502,8730025975369656412719662,8729824850546963320005166,8729821616430509004833782,8640727591474447290112416,8641531914781425140347544,8641428288979457624455072,8730025975973103367048846,8728112050702007341052302,8640721959610727832920056,8638813659032514589301632,8638808034339587219065624,4405450429711392901004850,4851695242171803205545112,4405450429711392901005440,4398033931216796256293440,4398008790543933216819250,4851847705006149510391264,4851850943465731997483182,4843576423630799381360284]),
  (305,[11858106601347725437793060,11858106601305287594656560,9961714939055462460177248,5933925095043909393178560,5943605127502394011059822,11858106601343296664982436,5942594931016758863207456,5938218441688697327134542,5943605130227297200696560,5942594931016758863373102,11236558540151618471813476,11858106601305287594283850,5943605130227297200695950,5942580779070669739569856,11240874895209216862866352,10291375659189674875074424,11858106601324234420520922,5938246849639302700652176,10284805948019878292098984,11858106601347725437792450,11858106601324234420854256]),
  (307,[12575429111828113083031244,12575429111784266869748992,12494438585994949053644134,12494970131192262893700454,12494438591958066656637608,12492174985912032366076774,11881026773800411564884520,11878231628520097298113000,11881041274384232119110400,12575429111784124047829132,6303046312612959835823744,12492703717563290266263934,12492172173753713830142044,7161416272249632629266480,9044154328422306032521180,9044158873381432188166300]),
  (313,[14964472137505905636877892,14964472137457608510502576,9505934710223020060936696,9496616217723316641753780,14580312809147583459509716,14579095696814970957245140,10542410272798361381428756,14013910075626992347253016,8727088700179868678749780,14584284924114271650147988,8741579906935053058872440,14964472137457454206191316,14579095699893563361428800,10555988647626107944824552,8741590126800227935745470,10555988665910417276684032,7488188539085019280363678,5493109061314364654877496,14585495717588989022719402,9489757599960060101012824,10542377098794717598687018,10542410291059062213814040]),
  (317,[16773412549241572404850004,16773412549190112415229232,15458295506139517833743954,15449122301693770724301554,15454138959209026304539554,12634136735092246063562154,15444965765088143937011862,13556268314759446762060854,14878043677485990809990020,15458295495815627098499862,14878035810224357751618820,16773412549189950080473892,15454138981931423561300322,15458295518466597239771670,14878043663863463372863972,4174724588048787389866242,6817389073851384580671162,12634128867830656485145520]),
  (325,[20984334932540479950518900,20984334932482197247956400,10516336797086227029855256,11675659114307654891242792,14384207176320016544914456,19701513096947861347206984,19686449090172450989319656,19695756161811455928183592,14385400404204094885255792,10500256936949442839706400,20984334932540110803766896,10516336811000164031956322,10498472889169648682448496,11677553705023651488208746,15405328596176155447897762,10516336811234002772955750,11661572783818067853934096])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem block1_ok : block1 = 68635596917359351943673312333752480850894296040127722217286782964700272381221096679148961862254592 := by
  decide +kernel

def block2 := direct [
  (329,[23422815421354499550931076,23422815421292544312335280,23351456659487857095662264,23353618306518628266738544,23422815421292355998105876,11738058230021730001515120,23353618961761572062129744,11595667508800569162578344,23349732715766856696920128,23141924156343890441343368,23351894362891325714911528,23353618957831072193275064,23138465786620130809934248,23134369870280145989156024,23069064886745627993439224,23139545629766843531243668,23422815421354499550930418]),
  (331,[24733985955368529600099884,24733985955304669945247872,17843860981351198411325952,22801730095800290629111270,23472840043486755024698904,23456398214414273606732400,21679651956975982488822016,9629311613069724769661134,22801717524099237587721886,17094487320930349861208158,12376354712788596878351776,12169057505984003546382166,17826773975328471385934158,23472841081590803612050026,6942240012989425231886110,19014761211035854225599816]),
  (335,[27553637695336037642274620,27553637695268228668965120,27391102157658636122117932,27391835980363155133580192,27553637695268026253669180,13807608895438478303205120,27391102167410613667769644,12081406247979484814286472,15532348640256492625327792,15519567894080217294090472,27387427579061236728664844,26729191859304869650707212,26733581662971090273845872,27386691564166539196330902,18162361695875283299091872,13787061858527414309502050,12556869902802976865912344,27387419912256483215155182,15514914871537691056581152,27391835980363155160172142,12081411724268706679713522]),
  (337,[29067798211195828976367524,29067798211125973394500912,28298976453536491313442008,27951926738314561663668874,14544704859762938686750912,15066444862103260286659540,17667402531602161504626018,14566188725737177456055024,28727633561616647077680904,29067798211125973394045962,28292838260213586067025584,19218830905116497978820458,27954221775930972188140624,29067798211125766107452212,14048540847242506446154226,27954208155679608049750024,28723808544375306924666648,27951926743429787101426218,14566188725737177456054350,28727633553251357288230856,14047905804414472115901026,27954208130520553954430616]),
  (341,[32319771760771264872956084,32319771760697167832267952,32225620132866217235368160,32222566603794792170297872,32319771760696950538427012,16195367496841271111408112,16574072294511154845496528,32227557009907194275840416,30719682961058581215965440,32224503480907292503838080,30814395773300119411460068,30814397397517668625393060,30699722155322829974843360,32222564983774249812678944,30814395750783250736849140,30814395730628561909426144]),
  (347,[37805125733875614528306284,37805125733794771354004352,21228222782941675386919864,21228222784758794067311228,21210468867246591914211544,31868390249446757927990934,18916132574186584905414602,24471871014659980182529290,36828596361790466101382346,32473755976456775530414744,31482700501113790137081198,31889789176779876733054544,36833279546658074413895944,36817301519134574485413398,37805125733875614528305590,36828573371789371346819066,36833289013129012106141704,31891215209670181024414470,16649430016692969576323166,24486663969318025659193398]),
  (349,[39809233573325479388592596,39809233573242281486455600,38781399884270551297883218,36971338910899331902320418,19918905668770900882232800,19947320414659758922354802,37997218572706607045651344,36950821667228747912878550,39809233573325479388591898,19947320423003343613803702,30177542696054665812582160,38792177770000364585451744,28123785415208319232458550,37997213001723861773092548,39809233573313481366080496,36944934414453150025960496,39809233573242043096562596,19947320394801921535501840,39809233573242281485967698,38774560803059578476991574]),
  (353,[44102933408583424241226212,44102933408495352284241456,40983450121890990147809288,40997602292172223226762896,44102933408495102788112756,22098241019770431187804656,43609891870577659212043540,23342339434054303378145224,40498212521936276505183424,40995469244275009400352256,43601780224201115044929362,40979963275810449850243288,40997597324907964055000008,40965811140741285478347848,43601780224201114972697176,43597177413131892454977224,30298595968090300413460910]),
  (355,[46400310643273800539531660,46400310643183207359900160,46137424623702276342929854,46140744185445557301588166,46134494148136013240056006,37935251436275998582773568,37935264354940030615304008,37935627627046210753703368,41112161711160011477382856,46400310643182952167339340,23249089379993349070540160,46143679305928054378364892,46134489503242746551124252,46137437530023424154583244,37915015640968956859178544,40853874764462881386016966]),
  (361,[53944134534839918040014084,53944134534741412809825712,34492682100487641868853544,34460816254004375017206004,43116695552551178474563774,52745792011628663067131476,24313235414326083380197076,46691513124437772209119764,53791088836142656056598014,52753255874431415369735572,53944134534741139941629332,27923769595978445302532212,53793563853332754206354242,52739191965747380226792960,29714220311251613730311464,46725057509548023763976158]),
  (367,[62559102972616193217743804,62559102972509232541426432,62222360068350663778424918,62223275132410891340332270,62223285853352847067966390,61712234628787509336062104,61702523992480449450649504,61711331570156097781149048,62222360066761465994268310,62223285851554391065873270,61702500658665436645670584,61715947873080257433046248,61712257986510988655129824,31300786794972560910555682,62223275148587570579195260,34919441804082833258069224,34238776446496453052815870,62213541163922408380235404,28446365937507531045581104,62559102972508941094901692,34869565143942577258371760]),
  (373,[72376008211987793010392372,72376008211871805970834096,72376008211871495013065476,36260654643744471018028016,70835638125999657966011872,60644551260107913283581682,70815936320677494847124596,29665734498497751505677568,36212177832955552234536358,70815907130758365728224180,72376008211987793010391626,70833587842731904015968820,44402684978281796190901792,36247891351580443276613280,62874492485028074273951856,70815936320677494922887610,44347597693341653978402416,36260654643744471018027270,36212307450096699076204192,70813833256410149627785360,70835661755933939471686660,44402708608216305211886758,44402684978281796266664806,36247978921338000928356146]),
  (383,[91806846677994613339731452,91806846677862236004489216,87510881734738853340167334,87475323859711747893775166,88712384333174281231388056,45993175935050785693034496,45933444943076239090977792,88708667501810616316545016,61080640418067911871275200,61015918847208238744914872,61080664035363809053352888,61034033313161285580707416,61079111404402958613200766,91806846677994613339730686,87479076572979551923235200,39042243716071751747875324,87510933041278140772511224,88712407950470178293598270,88712384385046485773476166]),
  (389,[105574316463662920338174836,105574316463519852646392240,105300314176571733054658448,105309354993750570470900224,105574316463519484862516036,52888780661436918153861360,54984680534789777083173990,91922895805751624871203104,91922536015054794208144624,52820974532670113647746182,91871131004989657839617874,105305868826634314844098178,88218768625067920731741554,105574316463662920338174058,105300314176571733098799186,57770478202440894102102784,105296828009475337768539568,105309354993750570514189830,91922552025728783538778074]),
  (397,[126774215223913446933800084,126774215223755062537237552,63506680911730347785912584,70519460244318654675290616,85199434864339989940728816,120425332423744609591376440,120357893725704144312906904,120413266591263953873567320,63427099107602862901194052,70414219823150394680714884,85106221919931934654902724,115331313335085482063498040,120382750511001093654989860,120425332432557534734071000,63506680965399041503016790,90242622491456436331878338,85106041659260737137277810,63506680965399041503017584,63426898703196664745645302,85199489396979643947753338,80687381567685924715878904,85194687555003126979588150]),
  (401,[138729686002998557118136484,138729686002832037511651632,138392553525665642288689758,82541262727863492836237620,56275070093802762810105172,137351898104515740664483252,137351857353648361537946356,137330343057687898862186260,65242879748612547941812372,138729686002831622250142772,69494389406178042328530672,69494389405510281136809464,138392553538854764338674424,56354410455407546838987448,69408168613238396302631616,82630923751796288277086048,69494389406178042328529870,108817595388298994318461710,138729686002848667621305258,69408168612554024676314644]),
  (403,[145075023472014555924161612,145075023471843845244557056,144363953203255891293756604,144363953230486234978609640,145075023471843421644204556,72672312099784834559997056,144364845946262868964214632,144364845917544080012639260,79506933862427484556350880,138976453106525429047782976,144347035851402460805990716,144363976404992653019462476,144347012649665778964956604,138958626356892563653027078,144363976404992653069024390,138959518019883231444613918,72978458945800326631971856]),
  (415,[188863410125845124644051580,188863410125647459879406080,115066227554399219018427088,74132549899469977235052304,80500034874265974132846096,186613949719874181792733168,164740970484028301467844048,186572372261550695840095536,166194158257445968138626894,94488694212244884597710080,92325266272831418791785022,96873511223043683321068294,186592083474283610234956288,166140456858027844765252696,154051624632951611773237618,109569372236218254375587884]),
  (419,[205872696816588656720626316,205872696816381287677662720,177358530850580325486194294,177469681043022534227666488,205872696816380792762775116,103120345998339791159095680,92763634816198844500740390,168396084386126795827404554,97712987549365753527137800,168401326901573260958855248,205872696816588656720625478,200955803082543277596694878,200999077459980114121743990,201465498288977017553532474,200968679195435720230775430,201465577814513994497612714,181889076357154135249654074]),
  (431,[265366116904544071238685884,265366116904305280806012672,244463656834175621346879422,244363948818949777893989214,244525048005672362203236870,193616914170747878235193240,237737854548624547310334520,237656381278712265699663928,244425340147445903655849990,227885281463840077867868320,265366116904304726767141052,244525048162401376273981420,237746257239583954297289152,237737691106480949759381440,244525092778185025775199422,244363904212677965505096428,202164198692015448337557342,212017509486277058725608434]),
  (437,[300485996872442822143555124,300485996872186953522843312,299794048758574230617266802,299783065839609383324826822,299803509322857677864516802,275840407459503757251589252,275153202194159907300419622,299814492241966561040826822,275840396688416164379269252,275074752772688750687529050,300485996872186368010359812,299794084635601644576733074,299814481485168348189487302,164244074752968445605035072,275840407342750175022299522,136755361551621310257002322,146349035614238826998608074,300485996872186953522078562,275840396559399608249184772]),
  (439,[313078155436904120924828636,313078155436642347436263040,154644475431420294793722832,158920811454117941278383184,104751366999606764694982032,292410558142419001266035704,275401882049087296581671920,292348957755561081878453208,158901319133911683075783448,156628374959432726458736320,158921012582148048017254750,79092221756295750118914238,104732094339164320131244318,244162106005659554730165154,260268385142371040507851408,258486760872718625984680428]),
  (443,[339678218104421824289853932,339678218104147914025547136,338163710732051388618041478,338127424316241728529236358,313687696450488940320185742,338893738405048488379523168,338163710731777478352949686,313701504280444307610151326,338930026790631607780425016,338163669868699087637309358,239833499346739442120953478,338910998167904835185551432,338930024842574998207275616,325923130112361522670713102,325949019792762757977717350,186218451998114108343706886,186010017668390736020424940,313558101944098090941681230]),
  (451,[398978242643120528997961484,398978242642820994857516032,390157249687715364350026414,390198327975067134060218102,398097040494105535351530184,199820437673958856957465472,199599886394623706347429216,398114645474476762257757424,181252053254278122505341584,181035414192646651427923072,255299164773061259296719760,255513847725617734352080776,218378123118905490518985246,398978242643120528997960582,390198282433728938677104888,202471968226750735804653180,390157249839022832328181840,398073515190606270499776870,398114638989983042425739710]),
  (455,[431943522779515266126648860,431943522779202220299327360,422483661935295558360541974,422519034012344777767776894,422483661872296328782868598,419676709187889604812672208,422519033949955127538983838,419672639352047268133252208,427215171157711051571661584,427246381814040385557271144,422471168468602550499242838,422523186229867432470488798,419568512378231506578672008,419676709320592931407897048,190699080725244955678485496,253161703919502186903590776,190409341796905929630150316,253317237024533957303217196,427183926271508002064800086,427215171142262886889828878]),
  (457,[449316598393282990854912644,449316598392963008759964592,397382280077169839047517354,397294313653394128748223568,224781398898505188846366592,224691169650435023969962480,250566890012580704040669466,278080989129319335342711466,449316598393260431894419332,397390838827618072291210216,449316598392963008759128282,225026524662465408735979230,449316598393080743122914730,199468976229925138825909306,449316598393080743123692144,433684412854667211179186362,433684412854667210898656512,433594103902846462764966592]),
  (463,[505223213422231529481804092,505223213421889997656197376,485659453436630821407749606,485673556272125005807228888,503031376318806244363452718,503052626664187884262575382,491126471704147128123135960,395294330939684758908774376,395296709299109295057238504,505223213421889260005606716,253020290142442905958305536,491126471851608452252974552,485673411590542695354379324,503007871907337460899525900,461043249030456918584891224,491126471712130013365552408,253020290142442905958304610,252748226578692756415844992,328256849238141439662764678]),
  (467,[545848589865154374870531404,545848589864797842810200832,515501370839660522723940870,515448894919166895825329670,515606210612290166715674552,534177771396050699435472510,544706619226185838275848504,526030052970239223663061424,516717040269441370460326960,545848589864797079357377292,273362063639314789595723904,267519709710400519542265372,544654143282668750072106952,278937947072832084364775672,515606210552249926346528572,534250136668291410718490168]),
  (469,[567229768922265818331624116,567229768921901591062713520,561180549926735473816883110,561190980055646739146271718,488611590636391985218915078,488611157644639220745516424,479632678153771771087681478,485239818920973532237813348,288896695483013581581199474,479586795231882951187593448,567229768921900814457846916,561180681439228559439238224,561123967826429844115287568,488861164957116165227646584,485072288085492727332389348,484989899107407970048489380,488861165199294327899941798]),
  (473,[612238237841039132885503172,612238237840659116595589296,415251891838248834529304480,517717218796237708423020878,591517480275911576390874052,414929152316841354088369732,570725564945845196780458436,570954826001162685658134352,600513038358150972645343950,591517238080181319957476608,600562165727212367254906802,518017441606875830899681170,591653945189767294993936960,591424441938803908478086148,600627911178988799531046626,600677038547521545686564382]),
  (479,[685710776138830667165508476,685710776138425945136647680,682826755136038894750802262,682871514232446723743016438,682889483152484261470045038,682808916811945791322714158,632957640217966620144137680,632811663581004021084445280,632731096990932603949226720,343391565368194686682205762,321926627126755997219916880,381852642801412603705476040,522186372097549581460115718,632957640036661044788572240,525047952911576719808796638,321612894816592522414803680,632960689251347451649318098,682826839146892264776773600,685710776138425100204561276,343034611029134452682039040,382020197599564066326295240,522186288086695717528661900]),
  (485,[766918791053526662673074420,766918791053095966351999920,765374138423801885699869926,469051080480117888037169908,384051661974500813701639920,703488697245305294259690868,383657360090363602603045920,418820180426090115771855786,576802729678707237678339728,336624895503210783651867376,469331664034004022631452208,576385663974632495349847648,766918791053526662673073450,469200772068299353744708528,765302521308995042953908976,765374138423801885699870896,576385663718741663799466868]),
  (491,[856565743437507428687783084,856565743437049441284673152,441140076567030973335813448,769346494973543243765131038,440744035595265661059081088,854784835767950086296296840,784868628063983263404396320,797074347120107203577519310,416258502090768112618916552,812898516856678654460745760,856565743437048508519138412,428936295698938203838816512,441140076657948897925061212,854859335311301768654157952,416728966869462364913949544,769644265911368402040848300,769644190200502531204855132,797489261087565071538702076]),
  (503,[1064264420965604201661832412,1064264420965087482726128256,488487150990839473257546056,577307705495754407788242280,1043089436319551800992225388,830448207659044769019395846,952048336088035207420626088,1036728303918044527008691552,941928231775476241932481806,532924729515612861070121856,532397083346824055400960192,1042971714996703290822628972,1036933907594236296680151400,1043261526142351528383155198,1043261526336414163965845416,665332174706037007120990256,1026330780598745313636453580,678448387071674315372561106]),
  (505,[1102923937423498875160027460,1102923937422971807683510960,1091978970807810855021241534,1092039632640343892650940062,1065879134970847485996792574,1065878767852348648143902032,1059459635237407006231789108,521708353765960068036011092,739530841457182710400542338,1102923937422970763984515540,552280027128281998635950960,1092039632787910491228463536,447488698591429506044592064,1092039427614710145222719416,1092039632640343892487037672,1059178835467743604703557432,1091979175833443891494804312,1059179219890806156391588552]),
  (509,[1184007641735981363571587156,1184007641735433101614586160,1126133554820702113610198838,1126083506658258651908301064,1184007641735432024478072356,592875127038946732582531440,745944898565020025979006354,592293876915495809129632022,592875126984012537827146880,564938390760956195111601824,1184007641735981363571586138,592817839453105629780044800,1146835174893554095982441906,620738850433956487386466624,1184007641735670251294632660,1125631592005553131628838256,1126083211095964164867083072,1126133554820702113610199856,1147008410223793904040899610,1184007641735927221113726256,1126133555061917195256809718]),
  (515,[1315580169182686905854240780,1315580169182105578914785280,1290054576866078320284186822,1290040058668061929467667134,1079290313054135663586602008,1079858380930687646729521758,1149728474422707810526046936,1129054556537920578283606384,658109864361471272804669280,1095197740870955962730220014,658746947990754764769424250,666382208677272851755165744,666381867586217459473257662,840005434944227775732718374,658746947990754764769425280,658108627305880431072697850,1290054917957133712566094904,650625817204695001585953254]),
  (521,[1459992184816233465179562884,1459992184815617496872732592,1457175071171766254378318130,1457207409981184572951777650,730346881804390471157686656,731045775773407997918266992,1457132144862945066939317022,1457250336290438475172492254,1359512689886281937660550388,792663878929473374060412282,1359512658989226588245194420,731045775773407997918265950,1459992184816233465179561842,730345540357233047881753598,1100086385379513760200183930,792663848032417325689112308,669422332167668011935254936,1100087541444337888662290260,1459992184815617496871645786,1457207410050523627472674840,1100673753851767717751857760,1356711786842899145892033712]),
  (523,[1511167782778008549957558572,1511167782777380674629536896,782655889473118250452899040,1301760414640004455742303578,782655778799774240749292534,1508337691142761545113175368,1301760415038161956347384040,1274869651313062201853356124,755945586191025285758860192,730450911167538285668826830,756666218058624874244200170,1302282631614157074567283804,816072907351075194008409388,696014561519038737014205918,1301286850706544944626744986,1508221838545446061506690214,1277261734748378386644612094]),
  (527,[1618326930064096529034043964,1618326930063444287268924672,1563226816304156713419527334,1514262315740298998534203334,1563226815959393828214835756,966799632341912202217844454,1120221734009042254016490174,810313753267156305686686464,1514116952746934971278238494,809547863999397959444460672,966799632630424089854399538,1058315406975701159504288320,1514262315740298999063034540,1563226815959393828442394118,1058460830810761593351970744,653723583571609718817784736,810313753267156305686685410,1563314014056910534190193918,1058833771940152348208347936,1119317521989077527999121790,1058834328992645899784509856,1563314013978175374023518144,1120221287263974016268957720,1119790104202666543954838334])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem block2_ok : block2 = 473780107930561993958105138520696391664084659492438335250324240869413316169370590702389714351130213106187359096453158149732968781776094974274859414899447037952 := by
  decide +kernel

def block3 := direct [
  (535,[1853115285145371088847901020,1853115285144667844950971520,1846258947685971132122611414,1846271866140784133979647894,1846258947696430190109929782,1846258796898508582846691374,1835885491599088972999155168,1835956536864242796993970304,1835949932886326302573893592,1846271866152628648169901622,1846110234662149940965252054,1835885219758440768558297016,1835723859917724594633585472,1835723588267961707551042264,927855141066213725416410450,1000543966328673619685331712,927855141066213725416411520,926991219362355339256707520,926989604555432239469492050,1000553730620024886225649144,1000553881536559976491204174,999615527797651330870987084]),
  (541,[2048592403857322622566352084,2048592403856579073050101552,2048592403856577698650562212,1025714677106299524651539312,866719893980266436143932352,1214163361191827037710891712,1024770191669959462579504096,865977922981040300299930384,1214932994147561459302649440,1213869793351638567082909424,1214933265216665973322590784,2048592403857322622566351002,2018487585129107147444443690,2018459923148530610706270676,2018487856173768199720324560,2048592403856579073048929746,2018166032904721627033969492,2018166355606036613480126026,2018166355606036613283298324]),
  (547,[2262188130298727074436281484,2262188130297941392070897152,2253992474223639633532399294,2253992288198526414267355734,2254022647468203042591093838,2253818792040022768612458814,2191812342537393531767665960,1131609840348409459153897402,1132643273990989737835672890,2253848834302101402800185894,2192016197991237203863579240,2192016825451314423244116160,1132643273990989737835673984,1244189709983390530417832920,1244190337443467750244322894,2192016825451314423690069214,1507679899356254353125326160,1507883754929849289838391384,1054094794475679181558336240]),
  (557,[2662434988148885726564500244,2662434988148025594797074992,2619331598059930348902716754,2619151788126195598159542038,2172605731011694042859465334,2357409180153806662373127268,1333008102771987508606917744,1447637246654776262830686368,2172605731491472949988508170,2313372674747425537765020438,2662434988148885726564499130,2662434988148024050573628132,1218302335026281034973444794,1331815791663166033146256992,2619717596504822384695944520,1446766024581364117352685280,1648030122331493627683429396,1333008102771987508606916630,2619717412037079202491210400,1447237167051150334271425300,2171790165006653060625278946]),
  (571,[3328327489078808194047099884,3328327489077834458772548992,2231420928740077121120364552,3177407258406402716037001726,3177060934109313338993079630,3229773260143859894002981680,3228784326977737207655640024,3089888289589354452042575560,3177406874894745153325596550,1664893318134047068319508256,1683740326260197724070493782,3229294518358475384039981560,2230066342977397081312484662,1101100521592084973613339454,3176621563188753275915054680,2311403729141371565309642812]),
  (577,[3656367256372427156686737764,3656367256371401203430093872,2311774204328055006392230880,1830557551068810351735905264,1828976763444144903410039872,3454267531518194422448300368,3453082969955754924658583536,3656367256372423523483045952,2309774551594998385130166418,2514466723071470509299024736,3656367256371401203428761002,1830557551064699497319839562,1828845140744580278841256360,1982570800899135188502986610,3650164760409683844908265262,3454268252345371538230189936,1980995492607742836629468872,1830557551068810351735904110]),
  (581,[3890726288553463847933664884,3890726288552401855544509872,3884020935993525232357233320,3884170689570694663642269880,3890726288552400027673296452,1947871852613606326126912752,3884170709366274888964218368,1934478532963667197810102240,3883894442240516530139448088,3783097333053311540164598288,3884044195819429145225247640,3884170709273528674578327752,3863962671558048228727156216,3863675140924821344206591880,3857396046334848983120657096,3783765315173685843381934372,3890726288553463847933663722]),
  (589,[4399871851478814446561030036,4399871851477677337814075440,4333125761702448763823639990,4303258380346394740286601494,3645979602012510954442944808,4362803156620739811805089958,3828920903895461114787109990,3828388911388095938914186918,3858735782380777598930778278,4399871851477675407237563236,2202734431921381826478274160,2247510767174707885118134704,4333125697541694084662471608,4303106511377044076612482410,2559735055258685837115494890,2740268767212457692398300484]),
  (593,[4675989143763784487991860132,4675989143762608259922885936,4668133851478692118256717072,4667947812338966931846346216,4675989143762606276400281396,2340948658563917952445825776,2372470102889471761453684936,4668266499986800729942294504,4542632685291790836063881320,4668080460848538097735577392,4550514785113147112269525732,4542632684727345708443069456,4667947767680731044002783984,4549851318145327527236222032,4550514784643068061829077140,4550514784210499254174324784,4542155257366393380964093518]),
  (595,[4819738675687235185505054540,4819738675686038998138551040,4803442523492620211053816582,4803646831740640892070300862,4803334010188293672599402302,4293643446848739908990997064,4293224029953375323926485952,4293221940745520464708920136,4803333839018233884131461142,4803755516214629160001243982,4803646478051391164801063542,4819738675686036987738197260,4738871090611501537400429286,4739278657388825358414274246,4294678038704092220705376184,4293643447806049971075994104]),
  (601,[5274849873400915728781516484,5274849873399658032370989232,5195803672938513687968513362,5056221933318640413012961282,2638523402263251346189782016,2640713042064723494130629210,5135179821637980657790660672,5056047053591927912033725262,5274849873400915728781515282,2640713042190702071409428670,3691299940493827438507393576,5196416769695921553438390960,2637648124617494626355216776,3693307414037460554076926370,5135179676690133284177197572,5274849873400810590249138624,5135179821758319332233342090,5274849873399658032369543226,5274849873400160604653505706,5195366473619308073968087310]),
  (613,[6301211462505359945476930292,6301211462503971641292512176,4264001342088699918003743008,2044577301173782376082855232,3298140130451083481322111144,6096613569768464320422239320,6096613760000019479723045416,6095825755943718187225213176,6290885943385579774149147586,3151892213595852172413224992,3216098930143081844839102826,6291137373060208738221973976,3092505655874740004196451274,3089035424469230788033650052,6095827229269402538389635172,3154456805819478358901289510,3397288730119164982687032016]),
  (623,[7288260897631148476100669372,7288260897629643237145572096,3426206835373072748090762168,3424225047665526270856836688,7136416932669982368577892432,3870576026836612152516479512,6292389890563368508312503376,4499731819661411188785249040,5995391986482196861369849190,7137055125316836687720811600,6234990104474267317876113798,6237688709012906344031612438,7288260897629640821030124476,7137055410951220184077258000,4665765854006379578265600246,5995391987291626490804744694,4662790829905697438507732658,5993953668553845412635521970,7137055411083991351628624102]),
  (625,[7501397400203169060584382500,7501397400201639516639070000,7345719072850324114158748378,7346236533856179343696200878,7022823889988051374093848352,7022133942717620029968288352,6962950823390564276011649146,6962089308646263113317139434,7022823890721686757889220852,6960938475044020187273401646,6962951743650959242689281934,7501397400201637069367192500,7501397400202928378401802304,7345142369085335774708871594,7346236533818778835258584526,7020176974197609523058192448,6913524281692868736574261922]),
  (637,[8900641686246811927577930324,8900641686245129875590648112,8900641686245127235005055012,4455555832178996339838867824,8789494700346014425953320320,6463684448845417008509706202,8788400087522776361541135508,8550145156862417146764708822,8789407921052341301349985108,8788399159593537237352225108,8900641686246811927577929050,4452064017266860985347491862,5209700284120070149908323008,4874301042178696116037397952,4874180746537245682947556752,3812974319266456470151943008,8788400087522776361839973866,8788311590566130704371185104,6464665734183872212019234602]),
  (647,[10239062691837666250776269084,10239062691835848024783303552,9955158361124588312200212326,9955304836332811999239854310,10034400459218249565533269048,5125460543881003201286611584,5121511816351805312707167552,10034254814910155410118882104,6406667251754148223924792168,6402376748736403791353886800,6406668025257959895121258448,6403378436172517392234080464,6406607210915376131502433806,10239062691837666250776267790,9953472595642310072838835168,4476709888278037727594709388,9955158362215794534305047960,10034401232722061236267180806,10034400460148515173412323230]),
  (653,[11125361068435945557787838612,11125361068434041486865835056,10903648995473810964430345960,10905107765685845002848057760,11125361068434038570982163556,5569063823912741059184659056,5160156436814199193779130984,10904272701838623288344910592,5977634172724346424332032266,8735904698377900518934453014,10903647240800830703297040536,4070185483550755935228565698,9968203945762824053230668920,8731594842686141051315676150,9884694264710155822801682416,8937637279007789633026716952]),
  (661,[12412933656158238013691420084,12412933656156214470647208112,6213502752950133195304197592,7940235123166295615906051568,6208816865596695493155730336,12035962443156850227942498856,6213502754413341029385358832,12039027246805250204564215432,6208816864135290785931930340,5574974774399861563728138400,12038430691064558545501199080,7940064407496102752778443992,12412933656156214470645459106,5572103692748755842434767608,7449068905591632904949525032,7934300976924796645994262704,6851463177871168794251487808,12039027246805250205206756410]),
  (665,[13105069325164113616384624580,13105069325162028129550204080,7544832195359188908217718912,7539796411452774544852878292,13026093301666778552445501172,13026093302183839852503084712,13025531572300352263579751288,13025531305742685837816071092,13105069325162024993478004820,6559918264740766892659444080,6323464922229260914550727952,5574885928264600524152618728,7537753543643604371762629328,6555000795872848688526958080,6316386736322410118176151992,9510097803965880923065218808,6554993401182821743859088350,13105069325164113616384623250,13026448513864612270676611778,13026094413650242665660410802]),
  (667,[13463832613789247971524106604,13463832613787130949089269632,8857922195636961049575279904,8853217500676222214708859192,13120728269476714101968820592,12939883723812486528153534502,13120123795297178385877257592,12939128080987799790237649702,13120881793067713578970137592,8650680836028225998660018032,13463832613787127775140808492,13122392015309606108498588704,12941031578760649451335806822,9180635086748234279180637192,12638481665079377302869652672,8656140698720097070453790720]),
  (673,[14593085384036899005063724772,14593085384034685080029659696,9124899554966907553339401568,7304667015205255025174994416,7299256162664932975434256192,13897599124432876768223565936,13901334414408902983424025840,9814974964728196954590234240,9818518553535424797227768272,5483404601468911201102323472,9812271551421093946358633696,9818520560523774540232940560,14593085384036899005063723426,5480373559257043470395214496,14593085384034685080027846634,13900817091042729532543175146,13901332409477022316812030992,13901332409477022317420031306]),
  (679,[15805756849537154481416971676,15805756849534840137405930880,15759645720878080729651662220,15759645721358057112229782200,15805756849534836728944568476,7911600181629495478854715520,15759679991497423176930299320,15759679990997126080765695820,8493301218499307900017476160,15690385843661329996937360248,15758790278677408859717139340,15759646401240780853210866076,15758789598314709238139897740,15689222096586438506842597024,15689598790011463961914023712,15690076959255970375991461024]),
  (689,[18026893784350460095888697636,18026893784347970314376117040,17792983807987042422734436590,17688367158995254149296695310,17687874397471972208607803488,9023250039693029075803960560,11056637989920740883954968898,18026893784347966700758086836,17922163255699660051238588498,17685899769235343379047637832,18026893784350460095888696258,9180101060119510134092383864,17923262496407531209583093108,8866152101209086536461425832,17792983973864949242346839104,17923262660993475559218720090,17922390849394269665057392084,17792983973746014819726129088]),
  (695,[19488931679141771559151179740,19488931679139171513372186240,18536763921327176971909836038,18532978053697919696640071718,18538740242835033854362898622,18229626165237270152116067392,13530116776593318989708564152,18229630076856203805424418008,18534954377412998077294975134,17781166094210667103595144128,19488931679139167772297188060,19210248793386671738346620094,19208959986967138769314490478,18230231163235334880334432072,13538322846055633384964541232,18229626167421304504747335112]),
  (707,[22732880588502333147321381644,22732880588499500854558190592,11089181249830507736751293392,11080612153990890908972160544,22700942792553703910941698712,18602342815303997733930757062,20096620009571123292465844422,22701305986020210168700901032,11660315416758772705819823080,11667749533016321135534406832,22700169915370561220198758432,22732880588499496848484387532,22701305697239091094174078832,20102294907476710075558828494,11378488108526364011819574144,11370463802883972730268042592,11089182053042103392043564894,18602342818097564282658351030,22732880588502333147321380230]),
  (727,[29215792553355868503330819164,29215792553352612477832761472,29135970581866648402939292044,29135970582543666897448451960,29215792553352607999116066652,14622954242657203558558561664,15386184828371895514555756504,15947278308994136509587034144,15933634404898811200318561888,29135971834292120793953371084,29134921391754011955350427484,13297190645397138760393021144,15939157371156928673328756044,15375300053840279320757309836,29134922644179479886133685644,29135971834292120794115328790,15386186080797367905731793250,13286692149215799762907702620,15947285178358078501530023890,14612911004859695047350368722]),
  (731,[30693787618972557583937163884,30693787618969211030779827072,30610613974620452116977712158,30609064680632997032260332702,17244582090502531839236197240,30651038541948879705437562080,29648014569655976800452130360,30610613974617105563818237902,30610612916356203495710077014,29645720887097831723406341192,17250760697889163705469927152,27292564886676412371353887216,30651783988404856146557077000,30652587875503424991092851672,13473058857464921363511614032,24792801714351424886017228624]),
  (733,[31457411108725279157672759252,31457411108721886591820954416,31457411108721881963488854436,15744786252591052873323837296,15734075533476135427349939344,15744668199032774762594598888,15734075533530990759902605792,15732496263184163929743141928,18061341897167031766839482816,15744786252536697400405713240,18050748075450553410607186408,31457411108725279157672757786,31457411108725242446744777666,31457411108725241764808033508,31457411108722386767166929536,31457411108721886591818803794,31457411108722386767164802602,31285804652862923334864486276,31287384919943593989838091698,31285804653593325027982726888]),
  (737,[33035504188170498133445117924,33035504188167012023882110512,33035504188167007293744842612,16534547914532585289799805424,32857908200207162211915369304,16523360825530022629156360512,18941411241586051889662316320,32856145185718072761248494708,16355188912080159917603182208,16342483900553031616497054520,18954117365238344011001448616,18953994819310231071431932216,33035504188170498133445116450,18942930276235781350358003704,32856390441752610833919355770,32854627264003818142904616116,32857908364279603033686183258,32856147410082152179011993266,32856390443259627247342512020,32856145186525011197046506104]),
  (743,[35534700690005409907364466332,35534700690001779623974244736,35057664511568778258071524686,35059142504805324641559274278,35057664510664173449918932398,34915839625569542882421751120,35059142503907863136663387718,34915713354992961962003838512,35296327662439078868533573520,35297484352798593357427814416,35057278774291210805447447598,35059270852141411449626443238,34911534168976433921837436296,34915839627543337817161317280,16207221426171046487258794912,20214307332971690434929705376,16193068034376335181024856156,20223159227271116587954079836,35294977283185559615552743566,35296327662173001834212665974]),
  (755,[41042749251160371141685120460,41042749251156438201949128960,39630798688132572367788595326,39628856573700132816183296766,39634680348909782150420616248,40499858121914785123247918694,40989377164558823869137961016,40120313922427403340680033072,39686934349602070535001585016,41042749251156432992755142540,20541744363811020223664568960,20269991441518339837613470396,40987435049777571418001495296,39634680348059042550545766556,40502373298542300381471534008,40496259947805743302517814158]),
  (757,[42031059764458382022971675444,42031059764454396735508015792,37535159961195896413789246832,37543738648761854875238761312,42031059764454391470925187332,21036335053793131094298792944,21033361808134185448286345552,41091580516968938935894900008,41083373858767857144106791168,37594778752630860242195943408,37543738652493876091429522680,41087259929064461667403064224,38425363481241044828305038304,37594192750921133203719661024,37598439828285686454156299044,37598439821779708015439654080]),
  (761,[44071367647836352160998262084,44071367647832260505891508912,39152409268452235861810440592,39159323046859176085904755072,44071367647832255129207051732,22057384360287721303183512432,43149177870345391201796341408,39390895883501561560678731760,35589289595937838805223768162,39148444261310190855360063592,43144461992786935784075131972,43140967117820253092253498500,43149177872372605897989157648,39382678839245954083966666600,39381310379562671712894235768,39141530482903250631265749112]),
  (767,[47297036648176626316604894204,47297036648172370862971564032,47172902668746452989009097454,47174589368927582537156983854,47175072695182028543737631958,47172422166923801889447322614,45022640793376052709769530664,45017505448687576746123153248,45014854917091136803078302560,23671625121945643874318535170,24966086483312099668169302480,25696979837295483606989668816,33594966279877393446265207494,45022640790960019072674965800,33718255732360483598738981534,24949451201252543461584423776,45022722521883950737969669698,47172904395475558582799999840,47297036648172365314789764092,23656233974367296575445932032,25705826494658664460624996816,33594964553148285219439995020]),
  (773,[50730884449338367696502835572,50730884449333943240054974896,29719781448648386482118946928,28145202055125988029146160304,25373653745935738205453820192,48108367041547675586334897520,25390034385929437988151423216,22634188161618864922342813936,35736815144826381073122749152,29710438526044098747399994960,35754297716616426423092138960,50730884449338367696502834026,29718427531578170147122862512,50730884449333943240052583234,50204246251867784448113626432,50204246253783686965586588276,29705519908270495437893699188,48113289272006558153335068976,50730884449333937516305559876,29710419528165309161798177894,35736796146947593323858915462]),
  (779,[54384573638751504683814143276,54384573638746905897222372480,27706939667774847032753493568,50893824421287715745844909510,27690766971085720205345618944,54313573824677643957658185608,51516562620751880404421288864,52018264812105082859611116726,26711276715829441407888206408,52637073442914541611013429408,54384573638746899993771172076,27218447229560147805753649920,27706939670565688032501288412,54315991213162235828527928968,26729865251029431309808350688,50903489324931715962631951004,50903487775324113420775882204,52018261313012886823150682620]),
  (785,[58270322410523030445186234020,58270322410518251876155529520,58197438910504063409441155806,38066762190129843060206438536,31388210699271025365102249184,55305759001596008397649793012,55305759005418029283168854752,54419633431224773143161989272,41776121368803167508185498584,56791869951458716567838884696,41760897799903282979649982964,58270322410523018045605191616,58196117174824917514713370802,56787621513627076716104659316,29162976683126251642679969520,29144448773683282889815715520,29162930290064836573856701722,41763994474006027880363095278,58270322410523030445186232450]),
  (791,[62400926450435516689681397084,62400926450430552759011943552,28626876920126060230432741040,33831877127904192950636173360,28626870943502223671522940350,45646131024458483943734751400,58217406562167803437024247920,61374056915158854107368746136,28612562959677264625866913384,57836542733471559417156236118,31210333646264169015039132096,61380429739293149339111785192,57823498359080549693289505072,37115994830099102360728684616,61380431816241798964518113440,57830174122728897152143863752,45638636587777039770753333278,61380431819058339095509621504,61377344979554617915853687106]),
  (803,[71450906652020293923881244812,71450906652014942014930361856,70561214881130706289255131966,70561553128117863220789780806,54680593338445637323080428440,65666179104445469758180921328,64953358102666450106241638128,70566310523517544480363002878,70566310316377973289371358326,65680801388742446103151558624,35758796595641634107214416256,70566199060035277276856899276,64969511119605233674711507888,43479889782884015325625280250,64945266509973954624753451088,70566199061619261477359960336,70562438709991674322498321756,69854252477833355090750645308]),
  (811,[78114717067353323065410503084,78114717067347699299129629312,77920775075299136323097550652,77920775074034553604830205640,78114717067347692364766599532,39093452208683330744372479232,36878680222147615882525341304,75619439932906172487032578488,75612564249173300462804703084,77923501748751142320070937020,77923504161349626327049468780,77920772662700657070129988252,52476125019341850832116003520,77920772662700657069888562238,52451667302235961032685809176,41307986882088118516689276112,42248321814604650246593859808,39069379885905983638325345578,77924095394420943653846177662,42255202984670575219762840816,36878677809549136629316352890])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem block3_ok : block3 = 13709450904188347967720189154459642443081849758060497052619973755372036856266012468997330255512405890760267207608958601751442037516899537935506424572089798280954658686158680215594495867424783396250667308409065726587982691201080317200753621991424 := by
  decide +kernel

def block4 := direct [
  (815,[81649304830111238467309128380,81649304830105474691284442880,47171493451216268578271525512,47147345176774234366331561432,36355027561471534931169137512,73436258496693263792361582774,73151145612027365957709054104,73451845947029012420775655694,81152411345965179241345577872,81149097478570814502528283352,36333088531959364811230612792,73133590473335555061290141312,73151387168602186166674312552,65375092630932038233767257816,65394515575938573814412600176,73121548134915682863599507512,73439556098462465479780863872]),
  (821,[87217952220820143437940984884,87217952220814164431791330992,87111361823530971080498366802,87112139690319449354034471266,43622267453074660509296516256,43648785509508704907126519792,87109940636587438093927045254,87113560877268968629350066822,83405559070551274688190417220,46622362094884453021558590114,83405558598448425048977246788,43648785509508704907126518150,87217952220820143437940983242,43622235153371330369956892198,61464470335041296902909925730,46622361622781599905088168132,87109940636587438093861155880,61464499802127523245681224452,87217952220814164431788633186,87112139691136589662216716232,61488304683478981163816943656,83299358472181750005267703288]),
  (823,[89147779130817714040470890972,89147779130811661879598202496,79397761565138634207913183910,79406045866901738713800478576,89147779130811654525815571676,44614480993942128454613407616,79418262610918802020363440556,89147779130817714040470889326,47517716132678638874632866790,55334101235268365338414667184,44587441954387275088163392192,79397761565138634205342165512,87738260977589365964260470114,70256928958037433732553179970,44587409100147232738993949458,87738268878277201311397212760,41670184915418705903037597808,47537395820582992973225322670,87746550302016663399510483808,79418267644191499273125700638,70272732360629811440840934082]),
  (827,[93121670124847367627065206764,93121670124841167008603839872,59772300914724968831523120328,83895409609061543355016229214,91208635357583662408234182440,59744736781011698282369992744,83907373326771665092236924974,91201287326170954987421043424,82219402712375528304704199248,35457670151428966156364775304,35435000265871906712372007656,91100147871819470390836263230,91102187141892933309994222518,82195854691319846667713263520,82209342316415914344537195640,82185794295358446091279848040,89303280935332069561112844604]),
  (835,[101544891320071698020704740620,101544891320065191747493381120,101303269160725368685111055164,101303269162181866407599496424,101544891320065183955546623180,50818017825369194444765621120,48264814612149270467879895616,53370930014442346409686418824,48248932038773263523037578656,101300216484169220155052807356,101303272208527269376369757692,55072971936049437177575032192,101299195470531023105900121312,101303272208527269376605621214,53370930010000630852066690984,55069470274160589990923545216,55056944461463893364928338472,74492090531487549376991024032,53370933062244247101180984874,101300213436367326742260387526,55072971931554517573340645352]),
  (839,[106005137741960178730915499036,106005137741953515175624429440,104742265665213454167264345750,104741822443262446380680489358,87500603802611166721974473488,93252167581765418870198717648,92242770029189723463596808208,104742273816451331279017887918,104735198089339771979275193030,93267975065529276138257680648,53049916088229255442399340160,64543316218727031569091884728,86747261331996822658311480078,92257957221707686791688725688,104748889750674026719216359750,41555011371048216586000278880,92217326352198908536375791464,104742265665213454168063121168]),
  (841,[108299886306634644122030846084,108299886306627900793246251952,101482195747931809771219542352,101491522286989237795387794976,108299886306627892775016565012,54198200365309058866505536112,107275347781128455569658911620,63205735425071964100620766624,101482178301627518805487669440,54166016160830085726276781438,45186006079423727157084919840,107266775535443190928899698272,101471486801376000252546820906,107273207263968772941329955136,107275347781887417362133563872,107266775535443190928425185050,101462149176756434990430611824,101471486801376000250280548432,107273207263968772941807158218]),
  (847,[115451397291012251752628244284,115451397291005264508396036352,115181037301885528211792081710,115181358683923319196254854190,115181037301989576839423618158,115181034362875823423518140886,114772562007379068655983994464,114774811584308950103415431240,114774648049142291727353281648,115181358684041210321910546670,115176374323247302854430243630,114772556598021202957992401944,114767577644186117850677280544,114767572237227293737392040504,57776778321861041886838485090,61455556476270433077120159304,57776778321861041886838486784,57742751997978449209057140352,57742711825222979796214421602,61455798983032667597130979504,61455801923659397283114656830,61419442639332420005522428156]),
  (859,[131025718520176963705964315756,131025718520169467457837861760,130722960972106867847911222822,130722957567964049246788643118,130723670220562971415476893398,130717815516624811003907235622,128430481230290796027903725320,65531898167811724256545739722,65570020272606382265265826122,130718522185115042066583419998,128436335934474308801975248456,128436347803445939247046821280,65570020272606382265265827840,70600625843642285592951301600,70600637712613916039405622622,128436347803445939248429569478,83065188405244208581415311560,83071043110929589340574273056,61757632790140840969880316520]),
  (877,[157895713092493640449793900564,157895713092485325482511169072,157895713092485316001359534052,79015326951431219539518718064,154308639569029121918769906600,78970380862453638235534975072,86517217864067776271016568168,154291624629996281174900298340,71453727663857157187928713120,71423541521997610966563579736,86572823914855964563603161280,101331960622653767567288125864,157895713092493640449793898810,101284759541759247343628510120,154308639564105135990468171524,154300225016502921472639864456,154300225010448303065185319140,154300239502984754344744821514,154291610137459834566974002660]),
  (893,[185780206204828871642629672532,185780206204819770276806623536,117092152610369564340992081096,117039284638196612495485054756,182449688278063998440307451396,182449688283161655383413032208,129152799368539764875084727544,182438989858297110965776929200,182465988352016492450381300560,129102257819785562118333404836,182455289932259238568803734596,182438986735441779512023962436,87974637115027975410221465526,117062275403222046027766879926,92968067391631475752611062390,129102204358658558625895032726,92916071828231545176655607318,182455274822230321622092255730,87974622004999050519991828840,92968067391631475752611064176,182449703388092923330537088082,68840257799457194210460403576]),
  (907,[213683017311931917974496556844,213683017311922080707523851392,213209233020025270507870582750,213214688548726696503462910150,213207160884024519260363291590,198378465052323722616533996584,198368895280495806088155316384,198368862248733291991351029544,213207157881763880981615669198,213216763686981253087933996598,213214683260206298498919589294,213683017311922069861581226732,198403659137109640517711641240,198378465062319157512914084256,106929799330832382412711447530,161328390718914819505582060654,111867441314700512475399211144,106870982130832958624768063392,111875635977717604427371081990,213214688548726696503184505224]),
  (925,[255000152086271640906135526100,255000152086260788333097463600,252517945952805162785947560994,248127992677460278217474055394,127534563435580063400518213600,127603389346302910722508024850,250608398585752915390216041616,248123528294002491372139180694,255000152086271640906135524250,127603389347389339691122461750,168874764409664225443160596000,252533141258409646841732098848,127512227441351703086135056000,168939870001912723802475946650,250608396660932690112850075716,255000152086271052060902046000,250608398586791674544557085818,255000152086260788333094039250,255000152086264309671986949850,252506338555793967415728820694]),
  (949,[321077830170388098506611654196,321077830170375763558848065200,316688152565018276743092458794,316698833942003977334835031574,307579081888589079833645903344,307561991692545296817489090352,305890000793231658799257683530,160581240076591100639932477600,160665711963706285015592340098,305870774314697103528048607190,307581208040626670566913303924,321077830170386821171184722800,316698833941997340439051727974,321077830170375763558844460898,321077830170375750561006984196,304541293482421954136528762502,160665711966126480147127074800,231612332204113235292200874898,321077830170388098506611652298,304503908673401554891552118738]),
  (967,[380203831278772835681474469404,380203831278759286100901672832,379423571606645651843991554870,379424377660256389547457431950,379424383749225981696233515510,378245142981273380613810214264,378231748511100204580463832064,378244343441446663164099376824,379423571606443811071739309590,379424383748997265954440631318,378231735703267609403798339224,378250833861368775576375520824,378245155794083057190269095648,190150999545015962052986532082,379424377663605040679747777308,203219791203323986223427822904,201648102067292922245041755310,379410970382455936804276222156,178849023617056541866074195424,380203831278759272088922155292,203110253474850458934508779808]),
  (973,[401959243515268336219921057172,401959243515254361164762165296,398237078045562350503221551602,371860619132940655374104916370,201031300687055588878407268192,398669179957583319746886782368,201134446448275004781762440816,398641179470418272019569262352,177178339866731106204448259392,177090883286043044607379993616,238289634193799569992102905882,401959243515254361164758376434,228391217387945119319369030368,228277470829070538177929467120,398669192588355721122966701776,371790653868406082793238192598,201031194679079001606153047158,398669192588815459946670124138,300242592393588643233389275696]),
  (983,[440685570086419701755276636252,440685570086404993874152972416,432637934632187981580445010846,432640667514392555386755484350,434881615294989499777015509880,220510800407945697355235239296,220398866107128511586770425792,434878895395014258104636069368,264878919287371021899266549872,264757875379168379844231092936,264878931566343341475326618696,264782028117720983308378407784,264877796225055405545640481902,440685570086419701755276634286,432598287695648621291791712800,196753631374649490237143492380,432637934643129571357586735320,434881627573961819351729692446,434881615304277563763467003270]),
  (989,[465481481889092400476800660436,465481481889077238355687041840,425504114021628855019416443632,425550743163541027814743940968,465481481889077223024923657636,232917133952164611245618939760,269598995042497586855859819448,425548855447208661704327953720,269599058959499115410810534728,269564956716141703653468683224,461707186798052900290289487584,425467086379104733014270656864,425548855461278392481153135274,461698622878820122478709323754,357944546137258727739234896730,358060497124795915405273647428,232799499036057486286610071382,213152551492121668693915722194,196213133664852706816918402338,252659627676019306644514028834,269564858317599874379500006274]),
  (997,[500469068225376980959857725684,500469068225361195798985515952,500469068225361179966322687172,250422664688346646905258643184,227245469622592345544561621640,273502678030005735616686026560,250297328145204530749872849952,273349181621602803321847986104,308629100126284077062991661384,227332589205745415893709670880,308478620846305744073696404784,500469068225376980959857723690,490465296007096526478758450290,490420530347324840783805290500,490465284418879329043624707736,500469068225361195798981537922,490420497059047384689672260740,490420530347324840785650966874,490443639967539710303730372100]),
  (1001,[518824073390861076042636916484,518824073390844971774296704432,518824073390844955686112532372,259606288185019994026044508272,516735330121872353673462168776,259476873414556640091195762816,291555683907435658353960949520,516748255569079704161617389556,253387129139104860228346297072,265823377625282174805511451936,227478321048934742211111414616,355860774812503336559710590952,518824073390861076042636914482,253210634305783907555787103912,516748255573842375679358997962,516767405836232301171875926264,518824073390844971774292694426,516754464373658114371591490210,516748255573842375679170142360,516748271584464462706444932594]),
  (1003,[528224017470134033313346186412,528224017470117767567612784256,514548082338851625342696044254,514521323839650689138004513310,514576393691033374210843910800,514531818417609135690712809310,519276167863677438238112850736,519276201587277995638197657016,519270396429007323093626806192,528224017470117751350514306156,264309385502174625472475545856,514574289760674381127628221548,514548042874991513900805973996,506678717917881936105054603400,201649903181762344702120980028,514576396560187536073770651982]),
  (1009,[557338834786647157953910085156,557338834786630399988683194160,557338834786630383380190290356,278876435560732996500172083440,219226786295683221455105148880,356080348214944665133682824320,278738514610133814482714514880,219135886957569477161386793056,356179966498184841851868829456,356021268556026924734410257440,356179995760026802101472922320,557338834786647157953910083138,539705730094271153839043510818,539697011146990404665463262756,539705759353953864618355255920,557338834786630399988679119818,539637893574833524228524613540,539637931506850882524420909922,539637931506850882522661054500]),
  (1015,[587871466097066744517585986780,587871466097049482488250481280,334105214249873723108484601408,558980702107398948562925641774,584981097685695549550237093528,584981117057435155886691331168,333966865637296474618708654688,558914595643140435340220797582,584971423613610106919605705696,558906612238491548211857845006,587871466097049465481320902620,284307687870643492885798588216,334105214266426692218225004748,557244733302221192135871420856,558980702123697253290308748428,558980714755085824390667089164,558932211023689828416193982476]),
  (1021,[619881961003892986026083532884,619881961003875207875529996592,548913056322372504614686702278,548913056326663798785085478200,548781124680429413862097636550,568372140823712798955811831622,595661446074647021565026142548,310168525097395279080118554992,310016927722973928875259602656,466745046393274350203174483690,466652543783824091456909036602,310168525097395279080118552950,466745046393274350199868748132,310114841174405857281212911330,510437150413887162253205957850,466584804048059188890606471760,619881961003888775768274492242,546436998192339147652636960322]),
  (1025,[642073959374028040419005747300,642073959374009911383167434800,641457469512480903306176248446,321271751196096705157205676544,642073959374025779675390531044,321115338612886868295716199844,601993300464990167852452115044,602068988895489061432651196944,642073959374025771116675823844,321271751215295934599942432750,321271751215223348244312858378,321115338631996513201946547796,321271450635159794024289967578,321191054455724971862297405344,321105567470071562783790002696,641437927490880622667858605696,642073959374009911383163230250,642073959374009893696298995700,601993300464990167856625061442,321115186034428061204673092750]),
  (1031,[676686918636721599451877721884,676686918636702933720560921472,654396821145485878221251036358,654396767820026858912327626622,450782110116269192465843651272,647213133433565289226718150512,647197911346326298283210885752,636723815572870716876924549008,654431792038516686432393900702,338425561492981923842123002176,654356744171214346727575556440,379918079081617672197179492214,450593281175755186545651600702,450593426279256209920927313128,428466908300457819375025544790,636703468872102721766982423808]),
  (1037,[712948644343958517922046680724,712948644343939302859098737712,706794338064575633848252205558,704044969073110223294908073558,704034374176388459377707727024,356731993789784395577182618224,422543295489768568968179684874,712948644343939284329621965412,710197286890463302798045915826,703991943446056737132544903600,712948644343958517922046678650,360854749252767175910695688848,710220463259298423952510594820,352604926959266515844432792848,706794339988068086679010347640,710220465170517655250072815818,710201261893454968016522836420,706794339987149601475530667984]),
  (1039,[725414017669855327937911794236,725414017669835926918119312640,381805372411455784457888397184,705228265624914968056878217968,381584054137394001819883347080,705138938681263474082453703144,673817544916606617434642221488,705114783345503131411032406000,705180621282808809536566184560,673837007518019124511857527728,705228274342192861441358415208,688488639479021267868819576880,673837007547207902930559634608,673837007550143286169765818508,673808147215330738912725527920,673837007520954507751063711628,673713393426147569658202902448,295243218227924633831893031308,461364176067170704421741501824]),
  (1079,[1018997671640704900410075418076,1018997671640681467252550897280,1002030150977611977257707864254,1002056377973063978058460068254,793758937616655833564469265888,916214527690765439600638448624,794000881649380310782864818544,916136770754744414061818565088,1001974998953754174551630031750,1002056377967429194501855904894,916029068317566242725111056280,1018997671640681445535069382876,509852791055290846375525173120,509616966654810991701541851840,450362056013645647381836234990,569153591625977611342744471934,1002030150972015373024241684440,625938222928891537520452932464,625618472143077533578432081288,625938344867810612788650279688,625881738269361035087573342888,916029190256485327894822901990]),
  (1081,[1036115740896400493715421794884,1036115740896376842637341533872,985362703065743206836833256592,985425583154509445203606806320,1036115740896376820758448714452,518417106243515912609741520752,985425551212304531122875865344,593137743062956849401235497232,985362612971916356265782488912,1028471817369463249441253419312,1028471849321144186609128441024,985230653348980018029830778736,985230621397299091791277436272,1028427515149717344464661368032,985429121582280912822720211312,729210223254956182668866345860,470480806126031595123128169520]),
  (1085,[1071120614756269796555221473620,1071120614756245704772242339120,1046459773758594306257172439504,1046373356127304945387299270678,1046518847135229433611997897878,535930311472267056160533579120,725170196088130799511365981718,535683793598781885270970065120,693835836242737537560813724818,737077612603716533628003102018,1071120614756269796555221471450,1071120614756245682567829350180,1046432429534763189892671309416,1046373356127304945386732016456,535930311472267056160533576950,506304489185545521650455936576,1035676596677228111666875426948,606981574335368626149605693298,654039615531240397950834166432]),
  (1105,[1262410098224214735356891210660,1262410098224188340410796154160,1262410098224188316523962220340,631633242832412396741435794160,631347952529742798366320744896,631624946451906730638870430656,631347952531439912994519636160,631279758096793417725179758576,782394606756231426596329232816,631633242830721588236105516256,782117578255836397822871115376,1262410098224214735356891208450,1262410098224213973485938895858,1262410098224213967779040374436,1262410098224194649041241249776,1262410098224188340410791267850,1262410098224194649041236505498,1244134960780898960602235931876,1244203182318710979852700651498,1244134960794821711947643249536]),
  (1115,[1368985316049106789142652495980,1368985316049079178377549380480,1337088141969107462930824439046,1337051828241134660841430302726,1337160736893138739010586730712,1356721752879251662226835671262,1367775959852489280091850674136,1348142300604922587778940944592,1338349695172046511387866275096,1368985316049079153614526373420,684952838394276842421030420480,678814708576458633151223169436,1367739646121403146738941584856,1337160736885842487353023660476,1356766839363443609312547847256,1356653506866271831884991686998]),
  (1151,[1822011620818330574465846911484,1822011620818298210446152517632,1730277119094096152480413449126,1049279696970973439803759433560,1801406440465554121708845796720,1738071970043898533580384182104,1730381529198628815000676123830,1738286471659664558294537587112,1730381478500513091850425940878,1730160293936936148355797323078,1048951698122796773749667357096,1801406440487855961078845326544,1801514998877030664137625964072,1801514972021627519974875916552,911203468465670945258077990658,840371465116601332324303000622,1049252250511043950936793574796,1049047895207703777934626454360,1801468289093427657555330522930]),
  (1163,[2000203224967874067679777659692,2000203224967839981480792859776,1983001584879758577535770640326,1983014953601559596799245115486,985263423160675071779015631328,1459797585619443252556888859740,1983087337851977198738944117766,1888393810718598653333553833360,1874612890115311283354651831440,1983087332131502295020177749166,1888628892182631069772522421752,1000746238669956203863711163136,1888393976478240005902762179366,1449486534437409791958176663932,1874482724361256889771506703600,1982929200629311021947683155324,1000316364856162725892685135978,1449486570637791240178632127852,1983001652834860572610121183000]),
  (1171,[2127442879281461607325281783884,2127442879281426332842742785792,1080749106519440201723847270352,1080749106548745540829897257228,1080321744291536815685194864936,1980322438491236970399532854640,1603408182933424938054937879510,1980085316384744674876671986280,2125652078502212109666031126760,1978524854074384424166495417222,1064402390912169339215584011392,1063948294329086247393776103898,1047992018256045232861601433180,1124119327543262287613188100062,2125633480689923228087797509880,1004460858752907760357502200568,1603389577511171226154336537606,2127442879281426302719353402892,1124342372539671577047217708636,1980322438450603263128316367680,1978524657581304596376670555708,1978729408218223140058674942332]),
  (1175,[2193720473928095333077127179100,2193720473928059452153307241600,1237550973356503654582074805312,1237100592939678856744601518712,991159917607009725864585748672,2040671366347708372779130006926,2035293802403507968693668312728,2040896754961575653016720770126,2184447030959272407742656714712,2184399413646489621284664747512,990738107577860114876238720472,2175137841235174481530346007198,2160205091116092695446917350846,2035014404277327549407885423072,2035296933666545203343734756672,2034825366279392324742343939672,2160200329414117958273888858956]),
  (1181,[2296580062571287949482818780884,2296580062571251143285016698672,2248115063623870048901102742582,2248087125153618023377143693352,2296580062571251112119729318052,1149018898717009453697213162352,1346952620638754708374936941426,1148532850113564888180320514518,1149018898713325712244610551632,1125675349971469833379905342992,2296580062571287949482818778522,1148998270388962104105290755312,2265482866920439934930925297218,1172336118965447822209948021552,2296580062571261743307217695572,2247835323420448716229508248624,2248087054123507130622469882640,2248115063623870048901102744944,2265584846661221572471405839690,2296580062571286386072895626224,2248115063648884213014053883606]),
  (1183,[2331806841790506725929315337852,2331806841790469607101021026816,2327841351601812654964128669196,2327841351591683050031293587320,2331806841790469575724152960636,1166642217757047287291322000896,1109490852915797765155902620488,2280709857342532145325538451688,2280593372221909845796955870268,2327889612885885139358772344332,2327889640321465156349707228732,2327841324166232655902826241516,1499665439055204815856289794400,2327841324166232655902177946358,1499162366542396544043386278472,1223790252333242428240991996176,1243030618826013257557415068768,1166149547901649814599227014338,1109032719883020677386187489880,2327897942048071029589536105718,1109490825480217766093951897650]),
  (1187,[2403704550317235804465209962124,2403704550317198054002826061312,1488065179845527005046751922960,2237746399697500407828491750694,2369288984093876450020710516680,1487571385816284044286157327816,2237937270901179867815384508566,2369181547963338920030537349976,2207575132742129950862942625200,1451622383442402194346556524976,1451072350576343176425587053280,1795254069528561197172658172960,1795748715661392280011438577816,2207213536446843706020460352960,2207061950328307241335771663840,2207423458326431366023668972568,2369283768108198577220599219398])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem block4_ok : block4 = 2266618732171610652586216224970724452639859132057973690693519779936570718519113765342684568356145973242545818591641686603861115532710540901335141386186086147744131689282975895636614620853679494726911669685104339076427163827729798203637939610798814473020293872355328124941670822232378584099656546607433510305608874210925088801250218283154772669646116164206592 := by
  decide +kernel

def block5 := direct [
  (1195,[2553438233639752472632246605740,2553438233639713433106379162240,1373632204613645045961775034896,1373632204647964144297979257836,1373268261952485541832597379256,2380436290663146255777107382256,1911433233018616575118396993078,2380130846761026646392873972216,2500177638694912053477376242296,2326840844185587327285527281878,1911433232967636479753299905238,2500177605081865612243034988256,2327135694074331980784387189086,2327253461386719752606039755918,2327253584703277153123513037566,2327253584723870589837591945788,925004618063353644630379126638,1911326391557178571396236097516,2500177638713653974504633015304,2380436290623809674500180840816]),
  (1199,[2631368712547181166598321963196,2631368712547141469468668819200,2609424140913277475892643834158,2609429711739176285217737665590,2046623043693464963076698769328,2409814168243577057222693841008,2392284771052731429722943364528,2609424224001922681054609602390,2609327233665946902619533063614,2410055729151747572609971126624,1316506944696583110195565420800,1125596985976028817773680791584,2033397226852762941848047270190,2033911001282368760137111507324,2391898707534546356408907162608,2556913848975139733408994920608,2609526621278135509333160505724,2556913938187974764778451214380]),
  (1207,[2793600440054832663737429319644,2793600440054791624815734142592,2788998255149430831938962615564,2788998255160581295691724538168,2793600440054791590814964685532,1397667738016318817980174262144,1335187302486496014241577169184,1460144340784652001006015652504,1334840163315081168074200665568,2788946545639275791509292522764,2788998287684119764101951048524,1492540645387970493003879381664,2788933104051556825231317243264,2788998287684119764102583235350,1492494547709303537970198559264,2678126554959506926760238294028,1492191595398732086937164454264,1945473106335789256720431907936,2788946513104586886050497017550,1460144373319340933169636272290,2788946513104586886051124591324]),
  (1231,[3334966946383847330735523693884,3334966946383802047303241251072,3329586048361330268707373745430,3329590445442702041429400030326,3329586048362005248964222272598,3329586015333360372051694293742,3321464653747944631953132149472,3321502028027380163259115828400,3321499797351734173165864793512,3329590445443466999976563489590,3329509066408696856786646507286,3321464592112847915870234555416,3321383274694368873475250968864,3321383213078077766225603540536,1668498924347785377736733070690,1757877279731621996571005225392,1668498924347785377736733073152,1667822323445573605488779176576,1667821773810397154008480267618,1757880594062446795629663374920,1757880627103066667673526190782,1757165518697881065463737516076]),
  (1243,[3639106333608969994246040820332,3639106333608922460766271140736,3633288654995871321714346723870,3633288618096158737045668347766,3633298066863639542038415378830,3633206264252910738354166340254,3589299813398021791394655291016,1819918759221884717270103484618,1820650531943631926965295996490,3633215646781136502401593715110,3589391616010308495157578661576,3589391747572016530902643233184,1820650531943631926965295998976,1934787020947234742797130745736,1934787152508942778545683441854,3589391747572016530906131357694,2226739137175505147425711186080,2226830939799594381213600362504,1729908364316256395854224895360]),
  (1267,[4322310928121326315983148832204,4322310928121274014125250636032,4233704740573050398708681935102,4233860754143954211108548775742,4264347773640307677289021187152,4264347927560563180419119349592,4233860754109678003703854607854,4233610561560206445997339922302,4264307409403234652358842448592,4233556738292283511011605421502,4322310928121273972845166942092,4264522754432790920144704111104,4233860695766714153914888094092,4182709860698357715444589296152,4233860754150259300364389595992,4233860754143954211103953607132,4233704559093857055476145285132]),
  (1309,[5796109287516688333278879903956,5796109287516626770844628358960,5756448440668176733712295633974,5738740301367868718813226657110,3589291761627648185211424283684,5707504245163918322491487603524,5707632712259908317017099549764,5707304706861533721365434889764,4102592355657027604424184166372,5796109287516626723814496021156,2899714363383255433308030454640,2926269921269714079145959849024,5756448432948209716503554609224,5756448440693259785113498014448,3217537443307246357099905596650,3377813253515555480554609084068]),
  (1313,[5957416822360137555731622385892,5957416822360075047146875734576,5952887361338436944531156597456,5952818266957140767885191713400,5957416822360074999539416627316,2980409126643993654081699108336,2998552991556973269427771548760,5952942593719846085550711637720,5880546798384565782773235013336,5952873499338644436419913846256,5880236086647350091098306489072,5952818261706470637291559982576,5884827737336017155810423172816,5885083211431053187840488250324,5885083211396079174136995638576,5880546798339585921606302362832,3143717515212871984322214916130,3633621951040276395657108167258,5880360418625678450536360472718]),
  (1345,[7398481266747291227507571293540,7398481266747220723199041365040,7327095524769531883720521195466,7327230361557409134238440369806,7178922228110280088922963645536,7178677070361693037625853693856,7151448220931650942351551334378,3699928607723306804588840703040,3701302512857774020512903679658,7151190805245936969403909456238,7178946643683427128129574229204,7398481266747286078659599473344,7327230361559058742645296298318,7398481266747220723199034126250,7398481266747220670779473878260,7129510630954554030682354391934,3701302512871603131303986605040,5085853867045758807599936014138,7398481266747291227507571290850,7128995799654125455382310008978]),
  (1367,[8561238050935937056915165619804,8561238050935860596083631970432,7896979331044477563474009958854,7898156061865713038870517453352,5314049867052432602144710067152,4282966571265869373589214162304,6066495175522590973812304285254,6442047531974466579076615922502,8179000720820783305966017523720,8179554767768231678964344426920,8561238050935937056915165617070,8561238050935860540150316857692,5878399483150083509287175726632,8179554340971101260340133867992,7898155678476881244872321411612,6067293724138367937641617169042]),
  (1369,[8674590919843601805420312824516,8674590919843524783740058527920,8617517739145522971657924889714,8212781244760458299938196619634,5744520407494796455534346389738,4338087948971325562610419164160,5669914412843054106036834353018,8269798751560620850919794406800,8617628945163532149946995351168,4185374879195754848033971210228,5021632678000063397214212022520,8674590919843524783740051028538,8617628945122797600953230466728,8217964757286805029579915150000,8212781062422394422429862023592,8269798711026250988452135427284,8674590919843524727478779839316,8212781244827058997829464405000]),
  (1373,[8905306648793327565304821500372,8905306648793249412053826786096,8905306648793249355132296301476,4455084549469085351075553116016,4455084549467833985082620782280,4453639207868818351272359339560,4453464519582103578525603444192,4453464519580843788147275767504,4455075043079543949734877322168,4453289824420400889379396645208,4455075170266820403124717412840,8905306648793327565304821497626,8879541980148364874688029780778,8879367352040945040107584002436,8879541980171437391108150161624,8905306648793249412053819242834,8905306648793327112834681704164,8879367352040945040109817618370,8905306648793327106698932047268]),
  (1397,[10407792179208522604790953676084,10407792179208437379548670501552,10400370095092497948274572706232,10400247478758015592349802970792,10407792179208437318542762701572,5206688711876983443988762393584,5281173768945017026708026971392,10400439342097009750638516289192,9656425910095996221510741571072,10400316725762585531458658637832,9663874703778431475846829866052,9663874722848439008440234590532,9654507154700380194031659557432,10400247459696906805316859512984,9663874703652285163393507679140,9661955879620331384571325381592]),
  (1409,[11240319244672872270053242963556,11240319244672783321843910080560,11240319244672783258715293664756,5623149952820372278340752685040,5717079917078743342812853584568,5032907230433674292690309641864,5621157342216575455001333782080,5524815974857021222847412328984,5527425358181592528738043460944,5718851912172142240901044247072,7391885509319739494120792564824,11240319244672872270053242960738,11208448722388640245609532511506,11208448870935052225796140500148,11208624207884593470770669713768,11240319244672783321843902136618,11208380816595971640393617120404,11208380965142383660366033707714,11208380816626535190364898425288]),
  (1417,[11827718156874426455793157513604,11827718156874334954151523827632,11827718156874334889577315625492,5916987920679500558197503381104,4815282462583382146982819568400,7283960293443273443530530627264,5914903007015848236133437365632,4813774321083524843463049061728,7285562327699679375107981901520,7283183142523905461342457833120,7285562601826987794153558380560,11827718156874426455793157510770,11561143479390737956506308467474,11561049586622434769670723920260,11561143753506255590647692004464,11827718156874334954151515793242,11560272095240745793100130925060,11560272435823159289964351814354,11560272435823159289960110022020]),
  (1423,[12286011721492621611483949555772,12286011721492528156558096573696,11854548443842976370207415094806,11855172726525441287231128267510,11854324073378955341922068880406,12242780250878951349479009901376,12242919554505769115127828259960,12242919727037831262826505513920,11854239170553712376163621371446,12286011721492528090883509513276,6146242239399632853467503260416,5947682798709594815866786190512,5447005589864195186360383429996,6845448567983018561512193926732,11855172835245674153050366318716,11854547896532571396836502886156]),
  (1429,[12760022477327790249114651658676,12760022477327694807688705992880,11894965322102984013180103086418,11716559690877665128973455748458,11716034502023006865220125897418,11716559690895932261698347369176,12296564995081734149357520642280,12296059492744112810284543371880,9061388201208108141093325703962,6381127991216753708749342452640,12295497408278350617105535631576,4133396781873541701606878845418,11894646263568181743316081989080,11894965322034150805141442443462,9061388201340042022018430104178,12296564995088650540135203588840,11893091707292678655440975603880]),
  (1439,[13586248468784175577846786304636,13586248468784076750626950679040,13265560701317858175196520829054,13265560239062619059085901418150,11336540265935127495633996848128,13162135520112919989395308662520,13161919512356494164642537342328,13011197254885721883889256584088,13265960582176933560875489385798,6794305030521928787491706584320,13265029527616683197880475685368,13265560238940839371176145744984,13161919040732304216440779489504,8372912097733695402149977001670,13010967275222937698537210800888,11334370887617048392977917227454]),
  (1447,[14281114409600299594622120169884,14281114409600197990164449594752,14261504961832090235145051334540,14261504961862903497079562498648,14281114409600197919947124233372,7144256762632257144660694112384,14261511781323249150712715565400,14261511781291536974062119387724,7509356987640977527168588874560,13995627650616434980502543287344,14261252820824441508755111955340,14261505053668734635965889400220,14261252728987797115116140929420,13995082562455424611520851388176,13994271046883688275920902084688,13995627742427920338311290345288]),
  (1481,[17599955545385458736306152458884,17599955545385344623320833713072,17588049607047783371587928200562,17587921328233550037694896382494,17588097830665915784845647844146,17173124093598487161669246126664,8804432455462520153373653527152,8801464003525206263613804744576,8352919029174868299565894538730,17173124077464689163403540064308,17599955545385344623320824936666,8804432455462520153373653524190,11510494435980441728562435803082,17588049607047783371587725844528,17588226109480295670324163092702,8801461999168732722837464533118,17172186038528412638766052476770,17599955545385458736306152455922,17599955545385344546269518168852,8872907343846975317960282889280,17588049607027759329075739066312,17588226093254273101431069045486,17161242207627983831170959252592]),
  (1487,[18251969475002565495451011524924,18251969475002449052596613728512,18031402512182652787091228561190,18031649937440143713917470531718,16913708268357609044883613800256,13557236197519908034053209015104,16915778393010530227551346899800,13560434168970825756039097492600,18030733848440206251011323694718,18031649937412135836877697737670,16914870556886693402761523535256,18251969475002448974289372599612,17835243867996812202566038606718,17835458303219699613830285069214,16915852953166272947767238193088,9130585816868890394634038087424,18031402512154846472864483249656,18251969475002449052596604880862,9130585816868890394634038084450,18030659970281124286347041410156,10856423953734875014943854810720]),
  (1501,[19857550407816723961334857366484,19857550407816601933929592048432,19156897975937987580089377501792,19157655333774675387910661773976,19857550407816601852632177790372,9933734357154276230124045756272,19157655069816688735230504920712,11123962265471303127064600546024,19156897207512589975477202455960,19752004614569904138223912889632,19752004878588486019340820998896,19155347265893168378233695470944,19155347001874586532213864048352,19751458430616924287726426875792,19157655069654627125779586696272,13399064943247504550972818216324,9113405966139293214353328309832]),
  (1525,[22903860531282625859459445653300,22903860531282493761440096090800,22903860531282493674818434749700,11457560209298920190622621090800,11453808553996107767003339592784,11457540396203342442578487870984,11453808553998236238893393840800,11453424645830854408976521549384,12628824653443918312918105861184,11457560209296805231710284412984,12625092678957939986700257701384,22903860531282625859459445650250,22903860531282625170689510006162,22903860531282625161828541014084,22903860531282507278621093776384,22903860531282493761440086785250,22903860531282507278621084519962,22843794552561412771215392134884,22844178580104095881500404816962,22843794552602522285391820376584]),
  (1559,[27929859206625632882046534852956,27929859206625485390085393912960,27893844870082854032314238837838,27894223907030696071239025741038,27894292966415289149236731370422,27893776097886402266677343626038,27268439637392241655194890074456,27267360468247657829090985488480,27266843599553531023594257149120,27697360001827870382411277379024,27321453576981821581494368793350,27321993244412106983367212437854,27268439637273140794691128553656,27268439637115059947215435049560,27321992850339530517779725887654,27321568414525860379317816547014]),
  (1583,[32045274738602219087776826341052,32045274738602059890360368975616,30872002773623661626242925036670,30873127228211579173730033256846,14876452412503676869295631895420,21429928313142111623886039200822,30873127228298100225081803225934,31782989419840120343065940149960,30974251459354432634061947302760,30870686235000248563374808010366,30971911627935962072016493224736,16030225841874302186434950564096,30974327836136119248260383603446,18678336687553792961839270794006,31781788297930074218355137044496,30873127228298100225071100659404,30873050593370828213914742797928,31782516867814107998565233671986]),
  (1589,[33154802032771957485495284906036,33154802032771795248694460491440,33154802032771795146594512799236,16585222595277006971608399538160,33071866198993697029632682707304,16580010396649133205863288591520,18205192330415493988939881305704,33071249203997310108412418895268,16251405508124909055125787568232,18212425860164719604591490992224,16244172114616964139172743975664,18212005254613142391038085055648,33154802032771957485495284902858,23088823456332500151853997073904,33071459523267945969235971594474,33070842462315204430034455482500,33071866265011174944226715797434,33071249526028370109712744706786,31736704170304418400571628750970,33071249204058264123328676556424]),
  (1631,[41926355324961814696813549077884,41926355324961629859716504950272,41669264324529850429390468317270,41669406719876962279570832238318,41670335896772629506815172338598,39125681343115675295074939448680,41669264937548756993621346179502,39127935313313506595507782850248,41669406106857909975940727507190,41668335191113736641449183294278,39330997881704588290529108010800,39333503469994903969048422765592,24236886684984729108146701453000,24230614740938651859327518957680,39125681343495766471321539020560,39121744153259720163798029477936,41669264324529850429395020178992,39330999750119819917934076733230]),
  (1639,[43813356097809246762060216519836,43813356097809057348026503162240,43331548267663600776694899103814,43332967301918275827188338006360,28404725914272202195767915461080,41624498389082564276059761997718,40901235809807275079056421552760,42824554659210031362330890309240,40683307654764348686659244883936,43813356097809057232459662811036,21916698893256548712581796191360,43333456222745304236792874383404,25844779025715034016815489498128,15421570110248898113867107367436,41622444921145987597700667954198,40903143765243702865923425807248,41624498389341734484377074782040]),
  (1667,[51026693565860506082300151982604,51026693565860299929750675013632,50965235037923387884638429300390,50965730596053840799068072413526,50965014855897928120741462781430,50965015004471328905396569473150,46593209965171547924460749261704,25517170153090487406153481157882,25524821478473310443993386971770,46588457702758903461874395343424,50476706999918632682339558284566,50476706999953023761637991617510,46584620505199417733018453207560,46593209964807034559013810719128,46589170933724296300980950863288,51026693565860299806083867564492,50477092318462966616677876839230,50477092318497745762383204958766,50476706999918632682335150031308,49252879129038830883442032547708,49252880620473765994231607090606]),
  (1679,[54428376885556981690481291887676,54428376885556768011699304346880,50475089080696762977012874385262,50473062707990546966588487982638,50478156674303285220932752504976,54428376885556767884433788604476,50478156674349342695586569697100,27226340648585536362675584459520,28101116780235342841892846108200,40929659577285738789748853749262,27218242394272440443545932224640,35167000269220771879022640587660,53226757119571916075401216363938,34450381344442324650582869898062,19284966972553938878308320274300,40927637326573764852550171962760,34450385265675516105137926220262,27218237571011979993326081326562]),
  (1687,[56806711605497489704597045900124,56806711605497270887378977373312,56739764338811837610689040394510,56739804230069267018756163082478,56739764338815101697553129207150,56739764084686052854147855769974,56638799681146333538598873999648,56639198587700696282950409401976,56639178393857863115232590401984,56739804230072966664730099162510,56738946313904917574465951818510,56638799202202746848953893511864,56637941764871666877392494636864,56637941286034697739314292475864,28415978893691836019027709959250,29728989520799272142451983071864,28415978893691836019027709962624,28407566824739971082199102373312,28407561838332767842758184404562,29729019566338565895571308100864,29729019820535969274115823722510,29720198611996025466787442402140]),
  (1697,[59909271964137029610752917638884,59909271964136804231976829960752,59909271964136804099166696992372,29967870076459008796437415206384,29967870076444576040836335443552,29960755872858974849949313200784,29959050812279791364402324434752,29959050812265315047081410357312,29967703222063616434455423694912,29957345653702284470963414451440,29967704226546431365347611717792,59909271964137029610752917635490,59346211510788711196305896915490,59344506903599713336823219727652,59346211510936425682093986190912,59909271964136804231976818438122,59909271964137025372411763304292,59344506903599713336830780796722,59909271964137025346741924733412]),
  (1709,[63830521198264742516647379502356,63830521198264509057215959245360,59761318738625633127350569873622,59764376155949187418605700987600,63830521198264508920610077795556,31929261932743825224989115696240,36405595559550562164712706084778,31919925891243489924117375498422,60096433232799865947948437819138,30807843324847139608965220469600,63830521198264742516647379498938,63494750968412888196175633496418,36400903949017268406024065545720,60100473199374110558686660289156,59764375389230864509782464415200,63495734476201612756776274219960,60100473391109688783443798314818,59761316182897889652241178194120,63495734284606032182469364350422,63494096382588526351661953943320]),
  (1753,[80234281950166063640044110217412,80234281950165798545295001518256,80234281950165798394071515683156,40134298903376510513422442431856,37113825499062113406048088120696,44611883179141816058929577258856,40122864633901825814131953160192,37106827303918146314730052566136,44618201251258256227186887987880,44618985647969210659456948659640,44603427366283884354502771276712,80234281950166063640044110213906,79869455136796766556388289679610,79869038175980294364016238653780,79869455627917614925307005020480,80234281950165798545294989222714,79867314966500571079977622561300,77123666245994321209455522059530,79867315695791249000676748375540]),
  (1793,[98292832112329172233541997509732,98292832112328875487657314316336,96922667114765963171424865036424,96925724236901417365708336266736,98292832112328875322154856004596,49166966990681062256098963259376,98074864961428902775511456322004,49714712627060752661067193885480,96706473846283120573179655928320,98073428239271802764636181496216,96701981791225980240531494342408,98072297766210398108625267936968,96922363285486164375342728046424,96925724151676021802996174749456,96925724151438751999349503440008,96706473130239972574824381488456,98073428954966068306886891346290,53771170649349841637704459042336,60677246987437164810381716334580,96704548986356816763508303946298]),
  (1823,[114120147526107737736951681998972,114120147526107415325378352554496,113493871669404350171702960736076,113496514165892040147383627544424,114120147526107415148520646807676,57083541326244984646469470895616,55768946579421691623215424176872,58397792823106312427415335214928,110995561755939186900019442354956,75659651357374315246980415840336,110991647041894047759497447943980,113494591242116095593422111100860,113494591242350740372796432985904,113493870417629527643468510610006,48758685866807681296393574224376,57067893425662777314495218667458,75280978179323176192157111228800,110492118299286974843113455098300,55755760821091055076146569372720,55768945327646869094980974050802]),
  (1837,[122252288904274415820974984181524,122252288904274080839848628836912,121652985530934083857307267076034,117400886755601961994450959335410,61134466592615830341373263586912,117999754453025041180226788713760,77518854509559105572334519832274,117397085452475336428245141321878,119794946666871242834081195757178,121653855878154740066597733139728,117999754216533673324938191363860,59531400670624679193616867187284,69512537290123185939211816137184,117456890410008064203229423956000,117999754217015954285239218959268,61151092768435441233951870115350,117400885514360142128356951586560,60739892387271316411328611459720,122252288904274080839848615334962,121655701988831929385628224070934]),
  (1843,[125892349595537675949696765245132,125892349595537335463054290375936,124661353054894536886534960037718,95940244767761290024702268572576,55514725282111789691981417156512,115451532552735283028692572361680,123087472650182161461404238208672,123095069263246629172804178651296,115916067953778062867278616829742,125892349595537335278308404576396,62971782337267335160669286235776,124665911269826721249889422082492,124664577881835588200563781749000,95957421402934370916467507883260,123087472650261070030729237570216,115929404098061117836171541527936]),
  (1871,[144185114260758111065992500141884,144185114260757743921471073755392,142800696063577479903510463692350,142800943027768726464570401169918,143186206094182877115305168128984,72121446797768285781512760014592,72102193880999820901141886729856,143185960010257041429081689133304,82523311249974636324529069685920,82502741190851187981777429666392,82523312096947857013107727443800,82505911411616225305905344377336,82523209420701583289949980565918,144185114260758111065992500138142,142795631945089628343286370469952,66188111762221413890003779605052,142800696063956250634386752746552,143186206941156097803876934361406,143186206094502789893423744828678]),
  (1877,[148399227219573947020097877776564,148399227219573573951783478353072,147372695118156082158493865078656,147368485173953756058570614786680,148399227219573573753025704850052,74229252620429743285516378094064,69960204545230108155446552689336,78497753335474881894675649246456,106939166957039063570071459768250,139785701357155336117021597117960,147370423107003761092945692843056,85752140403062784760142733039440,147374632445718906045564868124416,139791593086244942514376776532576,140175480080230709283472430453456,84639989302834284307669919021984,147372696755245854139611277657338,90338763161044080441734213247808])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem block5_ok : block5 = 10965671814330267009210982891751619142208184822613601074743997830607926928784892332561239075105845924413542220071043121792210507381150573910600375520917533156405357268246219302774675838650783149208311420777018942785480355596705839545915878914047001079768172104334267390613104166643337905993782441923998112538633109138096337084017967201916475275380089707887646411835277090333260542664262543330696588056856783457746669064730462290693115686964025035392040898342479137064700605293394855500405298067285319162348775256285741086796589263513161518595991886980949549416185856 := by
  decide +kernel

def block6 := direct [
  (1897,[163248349469855750064604113614084,163248349469855356695725136133552,163248349469855356488361453319572,81656435839005160927426767081584,68232734734476648340208408412880,97814880619475872698292204620096,81634935993515742370369350247552,68216221674445887414841306233760,97832117166078506571151910394640,97807806586966997785121640177248,97832119030118693362969369128400,163248349469855750064604113610290,160499179980586802809734836430994,160498456493964422742350627671300,160499181844576296476450129696496,163248349469855356695725121735322,160491380215639925915881209184900,160491382462047330526564493569234,160491382462047330526555509563140]),
  (1921,[182800320099547718552124758838884,182800320099547299666092784031792,181564602313018417884478834851466,181559701424166059601157292203310,182037415222967290688633868347092,182040881399517092709156630088372,168245425723416886986912750796910,168255524525774230617285079927278,182037413908703720777081937757684,168255524524688288213475946212802,168245425724502843782433550486018,182800320099547299448036531899892,182041673462361698306797425529216,176338772828510570351891750810664,181562225506037211542396934334410,181567128945704740673323265935342]),
  (1993,[254543290360097595127808692851332,254543290360097091646560675234736,247778319832814381190378507096400,247784788220973183458968116429152,254543290360097091393935848491796,127319525665215439162270623844976,247784786582427641915448841000944,140343499973005346244709624981600,247778314949194237411243130939392,253524038609732752593787102819120,253524040248576607782629460235840,247765314129428922706789444921456,247765312490585067613774655916400,253519298206091598858838112061280,247784786581650301906417425354400,166139430313571433042734620113796,117867835116477590334938004216448]),
  (2081,[375496189003354923779864682054884,375496189003354298904520829581872,375496189003354298604244337550452,187815740640620875304592288736752,222413886946908902947380517581832,167246285187618466856384233808680,187770657659990239848303139027776,167191583349034768171709776854208,237969853112836409430054553947992,153174504033718016730334237585552,237919744062284660317061653714600,375496189003354923779864682050722,371884958868662627725395583301850,371890679563918308082716320604212,371896138915024210726236060566056,371890679563213544126475365249972,368284383303553506862408458099188,368268091905358353095716891163764]),
  (2111,[427108593545474198811021910649084,427108593545473527583575322739712,410522910522062769422617768418286,410539194242219052239335374744462,410522910521041403815208387063022,409932480363321583682668942269304,410539194241198983299631942316686,409932290787942051500621967027992,426098381655333763829002062433304,426101829972543121603181708849032,410521185999447309586355546239662,410539385451388181635439127012686,409909108436915323133173678236992,409932480364669410694838488853392,200881233908611360092319534451152,229985496932853723253203351646672,200815308788622663712332778582924,230012484804349164562772381322124,410522901379003690570714979162432,410539194242364231684842976195608]),
  (2183,[577562516326910622576024036845852,577562516326909828819984380498816,545295056461179892546607948185590,545281608225302512660175442929814,545317949564897682544018396964912,577562516326909828456376464196636,545317949565030686214163544641756,288880446477738614732755271008896,572810380698089729144149367345944,288814341126272473596856840041792,319830836316232039487958464478498,371606497099707478316202525012930,371678752475583941912964075238914,357361182161899687337005979767166,572810383943053823298308402909152,567791464102682303676639472290280,567775718105453929450484772219592,536059689396742750239907185484130,288814310844389071791480798612338]),
  (2195,[606766336882202647280351561457740,606766336882201831469728587114240,307079935755084832715740993347472,559775571755762006743765358019846,307013762207862997010479050609112,606487104435012439744368586894448,560089104723031429969969266277864,560068211125621004012126592701384,299821706028844686629485846032368,299893543503075652738412652284848,559815219244824645864177953764926,606489118275537419678629087986808,606492769652020279106877288674368,606489118275726518842112587422688,368991883355962730774331102048088,368923507170459655779005397013208,307631164140667721413047241759648]),
  (2207,[637275444351005496127221345195644,637275444351004657774485904046592,304020448803552442513707581469824,333469801978947319671713739789184,634387012067073900921205581710524,587318578985869383150657461015680,587289157873703644406457846841688,633518762045256705005247173854144,585922074412505279891967667692414,318745975528765883648403133638144,318673828423709045383441459598592,634378639603479960632004734477500,633532622658099777176667083758528,634397865750817240507311596147366,613627348769758211270205899210560,355880738345094626563259819864984,611299158893490021227040619702444,437342160153413522930059398870930]),
  (2333,[1050252386941034440197033463972052,1050252386941033333642362116429616,1039000240421848113952138235756408,1039022428698612900344139973975576,1050252386941033333168056620432036,525294965954242310320322668170096,1048461148804865058473347162647460,529793802123408243514261482163024,1037221933509480771449183680080304,1048450923507206984427716707124776,1037189529854745542213754706964984,1048442630730682205072207450914904,1038998321375338441663293365048008,1039022428285204162427740478279416,1039022428284186683656490893639064,1037221929540118563699080979139736,1048450927475082419083923526106402,568506507157205734738407906168856,633322372547251490571309565058404,1037208047928548429002851547717482]),
  (2351,[1125456293820259161494892995191484,1125456293820258011594585396543232,1074747442058512076007304841277990,1074758024742607759473929905704086,1096276281956600886196484642598280,1074688614249605438902052630479110,1069406616386089938638393643922312,1096291138416967298100383094466000,719329214947494573921264655581832,1096239438243988598197709136245992,719424204712922445500391683127064,1125456293820258011105474226998972,1096276267805723825024573616704744,1074758012235702916797293919093390,562907620082437977722979819247872,562788005225167463335372217798016,406378626339186258233937610857174,750931915349992779767479454323542,1125456293820259161494892995186782]),
  (2473,[1774325509000010685877304027719172,1774325509000009205051548089893296,1774325509000009204452750752061076,887431745672451339734457996872816,969206208642658589578626355467112,887407219256030825813071197472248,1334914025469167391423017407612426,1768574362521802986925514558139418,887252394066619125586109147924158,887431745671449896544470225883240,1774325509000010685877304027714226,828603259749252173069462407862968,1768569727675674162223889033963050,1768574362521802986925522577389396,1768569722868296287568520987644416,1652993326971425750178401393477888,1768598152235925632491841275541140,887342890556324730402806163498346,1165622631792652168110725567666910]),
  (2581,[2606616049898255542292998454184884,2606616049898253708660152520605872,2524820042520021432805775802107120,2524908074707438812284454044496064,2606616049898253707949717450968452,1303686661201716714594965221344752,1303670801429206336840081406847536,2589489672070334722960359065950824,2589408306964215355017787482083424,2525870584166666626519366249879152,2524908074710738911083616588852120,2589452502924536678714969743550272,2589452518683805964754732684488608,2525867424428686182473570613986176,2525867455038036141483435077323744,2525792348788175229249419695464544,2606616049898255427304090860013602]),
  (2669,[3524508919056519923776787091127316,3524508919056517755539015145948720,3524508919056517754726636784006116,1762749552097162871687661210349680,3519252497602942383171145042647688,1762419572818839040769220764350560,1897000658358183028511020608813064,3519223310517507089625679578486148,1741621970980999900471798570697480,1897430555070950365234315987274848,1741192078437198824583008798414128,1897414708790219745649178306214304,3524508919056519923776787091121978,1897097608575436163801241216966184,3519231234027980376606110711400474,3519202045462003449483811494515300,3519252499084509197056551423773610,3519223319967243363356021662134578,3434746168710610219713696677597034,3519223310518529480227055163550888]),
  (2699,[3897442579257773979522698124817196,3897442579257771686672152195843200,3779066205486465422370296914548702,3779046950338448774382337664896158,3872892306552273256678161939499880,3757260626636712776104364238048640,3779164604480693896757052486231278,2074859932367562750404825323456000,2230796895443417351533852294968796,3779164604476586076142544982378878,3872844161450872653614933629336960,1949262684657158591522974669996800,3872892285450470484576713158180998,2605852189205337698208186065951958,3779164604480969863859299389428200,3779066160414227436034170022370860,3757436568310486467474669260839880,3872900308594640849832320503897758]),
  (2759,[4750115824836861265926193561328156,4750115824836858706665192354572160,4540126391464660721728461002652558,4540053400582359536516269472656398,4540262990667753903637877184180656,4650388128532629792655891714977270,4686424123897301723692652738091440,4562400148036586556591733809449200,4493506739470261448322881664726248,4750115824836858705737587756803356,2375703406049762699646697714765440,2401514746628353090325452696404856,2920991691549262537786884428028656,1829968673984152032511276852174300,4540262990668059950767565387381740,3330755493730902356109249750661022]),
  (2771,[4939292330709773029275713547927884,4939292330709770413878341614670592,2493484479936059962454465639641720,4636279237323659516391270942573822,2493055774679447652070384178388952,4937493597347817227024090057582192,2469868876712609039181206948043098,2785227954015392982360198932107000,2470314460128932980529905451807450,2229693629908011863428065719790040,3102540592087642149199027730683192,4937514180052374651320058350061210,2493252551562118909407181761917848,4937526396625117620511814129523366,2561158855527602691437654916372688,4907253742769941278750814198484742,3103024271921595069162885611074240,2229310897543556564676872694135976,4836031134126225145820679340303542,4636508780295702594176978197411110,4939292330709770412934495545716492]),
  (2807,[5547651497441448999965963022721244,5547651497441446210223565585508992,5527886447514646728830384317428150,5527892803509018526712705684508750,2756777537196957002307288608890264,4191420790275736261898720896375084,5527948401366315352038518063881766,5158309844712376654221928771746704,5142484247076174673790370583641040,5527948400237563938867359252935454,5158592861180421008168819358868720,2774566730946787720669224109263744,5158309933843248702842518523573910,4179566485583976185522631471292444,5142280767569354028382680465732944,5527830849657347933690043049159708,2774072684164217305686615356772242,4179566497242444681416703454305004,5527886468449746070239551829651944]),
  (2815,[5691558204919731323977875687312380,5691558204919728494258450850426880,5687533142114234762338072360912174,5687534577972409567549402060330094,5687533142114277019072131182981422,5687533135101915532705325855501014,5681469516284569203860691850803168,5681488182311522991253095973360424,5681487457497636155545869681918352,5687534577972457467638647813916782,5687495084860216672073110139897134,5681469502893341851467912732425176,5681430023170542319453557319240672,5681430009781101055786675529014264,2846537145860309520380537030261250,2949641451151979848197220164072232,2846537145860309520380537030266880,2846031903264132046405456477050880,2846031723781859869682907602958850,2949642531552337366004501613567184,2949642538565854218455861631491614,2949118263835309058916347871232444]),
  (3023,[10809953008560920716852321535328572,10809953008560916675504817186416896,10716981939467179707102660598457068,10716981939461355732570167795553896,10809953008560916674167950625090876,5406317208998302234526412018921216,5374121401954549102744837484857480,10717152206445864675470754579344524,5052283610123241541627743393501808,5051154113356228516946306740222720,10716992582910466123649861723306108,10516811749650419575197821741501132,10517037683952273101851505795908220,10716981884903455359109175078755734,7161877403674324338249965027675720,5405423307343383349928017156489058,6403023196296252790923823519935376,10516811749658500274211730290656536,5373408113365486947305089792767176,5374121347390824754751351965156146]),
  (3209,[18500035041464457312119163587796356,18500035041464451864941292075069360,18079370347718149144664746488035054,18079621763193648296769100340002600,18500035041464451863243823080449556,9252179020376753531965565507952240,10219592615574290635505591355328938,9250737870996643437523583887431422,18131122407135442138902879806761106,9113771138504006015083248590967464,18500035041464457312119163587789938,18448175192272774485905609340817458,18131503115270752676234255811973844,18079621716185458548154647465400472,9390521305257125289381248746019320,18448304538660415515142170339793120,9390471951555772657013622695964520,18131503121987253398062840703563530,18079370222362976477217266318928928,18448304531948094710389395023937374,18448132132769917024883728100878720]),
  (3439,[34490240063545166122526654557256636,34490240063545158422889214019511040,34229467576360311510838669390971388,34229068188751388634550262812233424,34490240063545158420650296426235836,17248880324494759149552460021986560,17018188846711567281814909632495088,34229534762472543030574585066277964,14270401971477167606166393481144504,17016153281763196951407117204489704,34229534636577613442460282696361708,34229467702243663113128430457503244,34229934150069876561815086122955408,34229467702243663113128484013153198,16316164380484130680699698485408680,17246373219796446823326550903669282,17476594604425531613488384613064648,33988954776557970386912439195471244,14267899968445389435777460032655888,14270401981225709986717286178969874]),
  (3443,[34852923713701371983827680823977932,34852923713701364239311526016123136,32889655185032614542390404947995222,32888817433129528030550177784998742,32890325289272866435832500370341448,33052296453330340951622227801563414,34600290082550773918834452683687048,34600046034826106630528980943193352,32979228384473498473829085692789192,34852923713701364237062174776473996,17430257277283578197215778161320576,16772283918420293010281348845421884,34599452330640866714907193910037736,32890325289255203227406683244915260,33052261157397106426990476722742268,33050862167879762041601474288079062]),
  (3671,[62062916569661953696425733233633884,62062916569661943025076098821105792,60541656365916398193903929555749382,60542747464235576281175031987505422,60220873158159865645243903938688240,31037797128822910677886900449451392,31033572000205054569656081394027456,60220873511218238972611764188550568,32508335421974528218461747390505830,60542747409705147018135034580009174,26523879351943472783727843702431536,62062916569661943025076098767193486,60542747409705147018134926573631020,29564118195017606701781466305748652,26523879704971800469315473234438174,39501615886915583296700533199029232,35551213024195354805567231770034480,40551767331058078328669008134913374,60542747464268354703076468948765852,60541255781623236734245750466765128]),
  (3983,[129308209387288028454488924113160252,129308209387288012409661140468188416,128983860724757895365829592997132526,128984341476877866113406078288834246,128983860724749278165489339002027182,128886968704033481762569668461264368,128984341476869280906041535619951110,128886952534209682189296973175240048,129146126754520607652311178840404528,129146420094797195914838605839656416,128983811830611872826465978678376686,128984357769460011535116095374567910,128885689414514139027438451964084840,128886968704053751093400615599571056,62426290066884034251383037647885104,68651889751832683719474330934103344,62417455228136629992550698042109180,68659172331616395586869945998631676,129145662240786787488877845713587566,129146126754517123595868994109617974]),
  (4903,[839080126622242655930677197615347612,839080126622242610582241764476061056,838739075833371920165699095723998604,838739075833397276471513148874090840,839080126622242610572992644364966556,419604231701441475137756289772413056,407796410514244188603828852488057272,838739110735949392213768959553270860,431411983090600168836852608843241280,407754911088021736074985435366137496,838739076086031280243706124081099676,838736668053750628057980309954949516,838736632905630872925934623319244736,838739076086031280243706150628795790,431754237772840133192130304506687832,419561449867051125232081191457768498,838739076086056636540018330626927772,431712703696699527201411391952712960,431368006086692796550336003540482424,431411983343259528914859663748038466]),
  (4907,[845260570991572959379858866640060844,845260570991572913846150313918667392,844915075928015370017656823967740190,844917076558921555662106400639536686,844914654785472907829866897944400590,844914654989302583634264529868733030,820299225457341130196084328532589104,821658424785215281833432394051411768,820283292231011802573573469923333344,840951528451806720583995317071472200,822872828011379645229242859851450414,822881531623923244749211201684683006,820299225457200537803019602915216128,820285711086560126761113250404993568,822871283707517811182231263896724446,822881952651926205466900914063866190]),
  (5231,[1502744937429112085346117792423933884,1502744937429112022660470943660643072,1476894639823162237947563731653846278,1476909628893789807089844844173827790,1471441579860660151361901172073507152,751480185502856982064635488640337152,751408383462149067414611168568264576,1471441583445288782200291148891172520,786811073964794452627315735439295702,1476909628248432526152437513477781878,664436480746669097372731647421476448,1502744937429112022660470943551179166,1476909628248432526152437246900110636,716093393042241250515083996028947500,664436484331082123502646219271942670,926331358473241673773419660237702752,838517905039716169833221018004361952,947617366062876981971401169448120462,1476887885860269471873351551114120680,1476909628248280579825648495865739592,1476887885860269471873351817762828902])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem block6_ok : block6 = 487424458951519674940977170282753181096123814194533561727055710028947184958073325674818587480135199051821933467577641881719195622093991158711661844992618351929425137563515889840983169734986266367936330335594742383807417066375506398974530311112997358590480743729854060986066055658283335067175049667634138489104906643811225969170494226819889624219082549810580682818003281015176619646265508477973835042652604533592671338982044991053283292083490448605903805498937721663713772377539029986667166028056160867299084037317309291456377454889817152502959482884563405240445059589699091576038562281402355348490363512856608514338992030808387672782693510807931784972002251400544513849520963466057745061138209157448529070404056851425531768902933844440425071578142724642748568467575247967047286966518095434162837667887013771941261399098547846472928549920490462944021041535658001606790981230114166899535275095317211192908346724047740203904383965238968718893473463776600341263436818385465650561775654319187385462303221409441805608076041199696002414466375184402470047534596807274195149617514418753987415193765296400616666662992590064342434425588890013356441403038992877029097331130649346788325089168541174710911611977033540190813035767285303523810488763687207473603266095656590438860917137882417324545761379209152191768039895548815808280922944458358659898709235528662213425561426980981289181876434426603017205489196854081876267806834673422581728241195802470306033337702890167524911769236588431633439974150326353429300125797942841093077176451385851417125373923695935185502614556592026922298376192 := by
  decide +kernel

def explicitSet := block0 ||| block1 ||| block2 ||| block3 ||| block4 ||| block5 ||| block6

def few : ℕ := 487424458951519674940977170282753181096123814194533561727055710028947184958073325674818587480135199051821933467577641881719195622093991158711661844992618351929425137563515889840983169734986266367936330335594742383807417066375506398974530311112997358590480743729854060986066055658283335067175049667634138489104906643811225969170494226819889624219082549810580682818003281015176619646265508477973835042652604533592671338982044991053283292083490448605903805498937721663713772377539029986667166028056160867299084037317309291456377454889817152502959482884563405240445059589699091576038562281402355348490363512856608514338992030808387672782693510807931784972002251400544513849520963466057745061138209157448529070404056851425531768902933844440425071578142724642748568467575247967047286966518095434162837667887013771941261399098547846472928549920490462944021041535658001606790981230114166899535275095317211192908346724047740203904383965238968718893473463776600341263436818385465650561775654319187385462303221409441805619041713014026269423677358076154089189742781629887796224361512249361914343978657628961855741768838514477884654496632011805566948784189566787629472852048182503193682357414760477485587450627816689399124456544306512928023015971045633235744115734156231377761147215907378234938802116571009211527165022041170066792798599415046652378781968034459366962032006289897564761709213709122613344022851384070282801370887366354049121981455446150139626302168696248649927874028358619319377502377177363133158336831591514908964810484772676224430336765233403936772244169757232560366297088

theorem explicit_eq : explicitSet = few := by
  rw [explicitSet, block0_ok, block1_ok, block2_ok, block3_ok, block4_ok, block5_ok, block6_ok]
  rfl

end SquareTransfer

/- From the finite congruence and wall tests to a similarity at each seed. -/

namespace SquareTransfer

def Transfer (d : ℕ) :=
  ∀ s t u : ℤ, t ≤ s → u ≤ t → 0 ≤ u → norm3 (s,t,u) % 12 = 2 →
    ∃ m : Mat, norm3 (mulV m (s,t,u)) = (d:ℤ)^2 * norm3 (s,t,u) ∧
      passes m (s,t,u) ∧ ∀ i, 0 ≤ dot (wall m i) (s,t,u)

def atLeaf (P : Mat → Prop) (X Y Z : Ray) :=
  ∃ m, P m ∧ ∀ i, 0 ≤ X m i ∧ 0 ≤ Y m i ∧ 0 ≤ Z m i
def atStep (C : Ray → Ray → Ray → Prop) (X Y Z : Ray) :=
  C X Y Z ∨ (C (X+X) (X+Y) (Z+X) ∧ C (Y+Y) (X+Y) (Y+Z) ∧
    C (Z+Z) (Z+X) (Y+Z) ∧ C (Y+Z) (Z+X) (X+Y))

def detects {α : Type} (f : α → Ray → Ray → Ray → Bool) (C : Ray → Ray → Ray → Prop) :=
  ∀ p X Y Z, f p X Y Z = true → C X Y Z

theorem divide_sound {α : Type} {f : α → Ray → Ray → Ray → Bool}
    {C : Ray → Ray → Ray → Prop} (h : detects f C) : detects (divide f) (atStep C) := by
  intro p X Y Z t
  simp only [divide, Bool.and_eq_true] at t
  exact .inr ⟨h _ _ _ _ t.1.1.1,h _ _ _ _ t.1.1.2,h _ _ _ _ t.1.2,h _ _ _ _ t.2⟩

def suitable (d : ℕ) (v : Vec) (m : Mat) := gram d m = true ∧ passes m v

theorem leaf_sound (d : ℕ) (v : Vec) (hv : norm3 v % 12 = 2) :
    detects (leafTest d) (atLeaf (suitable d v)) := by
  intro p X Y Z t
  have h := full_bit _ v hv t
  obtain ⟨w,_,hw⟩ := (gather_bit _ _ _).mp h
  dsimp only at hw
  split at hw
  next g =>
    simp only [Bool.and_eq_true, lineOK, decide_eq_true_eq] at g
    refine ⟨unpack d w, ⟨g.1.1.1, hits_bit _ _ hw⟩, ?_⟩
    intro i
    cases i
    · exact ⟨g.1.1.2.1,g.1.2.1,g.2.1⟩
    · exact ⟨g.1.1.2.2,g.1.2.2,g.2.2⟩
  · simp at hw

theorem by_fan (d k : ℕ) (h : ∀ v : Vec, norm3 v % 12 = 2 →
    (atStep^[k] (atLeaf (suitable d v))) rx ry rz) : Transfer d := by
  intro s t u hst htu hu hv
  obtain ⟨m,⟨hm,hpass⟩,hw⟩ := interpolate (suitable d (s,t,u)) k rx ry rz
    (h _ hv) (s-t) (t-u) u (by omega) (by omega) hu
  refine ⟨m,norm_mul _ _ hm _,hpass,fun i => ?_⟩
  have hi := hw i
  simp only [rx,ry,rz,ray,dot] at hi ⊢
  linarith only [hi]

theorem by_direct (ps : List (ℕ × List ℕ)) (d : ℕ) (h : (direct ps).testBit d = true) :
    Transfer d := by
  obtain ⟨⟨j,ws⟩,_,hj⟩ := (gather_bit _ _ _).mp h
  dsimp only at hj
  split at hj
  next g =>
    obtain rfl := (single_bit j d).mp hj
    exact by_fan _ 0 fun v hv => leaf_sound j v hv ws _ _ _ g
  · simp at hj

theorem few_transfer (d : ℕ) (h : few.testBit d = true) : Transfer d := by
  rw [← explicit_eq] at h
  simp only [explicitSet, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with (((((h|h)|h)|h)|h)|h)|h <;> exact by_direct _ d h

theorem seven_transfer : Transfer 7 :=
  by_fan 7 2 fun v hv => divide_sound (divide_sound (leaf_sound 7 v hv)) seven rx ry rz cut7

theorem nineteen_transfer : Transfer 19 :=
  by_fan 19 1 fun v hv => divide_sound (leaf_sound 19 v hv) nineteen rx ry rz cut19

end SquareTransfer

namespace SquareTransfer

/- For q=(a,b,c,e) a table entry describes a lower bound on a and
a set of remainders b²+c²+e². The top coordinate will be swept by shifts. -/

def allowed : ℕ := 85269754353208261695696201084545979298427260988142442484795438064578909416445577502935099312671559503562950414678830360475997127141846126056603209557361134170898760086509000884868801684101046108802455206814292206185788864600774735146397666025286549661245701145146515810031239866680542989462285630780259204671678209855311748416743809911890886598954127016573369830816546396260593750882918400

def code4 (a b c e : ℕ) := ((a%6*6+b%6)*6+c%6)*6+e%6

abbrev GroupRow := ℕ × ℕ × List ℕ

def remainder (r l w : ℕ) :=
  let b := w/16384
  let c := w/128%128
  let e := w%128
  if decide (3*b ≤ l) && decide (c ≤ b) && decide (e ≤ c) &&
      allowed.testBit (code4 r b c e) then 1 <<< (b*b+c*c+e*e) else 0

def piece (a : ℕ) (p : GroupRow) :=
  if a%6 == p.1 && decide (p.2.1 ≤ a) then gather (remainder p.1 p.2.1) p.2.2 else 0

def sweep (r : ℕ) (ps : List GroupRow) :=
  let high := gather (piece (360+r)) ps
  tab (fun i =>
    let a := 6*i+r
    (if 60 ≤ i then high else gather (piece a) ps) <<< (a*a)) 227

def required := pack 3600 512 fun _ => pack 6 600 fun _ => 34
def exempt : ℕ := (1 <<< 1) ||| (1 <<< 5) ||| (1 <<< 7) ||| (1 <<< 11) ||| (1 <<< 19)

end SquareTransfer

namespace SquareTransfer

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
def grp0 : List GroupRow := [
  (0,15,[82305,82432]),
  (0,24,[114944]),
  (0,33,[180736,181377,181504]),
  (0,36,[196865,197633]),
  (0,39,[214016,214149]),
  (0,48,[180609,181383,181510,213248]),
  (0,51,[278913,279040,279681,279814,280582]),
  (0,54,[295169,295943]),
  (0,57,[313094]),
  (0,72,[197893,279687,279808,280449,296197,296705,296711,311552,377217,378112,378118,379527,394241]),
  (0,96,[280455,280576,280588,312326,312453,313088,313221,395269]),
  (0,120,[280461,296971,377991,379533,395275,410630,477063]),
  (0,144,[313227,378880,378886,378892,395009,410757,411404,412299,491777,494341,510603,575367]),
  (0,168,[296965,378753,379654,379666,395777,395783,395789,412166,477069,509829,575488]),
  (0,192,[378759,379648,396037,412172,477184,477825,478599]),
  (0,216,[379539,395021,411525,475521,477196,477843,509835,606464]),
  (0,240,[378765,379660,396043,412305,477190,493325,493579,509702,510609,511365,575494,591623,607232,608006]),
  (0,264,[379521,477952,478605,494849,510597,610316,672897,673030]),
  (0,288,[396049,477837,477964,477970,478726,494081,510470,511371,607365]),
  (0,312,[477057,477958,478720,494347,494353,494867,576141,577798,591109,593431,608000,608780,689413,690949]),
  (0,336,[412293,478593,494861,495109,576268,577810,592385,593425,593933,673665,693005]),
  (0,360,[478611,478617,478732,478738,478744,495115,495121,495127,510482,511232,511244,511250,511377,511383,576129,576147,576274,576897,576903,576909,576915,576921,577024,577030,577036,577042,577048,577671,577677,577683,577689,577695,577792,577804,577816,577822,591617,592397,592403,592651,592657,593159,593165,593177,593413,593921,593939,593945,594181,594187,594193,594199,594205,608786,608913,609542,609548,609560,609681,609687,610304,610310,610322,610328,610449,610455,610461,673677,674439,674445,674560,674572,675201,675207,675219,675225,675328,675334,675346,675352,675975,675987,675993,675999,676096,676102,676114,676120,676126,676737,676743,676749,676755,676761,676870,676876,676882,676888,676894,676900,689153,689159,689933,691457,691475,691481,691723,691735,692243,692255,692497,692503,692509,692999,693011,693017,693023,693253,693259,693265,693271,693277,693283,707072,707078,707846,707858,707864,707973,707979,707985,707991,708614,708620,708626,708638,708741,708747,708753,708759,708765,709382,709388,709394,709400,709406,709515,709521,709527,770560,771207,771334,771969,772737,772755,772864,772870,773632,773638,773644]),
  (0,360,[774279,774400,774406,774412,774418,774424,774430,775168,775174,775180,775186,775192,775198,775204,775936,775942,775948,775954,775960,775966,775978,788231,788999,789253,789779,790021,790541,790559,790795,790807,790813,791303,791309,791315,791321,791333,791557,791563,791575,791581,791587,792065,792077,792083,792089,792095,792101,792325,792331,792343,792349,803072,803973,804614,805394,806156,806277,806289,806918,806936,807045,807051,807686,807704,807716,808448,808460,808466,808472,808478,808484,868864,869505,870279,871809,871815,871821,871936,871942,872704,873484,873490,873496,873502,873508,874240,874246,874252,874258,874264,874270,875008,875014,875020,875038,875050,884993,887315,887563,888071,888089,888325,888331,888343,888857,889093,889613,889619,889631,889637,889867,889873,889879,889885,890369,890381,890387,890393,890629,890635,890647,890653,890659,890665,891137,891143,891149,891155,891161,891415,891421,891427,902144,903825,904448,904472,904587,905216,905222,905240,905990,905996,906002,906014,906758,906770,906776,906782,907520,907532,907538,907556,970264,971014,971020,971776,971794,972544,972580,973312]),
  (0,360,[973324,974116,984065,984071,985099,987403,987911,988177,988691,988697,988969,989453,990209,990505,1000448,1001228,1001984,1001990,1002752,1002776,1003532,1004288,1004318,1005062,1005842,1005848,1005854,1005860,1006592,1006610,1067014,1067794,1068544,1068562,1069312,1069336,1069342,1070092,1070866,1071616,1072384,1083905,1084691,1084945,1085725,1086475,1086995,1087013,1087261,1097984,1099520,1099532,1164550,1165312,1165324,1168384,1169926,1179905,1182221,1182227,1183745,1184017,1203992,1264390,1266718,1282049,1296128,1296134,1382669])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
def grp1 : List GroupRow := [
  (1,9,[49280]),
  (1,12,[65536,65665,65794]),
  (1,15,[82177,82304]),
  (1,18,[98689,98816]),
  (1,24,[82564,99076,115072,115332,115459,115588,131586,131973]),
  (1,27,[147584,148096,148229,148352,148358,148612]),
  (1,30,[163840,163969,164481,164608,164614,164737,164741,164743,164866]),
  (1,33,[180868,181124,181255,181376,181382,181636,181642]),
  (1,36,[196993,197120,197761,197765,197767]),
  (1,39,[213763,214150,214273,214277,214279,214531]),
  (1,48,[164098,197380,197888,197894,198148,213636,214404,214410,214537,214660,214666,229890,230017,230664,230791,231051,246662,247168,247174,247307,247430,247684,262144,262785,262912,262918,263045,263553,263938]),
  (1,51,[278912,279680,279686,280194,280327,280448]),
  (1,54,[295297,295424,295684,296071,296579,296845]),
  (1,57,[312448,312454,313351,313603]),
  (1,72,[164872,247436,247690,262402,263559,263686,263813,279559,279946,280202,280460,280714,296585,296839,296843,296966,312714,312841,312970,313222,313345,313357,328194,344966,345472,345605,345611,345734,345988,346373,346379,361216,361857,378500,378504,394115]),
  (1,75,[411907]),
  (1,81,[444038]),
  (1,90,[493451]),
  (1,96,[198154,230658,263680,263692,263815,263819,280200,280333,280720,296192,296198,296458,297220,312708,313228,313488,313609,328968,329869,330123,345740,346252,346385,346496,346502,346756,346762,361474,362123,378625,379272,379393,379532,394756,394889,395143,410758,411139,411268,411913,443270,444677,445312,510598]),
  (1,120,[263170,263821,263944,296452,296960,297232,313349,313482,313615,313738,313744,328962,329095,330129,346508,346514,360706,361222,361984,361996,362119,362885,378506,379405,379520,379526,379538,393728,394502,395147,395657,395909,395911,411532,412294,444800,445066,458752,477830,492806,494225,494723,509830]),
  (1,144,[263176,263950,313355,329355,329730,346768,362881,362887,362891,379018,379024,379280,394762,395264,395663,395917,411659,411919,412300,412681,444812,460294,460429,461191,476804,493193,494213,510604,689027]),
  (1,168,[296972,361480,362242,362637,362770,362893,394496,395530,395921,395923,411792,412306,412687,426498,428421,444689,444818,445324,445445,445568,445828,445834,459526,461314,476929,477572,477842,478465,493834,494219,494221,494993,510610,511360,543104,543376]),
  (1,192,[297226,329736,362248,362758,362897,363022,379274,379278,379411,379786,379792,395524,396292,412048,412417,412693,428808,445330,445457,445580,461062,477328,478350,478592,493967,494735,494989,494999,509963,510733,510985,542860,592271,592529,608902]),
  (1,216,[362752,362764,362899,395276,396038,396044,412427,412554,412560,412804,412816,427266,445463,445586,445840,445846,459010,461201,461703,478610,494227,494342,494981,494995,509322,510739,511765,543122,544523,557830,576128,576140,592265,608394,609295]),
  (1,240,[329742,363028,395270,412429,412810,427272,428802,429207,445592,460288,461709,461959,461963,461965,477578,478102,493828,494741,495001,510991,510997,511378,511626,511747,543761,543884,543890,544529,544640,592525,593045,594053,608914,609418,641426,641674,642182,690821]),
  (1,264,[362254,363010,396032,412433,428433,428814,460300,461715,461836,477715,478096,478358,478483,478616,478870,495364,510721,511759,527233,543767,544144,559366,560769,575880,576908,593033,593303,609676,641680,642053,642194,642706,642821,690827]),
  (1,288,[363016,379798,428034,428941,429195,459784,461056,461326,461824,461969,461971,478352,478876,494348,494354,510727,511384,511638,511771,543896,544535,544658,544918,558598,560019,561035,577664,577670,577682,591872,593299,593305,593801,609682,625035,642694,656134,691343]),
  (1,312,[395536,396050,412435,412566,428040,429201,460546,478356,478489,493580,510864,511495,511620,511644,528279,544408,544912,558856,576920,577422,577676,591878,593807,610063,610069,642827,643474,643589,690835,692117,707968]),
  (1,336,[412822,428947,460552,462088,478477,493574,494614,511120,511501,526344,527106,544541,544664,558604,559372,559378,561043,577410,577694,590336,590596,591364,593813,594065,594067,610075,610444,610456,610462,642200,642454,642962,657035,657793,658432,675716,675968,691603,692363,708355,708748,740492]),
  (1,360,[396298,396304,396310,428046,428820,460558,461074,461320,461332,461830,461842,461848,461975,461977,462082,462094,462100,462106,478858,493840,494596,494602,494608,495110,495116,495122,495128,495370,495376,495382,495388,510870,511126,511507,511511,511513,511632,511882,511888,511894,511900,526350,527112,527118,527124,527874,527880,527886,527892,527898,528019,528025,528261,528285,544670,544924,558862,559624,559630,559636,560134,560140,560152,560279,560386,560392,560398,560404,560410,560787,560793,560902,560908,560914,560920,560926,561025,561047,561049,561053,561055,561154,561160,561166,561172,561178,561184,576019,576660,576662,576787,576793,577156,577168,577174,577180,577412,577424,577430,577434,577436,577543,577549,577555,577561,577567,577688,577942,577948,577954,591370,591884,592640,592652,592658,592900,592906,592912,592918,593408,593414,593420,593426,593432,593668,593674,593680,593686,593692,593819,594071,594073,594077,594079,594182,594188,594194,594200,594206,594436,594442,594448,594454,594460,594466,609043,609168,609815,609817,609942,609948,610180,610186,610198,610204,610450,610567,610579,610583,610585]),
  (1,360,[610589,610591,610716,610722,610837,610843,610849,610948,610954,610966,610972,610978,623880,624648,625410,625416,625422,625428,625815,626184,626190,626196,626202,626317,626329,626589,626946,626952,626958,626964,626970,627079,627091,627097,627103,627345,627351,627357,627363,642712,642845,642968,642974,643216,643222,643480,643486,643613,643619,643718,643736,643742,643748,643978,643984,643990,643996,644002,655360,656386,656392,656896,657154,657676,657682,657805,657928,657934,657940,658444,658450,658456,658573,658690,658696,658702,658708,658714,659091,659097,659206,659212,659218,659230,659329,659341,659347,659351,659353,659357,659464,659470,659476,659482,659865,659871,659968,659974,659980,659986,659992,659998,660004,660103,660109,660113,660115,660119,660121,660125,660127,660131,660133,660226,660232,660238,660244,674958,674966,675097,675460,675478,675484,675728,675732,675734,675738,675740,675871,675998,676240,676246,676252,676258,676502,676506,676508,676512,676514,676615,676639,676645,676736,676742,676760,676766,676772,677002,677008,677014,677020,677026,677032,689408,690176,690188,690442,690448,690956,690962]),
  (1,360,[691210,691607,691609,691712,691730,691736,691978,691984,691990,691996,692123,692357,692359,692377,692381,692383,692492,692498,692504,692510,692746,692752,692758,692764,692770,692885,692891,692897,693121,693125,693127,693131,693145,693149,693151,693155,693157,693248,693260,693266,693272,693278,693284,693514,693520,693526,693532,693538,707472,707992,708240,708252,708373,708760,708766,708895,709014,709020,709026,709135,709141,709147,709153,709270,709276,709282,709528,709534,709540,709643,709649,709655,709661,709663,709667,709669,709764,709782,709788,709794,709800,709891,709909,709915,709921,709927,710020,710026,710032,710038,710044,710050,710056,722178,722184,722952,722958,723726,724482,724488,724494,724500,724506,725250,725256,725262,725268,725407,725667,726169,726175,726181,726411,726429,726435,726441,740375,741016,741131,741149,741272,741278,741526,741532,741760,741790,741905,741911,741917,741923,742022,742028,742034,742040,742046,742052,742288,742294,742300,742528,742534,742552,742558,742564,742673,742679,742685,742691,742697,742796,742808,742814,742820,742826,743044,743056,743062,743068,743074,743080]),
  (1,360,[754432,755458,755974,756113,756226,756238,756742,756748,756754,756760,756887,757006,757012,757018,757401,757510,757522,757528,757534,757643,757651,757661,757762,757774,758157,758175,758272,758284,758290,758296,758308,758417,758425,758429,758431,758435,758931,758937,758943,758949,759040,759052,759058,759064,759070,759173,759181,759185,759193,759197,759199,759203,759205,759209,759211,774151,774556,774792,774794,774812,774816,774818,774925,774937,774943,774949,775040,775076,775330,775336,775572,775574,775580,775584,775586,775590,775592,775699,775705,775711,775717,775723,775820,775826,775832,775844,775850,776068,776086,776092,776098,776104,776110,787972,788480,788492,788752,789248,789266,789520,790016,790028,790040,790282,790288,790403,790415,790427,790661,790673,790679,790687,790796,790808,790814,791044,791050,791056,791062,791068,791074,791189,791195,791201,791455,791459,791461,791552,791564,791570,791576,791582,791818,791824,791830,791836,791842,791848,791957,791963,791969,791975,792209,792215,792217,792223,792227,792229,792233,792235,792320,792332,792338,792344,792356,792580,792592,792598,792604,792610]),
  (1,360,[792616,805782,806413,806556,807052,807070,807197,807312,807330,807445,807451,807562,807580,807814,807838,807844,807943,807949,807971,807973,808068,808086,808092,808098,808104,808195,808219,808225,808231,808324,808330,808348,808354,808360,808582,808588,808594,808606,808612,808618,808715,808723,808729,808733,808735,808739,808741,808745,808747,808854,808860,808866,808872,808878,808963,808975,808981,808987,808993,808999,809005,809104,809110,809116,809122,809128,809134,821250,822030,822036,822792,822798,824358,824485,824715,824745,825235,825247,825253,825259,825495,825507,825513,825519,838802,839836,840094,840221,840227,840326,840350,840356,840604,840610,840862,840868,840971,840995,841001,841118,841124,841130,841348,841366,841372,841378,841606,841624,841630,841636,841642,841763,841769,841775,841862,841886,841892,841898,841904,842122,842128,842140,842146,842152,842158,852736,852994,853000,853516,853768,854284,854536,854548,855040,855052,855814,855826,855832,855838,856479,856576,856588,856600,856606,856729,856733,856741,857217,857235,857247,857253,857344,857356,857362,857485,857497,857507,857509,857513,858003]),
  (1,360,[858009,858015,858021,858027,858124,858130,858142,858247,858263,858265,858269,858271,858275,858277,858281,858283,858287,858289,858370,868736,870284,872479,872582,872606,873110,873253,873350,873374,873380,873622,873640,873894,873896,874015,874021,874027,874124,874130,874142,874154,874378,874396,874402,874408,874634,874644,874646,874662,874664,874777,874783,874789,874795,874801,874886,874910,874916,874922,874928,875146,875170,875176,875182,885508,886790,887044,887183,887558,887570,887830,887957,888344,888580,888592,888598,888604,888991,889094,889106,889112,889366,889505,889729,889753,889759,889763,889765,889856,889874,889892,890128,890146,890255,890267,890273,890279,890497,890521,890531,890537,890539,890660,890896,890908,890920,891023,891029,891041,891047,891053,891265,891283,891289,891295,891299,891301,891305,891307,891311,891313,891416,891428,891670,904860,905356,906118,906148,906265,906402,906408,906886,906910,906916,906922,907019,907037,907045,907049,907051,907170,907176,907182,907267,907285,907291,907297,907303,907309,907402,907414,907432,907438,907672,907678,907684,907690,907696,907789,907801,907805]),
  (1,360,[907807,907817,907926,907950,908041,908053,908059,908065,908071,908077,908083,908170,908194,908206,908212,919560,921501,921882,922015,922789,923037,923049,923545,923557,923781,923805,924319,924561,924573,937600,937618,937751,937856,938519,938660,938914,939160,939166,939299,939305,939392,939410,939428,939434,939682,939688,939916,939928,939940,939946,940055,940067,940073,940079,940178,940190,940196,940202,940208,940420,940438,940444,940450,940456,940678,940702,940714,940720,940817,940841,940847,940853,940928,940964,940970,940976,940982,941188,941206,941212,941218,941224,941230,941236,950530,951298,951820,953223,953626,954009,954124,954130,954265,954910,954916,955551,955557,955789,955801,955805,955811,955817,955819,955906,956325,956331,956549,956567,956573,956585,956587,956591,957063,957069,957081,957099,957208,957331,957337,957341,957349,957353,971920,972194,972200,972313,972331,972458,972706,972718,972944,972974,973099,973190,973208,973220,973232,973456,973468,973700,973710,973722,973730,973843,973970,973982,973988,973994,974000,974006,974242,984580,985094,985862,986128,986636,986648,986908,987289,987652]),
  (1,360,[987670,987676,988051,988061,988069,988190,988196,988565,988577,988583,988823,988825,988829,988837,988843,988940,988952,988964,989188,989200,989206,989333,989345,989351,989579,989581,989587,989593,989597,989599,989603,989609,989611,989615,989617,989702,989726,990101,990119,990125,990131,990343,990349,990353,990355,990365,990367,990371,990373,990377,990379,990383,990385,990389,990391,990476,1000068,1002511,1003787,1004194,1004440,1004573,1004968,1005202,1005214,1005226,1005337,1005353,1005355,1005474,1005607,1005730,1005988,1005994,1006000,1006081,1006218,1006260,1006345,1006357,1006375,1006381,1006387,1006498,1006738,1006750,1006756,1006762,1006768,1006774,1006861,1006877,1006986,1006992,1007107,1007113,1007143,1007149,1007155,1007161,1022115,1022641,1022871,1023373,1023621,1023633,1035410,1037591,1037738,1037986,1037992,1038226,1038250,1038371,1038383,1038500,1038506,1038512,1038760,1038766,1038994,1039006,1039024,1039109,1039139,1039145,1039151,1039157,1039262,1039268,1039274,1039280,1039286,1039510,1039516,1039528,1039534,1039750,1039762,1039774,1039780,1039786,1039792,1039798,1039889,1039907,1039919,1039925,1040012,1040018,1040030,1040036,1040042,1040048,1040272,1040278,1040284,1040296,1040302,1040308]),
  (1,360,[1048576,1049344,1050112,1051648,1051660,1051672,1052440,1052698,1053196,1053454,1053855,1053976,1054744,1054849,1054867,1054873,1055653,1055665,1069698,1071236,1071248,1071266,1071524,1071536,1072129,1072274,1072292,1072310,1073030,1073036,1073042,1073060,1073066,1073072,1081856,1082630,1084166,1084420,1084432,1084823,1086373,1086875,1087139,1087141,1087145,1087655,1087661,1087885,1087907,1087909,1087913,1087915,1087919,1087921,1088417,1088423,1088429,1088435,1088669,1088675,1088681,1088687,1088689,1088693,1089167,1089191,1089197,1089431,1089433,1089443,1089451,1089455,1089457,1101196,1102242,1103635,1103647,1103911,1104286,1104304,1104403,1104679,1104685,1105024,1105066,1105072,1105157,1105320,1105441,1105447,1105453,1105459,1105792,1105834,1105925,1106191,1106203,1106209,1117704,1118466,1120171,1122693,1135522,1135913,1136000,1136024,1136036,1136816,1137064,1137070,1137316,1137461,1137536,1137584,1137590,1137838,1137844,1138048,1138078,1138199,1138211,1138334,1138346,1138588,1138600,1138822,1138834,1138840,1138852,1138858,1138979,1139096,1139102,1139338,1139356,1148680,1151653,1155237,1169048,1169580,1169828,1169840,1170572,1170608,1171328,1171334,1171340,1171370,1172096,1172102,1181696,1182736,1183109,1184012,1185167,1185191,1185959,1186219,1186225,1186727]),
  (1,360,[1186733,1186739,1187459,1187495,1187725,1187729,1187735,1188239,1188251,1188485,1188491,1188503,1188521,1188529,1197317,1201429,1201822,1201834,1202584,1202983,1203733,1203745,1203751,1204126,1204888,1205005,1205293,1234828,1234991,1235114,1235350,1236130,1236626,1236656,1236880,1236886,1237271,1237388,1237394,1248256,1267370,1283729,1284509,1285271,1285283,1286039,1297024,1300870,1300888,1300894,1302400,1302412,1331078,1332644,1333382,1333642,1334168,1334680,1334831,1367186,1401496])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
def grp2 : List GroupRow := [
  (2,6,[33025]),
  (2,12,[65793,65920]),
  (2,15,[82049,82178,82434]),
  (2,18,[98690]),
  (2,24,[115329,131329,131714,131970,132097,132101,132103]),
  (2,27,[147968,148226,148228]),
  (2,30,[164097,164224,164484,164869,164871,164992,164998,165125]),
  (2,33,[181121,181127,181252,181256]),
  (2,36,[196994]),
  (2,39,[213633]),
  (2,42,[231181]),
  (2,48,[164865,180353,181512,197762,214401,214407,230401,230792,231042,246530,246532,247046,247298,247306,263173,263296,264076]),
  (2,51,[279431,280193,280199]),
  (2,60,[329485]),
  (2,72,[197764,197768,230407,230786,231173,231175,247040,247304,262788,263562,279554,296066,296842,312705,313473,327937,344576,345344,377729]),
  (2,96,[231169,247300,263816,263937,264070,264197,280205,295939,296068,312711,313479,328705,329870,345350,345602,346124,362888,394370,394376,443914]),
  (2,120,[231048,231179,263943,263947,264064,280328,296707,296834,296836,313485,329090,329479,329483,344836,346118,362380,362640,378503,394372,395924,443912,475265,493448]),
  (2,144,[264203,280330,280584,280590,296713,296840,296846,329473,345610,346112,346376,361866,362247,378509,379265,395138,395918,411015,460672,491906]),
  (2,168,[263949,280334,313098,329858,330241,362368,362507,363136,379271,395908,411396,411777,444428,460678,461446,526081]),
  (2,192,[330120,330247,330251,346370,346372,346384,362634,363015,395140,395150,411783,412545,427781,445196,445456,459136,461573,476813,493315,493444,494978,508545,542984,557440,573569,642820]),
  (2,216,[329864,330126,330253,346378,362628,363021,363269,379283,395146,395779,395791,395914,412551,412557,428561,443906,443908,445444,461440,476801,494986,510087,543488,560790,574337,576653]),
  (2,240,[346382,363019,379277,379396,379650,411789,460805,461458,462085,477581,525317,543760,575885,590980]),
  (2,264,[330257,362894,363027,363148,378894,379656,395785,395912,428424,444688,460557,461585,462208,493321,494224,494980,494984,509319,510093,511617,528409,542210,542218,542732,542980,543754,575105,575873,577427,592393,641290,690824]),
  (2,288,[330259,379406,379408,379662,412176,429186,444682,476938,478337,478349,494095,494228,510861,510867,511236,542216,544256,559627,575111,705153]),
  (2,312,[363025,363154,363281,395920,412563,428430,428555,428563,428936,429313,445448,445450,445454,445460,461198,494851,494992,510849,526466,526849,542990,544262,576647,593155,608391,609945,627086,671873]),
  (2,336,[379668,428942,429198,429317,461579,462081,462232,477587,494089,494210,510855,511629,527629,544516,544520,560530,575891,591754,592526,593290,594062,641296,672641,676499,690836]),
  (2,360,[379412,428948,429204,429323,429325,429329,429331,429335,429337,445202,445462,461331,461712,461718,461972,462087,462091,462093,462097,462099,462103,462105,462220,462226,462341,462347,462353,462359,477972,478355,478361,478468,478474,478480,478484,478486,478490,478740,478746,494218,494863,494869,494990,494996,494998,495002,511242,511248,511254,511635,511641,526728,526867,527252,527502,527508,527635,527639,527641,528008,528020,528026,528270,528276,528282,528389,528395,528397,528401,528403,528407,528413,528415,542992,543500,543506,543748,543758,543764,543766,544274,544280,544514,544526,544528,544532,544534,544538,544540,559877,559883,560016,560385,560407,560409,560536,560645,560663,560772,560784,560796,561038,561044,561050,561157,561165,561175,561177,561181,561183,561286,561298,561304,561310,561419,561425,561431,561437,576270,576276,576659,576665,576784,577050,577409,577415,577421,577433,577439,577550,577552,577556,577558,577562,577564,577568,577818,577824,592516,592532,593173,593284,593294,593300,593302,593306,593923,593929,593935,593941,593947,594058,594064,594068,594070,594074,594076,594080,609165,609171]),
  (2,360,[609546,609558,609933,609939,610314,610326,610332,610689,610695,610701,610707,610713,610719,625169,625544,625556,625931,625933,625945,626330,626586,626699,626701,626705,626707,626711,626713,626717,626719,627092,627098,627104,627330,627348,627354,627360,627461,627463,627475,627479,627481,627485,627487,627491,627493,641030,641282,642056,642062,642064,642068,642566,642578,642584,642826,642830,642832,642838,642842,642844,643334,643346,643352,643358,643588,643594,643598,643600,643604,643606,643610,643612,643616,643618,657292,658054,658066,658326,658574,658580,658689,658699,658705,658713,658834,659088,659100,659354,659475,659485,659487,659584,659590,659608,659614,659729,659735,659741,659868,659874,660098,660110,660116,660122,660128,660241,660247,660249,660253,660255,660259,660261,660352,660358,660370,660376,660382,660388,660491,660509,660515,672647,674177,674195,674945,674963,674969,675086,675719,675731,675737,675743,675844,675848,675860,675862,675866,676128,676481,676487,676505,676511,676517,676610,676628,676634,676636,676640,676642,676646,676878,676884,676890,676896,676902,690691,691592,691594,691600,691604]),
  (2,360,[691606,692227,692245,692251,692354,692362,692368,692374,692378,692380,692384,693001,693007,693013,693019,693025,693128,693130,693134,693136,693140,693142,693146,693148,693152,693154,693158,706689,707475,708237,708249,708630,708636,708993,708999,709005,709011,709017,709023,709386,709392,709398,709404,709410,709761,709767,709779,709785,709791,709797,724634,724884,725023,725396,725408,725646,725652,725664,725779,725789,725791,725795,725797,726146,726158,726164,726170,726176,726182,726402,726426,726432,726438,726529,726533,726545,726547,726551,726553,726557,726559,726563,726565,726569,738824,739334,740374,740864,740870,740882,741122,741124,741128,741130,741136,741140,741148,741650,741656,741662,741898,741908,741910,741914,741916,741920,741922,742400,742406,742418,742424,742430,742436,742658,742664,742666,742670,742672,742676,742678,742682,742684,742688,742690,742694,742696,755590,757398,757658,757771,757785,757791,757894,757912,758166,758172,758432,758551,758559,758563,758565,758662,758680,758686,758692,758807,758813,758819,758928,758940,758946,759170,759176,759188,759200,759206,759307,759321,759325,759327]),
  (2,360,[759331,759339,759424,759430,759436,759448,759454,759460,759563,759575,759581,772487,773255,773267,773273,773384,774017,774029,774041,774047,774164,774166,774432,774791,774797,774803,774809,774815,774821,774934,774940,775188,775194,775206,775553,775559,775565,775577,775583,775589,775700,775702,775706,775712,775714,775718,775720,775962,775968,788354,789890,790543,790555,790658,790664,791305,791329,791434,791444,791450,791452,791456,791458,791462,792067,792073,792085,792091,792097,792103,792194,792200,792202,792208,792218,792220,792224,792226,792230,792232,804225,805767,805779,806553,807315,807321,807327,807690,808065,808083,808089,808095,808101,808464,808476,808488,808833,808839,808845,808851,808857,808875,821384,822533,822547,823944,823950,824087,824095,824101,824462,824474,824480,824730,824736,824851,824855,825224,825236,825607,825617,825619,825623,836870,838660,838666,838670,839432,839444,839966,840196,840206,840208,840214,840226,840710,840728,840734,840962,840974,840976,840980,840988,840994,840998,841000,841478,841484,841496,841502,841508,841730,841744,841748,841754,841762,841766,853894,854674,855448]),
  (2,360,[856095,856210,856222,856349,856482,856839,856845,856869,856966,856978,856984,856990,857117,857238,857480,857605,857625,857641,857740,857758,857764,857770,857861,858024,858260,858272,858379,858502,858508,858526,858629,869255,870023,871559,872321,872327,872345,872351,873089,873101,873113,873119,873236,873238,873244,873869,873881,873899,874625,874631,874637,874661,874772,887426,887440,888079,888085,888202,888214,888847,888859,888980,888982,888988,888992,889627,889732,889742,889756,889760,890383,890401,890407,890500,890510,890512,890518,890524,890536,890540,891151,891157,891163,891268,891278,891284,891286,891292,891304,903303,904077,904083,905238,905607,905625,906375,906387,906393,906756,906768,906774,907149,907173,907917,907935,922266,922760,923147,923171,924320,924697,936704,937490,937754,938506,938510,938528,938530,939014,939020,939026,939038,939266,939278,939284,939292,939296,939776,939782,939788,939812,940034,940042,940052,940060,940550,940562,940574,954391,954508,955028,955159,955917,956068,956195,956812,957326,957580,968321,969089,969869,969875,971393,972191,972197,972308,972959,973703,973709,973715]),
  (2,360,[973733,987145,987157,987292,988040,988046,988048,988054,988675,988814,988834,989479,989572,989582,990350,1003137,1003155,1003161,1003911,1003917,1003923,1004709,1005471,1005483,1006209,1006251,1007001,1019921,1035788,1036804,1036820,1036828,1037330,1037342,1037570,1037596,1038080,1039120,1053834,1054354,1055110,1065863,1067399,1068941,1069733,1070483,1071233,1071251,1084687,1086229,1087132,1087876,1087888,1098369,1102233,1103751,1133312,1134340,1135120,1135880,1164161,1168001,1168775,1168799,1169555,1200525,1200531,1234954,1264019,1282184,1297287])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
def grp3 : List GroupRow := [
  (3,12,[65792]),
  (3,15,[82304]),
  (3,18,[98560,98689,98947]),
  (3,21,[115072]),
  (3,24,[98816,99074,99076,131584,131844,131971]),
  (3,27,[148354]),
  (3,30,[164096,164864,164870]),
  (3,33,[180608,181376]),
  (3,36,[196864,196993,197251,197378,197638,197761,197765,198025,198146,198154]),
  (3,42,[230922,231043]),
  (3,45,[247426]),
  (3,48,[164610,181382,197120,197380,197632,197767,197894,214150,229888,230148,230275,230656,230662,231049,246404,246658,263168]),
  (3,51,[278912,279680,280448]),
  (3,54,[296966,297224]),
  (3,57,[312448]),
  (3,60,[328960,328966]),
  (3,63,[344962]),
  (3,69,[377216]),
  (3,72,[198148,230916,247172,262400,262787,263682,263942,295168,295297,295424,295555,297218,313216,329353,329988,345736,346498,361091,361472,363008,377984,394115,394246]),
  (3,96,[198152,247432,263555,263936,263948,279686,280460,295682,295684,295811,296069,296071,296972,312454,313228,328192,329220,330115,345482,345730,346244,361865,361986,363014,394373,427657]),
  (3,120,[263688,280454,295942,296329,296579,296585,329740,330000,330121,344708,346504,361478,362240,362627,394375,394633,394756,394889,395008,395137,426883,427264,428038,428419,459395,459776,493447]),
  (3,144,[296198,296450,296452,296839,296843,297091,329347,329734,330127,346250,361218,362633,362760,362766,377990,378752,379538,394760,394762,395014,395143,395147,395395,427524,428425,444040,460163,493705,541570]),
  (3,168,[296456,296704,296845,297097,297230,329226,329728,378764,379520,395264,395270,395657,410758,411532,426756,428032,428044,428431,428806,443786,444034,444548,460931,461324,461838,477830,493961,494213,557699]),
  (3,192,[296458,296710,296960,297103,297232,329994,346510,362246,362754,378758,379532,395020,395401,395909,395911,428298,429187,444808,444814,445322,459008,460296,461058,493711,493967,494219,511360,541316,576128]),
  (3,216,[363020,393728,393988,395407,395528,395663,395915,411526,412300,428800,429193,444560,444802,461064,491905,492163,492290,492292,494221,494723,495253,495376,524800,525955,527364,542084,543106,558854,592265,592519]),
  (3,240,[296716,379526,394240,395276,395530,395782,395921,429199,445582,460943,461318,461699,476294,477842,492673,492679,494479,494983,511372,526602,527370,542858,573824,592271,592523,592658,593164,623491,690434]),
  (3,264,[395917,396032,396175,412294,428304,428818,429060,445576,460556,461705,461832,492806,493058,493187,493441,494227,494735,510592,526729,543118,561170,576896,590723,593027,624259,626176,639874,656898,690188]),
  (3,288,[297226,395534,428292,428812,429205,445328,461312,461711,461844,462098,477824,477836,493064,493193,493451,493699,494485,494989,495380,509830,526336,527872,543626,559247,560003,560136,575360,591241,592529,593287,608902,639620,658440,690442,691087]),
  (3,312,[363026,395536,395788,395923,396181,461826,478610,493066,493318,526735,527122,527491,527878,542864,559622,560009,561164,575372,576908,591745,592916,623878,625027,673670,674432,690944,691343]),
  (3,336,[396044,396292,412306,445588,493574,494995,495382,511384,527110,527376,527497,543886,591491,591755,593545,593920,625033,626436,656130,690055,690307,691597]),
  (3,360,[395794,396050,396296,396298,396302,396304,396308,396310,429066,429072,429078,462080,462086,462092,462104,478592,478604,478616,493324,493826,493832,493834,493838,493840,494086,494092,494098,494225,494348,494354,494467,494596,494600,494602,494606,494608,494612,494614,494741,494854,494860,494866,494872,494993,494999,495001,495104,495116,495122,495128,495241,495259,495362,495364,495368,495374,495386,495388,510610,511378,526342,527116,527382,527503,527509,527884,527890,527896,528132,528138,528144,528150,528156,528259,528265,528271,528277,528283,543638,543880,543892,544388,544394,544400,544406,544642,544654,544660,544666,559374,559634,560021,560142,560390,560396,560402,560771,560777,560783,560789,560898,560904,560910,560916,560922,561158,561176,561182,576140,576914,576920,577664,577670,577676,577682,577688,577694,590336,590848,590854,591110,591364,591368,591878,591884,592396,592402,592517,592525,592640,592652,592783,592900,592904,592906,592910,592912,592918,593033,593045,593170,593176,593293,593299,593303,593305,593408,593420,593426,593432,593557,593563,593668,593678,593680,593684,593686,593690,593692,593801]),
  (3,360,[593807,593813,593819,593932,593938,593944,593950,594053,594055,594059,594065,594067,594071,594073,594077,594079,594182,594194,594200,594206,594313,594325,594331,594337,594436,594442,594446,594448,594452,594454,594458,594460,594464,594466,608914,609676,609682,610438,610450,610456,610462,624138,625414,625420,625680,625801,625807,625813,626182,626188,626194,626200,626442,626448,626454,626460,626569,626575,626581,626587,626950,626956,626962,626968,626974,627210,627216,627222,627228,627234,627331,627337,627343,627349,627355,627361,641156,641936,641942,642190,642196,642692,642698,642704,642716,642958,642964,642970,643460,643472,643478,643484,643720,643726,643732,643738,643744,656384,656777,657539,657545,657672,657920,657932,658307,658319,658325,658452,658694,658700,658712,659081,659087,659099,659208,659214,659220,659456,659462,659468,659474,659480,659843,659849,659855,659861,659867,659976,659982,659988,659994,660000,660224,660236,660242,660248,660254,660260,674450,675218,675968,675974,675986,675998,676736,676742,676754,676760,676766,676772,688384,688513,689666,690059,690448,690569,690700,690821,690827,690829]),
  (3,360,[690835,690962,691075,691210,691214,691220,691222,691331,691349,691474,691480,691591,691603,691607,691609,691736,691849,691861,691867,691970,691976,691982,691984,691988,691990,691994,691996,692111,692117,692123,692236,692242,692248,692254,692357,692359,692363,692369,692375,692377,692381,692383,692486,692498,692504,692510,692611,692617,692629,692635,692641,692746,692750,692752,692756,692758,692762,692764,692768,692770,692885,692891,692897,692992,693010,693016,693022,693121,693125,693131,693139,693145,693149,693151,693155,693157,693254,693260,693272,693278,693397,693403,693409,693415,693512,693514,693518,693524,693526,693530,693532,707200,707980,707992,708736,708748,708754,708760,708766,709504,709528,709534,709540,722436,722944,722956,723216,723972,723978,724105,724111,724480,724492,724746,724758,724873,724879,724885,724891,725260,725266,725272,725278,725508,725514,725520,725526,725532,725538,725635,725641,725653,725659,725665,726016,726028,726034,726040,726046,726052,726282,726288,726294,726300,726306,726312,726403,726409,726415,726421,726427,726433,726439,738692,738946,738952,739460,739714,739726,740234]),
  (3,360,[740240,741002,741014,741020,741250,741262,741274,741776,741782,741794,742018,742024,742030,742042,742048,742532,742538,742544,742550,742556,742562,742786,742792,742804,742810,742816,742822,755081,755462,756623,756750,756992,757010,757403,757506,757518,757530,757760,757772,757778,757790,758153,758165,758177,758280,758286,758292,758298,758528,758534,758540,758546,758552,758558,758927,758933,758939,758945,759054,759060,759066,759296,759308,759314,759320,772748,774272,774284,774290,774296,774302,775040,775046,775058,775064,775070,775076,775808,775820,775826,775832,775838,775844,775850,787456,787976,788224,788480,788492,788623,788738,788752,789139,789379,789391,789397,789512,789520,789524,789778,789784,789905,789907,789911,789913,790016,790028,790034,790040,790165,790292,790298,790300,790415,790421,790427,790528,790540,790546,790552,790558,790661,790673,790675,790679,790681,790687,790808,790915,790933,790939,790945,791050,791054,791056,791060,791066,791183,791189,791195,791201,791308,791314,791425,791429,791443,791449,791455,791459,791461,791564,791689,791695,791701,791707,791713,791816,791818,791939,791957]),
  (3,360,[791963,791969,791975,792064,792193,792211,792215,792217,792221,792223,792233,792235,792451,792463,804736,806272,807052,807070,807814,807838,807844,808582,808588,808594,808600,808606,808612,820099,820873,821641,822016,822034,822409,822796,823056,823171,823570,823576,823836,823945,823951,823957,823963,823969,824320,824332,824338,824344,824356,824586,824592,824707,824719,824725,824731,824737,824743,825088,825094,825348,825475,825481,825487,825493,825499,836996,837250,838024,838550,839312,839318,839566,840068,840080,840092,840322,840334,840340,840346,840352,840836,840842,840848,840854,840860,840872,841090,841108,841120,841126,841604,841622,841628,841640,841858,841870,841876,841882,841888,841900,853512,854153,854159,854274,854528,854915,854933,855048,855296,855695,855701,855828,856064,856070,856076,856088,856463,856475,856481,856584,856596,856832,856844,856850,856856,857225,857243,857255,857352,857358,857370,857600,857618,857987,857999,858005,858011,858017,858023,858114,858126,858132,869510,870284,872582,872588,872600,872606,873350,873368,873374,873380,874112,874118,874124,874130,874136,874142,874154,874886]),
  (3,360,[874904,874910,885508,886022,886663,886784,887054,887183,887314,887830,887939,887957,888082,888211,888338,888475,888580,888598,888725,888731,888965,888977,888989,889219,889237,889493,889499,889505,889729,889753,889757,889759,889763,889993,890005,890017,890023,890243,890255,890261,890267,890273,890497,890509,890515,890519,890525,890531,890767,890785,890791,891023,891041,891265,891275,891283,891293,891535,891547,903808,903826,906112,906136,906886,907660,907672,918016,918403,918790,919552,919945,920592,920725,921112,921475,921481,921487,921862,922116,922128,922134,922249,922255,922261,922267,922648,923023,923029,923035,923041,923047,923392,923779,923785,923791,923797,923803,923809,923815,924208,924547,924553,924559,924565,924571,924577,934786,935560,936074,936854,937616,937858,938396,938626,938632,938638,939146,939152,939158,939176,939394,939400,939412,939418,939424,939914,940162,940174,940180,940192,940688,940700,940936,940960,951042,951683,951810,952584,952844,953231,953237,953993,954011,954114,954761,954906,955523,955535,955541,956291,956303,967814,968582,970898,970904,971672,972428,972434,984457,984580]),
  (3,360,[984584,985358,985360,985612,985735,985987,986116,987017,987289,987541,987553,987809,988051,988061,988297,988547,988813,988823,988825,989059,1003672,1003678,1005202,1019011,1019023,1019797,1019803,1020547,1021315,1021327,1033858,1035152,1036180,1036186,1036688,1036948,1036960,1037444,1037450,1037698,1037716,1038212,1038236,1038484,1038496,1038980,1038992,1049219,1049600,1051523,1051529,1052309,1052672,1052684,1053827,1053833,1053857,1054613,1055363,1055369,1055375,1055381,1066118,1067654,1068428,1070738,1082243,1084043,1084813,1085083,1085591,1085827,1085845,1086361,1086607,1087117,1100416,1115779,1116928,1117333,1118095,1118875,1118881,1119619,1119625,1119631,1119643,1120393,1120810,1132682,1133450,1134466,1135264,1135748,1135772,1136020,1149833,1181321,1182607,1183369,1196416,1230980,1232020,1234052,1247369,1247375,1264274,1312387,1314691,1330820,1445888])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
def grp4 : List GroupRow := [
  (4,6,[33025]),
  (4,9,[49408]),
  (4,12,[66049]),
  (4,15,[82434]),
  (4,18,[98819]),
  (4,21,[115202,115204]),
  (4,24,[98690,115333,131456,131716,131970,132097,132103]),
  (4,27,[147712,148226,148228,148480,148486]),
  (4,30,[164484,164740,165121,165125,165127]),
  (4,33,[181512]),
  (4,36,[197123,197764,197891]),
  (4,39,[213506,214280]),
  (4,42,[229760,229889,230020,230401,230534,230657,230663,231175]),
  (4,45,[246530]),
  (4,48,[181125,196994,197762,197768,197897,214274,214282,230407,230528,230661,230794,231048,231169,231181,247300,247304,247552,263425,263429,263431,263562,263818,264193,264197,264203]),
  (4,51,[279429,279816,280578]),
  (4,54,[295298,295427]),
  (4,57,[312578]),
  (4,60,[328961,329485]),
  (4,63,[345094,345856,345868]),
  (4,72,[213637,214405,214411,247298,247306,247558,264205,280584,296066,296201,296840,313092,313098,313346,313354,328832,329473,329479,329600,329741,330247,344320,344836,361729,362116,362122,362509,378120,378507,394505,395920]),
  (4,75,[410882,411652]),
  (4,81,[442624]),
  (4,96,[280197,280590,296834,296842,313358,313360,328838,329735,329739,329866,330126,330241,330253,345862,346376,362507,363269,363275,394376,395918,411396,411402,411650,427142,428043,444928,525573,525954]),
  (4,120,[247564,296846,296963,296969,312709,329612,329872,330259,345604,346378,346630,346636,362640,362896,363271,363277,363283,378894,379269,379656,379662,395140,395146,395150,395279,395912,396041,412418,428033,428170,443908,460170,461579,494212,527117]),
  (4,144,[280203,296975,313489,346382,363281,395273,395914,395924,396035,412164,412170,412176,412424,427910,428557,428678,428805,428819,429319,444160,445444,461573,461712,511254,526734,542986,558724]),
  (4,168,[312715,345610,346624,379275,412430,412432,412438,427916,428176,428430,428684,428817,428944,429198,429313,429331,443914,461569,461575,461956,461968,492803,493448,493450,494222,509968,542476,559504,575490,592522]),
  (4,192,[313477,346384,379668,396047,411787,412436,428563,429204,444686,445448,445460,461585,461587,462343,462349,462353,477573,478734,494351,510468,510730,510734,525440,527109,527635,527756,542216,543232,560772,560784]),
  (4,216,[378501,395908,412555,428690,428950,429337,444688,445450,445708,461718,462355,477972,493577,494210,494339,494345,509317,511490,511492,511496,526867,527123,527744,527877,528004,540928,542992,544018,561046,574341,576270,577038,577800,591758,592526,641282,722048]),
  (4,240,[313483,396053,444946,445462,462359,476811,477579,478740,478746,493583,510740,511236,511502,511508,511621,528258,528276,542984,544006,560653,591887,593296,609032,609034,625298,658564,689411,690824]),
  (4,264,[346642,379281,411793,445456,445714,461974,462361,494978,494980,495113,510091,511504,511510,527254,527508,527891,528010,528270,543238,544024,544538,560278,561028,561409,561415,561433,577032,592532,592661,593284,609794,610580,625427,641290,658177,659731,690836,708868,739084]),
  (4,288,[411019,412561,445720,494224,494984,494996,495002,511627,527641,527762,527895,528022,528397,528403,543748,543764,544514,544516,544520,544534,561040,575109,594058,610314,610568,610570,625558,626183,626189,626326,626332,639748,642062,707348,854410]),
  (4,312,[477585,494228,494357,495119,495125,511514,511516,527768,528028,542218,560665,560790,576651,577806,591752,591754,594179,608401,609812,610326,610564,610588,625945,626193,627348,642310,658955,675348,709636,723584,725646,836356]),
  (4,336,[478359,494992,494998,510097,510853,510871,527897,528409,543758,543766,544526,560663,561431,577050,577818,593300,593302,593417,593435,609814,609818,610574,610592,626199,658326,658582,659088,692366,724612,789898]),
  (4,360,[412567,478347,478353,495131,510859,510865,511633,511639,511645,528282,528415,543250,543760,544528,544532,544540,544780,544786,544792,544798,560796,561052,561437,561439,575883,575889,576657,576663,577413,577419,577425,577431,577437,577824,593306,593429,594052,594056,594062,594064,594068,594070,594074,594076,594080,594185,594191,594197,594203,594209,609169,609175,609925,609937,609943,609949,610332,610586,610594,610693,610705,610711,610717,610723,626048,626060,626066,626072,626201,626580,626586,626713,626719,626822,626834,626840,626846,626961,626963,626967,626969,626973,626975,627100,627106,627330,627354,627360,627475,627481,627487,627493,641296,641542,642058,642064,642830,642836,642838,642842,642844,643072,643096,643102,643588,643592,643594,643600,643604,643606,643610,643612,643616,643618,643840,643846,643858,643870,643876,658967,659350,659356,659735,659737,659741,659743,659868,659874,660100,660124,660130,660491,660493,660503,660509,660511,660515,660517,674181,674187,674961,674967,675354,675717,675723,675729,675735,675741,676110,676116,676128,676485,676497,676503,676509,676878,676890,676896,676902,691592]),
  (4,360,[691594,691606,691721,691733,691739,692362,692372,692374,692378,692380,692384,692483,692495,692501,692507,692513,693128,693130,693134,693140,693142,693146,693148,693152,693154,693158,693251,693263,693269,693275,693281,693287,705157,706699,707461,707479,708124,708235,708241,708247,708253,708618,708630,708636,708874,708880,708892,708896,708997,709003,709009,709015,709021,709386,709398,709404,709410,709646,709648,709654,709660,709664,709666,709670,709672,709765,709771,723862,724376,724884,724890,725017,725023,725120,725150,725271,725279,725404,725410,725664,725779,725785,725791,725797,725888,725906,725912,725918,725924,726017,726035,726039,726045,726047,726051,726053,726148,726160,726166,726172,726178,726184,726420,726426,726432,726438,726559,726565,726571,740366,740374,740614,740620,741124,741140,741148,741388,741400,741406,741898,741902,741904,741908,741914,741916,741920,741922,742144,742150,742156,742162,742168,742174,742180,742664,742666,742670,742676,742678,742682,742684,742688,742690,742694,742696,742930,742936,742942,742948,742954,756880,757265,757273,757648,758039,758045,758422,758428,758434,758791]),
  (4,360,[758797,758807,758813,758815,758819,758821,758916,758934,758940,758946,758952,759184,759202,759208,759563,759569,759571,759577,759581,759583,759587,759589,759593,759595,770949,772491,772497,773259,773658,774027,774033,774039,774045,774432,774801,775188,775194,775206,775962,775968,775974,775980,788366,789124,789269,789890,790031,790043,790658,790684,790688,790805,790817,791426,791438,791440,791444,791450,791452,791456,791458,791462,791555,791567,791579,791585,791591,792194,792200,792202,792206,792208,792218,792220,792224,792226,792230,792232,792236,792335,792347,792353,792359,792365,803461,804229,806533,806551,806934,807202,807307,807708,807940,807950,807964,807968,807970,807974,808458,808470,808482,808488,808708,808714,808724,808732,808736,808738,808742,808744,808748,808750,821906,822674,823194,823309,823321,823436,823448,823454,823708,823714,823962,824071,824101,824198,824216,824222,824228,824351,824355,824357,824470,824476,824482,824488,824712,824736,824742,824851,824869,824875,824966,824972,824984,824996,825002,825099,825107,825111,825119,825123,825125,825129,825131,825250,825256,825262,825486,825504]),
  (4,360,[825510,825516,825613,825619,825625,825637,825643,825649,838678,839432,839438,839440,839704,840208,840212,840214,840220,840226,840472,840484,840986,840994,840998,841000,841246,841252,841258,841730,841736,841744,841748,841754,841756,841762,841766,841768,841772,841774,841990,841996,842008,842014,842020,842026,842032,856349,856708,856714,857113,857119,857123,857238,857482,857494,857506,857512,857861,857869,857873,857875,857885,857891,857893,857897,857899,857994,858012,858018,858024,858030,858250,858262,858268,858280,858286,858625,858629,858649,858653,858661,858665,858667,858671,858673,870021,871569,871575,872325,872724,873510,874272,874284,875010,875040,875046,875052,875058,886660,888202,888218,888341,888980,888988,888992,889109,889115,889744,889748,889756,889760,889762,889766,889871,889877,889889,889895,890512,890522,890530,890534,890536,890540,890645,890651,890657,890663,890669,891268,891278,891284,891290,891298,891302,891304,891310,891395,891401,891407,891425,891431,904075,904081,904726,904843,906248,906272,906280,906780,906792,907034,907040,907046,907048,907052,907542,907554,907560,907566,907778,907786]),
  (4,360,[907796,907798,907802,907808,907810,907814,907816,907820,907822,907826,907828,921758,921885,922496,922526,922532,922661,922786,922792,923028,923046,923173,923179,923288,923300,923397,923405,923411,923417,923421,923427,923429,923433,923435,923560,923566,923814,923820,923905,923911,923923,923935,923941,923947,923953,924056,924062,924068,924080,924179,924191,924195,924197,924201,924203,924207,924209,924316,924328,924334,924340,924558,924576,924582,924588,924594,924673,924679,924697,924703,924715,924721,924727,936202,937234,937736,937754,937756,938014,938524,938528,938770,938788,939272,939278,939284,939286,939292,939298,939304,939520,939550,939556,939562,940042,940046,940058,940060,940064,940072,940076,940078,940294,940300,940306,940312,940318,940324,940804,940814,940816,940820,940834,940838,940850,940852,941068,941086,941092,954655,955429,955560,955816,956165,956201,956310,956560,956572,956584,956590,956941,956953,956957,956963,956965,956969,956971,956975,956977,957078,957096,957102,957108,957322,957334,957352,957358,957364,957713,957721,957725,957731,957737,957739,957743,957745,957749,957751,971802,971814]),
  (4,360,[972582,972588,973326,973350,973362,974100,974112,974124,974130,974136,985097,985742,987268,987284,987290,988048,988060,988064,988066,988169,988181,988199,988820,988822,988828,988834,988838,988840,988844,988949,988961,988967,989570,989572,989588,989590,989596,989602,989608,989612,989614,989717,989729,989741,989747,990338,990344,990352,990358,990362,990376,990380,990382,990386,990467,990491,990515,1003036,1003802,1003808,1004582,1005078,1005346,1005350,1005858,1005864,1005870,1006114,1006120,1006124,1006126,1006130,1006608,1006614,1006632,1006638,1006644,1006856,1006874,1006880,1006886,1006892,1006894,1006898,1006900,1006904,1006906,1019276,1019282,1020806,1020836,1021344,1021350,1021568,1021580,1021598,1021604,1021864,1021870,1022112,1022124,1022215,1022233,1022239,1022245,1022251,1022257,1022348,1022366,1022378,1022384,1022469,1022493,1022495,1022507,1022511,1022513,1022632,1022638,1022644,1022880,1022886,1022892,1022898,1023007,1023013,1023019,1023025,1023031,1023104,1023110,1023122,1023134,1023140,1023146,1023249,1023255,1023257,1023273,1023275,1023279,1023281,1023285,1023287,1023370,1023394,1023406,1023412,1023636,1023648,1023654,1023660,1023666,1023757,1023793,1023799,1033730,1036034,1036046,1036058]),
  (4,360,[1036820,1036828,1037062,1037588,1037596,1037600,1037602,1037606,1037860,1038346,1038350,1038368,1038370,1038374,1038610,1038622,1038634,1039108,1039118,1039136,1039148,1039396,1039414,1039876,1039892,1040134,1040140,1040158,1040182,1054493,1054614,1054632,1054638,1054894,1055656,1055662,1055668,1056025,1056029,1056041,1056043,1056047,1056049,1056053,1056055,1056132,1056138,1056162,1056168,1056174,1056180,1056400,1056412,1056430,1056436,1056442,1056773,1056787,1056793,1056797,1056799,1056809,1056811,1056815,1056817,1070886,1071654,1071660,1071666,1072410,1072428,1073154,1073160,1073166,1073178,1073190,1073196,1083278,1085723,1086346,1086503,1087138,1087247,1087277,1087894,1087906,1087912,1088027,1088644,1088650,1088674,1088678,1088686,1088783,1088801,1088807,1089418,1089422,1103618,1103656,1104162,1104174,1104386,1104412,1104422,1104424,1104436,1104906,1104936,1104942,1104948,1105192,1105198,1105204,1105208,1105692,1105698,1105716,1105936,1105940,1105942,1105946,1105960,1118348,1119781,1119902,1120031,1120150,1120428,1120549,1120646,1120688,1120805,1120817,1120942,1120948,1121202,1121426,1121549,1121571,1121579,1121583,1121585,1121589,1121704,1121716,1121970,1122323,1122327,1122335,1122339,1122347,1122454,1122460,1122708,1122847,1122853,1135118,1135130,1135882]),
  (4,360,[1135894,1135900,1136152,1136158,1136660,1137418,1137428,1137448,1138178,1138180,1138192,1138204,1138220,1138432,1138450,1138468,1138948,1151243,1152936,1153168,1153192,1153559,1153565,1153567,1153577,1153583,1153716,1153972,1154323,1154347,1154351,1154460,1154716,1154722,1154734,1155079,1155097,1155103,1155109,1155228,1155472,1155490,1155841,1155847,1155851,1155865,1155869,1169958,1169970,1170732,1171494,1180931,1185434,1185563,1186196,1186198,1186204,1187758,1187843,1201174,1202726,1202738,1203488,1203496,1203978,1203990,1204250,1204746,1204758,1217946,1218726,1218865,1219240,1219615,1219627,1219742,1219865,1220238,1220244,1220480,1221407,1221889,1233412,1234202,1234976,1235992,1251103,1252645,1253387,1253782,1268262,1269036,1281410,1281412,1282198,1284494,1285258,1298708,1315712,1318163,1318173,1331732,1333294,1333510,1350187,1378960,1382824,1413395,1479689])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
def grp5 : List GroupRow := [
  (5,6,[32768]),
  (5,9,[49280,49538]),
  (5,15,[82177,82304,82562]),
  (5,18,[98560,98689,98947,99074]),
  (5,21,[115072,115330,115332,115586]),
  (5,24,[131072,131588,131717,131840,131846,131973]),
  (5,27,[147584,147842,148096,148225,148352,148358]),
  (5,30,[164481,164741,164868]),
  (5,33,[180866,181249,181253,181255,181382,181634]),
  (5,36,[196864,196993,197251,197378,197632,197638]),
  (5,39,[213634,213890]),
  (5,42,[229376,229892,230277,230918]),
  (5,45,[246529,246662,247174,247682]),
  (5,48,[148616,181376,181640,197765,198146,214150,214277,214658,230144,230150,230660,230666,230785,230791,230924,247430,247694,262785,263045,263172]),
  (5,51,[279299,279686,280194,280325,280327,280454,280460]),
  (5,54,[295168,295555,295682,296329,296450,296704,296839,297091]),
  (5,57,[312454]),
  (5,60,[328196,328448,329732]),
  (5,69,[378498]),
  (5,72,[197767,198025,198152,214408,214410,214664,230795,230912,246920,263553,263559,263940,263946,278912,279938,280331,295936,295942,296456,296716,296837,297097,297218,297224,313228,313730,328964,328970,329216,329222,329744,345740,361349,361476,362250,394633]),
  (5,75,[410758]),
  (5,78,[427526]),
  (5,96,[231051,247303,247424,263813,279944,280067,280200,280333,296710,296843,296845,297103,312708,327680,329984,344704,346252,346375,362244,362631,362885,378758,379538,393986,394240,394246,395020,395141,395143,395528,395776,426500,427520,428036,445586]),
  (5,120,[247436,247688,263819,280706,280718,312968,313482,313742,329095,329228,329738,329990,344960,346246,346381,346754,362637,362891,377861,379520,394760,395008,395147,395782,411266,412306,426758,427268,427274,428042,428288,459780,491905,492290,524288]),
  (5,144,[280712,297230,313216,313476,313480,313486,329355,330002,345472,345607,345728,345998,362117,363012,363018,363024,378637,379022,379778,395014,395534,395788,395905,395911,428306,428804,460548,476929,492673,492679,493064,495241,524804,525056,525830,526598,543110,543362,558084]),
  (5,168,[313355,313736,329867,329996,346514,346766,362897,378371,378504,379526,379532,394375,395794,395915,396296,396302,411790,412034,412546,428294,429056,444290,444556,460554,461322,462096,493318,493826,494098,494225,494993,495247,525824,558858,657162]),
  (5,192,[313488,329869,330123,346496,379278,379790,395522,396290,396308,412300,412427,428048,428300,428810,428929,429062,429068,444550,444685,444812,445058,445312,445838,461316,493699,494086,495368,510610,525578,525836,526340,526352,527108,527372,558465,559620,591368,610565,690307,721412]),
  (5,216,[329873,378764,379272,379393,395921,395923,411659,412046,412294,412558,428433,428816,428822,428941,429074,444302,445447,461328,477830,493324,493705,494092,494606,494999,526346,543122,558852,561047,593152]),
  (5,240,[330129,346508,379405,411532,412433,412814,429195,444818,445070,445324,445453,460427,462084,462090,476552,477449,478338,478610,493838,494485,494594,494860,526604,527114,527366,527876,527894,528152,543104,559632,577289,591622,626186,657936,690700]),
  (5,264,[379784,395407,395909,396181,411792,428945,428947,445076,445580,445826,477320,478465,478469,494209,494221,494467,494854,495362,509320,511378,527360,528140,543634,544531,559626,560394,561168,590848,592136,593158,593672,624896,625418,656388,691075,787456]),
  (5,288,[379409,379411,395917,412566,429080,429201,445459,460941,461195,477842,478223,478350,527120,527378,543116,544658,559245,560388,575747,592384,592390,592904,593164,623366,624128,624650,624656,625682,642446,642694,657930,690059,722948]),
  (5,312,[346772,412808,428951,461703,462102,478477,494227,494600,494612,494866,509963,510344,511360,527882,544154,575630,576386,592513,593926,593932,624914,625676,626180,626948,642950,657924,658710,659466,691591,722444]),
  (5,336,[379796,396175,412560,429207,445330,461201,461709,478481,494872,494987,494989,495001,511118,511372,527126,527888,560013,560400,577301,577682,592402,592519,593170,624908,625424,627212,642829,674063,690446,691456,722180,722186,722432,723734,788738]),
  (5,360,[412564,412820,445592,445832,445844,445850,461715,461963,461969,461975,477715,477836,478100,478356,478483,478487,478489,478604,478616,478856,478868,478874,494995,495253,495259,495374,495380,495386,510096,510868,510870,511124,511384,511505,511511,511620,511626,511630,511632,511636,511638,511642,511644,511874,511886,511892,511898,527237,527245,527249,527251,527384,527511,527900,528017,528019,528023,528025,528029,528134,528146,528158,528261,528267,528279,528285,543616,543628,543763,543890,543896,544136,544148,544396,544408,544537,544640,544646,544652,544664,544670,544904,544916,544922,544928,560273,560279,560406,560781,560793,561035,561041,561053,561156,561162,561174,561180,576001,576013,576140,576398,576660,576779,576785,576787,576791,576793,576896,576908,576914,576920,577160,577172,577178,577422,577434,577543,577547,577549,577553,577555,577559,577561,577565,577567,577664,577676,577688,577694,577922,577940,577946,577952,592142,592396,592525,592916,593176,593299,593303,593305,593551,593563,593678,593684,593690,593920,593938,593944,593950,594053,594055,594065,594067,594071,594073,594077,594079,594313,594325]),
  (5,360,[594331,594337,594440,594446,594452,594458,594464,608902,609160,609166,609682,609809,609815,609922,609942,609946,609948,610178,610196,610202,610450,610456,610462,610577,610583,610589,610696,610702,610710,610714,610716,610720,610722,610952,610958,610964,610970,610976,625430,625559,625670,626192,626198,626204,626321,626329,626438,626444,626450,626456,626462,626589,626954,626960,626966,626972,626978,627073,627079,627085,627091,627095,627097,627101,627103,627107,627200,627206,627218,627224,627230,627236,627345,627351,627357,627363,642200,642458,642706,642712,642841,642944,642962,642968,642974,643226,643232,643474,643480,643486,643585,643597,643603,643609,643615,643736,643742,643748,643976,643982,643994,644000,644006,658571,658583,658698,658704,659097,659357,659460,659472,659478,659484,659859,659865,659871,660113,660119,660125,660131,660228,660234,660240,660246,660252,660258,674432,674825,674837,675097,675218,675476,675593,675605,675611,675732,675738,675863,675865,675869,675871,675968,675986,675998,676232,676244,676250,676256,676373,676379,676488,676506,676512,676613,676615,676627,676637,676639,676643,676645]),
  (5,360,[676754,676766,676772,677000,677006,677024,677030,689932,690827,691208,691214,691468,691474,691480,691609,691855,691867,691976,691982,691994,692236,692242,692248,692254,692357,692359,692363,692369,692377,692381,692383,692611,692629,692641,692744,692750,692756,692762,692768,692992,693004,693010,693016,693022,693028,693131,693133,693137,693145,693149,693151,693155,693157,693397,693403,693409,693415,693512,693518,693524,693530,693536,693542,707472,707992,708119,708240,708748,708754,708760,708766,708887,708893,709020,709024,709026,709250,709256,709280,709504,709528,709534,709540,709643,709649,709655,709661,709667,709768,709782,709786,709788,709792,709794,709798,709800,710018,710042,710048,710054,722960,723722,723728,723968,723986,723992,724484,724490,724496,724502,724508,724619,724748,724754,724760,724875,725258,725264,725270,725276,725282,725395,725399,725405,725407,725504,725516,725522,725528,725534,725540,725655,725661,725667,726020,726026,726032,726038,726044,726050,726056,726149,726161,726173,726175,726179,726181,726185,726272,726284,726290,726296,726302,726308,726314,726429,726435,726441,738440,739730]),
  (5,360,[740492,740738,741010,741145,741260,741272,741536,741772,741784,741790,741901,741907,741919,742028,742040,742046,742052,742286,742298,742304,742310,742540,742546,742558,742564,742669,742681,742687,742693,742784,742796,742802,742808,742814,742820,742826,743042,743048,743066,743072,743078,756113,756240,756996,757002,757008,757014,757655,757661,757764,757770,757776,757782,757788,758151,758175,758417,758429,758435,758538,758544,758550,758556,758562,758913,758931,758937,758943,758949,759173,759185,759203,759209,759300,759306,759312,759318,759324,759330,759336,772232,774155,774272,774290,774530,774554,774665,774671,774683,774689,774816,774917,774925,774929,774935,774937,774943,774947,774949,775046,775064,775070,775076,775304,775322,775328,775334,775427,775451,775457,775554,775578,775584,775590,775685,775691,775697,775699,775705,775711,775715,775820,775826,775832,775838,775844,775850,776072,776084,776090,776096,776102,787970,788744,788992,789004,789010,789379,789397,789512,789518,789524,789778,789913,790286,790292,790298,790528,790540,790546,790552,790558,790675,790679,790687,790939,790945,791048,791054,791060]),
  (5,360,[791072,791296,791308,791314,791320,791326,791332,791437,791455,791459,791461,791695,791701,791707,791822,791828,791834,791840,791846,792064,792076,792082,792088,792094,792100,792106,792193,792215,792217,792223,792451,792463,792475,792578,792584,792590,792596,792602,792608,792614,792620,805522,806423,806556,807070,807197,807312,807324,807328,807330,807578,807584,807838,807844,807971,808080,808092,808098,808102,808346,808352,808358,808582,808606,808612,808618,808709,808715,808727,808733,808739,808745,808858,808860,808866,808870,808878,809102,809108,809114,809126,819974,820742,821516,821522,822020,822038,822800,822806,822923,822935,823046,823052,823064,823070,823556,823568,823574,823580,823586,823715,823814,823820,823826,823832,823838,824324,824336,824342,824348,824354,824360,824465,824483,824485,824588,824594,824600,824606,824612,824618,824739,824745,825092,825104,825110,825116,825122,825128,825134,825227,825235,825247,825251,825253,825257,825259,825263,825356,825362,825368,825374,825380,825392,825495,825507,825513,825519,838808,839066,839425,839443,839558,839828,839834,840088,840193,840344,840350,840356]),
  (5,360,[840590,840602,840608,840614,840862,840868,840997,841118,841370,841382,841606,841624,841630,841642,841729,841862,841886,842114,842126,852996,853764,854532,854544,855306,855318,856068,856080,856086,856092,856479,856721,856836,856848,856860,856866,857235,857247,857604,857610,857616,857622,857628,857634,857640,857991,858372,858384,858390,858396,858402,858408,858414,872084,872207,872219,872588,872600,872864,872987,873114,873247,873253,873374,873380,873731,873749,873761,873767,873858,873894,874001,874124,874136,874388,874406,874499,874511,874650,874662,874753,874769,874775,874781,874783,874787,874789,874793,874886,875150,875162,875174,885506,887810,888070,888082,888088,888578,888590,888596,888602,888856,889370,889376,889600,889606,889618,889624,889630,889636,889757,889765,889993,890017,890126,890132,890138,890150,890368,890386,890392,890398,890404,890497,890509,890519,890525,890531,890537,890779,890882,890894,890900,890906,890912,890918,890924,891142,891154,891160,891166,891172,891265,891269,891287,891289,891295,891535,891650,891668,891674,891680,905870,906263,906382,906394,906632,906662,906886,906898,907019]),
  (5,360,[907037,907043,907049,907140,907158,907162,907430,907660,907678,907930,917504,918020,918272,918788,918794,919052,919562,919568,920330,920342,920576,920588,920600,921092,921104,921116,921356,921483,921866,921872,921878,921884,921890,922015,922112,922124,922130,922142,922148,922628,922640,922652,922658,922664,922771,922880,922904,922910,922916,923396,923402,923408,923414,923420,923426,923432,923438,923648,923660,923666,923672,923678,923690,924164,924170,924176,924182,924188,924194,924200,924206,924422,924434,924440,924452,938114,938144,938636,939136,939154,939301,939392,939410,939416,940813,941186,951300,952836,953495,953604,953616,953622,954378,954384,954396,955043,955140,955146,955152,955158,955164,955170,955551,955557,955811,955817,955908,955920,955926,955932,955938,955944,956325,956549,956573,956676,956688,956694,956700,956706,956712,956718,957057,957063,957069,957081,957087,957444,957450,957456,957462,957468,957474,957480,957492,970650,970898,971543,972198,972446,973454,973466,973710,985352,985612,985739,986374,986380,986773,987142,987148,987160,987166,987289,987656,987668,987674,987680,987916,987922]),
  (5,360,[987934,988051,988442,988448,988684,988690,988696,988702,988708,988714,989059,989186,989192,989204,989210,989216,989458,989464,989470,989476,989954,989972,989984,990214,990220,990226,990238,990728,990740,990746,990758,1004710,1004966,1005474,1006218,1006466,1017092,1017483,1018634,1018886,1019402,1019414,1019420,1019654,1019666,1019672,1019678,1020164,1020182,1020194,1020440,1020938,1020950,1020956,1020968,1021184,1021202,1021208,1021220,1021700,1021706,1021718,1021724,1021730,1021736,1021742,1021964,1021970,1021976,1021982,1021988,1022468,1022486,1022492,1022498,1022504,1022510,1022774,1023236,1023242,1023254,1023260,1023266,1023512,1023518,1035148,1035410,1036813,1036958,1051146,1051908,1051920,1052688,1052694,1052700,1053450,1053462,1053474,1054212,1054218,1054224,1054236,1054242,1054248,1054980,1054998,1055004,1055010,1055016,1055748,1055760,1055766,1055772,1056522,1056564,1069861,1070357,1070726,1083910,1084672,1084823,1085464,1085470,1085827,1085845,1085966,1086238,1087000,1087520,1087526,1087750,1088512,1089280,1089818,1115013,1115660,1116170,1116422,1116434,1116944,1117196,1117208,1117712,1117724,1117964,1118486,1118498,1118732,1118744,1118750,1118756,1119248,1119254,1119260,1119272,1119500,1119512,1120010,1120028,1120034]),
  (5,360,[1120040,1120268,1120274,1120280,1120298,1120772,1120778,1120784,1120790,1120796,1121540,1121546,1121810,1122308,1134470,1148682,1150218,1150224,1150992,1151766,1151772,1151778,1152528,1152540,1152552,1153284,1153302,1154052,1154070,1155600,1180672,1181192,1182728,1182740,1183508,1183744,1183756,1183768,1184548,1185032,1185050,1185056,1185280,1185812,1213190,1214468,1216004,1216262,1216784,1216802,1217546,1217564,1217570,1218308,1218320,1218332,1220636,1246986,1247760,1248516,1248522,1249296,1250052,1250064,1250820,1250832,1252386,1253160,1280270,1312772,1312784,1313552,1313792,1314308,1314326,1315076,1315334,1315856,1316864,1316888,1317404,1347588,1348362,1349136,1349154,1349928,1378816,1410308,1410314,1411088,1444356,1542672,1641744])]

def swept := sweep 0 grp0 ||| sweep 1 grp1 ||| sweep 2 grp2 ||| sweep 3 grp3 ||| sweep 4 grp4 ||| sweep 5 grp5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem finite_cover : ((swept ||| few ||| exempt) &&& required) = required := by
  decide +kernel

end SquareTransfer

namespace SquareTransfer

def Shape (d : ℕ) :=
  ∃ a b c e : ℕ, 3*b ≤ a ∧ c ≤ b ∧ e ≤ c ∧
    allowed.testBit (code4 a b c e) = true ∧ d = a^2+b^2+c^2+e^2

theorem shift_shape (ps : List GroupRow) (a x d : ℕ) (hx : x ≤ a) (hrx : a%6 = x%6)
    (ha : (gather (piece x) ps <<< (a*a)).testBit d = true) : Shape d := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, gather_bit] at ha
  obtain ⟨hd,⟨r,l,ws⟩,_,hr⟩ := ha
  simp only [piece] at hr
  split at hr
  next h =>
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨w,_,hw⟩ := (gather_bit _ _ _).mp hr
    simp only [remainder] at hw
    split at hw
    next good =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at good
      rw [single_bit] at hw
      refine ⟨a,w/16384,w/128%128,w%128,le_trans good.1.1.1 (le_trans h.2 hx),good.1.1.2,
        good.1.2,?_,?_⟩
      · rw [← h.1] at good
        simpa only [code4, Nat.mod_mod, hrx] using good.2
      · simp only [sq]
        omega
    · simp at hw
  · simp at hr

theorem sweep_bit (r : ℕ) (ps : List GroupRow) (d : ℕ) (h : (sweep r ps).testBit d = true) :
    Shape d := by
  obtain ⟨i,_,hi⟩ := (tab_bit _ _ _).mp h
  change ((if 60 ≤ i then gather (piece (360+r)) ps else gather (piece (6*i+r)) ps) <<<
    ((6*i+r)*(6*i+r))).testBit d = true at hi
  split at hi
  · exact shift_shape ps (6*i+r) (360+r) d (by omega) (by omega) hi
  · exact shift_shape ps (6*i+r) (6*i+r) d le_rfl rfl hi

theorem required_bit (d : ℕ) (hd : d < 1843200) (h6 : d^2%6 = 1) :
    required.testBit d = true := by
  have h : d%6 = 1 ∨ d%6 = 5 := by
    rw [sq, Nat.mul_mod] at h6
    have hm : d%6 < 6 := Nat.mod_lt d (by decide)
    interval_cases d%6 <;> simp_all
  have e : d = 3600*(d/3600) + d%3600 := by omega
  have f : d%3600 = 6*(d%3600/6)+d%6 := by omega
  unfold required
  conv => lhs; arg 2; rw [e]
  rw [pack_bit _ _ _ _ _ (by omega) (by omega)]
  conv => lhs; arg 2; rw [f]
  rw [pack_bit _ _ _ _ _ (by omega) (by omega)]
  rcases h with h|h <;> rw [h] <;> decide

theorem exempt_bit (d : ℕ) (h : exempt.testBit d = true) :
    d = 1 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 19 := by
  simp only [exempt, Nat.testBit_or, Bool.or_eq_true, single_bit] at h
  omega

theorem finite_cases (d : ℕ) (hd : d < 1843200) (h6 : d^2%6 = 1) :
    Shape d ∨ few.testBit d = true ∨ d = 1 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 19 := by
  have h := required_bit d hd h6
  rw [← finite_cover, Nat.testBit_and, Bool.and_eq_true] at h
  have t := h.1
  simp only [Nat.testBit_or, Bool.or_eq_true] at t
  rcases t with (h|h)|h
  · left
    simp only [swept, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ((((h|h)|h)|h)|h)|h <;> exact sweep_bit _ _ _ h
  · exact .inr (.inl h)
  · exact .inr (.inr (exempt_bit d h))

end SquareTransfer

namespace SquareTransfer

/- A homogeneous cone of quaternion multipliers. The vectors used to
interpolate are (1,0,0,0), (3,1,0,0), (3,1,1,0), (3,1,1,1). -/

abbrev Qu := ℤ × ℤ × ℤ × ℤ
def qnorm (q : Qu) :=
  q.1*q.1 + q.2.1*q.2.1 + q.2.2.1*q.2.2.1 + q.2.2.2*q.2.2.2
def rot (q : Qu) : Mat :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let e := q.2.2.2
  let d := qnorm q
  ((d-2*(c*c+e*e),2*(b*c-a*e),2*(b*e+a*c)),
   (2*(b*c+a*e),d-2*(b*b+e*e),2*(c*e-a*b)),
   (2*(b*e-a*c),2*(c*e+a*b),d-2*(b*b+c*c)))
def twist (k : ℕ) (q : Qu) : Mat :=
  if k = 0 then rot q else if k = 1 then tr (rot q) else
    let d := qnorm q
    ((d,0,0),(0,d,0),(0,0,d))

def unitRow (k : ℕ) : Vec :=
  let s : ℤ := if k%2 = 1 then 1 else -1
  if k < 2 then (s,0,0) else if k < 4 then (0,s,0) else (0,0,s)
def signed (k : ℕ) : Mat := (unitRow (k/36%6),unitRow (k/6%6),unitRow (k%6))
def action (k : ℕ) (q : Qu) :=
  comp (signed (k/216)) (comp (twist (k/46656) q) (signed k))

def qw (i : Bool) : Vec := if i then (1,2,-1) else (1,0,1)
def form (k : ℕ) (u v : Vec) (q : Qu) := dot u (mulV (twist k q) v)
def param (x y z w : ℤ) : Qu := (x+3*(y+z+w),y+z+w,z+w,w)

def coneTest (f : Qu → ℤ) :=
  let a := f (1,0,0,0)
  let b := f (3,1,0,0)
  let c := f (3,1,1,0)
  let e := f (3,1,1,1)
  decide (0 ≤ a) && decide (0 ≤ b) && decide (0 ≤ c) && decide (0 ≤ e) &&
    decide (a+b ≤ f (4,1,0,0)) && decide (a+c ≤ f (4,1,1,0)) &&
    decide (a+e ≤ f (4,1,1,1)) && decide (b+c ≤ f (6,2,1,0)) &&
    decide (b+e ≤ f (6,2,1,1)) && decide (c+e ≤ f (6,2,2,1))

def rayTest (k : ℕ) (i : Bool) (r : Vec) :=
  coneTest (form (k/46656) (mulV (tr (signed (k/216))) (qw i)) (mulV (signed k) r))
def sideTest (k : ℕ) (i : Bool) :=
  rayTest k i (1,0,0) && rayTest k i (1,1,0) && rayTest k i (1,1,1)
def actionTest (k : ℕ) :=
  gram 1 (signed (k/216)) && gram 1 (signed k) && sideTest k false && sideTest k true

def repr4 (i : ℕ) : Qu := ((i/216:ℕ),(i/36%6:ℕ),(i/6%6:ℕ),(i%6:ℕ))
def actions : List ℕ := [3472,3532,6935,6945,11345,12586,12596,13444,14827,20812,20882,24344,25546,25556,25606,28710,29891,31692,33772,33842,33878,39345,40741,40747,40807,41569,42851,42921,52298,52368,57950,59242,59302,60186,61397,63088,63148,63218,67488,67548,67584,70871,72262,72263,72333,75250,76663,78208,78218,78224,79626,79686,80448,86125,87317,87327,87397,88311,89587,105899,106115,106763,108059,108275,118859,119075,126419,134195]
def shapeTest (i : ℕ) (ks : List ℕ) :=
  full (gather (fun k => if k ∈ actions then hits (action k (repr4 i)) else 0) ks)
def certify := gather fun p : ℕ × List ℕ =>
  if shapeTest p.1 p.2 then 1 <<< p.1 else 0

end SquareTransfer

namespace SquareTransfer

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem action_check : actions.all actionTest = true := by
  decide +kernel

def charts := certify [
  (13,[105899,106763,108275,12596,13444,6945,119075,52368,63088,78218,126419,67548,40747,33842,52298,20882,79626,63148,20812,79686]),
  (29,[105899,106763,108275,12596,13444,6945,119075,52368,63088,78218,126419,67548,40747,33842,52298,20882,79626,63148,20812,79686]),
  (48,[105899,106763,108275,12596,24344,72333,20882,89587,3472,118859,126419,67548,33842,134195,52368,3532,67584,79686,52298,63148,106115,6935]),
  (59,[105899,106763,108275,3532,57950,6945,126419,61397,118859,25556,33772,52368,67488,72333,40807,59302,6935,11345,25606,72263]),
  (199,[105899,106763,108275,3532,57950,6945,126419,61397,118859,25556,33772,52368,67488,72333,40807,59302,6935,11345,25606,72263]),
  (204,[105899,106763,108275,12596,24344,72333,20882,89587,3472,118859,126419,67548,33842,134195,52368,3532,67584,79686,52298,63148,106115,6935]),
  (220,[105899,106763,108275,59302,25556,67488,87317,119075,134195,3532,52368,57950,13444,40807,6935,106115,108059,86125,6945]),
  (225,[105899,106763,108275,57950,12596,20812,119075,3532,42921,25556,12586,33842,134195,67548,78208,108059,60186,106115,6935,24344,72333]),
  (235,[105899,106763,108275,57950,59302,33842,119075,52368,42921,106115,3472,59242,6945,52298,87317,40747,79626,134195,11345,118859]),
  (239,[105899,106763,108275,3532,13444,42921,119075,6945,134195,25606,40741,106115,63148,25556,78208,61397,25546,29891,78218,60186]),
  (240,[105899,106763,108275,57950,118859,126419,3532,33772,119075,134195,3472,67548,106115,72262,72333,67488,12596,52368,6935,25556,108059,12586,6945]),
  (255,[105899,106763,108275,63218,20812,31692,119075,3532,134195,67584,33772,106115,78218,33842,108059,57950,25556,6945,118859,52298,13444,40741]),
  (262,[105899,106763,108275,3532,78208,79686,134195,12586,40741,20812,59302,61397,67548,87317,119075,40807,108059,126419,6945,106115,52298,52368,67584]),
  (270,[105899,106763,108275,63218,31692,80448,119075,3532,87327,106115,79626,126419,57950,3472,20882,108059,118859,134195,70871,87397,33878,13444,6945,87317]),
  (277,[105899,106763,108275,3532,63148,70871,25606,67584,59302,119075,33842,42851,134195,106115,12586,40741,87397,52298,40807,61397]),
  (281,[105899,106763,108275,12596,63218,63148,25606,118859,12586,25546,119075,11345,134195,72262,106115,29891,52298,13444,61397,76663,3472,52368]),
  (286,[105899,106763,108275,3532,31692,87327,119075,78218,76663,89587,12596,126419,57950,60186,61397,28710,118859,87397,52298,39345]),
  (299,[105899,106763,108275,57950,24344,3472,12586,72263,134195,52298,119075,87327,78208,40747,20812,118859,11345,25546,25606,67488]),
  (314,[105899,106763,108275,24344,118859,126419,11345,60186,70871,119075,3472,57950,72263,25606,106115,52298,52368,25546,78208,134195,25556,87317,108059,72333,40807]),
  (319,[105899,106763,108275,13444,63218,52298,12586,79626,3472,118859,119075,3532,70871,39345,106115,67488,126419,6945,87327,14827]),
  (329,[105899,106763,108275,3532,20812,25606,63148,67584,33772,119075,33842,61397,29891,134195,59302,52298,88311,106115,108059,6945,40741]),
  (330,[105899,106763,108275,57950,31692,80448,119075,3532,42921,106115,79626,87397,3472,52298,118859,126419,78224,108059,52368,134195,12586,6935,42851]),
  (346,[105899,106763,108275,59302,78218,40741,40807,126419,3532,119075,52368,13444,61397,87327,6935,86125,79686,108059,67488,118859,134195,14827,87317]),
  (354,[105899,106763,108275,12596,80448,87397,40741,118859,11345,33772,33878,79686,134195,3472,13444,75250,63148,106115,119075,12586,72263,67548]),
  (360,[105899,106763,108275,63218,118859,126419,3532,78208,119075,134195,3472,67548,106115,12586,67488,72262,6945,72263,20812,25556,78218]),
  (367,[105899,106763,108275,3532,118859,3472,59242,78224,126419,72263,119075,12596,29891,57950,79626,106115,134195,12586,42851,11345]),
  (371,[105899,106763,108275,57950,12596,75250,119075,72263,3472,59242,12586,14827,61397,40747,25546,33842,106115,59302,118859]),
  (374,[105899,106763,108275,57950,118859,126419,11345,70871,67584,119075,12586,12596,6945,79626,106115,59242,59302,67488,42921,134195,6935,78208,42851]),
  (391,[105899,106763,108275,3532,13444,52298,118859,3472,70871,40747,59302,57950,41569,126419,12596,67548,106115,25546,25606,20812,87317]),
  (404,[105899,106763,108275,24344,31692,80448,119075,52368,134195,33878,88311,89587,12596,3532,25546,13444,106115,108059,118859,40807]),
  (406,[105899,106763,108275,63088,80448,42921,119075,6945,134195,79686,40741,89587,3472,13444,70871,29891,108059,11345,78208,33878,118859,24344,67548]),
  (409,[105899,106763,108275,63218,20812,86125,119075,3532,134195,67584,28710,76663,52368,61397,87327,57950,106115,108059,72333]),
  (414,[105899,106763,108275,3532,31692,87317,78208,89587,12586,40741,87397,106115,134195,118859,60186,3472,57950,119075,13444,70871,6935,78218,78224]),
  (430,[105899,106763,108275,63218,86125,87397,6945,40741,118859,126419,60186,78218,13444,31692,87327,134195,67584,106115,11345,67488,79686]),
  (447,[105899,106763,108275,57950,12596,80448,119075,3532,42921,106115,12586,72262,3472,118859,79626,126419,108059,24344,25556,33842,52298,20882,33772]),
  (452,[105899,106763,108275,59302,61397,70871,76663,40741,42851,42921,13444,20812,86125,126419,67584,79626,78224,40807,106115,108059,118859,52298,87317]),
  (454,[105899,106763,108275,3532,13444,52298,67584,87397,33772,79686,63218,33842,126419,61397,29891,70871,31692,6945,25556,78208,40741]),
  (484,[105899,106763,108275,63218,24344,29891,79626,25546,11345,78208,87317,126419,59302,60186,75250,87327]),
  (499,[105899,106763,108275,12596,6945,24344,126419,25546,118859,25556,78208,52368,67488,72333,59302,6935,67584,106115,12586,40807]),
  (512,[105899,106763,108275,3532,12596,13444,119075,57950,59302,70871,106115,52298,87397,126419,61397,78218,67584,33772,72262]),
  (517,[105899,106763,108275,57950,12596,61397,119075,59302,118859,134195,3472,12586,79626,106115,59242,87317,13444,40747,14827,52368,39345]),
  (521,[105899,106763,108275,3532,13444,118859,126419,59242,3472,12586,40741,119075,87317,106115,134195,12596,61397,87327,40747,11345,52298,52368,40807]),
  (536,[105899,106763,108275,3532,57950,70871,59302,67584,87397,52298,12596,63218,31692,61397,72263,6945,76663,40741,42851,106115,11345]),
  (542,[105899,106763,108275,59302,29891,33842,119075,52368,42921,106115,40747,52298,86125,13444,20812,108059,134195,63148,79626,41569,118859,3532,33878,42851]),
  (544,[105899,106763,108275,3532,20812,42921,119075,6945,134195,20882,40741,106115,11345,72333,118859,61397,108059,126419,60186,29891,57950,59242,67488,67584,80448]),
  (564,[105899,106763,108275,12596,75250,80448,119075,72263,134195,12586,28710,106115,79626,52368,52298,13444,20812,67548,3472,63088,67488,67584]),
  (584,[105899,106763,108275,13444,63218,86125,80448,119075,33842,106115,3472,52298,63148,87397,72262,20882,118859,14827]),
  (589,[105899,106763,108275,57950,6945,24344,20812,31692,118859,119075,126419,52368,25546,78208,33772,42851]),
  (593,[105899,106763,108275,63088,42921,12586,3472,59242,89587,72333,6935,31692,67548,79626,33878,20882,88311,11345,29891,57950,6945,24344,78224,40807]),
  (594,[105899,106763,108275,3532,31692,6935,52298,70871,106115,119075,13444,72263,79626,118859,126419,134195,57950,25556,11345,67584,78208,78224,87397]),
  (605,[105899,106763,108275,61397,63218,86125,119075,126419,118859,12586,87317,67548,3532,78208,39345,106115,72263,57950,3472,52298,14827,72333,78218]),
  (610,[105899,106763,108275,12596,24344,31692,119075,126419,59302,25556,106115,52368,67488,33842,70871,40747,40741,118859,52298,13444,40807]),
  (619,[105899,106763,108275,57950,72263,126419,59302,79626,118859,6935,72333,67488,78208,79686,25556,42921,3532,12586,42851,108059,6945,20882]),
  (626,[105899,106763,108275,3532,24344,70871,59302,78224,42851,20882,12596,63218,29891,3472,119075,72333,12586,6935,25556,89587,108059,118859,126419]),
  (628,[105899,106763,108275,12596,75250,31692,119075,126419,3532,78218,59302,25546,72263,106115,12586,59242,20882,3472,6935,6945,72333,86125]),
  (638,[105899,106763,108275,3532,63218,79626,126419,57950,52368,41569,119075,59302,78218,87327,72263,40747,3472,12586,52298,87317,40741]),
  (650,[105899,106763,108275,57950,118859,126419,3532,78208,119075,134195,3472,52368,106115,52298,6935,67488,6945,25556,72263,78218,79626,13444]),
  (652,[105899,106763,108275,57950,118859,126419,3532,78208,119075,134195,3472,52368,106115,52298,6935,67488,6945,25556,72263,78218,79626,13444]),
  (657,[105899,106763,108275,3532,33842,3472,79626,119075,126419,67548,52298,72263,106115,11345,63148,78218,134195,63218,78208,60186]),
  (660,[105899,106763,108275,3532,25556,78208,33772,119075,134195,52368,63088,13444,63218,63148,72333,106115,108059,72263,3472,6945]),
  (667,[105899,106763,108275,57950,52298,118859,3472,60186,67584,126419,72263,79626,13444,20812,70871,31692,52368,78224,3532,6935,106115,25556]),
  (671,[105899,106763,108275,57950,52298,118859,3472,60186,67584,126419,72263,79626,13444,20812,70871,31692,52368,78224,3532,6935,106115,25556]),
  (672,[105899,106763,108275,3532,25556,78208,33772,119075,134195,52368,63088,13444,63218,63148,72333,106115,108059,72263,3472,6945]),
  (681,[105899,106763,108275,3532,33842,3472,79626,119075,126419,67548,52298,72263,106115,11345,63148,78218,134195,63218,78208,60186]),
  (702,[105899,106763,108275,6945,79686,40741,89587,118859,33772,134195,11345,70871,25556,78208,78224,106115,13444,52298,108059,6935]),
  (724,[105899,106763,108275,3532,25556,78208,33772,119075,134195,52368,25546,61397,29891,25606,72333,106115,108059,72263,3472,40747]),
  (729,[105899,106763,108275,12596,52298,118859,3472,6935,52368,72263,126419,119075,67488,33772,42851,106115,3532,6945,79626,11345,87317,40741]),
  (744,[105899,106763,108275,12596,118859,126419,3532,87317,119075,134195,3472,52368,106115,52298,6935,67488,6945,25556,72263,79626,87327,20812]),
  (764,[105899,106763,108275,6945,40741,79686,89587,134195,119075,20812,67548,59302,126419,78224,61397,80448,108059,31692,33878,118859,57950,63088]),
  (790,[105899,106763,108275,6945,40741,79686,89587,134195,119075,20812,67548,59302,126419,78224,61397,80448,108059,31692,33878,118859,57950,63088]),
  (794,[105899,106763,108275,3532,25556,78208,33772,119075,134195,52368,25546,61397,29891,25606,72333,106115,108059,72263,3472,40747]),
  (804,[105899,106763,108275,12596,118859,126419,3532,87317,119075,134195,3472,52368,106115,52298,6935,67488,6945,25556,72263,79626,87327,20812]),
  (825,[105899,106763,108275,12596,52298,118859,3472,6935,52368,72263,126419,119075,67488,33772,42851,106115,3532,6945,79626,11345,87317,40741]),
  (846,[105899,106763,108275,6945,79686,40741,89587,118859,33772,134195,11345,70871,25556,78208,78224,106115,13444,52298,108059,6935]),
  (884,[105899,106763,108275,3532,13444,52298,67584,87397,33772,79686,63218,33842,126419,61397,29891,70871,31692,6945,25556,78208,40741]),
  (886,[105899,106763,108275,59302,61397,70871,76663,40741,42851,42921,13444,20812,86125,126419,67584,79626,78224,40807,106115,108059,118859,52298,87317]),
  (891,[105899,106763,108275,57950,12596,80448,119075,3532,42921,106115,12586,72262,3472,118859,79626,126419,108059,24344,25556,33842,52298,20882,33772]),
  (916,[105899,106763,108275,3532,63218,79626,126419,57950,52368,41569,119075,59302,78218,87327,72263,40747,3472,12586,52298,87317,40741]),
  (926,[105899,106763,108275,12596,75250,31692,119075,126419,3532,78218,59302,25546,72263,106115,12586,59242,20882,3472,6935,6945,72333,86125]),
  (928,[105899,106763,108275,3532,24344,70871,59302,78224,42851,20882,12596,63218,29891,3472,119075,72333,12586,6935,25556,89587,108059,118859,126419]),
  (935,[105899,106763,108275,57950,72263,126419,59302,79626,118859,6935,72333,67488,78208,79686,25556,42921,3532,12586,42851,108059,6945,20882]),
  (944,[105899,106763,108275,12596,24344,31692,119075,126419,59302,25556,106115,52368,67488,33842,70871,40747,40741,118859,52298,13444,40807]),
  (949,[105899,106763,108275,61397,63218,86125,119075,126419,118859,12586,87317,67548,3532,78208,39345,106115,72263,57950,3472,52298,14827,72333,78218]),
  (954,[105899,106763,108275,3532,31692,6935,52298,70871,106115,119075,13444,72263,79626,118859,126419,134195,57950,25556,11345,67584,78208,78224,87397]),
  (961,[105899,106763,108275,63088,42921,12586,3472,59242,89587,72333,6935,31692,67548,79626,33878,20882,88311,11345,29891,57950,6945,24344,78224,40807]),
  (965,[105899,106763,108275,57950,6945,24344,20812,31692,118859,119075,126419,52368,25546,78208,33772,42851]),
  (970,[105899,106763,108275,13444,63218,86125,80448,119075,33842,106115,3472,52298,63148,87397,72262,20882,118859,14827]),
  (974,[105899,106763,108275,3532,20812,42921,119075,6945,134195,20882,40741,106115,11345,72333,118859,61397,108059,126419,60186,29891,57950,59242,67488,67584,80448]),
  (976,[105899,106763,108275,59302,29891,33842,119075,52368,42921,106115,40747,52298,86125,13444,20812,108059,134195,63148,79626,41569,118859,3532,33878,42851]),
  (984,[105899,106763,108275,12596,75250,80448,119075,72263,134195,12586,28710,106115,79626,52368,52298,13444,20812,67548,3472,63088,67488,67584]),
  (1018,[105899,106763,108275,3532,57950,70871,59302,67584,87397,52298,12596,63218,31692,61397,72263,6945,76663,40741,42851,106115,11345]),
  (1033,[105899,106763,108275,3532,13444,118859,126419,59242,3472,12586,40741,119075,87317,106115,134195,12596,61397,87327,40747,11345,52298,52368,40807]),
  (1037,[105899,106763,108275,57950,12596,61397,119075,59302,118859,134195,3472,12586,79626,106115,59242,87317,13444,40747,14827,52368,39345]),
  (1042,[105899,106763,108275,3532,12596,13444,119075,57950,59302,70871,106115,52298,87397,126419,61397,78218,67584,33772,72262]),
  (1055,[105899,106763,108275,12596,6945,24344,126419,25546,118859,25556,78208,52368,67488,72333,59302,6935,67584,106115,12586,40807]),
  (1070,[105899,106763,108275,63218,24344,29891,79626,25546,11345,78208,87317,126419,59302,60186,75250,87327]),
  (1082,[105899,106763,108275,59302,25556,67488,87317,119075,134195,3532,52368,57950,13444,40807,6935,106115,108059,86125,6945]),
  (1092,[105899,106763,108275,57950,118859,126419,3532,33772,119075,134195,3472,67548,106115,72262,72333,67488,12596,52368,6935,25556,108059,12586,6945]),
  (1099,[105899,106763,108275,3532,13444,42921,119075,6945,134195,25606,40741,106115,63148,25556,78208,61397,25546,29891,78218,60186]),
  (1103,[105899,106763,108275,57950,59302,33842,119075,52368,42921,106115,3472,59242,6945,52298,87317,40747,79626,134195,11345,118859]),
  (1113,[105899,106763,108275,57950,12596,20812,119075,3532,42921,25556,12586,33842,134195,67548,78208,108059,60186,106115,6935,24344,72333]),
  (1124,[105899,106763,108275,63218,86125,87397,6945,40741,118859,126419,60186,78218,13444,31692,87327,134195,67584,106115,11345,67488,79686]),
  (1134,[105899,106763,108275,3532,31692,87317,78208,89587,12586,40741,87397,106115,134195,118859,60186,3472,57950,119075,13444,70871,6935,78218,78224]),
  (1145,[105899,106763,108275,63218,20812,86125,119075,3532,134195,67584,28710,76663,52368,61397,87327,57950,106115,108059,72333]),
  (1148,[105899,106763,108275,63088,80448,42921,119075,6945,134195,79686,40741,89587,3472,13444,70871,29891,108059,11345,78208,33878,118859,24344,67548]),
  (1150,[105899,106763,108275,24344,31692,80448,119075,52368,134195,33878,88311,89587,12596,3532,25546,13444,106115,108059,118859,40807]),
  (1152,[105899,106763,108275,63218,118859,126419,3532,78208,119075,134195,3472,67548,106115,12586,67488,72262,6945,72263,20812,25556,78218]),
  (1163,[105899,106763,108275,3532,13444,52298,118859,3472,70871,40747,59302,57950,41569,126419,12596,67548,106115,25546,25606,20812,87317]),
  (1180,[105899,106763,108275,57950,118859,126419,11345,70871,67584,119075,12586,12596,6945,79626,106115,59242,59302,67488,42921,134195,6935,78208,42851]),
  (1183,[105899,106763,108275,57950,12596,75250,119075,72263,3472,59242,12586,14827,61397,40747,25546,33842,106115,59302,118859]),
  (1187,[105899,106763,108275,3532,118859,3472,59242,78224,126419,72263,119075,12596,29891,57950,79626,106115,134195,12586,42851,11345]),
  (1189,[105899,106763,108275,3532,20812,25606,63148,67584,33772,119075,33842,61397,29891,134195,59302,52298,88311,106115,108059,6945,40741]),
  (1194,[105899,106763,108275,12596,80448,87397,40741,118859,11345,33772,33878,79686,134195,3472,13444,75250,63148,106115,119075,12586,72263,67548]),
  (1208,[105899,106763,108275,59302,78218,40741,40807,126419,3532,119075,52368,13444,61397,87327,6935,86125,79686,108059,67488,118859,134195,14827,87317]),
  (1218,[105899,106763,108275,57950,31692,80448,119075,3532,42921,106115,79626,87397,3472,52298,118859,126419,78224,108059,52368,134195,12586,6935,42851]),
  (1235,[105899,106763,108275,13444,63218,52298,12586,79626,3472,118859,119075,3532,70871,39345,106115,67488,126419,6945,87327,14827]),
  (1240,[105899,106763,108275,24344,118859,126419,11345,60186,70871,119075,3472,57950,72263,25606,106115,52298,52368,25546,78208,134195,25556,87317,108059,72333,40807]),
  (1255,[105899,106763,108275,57950,24344,3472,12586,72263,134195,52298,119075,87327,78208,40747,20812,118859,11345,25546,25606,67488]),
  (1263,[105899,106763,108275,63218,20812,31692,119075,3532,134195,67584,33772,106115,78218,33842,108059,57950,25556,6945,118859,52298,13444,40741]),
  (1268,[105899,106763,108275,3532,31692,87327,119075,78218,76663,89587,12596,126419,57950,60186,61397,28710,118859,87397,52298,39345]),
  (1273,[105899,106763,108275,12596,63218,63148,25606,118859,12586,25546,119075,11345,134195,72262,106115,29891,52298,13444,61397,76663,3472,52368]),
  (1277,[105899,106763,108275,3532,63148,70871,25606,67584,59302,119075,33842,42851,134195,106115,12586,40741,87397,52298,40807,61397]),
  (1278,[105899,106763,108275,63218,31692,80448,119075,3532,87327,106115,79626,126419,57950,3472,20882,108059,118859,134195,70871,87397,33878,13444,6945,87317]),
  (1292,[105899,106763,108275,3532,78208,79686,134195,12586,40741,20812,59302,61397,67548,87317,119075,40807,108059,126419,6945,106115,52298,52368,67584])
  ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem chart_check : charts = allowed := by
  decide +kernel

end SquareTransfer

namespace SquareTransfer

theorem twist_norm (k : ℕ) (q : Qu) (v : Vec) :
    norm3 (mulV (twist k q) v) = qnorm q ^ 2 * norm3 v := by
  unfold twist
  split
  · simp only [norm3, mulV, dot, rot, qnorm]
    ring
  split <;> simp only [norm3, mulV, dot, tr, rot, qnorm] <;> ring

theorem action_norm (k : ℕ) (q : Qu) (v : Vec) (h : actionTest k = true) :
    norm3 (mulV (action k q) v) = qnorm q ^ 2 * norm3 v := by
  simp only [actionTest, Bool.and_eq_true] at h
  rw [action, comp_mul, comp_mul, norm_mul _ _ h.1.1.1, twist_norm, norm_mul _ _ h.1.1.2]
  ring

def expand4 (f : Qu → ℤ) (x y z w : ℤ) :=
  let a := f (1,0,0,0)
  let b := f (3,1,0,0)
  let c := f (3,1,1,0)
  let e := f (3,1,1,1)
  x^2*a + y^2*b + z^2*c + w^2*e +
    x*y*(f (4,1,0,0) - (a+b)) + x*z*(f (4,1,1,0) - (a+c)) +
    x*w*(f (4,1,1,1) - (a+e)) + y*z*(f (6,2,1,0) - (b+c)) +
    y*w*(f (6,2,1,1) - (b+e)) + z*w*(f (6,2,2,1) - (c+e))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem expansion (k : ℕ) (u v : Vec) (x y z w : ℤ) :
    form k u v (param x y z w) = expand4 (form k u v) x y z w := by
  by_cases h : k = 0
  · simp only [expand4, form, twist, h, ↓reduceIte, rot, param, qnorm, mulV, dot]
    ring
  by_cases g : k = 1
  · subst k
    simp only [expand4, form, twist, one_ne_zero, ↓reduceIte, tr, rot, param, qnorm, mulV, dot]
    ring
  simp only [expand4, form, twist, h, g, ↓reduceIte, param, qnorm, mulV, dot]
  ring

theorem expand_nonneg (f : Qu → ℤ) (h : coneTest f = true) (x y z w : ℤ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ expand4 f x y z w := by
  simp only [coneTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,he⟩,hab⟩,hac⟩,hae⟩,hbc⟩,hbe⟩,hce⟩ := h
  unfold expand4
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg x) ha)
    (mul_nonneg (sq_nonneg y) hb)) (mul_nonneg (sq_nonneg z) hc)) (mul_nonneg (sq_nonneg w) he))
    (mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hab)))
    (mul_nonneg (mul_nonneg hx hz) (sub_nonneg.mpr hac)))
    (mul_nonneg (mul_nonneg hx hw) (sub_nonneg.mpr hae)))
    (mul_nonneg (mul_nonneg hy hz) (sub_nonneg.mpr hbc)))
    (mul_nonneg (mul_nonneg hy hw) (sub_nonneg.mpr hbe)))
    (mul_nonneg (mul_nonneg hz hw) (sub_nonneg.mpr hce))

theorem dot_wall (m : Mat) (i : Bool) (r : Vec) :
    dot (wall m i) r = dot (qw i) (mulV m r) := by
  cases i <;> simp only [wall, qw, left, right, mix, mulV, dot, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem dot_tr (m : Mat) (x y : Vec) : dot x (mulV m y) = dot (mulV (tr m) x) y := by
  simp only [dot, mulV, tr]
  ring

theorem ray_nonneg (k : ℕ) (i : Bool) (r : Vec) (h : rayTest k i r = true)
    (a b c e : ℤ) (ha : 3*b ≤ a) (hb : c ≤ b) (hc : e ≤ c) (he : 0 ≤ e) :
    0 ≤ dot (wall (action k (a,b,c,e)) i) r := by
  rw [dot_wall, action, comp_mul, comp_mul, dot_tr (signed (k/216))]
  let u := mulV (tr (signed (k/216))) (qw i)
  let v := mulV (signed k) r
  change 0 ≤ form (k/46656) u v (a,b,c,e)
  rw [show (a,b,c,e) = param (a-3*b) (b-c) (c-e) e by
    ext <;> simp only [param] <;> omega, expansion]
  exact expand_nonneg _ h _ _ _ _ (by omega) (by omega) (by omega) he

theorem chamber (x : Vec) (s t u : ℤ) (hst : t ≤ s) (htu : u ≤ t) (hu : 0 ≤ u)
    (h1 : 0 ≤ dot x (1,0,0)) (h2 : 0 ≤ dot x (1,1,0)) (h3 : 0 ≤ dot x (1,1,1)) :
    0 ≤ dot x (s,t,u) := by
  have h := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hst) h1)
    (mul_nonneg (sub_nonneg.mpr htu) h2)) (mul_nonneg hu h3)
  simp only [dot] at h ⊢
  linarith only [h]

theorem action_pos (k : ℕ) (h : actionTest k = true) (i : Bool)
    (a b c e : ℤ) (ha : 3*b ≤ a) (hb : c ≤ b) (hc : e ≤ c) (he : 0 ≤ e)
    (s t u : ℤ) (hst : t ≤ s) (htu : u ≤ t) (hu : 0 ≤ u) :
    0 ≤ dot (wall (action k (a,b,c,e)) i) (s,t,u) := by
  simp only [actionTest, Bool.and_eq_true] at h
  have good : sideTest k i = true := by cases i; exact h.1.2; exact h.2
  simp only [sideTest, Bool.and_eq_true] at good
  exact chamber _ s t u hst htu hu (ray_nonneg _ _ _ good.1.1 a b c e ha hb hc he)
    (ray_nonneg _ _ _ good.1.2 a b c e ha hb hc he)
    (ray_nonneg _ _ _ good.2 a b c e ha hb hc he)

end SquareTransfer

namespace SquareTransfer

/- Squares and twice the mixed products modulo 12 depend only on q modulo 6. -/

def eqQ (q r : Qu) := q.1 ≡ r.1 [ZMOD 6] ∧ q.2.1 ≡ r.2.1 [ZMOD 6] ∧
  q.2.2.1 ≡ r.2.2.1 [ZMOD 6] ∧ q.2.2.2 ≡ r.2.2.2 [ZMOD 6]
def eqM (m n : Mat) := eqV 12 m.1 n.1 ∧ eqV 12 m.2.1 n.2.1 ∧ eqV 12 m.2.2 n.2.2

theorem eqQ_repr (a b c e : ℕ) :
    eqQ (repr4 (code4 a b c e)) (a,b,c,e) := by
  simp only [eqQ, repr4, code4, Int.ModEq]
  omega

theorem msq {x y : ℤ} (h : x ≡ y [ZMOD 6]) : x*x ≡ y*y [ZMOD 12] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨k,hk⟩ := h
  exact ⟨k*(x+3*k), by rw [show y = x+6*k by omega]; ring⟩

theorem twice {x y : ℤ} (h : x ≡ y [ZMOD 6]) : 2*x ≡ 2*y [ZMOD 12] := by
  unfold Int.ModEq at h ⊢
  omega

theorem twist_congr (k : ℕ) {q r : Qu} (h : eqQ q r) : eqM (twist k q) (twist k r) := by
  obtain ⟨a,b,c,e⟩ := h
  have d : qnorm q ≡ qnorm r [ZMOD 12] :=
    (((msq a).add (msq b)).add (msq c)).add (msq e)
  have g : eqM (rot q) (rot r) :=
    ⟨⟨d.sub (twice ((c.mul c).add (e.mul e))),twice ((b.mul c).sub (a.mul e)),
       twice ((b.mul e).add (a.mul c))⟩,
     ⟨twice ((b.mul c).add (a.mul e)),d.sub (twice ((b.mul b).add (e.mul e))),
       twice ((c.mul e).sub (a.mul b))⟩,
     ⟨twice ((b.mul e).sub (a.mul c)),twice ((c.mul e).add (a.mul b)),
       d.sub (twice ((b.mul b).add (c.mul c)))⟩⟩
  unfold twist
  split
  · exact g
  split
  · exact ⟨⟨g.1.1,g.2.1.1,g.2.2.1⟩,⟨g.1.2.1,g.2.1.2.1,g.2.2.2.1⟩,
      ⟨g.1.2.2,g.2.1.2.2,g.2.2.2.2⟩⟩
  · exact ⟨⟨d,rfl,rfl⟩,⟨rfl,d,rfl⟩,⟨rfl,rfl,d⟩⟩

theorem mul_congr {m n : Mat} {u v : Vec} (h : eqM m n) (g : eqV 12 u v) :
    eqV 12 (mulV m u) (mulV n v) :=
  ⟨dot_congr h.1 g,dot_congr h.2.1 g,dot_congr h.2.2 g⟩

theorem action_congr (k : ℕ) {q r : Qu} (h : eqQ q r) (v : Vec) :
    eqV 12 (mulV (action k q) v) (mulV (action k r) v) := by
  simp only [action, comp_mul]
  exact mul_congr ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩
    (mul_congr (twist_congr _ h) ⟨rfl,rfl,rfl⟩)

theorem pass_image (m : Mat) (v : Vec) :
    passes m v ↔
      let y := mulV m v
      (y.1+y.2.2)%3 = 2 ∧ (y.1-y.2.1-y.2.2)%3 = 0 ∧ (y.1+2*y.2.1-y.2.2)%4 = 1 := by
  have L : dot (left m) v = (mulV m v).1 + (mulV m v).2.2 := by
    simp only [left, mix, dot, mulV]
    ring
  have W : dot (middle m) v = (mulV m v).1 - (mulV m v).2.1 - (mulV m v).2.2 := by
    simp only [middle, mix, dot, mulV]
    ring
  have V : dot (right m) v = (mulV m v).1 + 2*(mulV m v).2.1 - (mulV m v).2.2 := by
    simp only [right, mix, dot, mulV]
    ring
  rw [passes, L, W, V]

theorem passes_congr (k : ℕ) {q r : Qu} (h : eqQ q r) (v : Vec)
    (g : passes (action k q) v) : passes (action k r) v := by
  have e := action_congr k h v
  rw [pass_image] at g ⊢
  simp only [eqV, Int.ModEq] at e
  dsimp only at g ⊢
  omega

end SquareTransfer

/- Application of the quaternion criterion to arbitrary integer input triples. -/

namespace SquareTransfer

theorem certified_shape (ps : List (ℕ × List ℕ)) (i : ℕ)
    (hi : (certify ps).testBit i = true) (v : Vec) (hv : norm3 v % 12 = 2) :
    ∃ k, actionTest k = true ∧ passes (action k (repr4 i)) v := by
  obtain ⟨⟨j,ks⟩,_,hj⟩ := (gather_bit _ _ _).mp hi
  dsimp only at hj
  split at hj
  next g =>
    obtain rfl := (single_bit j i).mp hj
    have b := full_bit _ v hv g
    obtain ⟨k,_,hk⟩ := (gather_bit _ _ _).mp b
    split at hk
    next hm =>
      exact ⟨k, List.all_eq_true.mp action_check k hm, hits_bit _ _ hk⟩
    · simp at hk
  · simp at hj

theorem shape_transfer (d : ℕ) (h : Shape d) : Transfer d := by
  obtain ⟨a,b,c,e,ha,hb,hc,hi,hd⟩ := h
  intro s t u hst htu hu hv
  rw [← chart_check] at hi
  obtain ⟨k,hk,hr⟩ := certified_shape _ _ hi (s,t,u) hv
  refine ⟨action k (a,b,c,e), ?_, passes_congr k (eqQ_repr a b c e) _ hr, ?_⟩
  · have eq : qnorm (a,b,c,e) = (d:ℤ) := by
      rw [hd]
      simp only [qnorm, sq, Nat.cast_add, Nat.cast_mul]
    rw [action_norm _ _ _ hk, eq]
  · intro i
    exact action_pos k hk i _ _ _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hc) (by omega) s t u hst htu hu

/-- A complete bounded test on d. The result itself quantifies over all
ordered inputs of norm 2 modulo 12, with no size bound on those inputs. -/
theorem bounded_transfer (d : ℕ) (hd : d < 1843200) (h6 : d^2%6 = 1)
    (h1 : d ≠ 1) (h5 : d ≠ 5) (h11 : d ≠ 11) : Transfer d := by
  rcases finite_cases d hd h6 with h | h | h | h | h | h | h
  · exact shape_transfer d h
  · exact few_transfer d h
  · contradiction
  · contradiction
  · exact h.symm ▸ seven_transfer
  · contradiction
  · exact h.symm ▸ nineteen_transfer

end SquareTransfer

/- Passage from the integer certificate to the exact counting function. -/

namespace SquareTransfer

theorem from_image (n : ℕ) (m : Mat) (v : Vec)
    (hn : norm3 (mulV m v) = 12*(n:ℤ)+2) (hp : passes m v)
    (hw : ∀ i, 0 ≤ dot (wall m i) v) : 0 < OeisA160324.a n := by
  rw [pass_image] at hp
  have hL := hw false
  have hV := hw true
  rw [dot_wall] at hL hV
  generalize mulV m v = y at hn hp hL hV
  obtain ⟨A,B,C⟩ := y
  simp only [qw, Bool.false_eq_true, ↓reduceIte, norm3, dot] at hL hV hn
  dsimp only at hp
  have par (x : ℤ) : (x*x)%2 = x%2 := by
    rw [Int.mul_emod]
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have p := par A
  have q := par B
  have r := par C
  exact from_cubic n A B C (by simpa only [sq] using hn) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem of_transfer (d n : ℕ) (ht : Transfer d) (h : d^2 ∣ 6*n+1) :
    0 < OeisA160324.a n := by
  obtain ⟨m,_,hm,he⟩ := square_quotient d n h
  obtain ⟨s,t,u,_,hst,htu,hu,hn⟩ := seed_ordered m hm
  have hv : norm3 (s,t,u) = 2*(m:ℤ) := by simpa only [norm3, dot, sq] using hn
  obtain ⟨M,hM,hp,hw⟩ := ht s t u hst htu hu (by omega)
  have hh : 6*(n:ℤ)+1 = (d:ℤ)^2*m := by exact_mod_cast he
  apply from_image n M (s,t,u) _ hp hw
  rw [hM, hv]
  linear_combination -2 * hh

/-- Every square factor with base larger than one works for every cofactor. -/
theorem all_multipliers (d n : ℕ) (hd : 1 < d) (h : d^2 ∣ 6*n+1) :
    0 < OeisA160324.a n := by
  by_cases hbig : 1843200 ≤ d
  · exact large_multiplier d n hbig h
  by_cases hx : d = 5 ∨ d = 11
  · exact special_multiplier d n hx h
  obtain ⟨_,h6,_,_⟩ := square_quotient d n h
  exact of_transfer d n (bounded_transfer d (by omega) h6 (by omega) (by omega) (by omega)) h

theorem nonsquarefree (n : ℕ) (hs : ¬ Squarefree (6*n+1)) : 0 < OeisA160324.a n := by
  obtain ⟨m,d,he,hm⟩ := Nat.sq_mul_squarefree (6*n+1)
  have hd : 1 < d := by
    by_contra! bad
    interval_cases d
    · simp at he
    · simp at he
      exact hs (he ▸ hm)
  exact all_multipliers d n hd ⟨m,he.symm⟩

theorem counterexample_squarefree (n : ℕ) (h : OeisA160324.a n = 0) : Squarefree (6*n+1) := by
  by_contra hs
  exact (ne_of_gt (nonsquarefree n hs)) h

end SquareTransfer

theorem OMA.solution : OMA.R_OeisA160324_conjecture1_R1_H2_R1.H2 := by
  intro n _ hs _ _ _ _
  exact SquareTransfer.nonsquarefree n hs
