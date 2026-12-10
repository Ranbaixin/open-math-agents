import OMAReductions.R_OeisA160324_conjecture1_R1
import Mathlib

-- Reduction OeisA160324.conjecture1.R1.H2.R1
-- Credit: @Ranbaixin
-- SPDX-License-Identifier: Apache-2.0

/-!
# Removing a uniform family of square divisors from the A160324 tail

For every positive t, the multiplier d = 5 * (18*t^2 + 1) works for all n
with d^2 dividing 6*n+1. The multipliers 101, 103 and 107 work as well.
The proof first orients the pentagonal coordinate at cost 5, then orients
the hexagonal one at cost 18*t^2 + 1 while preserving both residues.
H1 retains the squarefree case. H2 retains just the other nonsquarefree cases.
In particular the two hypotheses together omit entire arithmetic progressions.

Portions of Left to Solve, Copyright 2026 Guillaume Baud and contributors.
The signed representation and its prerequisites are adapted from @andrewleber,
PR 149814, reductions/OeisA240088.conjecture.R3.lean at cef037bb1b4cf87acedae8425e93ea875ca145c5.
That proof follows Ankeny via OeisA261876.conjecture_1.R1.H1, PR 103928 and PR 102187.
The conversion to the official finite sum is adapted from @perturbedmuffin
(R2, blob 3d8f8b5a28c5348d46169e1f30167b2754cd6969) via @vubui, PR 195310,
commit a72e493bdb076db33b5cb802b2ab11c46bb42120, which also inspired the
similarity certificates. Both adaptations are included here with local names.
No unmerged reduction or conjecture is used as an assumption.
-/

namespace OMA.R_OeisA160324_conjecture1_R1_H2_R1

/-- The squarefree part of the tail. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → Squarefree (6 * n + 1) → 0 < OeisA160324.a n

/-- Nonsquarefree arguments outside the three fixed and the uniform families. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ¬ Squarefree (6 * n + 1) →
    ¬ 101 ^ 2 ∣ 6 * n + 1 → ¬ 103 ^ 2 ∣ 6 * n + 1 → ¬ 107 ^ 2 ∣ 6 * n + 1 →
    (∀ t : ℕ, 1 ≤ t → ¬ (5 * (18 * t ^ 2 + 1)) ^ 2 ∣ 6 * n + 1) →
    0 < OeisA160324.a n

/- ## A signed seed for every smaller argument -/
namespace Seed

open MeasureTheory

lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

private theorem three_squares_two_mod_four (k : ℕ) (hk : k % 4 = 2) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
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


private theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod x x, ← pow_two]
  have hlo : 0 ≤ x % 4 := by omega
  have hhi : x % 4 < 4 := by omega
  have hr : (x % 4) ^ 2 % 4 = (x % 4) % 2 := by
    generalize x % 4 = r at hlo hhi ⊢
    interval_cases r <;> norm_num
  rw [hr]
  omega

private theorem sq_mod_three (x : ℤ) : x ^ 2 % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [pow_two, Int.mul_emod x x, ← pow_two]
  have hlo : 0 ≤ x % 3 := by omega
  have hhi : x % 3 < 3 := by omega
  generalize x % 3 = r at hlo hhi ⊢
  interval_cases r <;> norm_num

private theorem order_by_parity (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 12 * (n : ℤ) + 2 ∧
      A % 2 = 1 ∧ B % 2 = 1 ∧ C % 2 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 4) h
  change (a ^ 2 + b ^ 2 + c ^ 2) % 4 = (12 * (n : ℤ) + 2) % 4 at hmod
  rw [Int.add_emod (a ^ 2 + b ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
    sq_mod_four a, sq_mod_four b, sq_mod_four c] at hmod
  by_cases ha : a % 2 = 0
  · exact ⟨b, c, a, by linarith only [h], by omega, by omega, ha⟩
  by_cases hb : b % 2 = 0
  · exact ⟨a, c, b, by linarith only [h], by omega, by omega, hb⟩
  exact ⟨a, b, c, h, by omega, by omega, by omega⟩

private theorem choose_mod_three_signs (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2)
    (hb : b % 2 = 1) (hc : c % 2 = 0) :
    ∃ B C : ℤ, a ^ 2 + B ^ 2 + C ^ 2 = 12 * (n : ℤ) + 2 ∧
      B % 2 = 1 ∧ C % 2 = 0 ∧ (a - B - C) % 3 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 3) h
  change (a ^ 2 + b ^ 2 + c ^ 2) % 3 = (12 * (n : ℤ) + 2) % 3 at hmod
  rw [Int.add_emod (a ^ 2 + b ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
    sq_mod_three a, sq_mod_three b, sq_mod_three c] at hmod
  rw [show (12 * (n : ℤ) + 2) % 3 = 2 by omega] at hmod
  have hs : (a - b - c) % 3 = 0 ∨ (a + b - c) % 3 = 0 ∨
      (a - b + c) % 3 = 0 ∨ (a + b + c) % 3 = 0 := by
    rw [Int.sub_emod (a - b) c, Int.sub_emod (a + b) c,
      Int.add_emod (a - b) c, Int.add_emod (a + b) c]
    simp only [Int.sub_emod a b, Int.add_emod a b]
    have hal : 0 ≤ a % 3 := by omega
    have hau : a % 3 < 3 := by omega
    have hbl : 0 ≤ b % 3 := by omega
    have hbu : b % 3 < 3 := by omega
    have hcl : 0 ≤ c % 3 := by omega
    have hcu : c % 3 < 3 := by omega
    generalize a % 3 = ar at hal hau hmod ⊢
    generalize b % 3 = br at hbl hbu hmod ⊢
    generalize c % 3 = cr at hcl hcu hmod ⊢
    interval_cases ar <;> interval_cases br <;> interval_cases cr <;>
      norm_num at hmod <;> norm_num
  rcases hs with hs | hs | hs | hs
  · exact ⟨b, c, h, hb, hc, hs⟩
  · exact ⟨-b, c, by simpa using h, by omega, hc, by omega⟩
  · exact ⟨b, -c, by simpa using h, hb, by omega, by omega⟩
  · exact ⟨-b, -c, by simpa using h, by omega, by omega, by omega⟩

private theorem ternary_from_three_squares (n : ℕ) :
    ∃ u v w : ℤ, u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4 ∧ u % 2 = 1 := by
  obtain ⟨a, b, c, h⟩ := three_squares_two_mod_four (12 * n + 2) (by omega)
  have he : (a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2 = 12*(n:ℤ)+2 := by exact_mod_cast h
  obtain ⟨a, b, c, he, ha, hb, hc⟩ := order_by_parity n a b c he
  obtain ⟨b, c, he, hb, hc, hdiv⟩ := choose_mod_three_signs n a b c he hb hc
  let u := a + c
  let v := (a + 2 * b - c) / 3
  let w := (a - b - c) / 6
  have hv : 3 * v = a + 2 * b - c := by dsimp [v]; omega
  have hw : 6 * w = a - b - c := by dsimp [w]; omega
  refine ⟨u, v, w, ?_, by dsimp [u]; omega⟩
  have hid : 3 * ((a + c) ^ 2) + (a + 2 * b - c) ^ 2 + 2 * (a - b - c) ^ 2 =
      6 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
  rw [← hv, ← hw, he] at hid
  dsimp [u]
  nlinarith only [hid]

theorem odd_pair (n : ℕ) (u v w : ℤ)
    (he : u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4)
    (hu : u % 2 = 1) : v % 2 = 1 := by
  have hmod := congrArg (fun t : ℤ => t % 4) he
  change (u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2) % 4 = (24 * (n : ℤ) + 4) % 4 at hmod
  rw [Int.add_emod (u ^ 2 + 3 * v ^ 2), Int.add_emod (u ^ 2) (3 * v ^ 2),
    Int.mul_emod 3, sq_mod_four u, sq_mod_four v, hu] at hmod
  have hw0 : (24 * w ^ 2) % 4 = 0 := by rw [Int.mul_emod 24]; norm_num
  rw [hw0] at hmod
  omega

/-- The generalized pentagonal coordinate can be signed to the residue five. -/
theorem signed_representation (n : ℕ) :
    ∃ x y z : ℤ, x^2 + 3*y^2 + 24*z^2 = 24*(n:ℤ)+4 ∧ x%6=5 := by
  obtain ⟨u,y,z,he,hu⟩ := ternary_from_three_squares n
  have h3 : u % 3 ≠ 0 := by
    intro h0
    obtain ⟨k,hk⟩ : (3:ℤ) ∣ u := Int.dvd_of_emod_eq_zero h0
    rw [hk] at he
    have hdiv : (3:ℤ) ∣ 24*(n:ℤ)+4 := ⟨3*k^2+y^2+8*z^2, by linear_combination -he⟩
    omega
  have h2 : u % 6 % 2 = 1 := by simpa using hu
  have h3' : u % 6 % 3 ≠ 0 := by simpa using h3
  have h6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
  rcases (show u%6=5 ∨ (-u)%6=5 by omega) with h | h
  · exact ⟨u,y,z,he,h⟩
  · exact ⟨-u,y,z,by simpa using he,h⟩

end Seed

/- ## From integer coordinates to the original counting function -/

open OeisA160324 (a polygonalNumber hexagonal)

private theorem polygonal_identity (k t : ℕ) :
    2 * (polygonalNumber k t : ℤ) =
      ((k - 2 : ℕ) : ℤ) * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) := by
  have hd : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)
  have hd' : 2 * ((t * (t - 1) / 2 : ℕ) : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := by
    exact_mod_cast hd
  have hprod : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
    cases t with
    | zero => norm_num
    | succ t =>
      push_cast [Nat.cast_sub (Nat.succ_pos t)]
      ring
  calc
    _ = ((k - 2 : ℕ) : ℤ) * (2 * ((t * (t - 1) / 2 : ℕ) : ℤ)) + 2 * (t : ℤ) := by
      simp only [polygonalNumber, Nat.cast_add, Nat.cast_mul]
      ring
    _ = _ := by rw [hd', hprod]; ring

private theorem pentagonal_bound (t : ℕ) : t ^ 2 ≤ OeisA160324.pentagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 5 t
  change 2 * (OeisA160324.pentagonal t : ℤ) = 3 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (OeisA160324.pentagonal t : ℤ) by nlinarith)

private theorem hexagonal_bound (t : ℕ) : t ^ 2 ≤ hexagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 6 t
  change 2 * (hexagonal t : ℤ) = 4 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (hexagonal t : ℤ) by nlinarith)

theorem of_quadrant {n : ℕ} {x y z : ℤ}
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : 24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2 = 24 * (n : ℤ) + 4) :
    0 < a n := by
  let X := x.natAbs
  let Y := y.toNat
  let Z := z.toNat
  have hY : (Y : ℤ) = y := Int.toNat_of_nonneg hy
  have hZ : (Z : ℤ) = z := Int.toNat_of_nonneg hz
  have hX : (X : ℤ) ^ 2 = x ^ 2 := by
    change ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2
    rw [Int.natCast_natAbs, sq_abs]
  have hp := polygonal_identity 5 Y
  have hh := polygonal_identity 6 Z
  change 2 * (OeisA160324.pentagonal Y : ℤ) = 3 * (Y : ℤ) * ((Y : ℤ) - 1) + 2 * (Y : ℤ) at hp
  change 2 * (hexagonal Z : ℤ) = 4 * (Z : ℤ) * ((Z : ℤ) - 1) + 2 * (Z : ℤ) at hh
  rw [hY] at hp
  rw [hZ] at hh
  have hval : X ^ 2 + OeisA160324.pentagonal Y + hexagonal Z = n := by
    exact_mod_cast (show (X : ℤ) ^ 2 + (OeisA160324.pentagonal Y : ℤ) + (hexagonal Z : ℤ) = (n : ℤ) by
      rw [hX]
      nlinarith only [hf, hp, hh])
  have hxle : X ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hyle : Y ≤ n.sqrt := Nat.le_sqrt'.mpr ((pentagonal_bound Y).trans (by omega))
  have hzle : Z ≤ n.sqrt := Nat.le_sqrt'.mpr ((hexagonal_bound Z).trans (by omega))
  unfold a
  dsimp only
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨X, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Y, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Z, Finset.mem_range.mpr (by omega), ?_⟩
  simp [hval]

open Seed

/-- Only the square coordinate may be replaced by an absolute value at the end. -/
theorem positive_of_lift {d n : ℕ} (hd : d ^ 2 % 6 = 1) (lift :
    ∀ y z x : ℤ, y % 6 = 5 → z % 4 = 3 → 0 ≤ x →
      ∃ u v k : ℤ, 0 < u ∧ 0 < v ∧ u % 6 = 5 ∧ v % 4 = 3 ∧
        u ^ 2 + 3 * v ^ 2 + 24 * k ^ 2 = (d : ℤ) ^ 2 * (y ^ 2 + 3 * z ^ 2 + 24 * x ^ 2))
    (h : d ^ 2 ∣ 6 * n + 1) : 0 < OeisA160324.a n := by
  obtain ⟨q, hq⟩ := h
  have hmod : d ^ 2 * q % 6 = 1 := by omega
  rw [Nat.mul_mod, hd] at hmod
  have hq6 : q % 6 = 1 := by simpa using hmod
  let m := q / 6
  have hqm : q = 6 * m + 1 := by omega
  rw [hqm] at hq
  have hs : 6 * (n : ℤ) + 1 = (d : ℤ) ^ 2 * (6 * (m : ℤ) + 1) := by exact_mod_cast hq
  obtain ⟨y, z, x, he, hy⟩ := signed_representation m
  have hodd := odd_pair m y z x he (by omega)
  obtain ⟨w, hw, hw2⟩ : ∃ w : ℤ, w % 4 = 3 ∧ w ^ 2 = z ^ 2 :=
    if h3 : z % 4 = 3 then ⟨z, h3, rfl⟩ else ⟨-z, by omega, neg_sq z⟩
  obtain ⟨u, v, k, hu, hv, hu6, hv4, hform⟩ := lift y w |x| hy hw (abs_nonneg _)
  apply of_quadrant (x := k) (y := (u + 1) / 6) (z := (v + 1) / 4) (by omega) (by omega)
  rw [show 6 * ((u + 1) / 6) - 1 = u by omega, show 4 * ((v + 1) / 4) - 1 = v by omega]
  rw [hw2, sq_abs, he] at hform
  linear_combination hform - 4 * hs

/- ## The uniform family -/

/-- First orient the pentagonal coordinate, without moving the other residue. -/
private theorem orient_y (y z x : ℤ) (hy : y % 6 = 5) (hz : z % 4 = 3) (hx : 0 ≤ x) :
    ∃ u k : ℤ, 0 < u ∧ u % 6 = 5 ∧ (5 * z) % 4 = 3 ∧
      u ^ 2 + 3 * (5 * z) ^ 2 + 24 * k ^ 2 = 25 * (y ^ 2 + 3 * z ^ 2 + 24 * x ^ 2) := by
  by_cases h : y < 0
  · exact ⟨-5 * y, 5 * x, by omega, by omega, by omega, by ring⟩
  · exact ⟨y + 24 * x, x - y, by omega, by omega, by omega, by ring⟩

/-- The sign of z and the parity of T determine the second similarity. -/
private theorem choose_coefficients (T z : ℤ) (ht : 1 ≤ T) (hz : z % 4 = 3) :
    ∃ c s : ℤ, c % 4 = 1 ∧ 0 ≤ s ∧ 0 < c * z ∧
      c ^ 2 + 72 * s ^ 2 = (18 * T ^ 2 + 1) ^ 2 := by
  have ht2 : 1 ≤ T ^ 2 := by nlinarith
  by_cases h : T ^ 2 % 2 = 0 <;> by_cases hz' : 0 < z
  · exact ⟨18 * T ^ 2 + 1, 0, by omega, le_rfl, mul_pos (by omega) hz', by ring⟩
  · exact ⟨1 - 18 * T ^ 2, T, by omega, by omega,
      mul_pos_of_neg_of_neg (by omega) (by omega), by ring⟩
  · exact ⟨18 * T ^ 2 - 1, T, by omega, by omega, mul_pos (by omega) hz', by ring⟩
  · exact ⟨-(18 * T ^ 2 + 1), 0, by omega, le_rfl,
      mul_pos_of_neg_of_neg (by omega) (by omega), by ring⟩

private theorem norm_identity (u z k c s D : ℤ) (hc : c ^ 2 + 72 * s ^ 2 = D ^ 2) :
    (D * u) ^ 2 + 3 * (c * z + 24 * s * k) ^ 2 + 24 * (c * k - 3 * s * z) ^ 2 =
      D ^ 2 * (u ^ 2 + 3 * z ^ 2 + 24 * k ^ 2) := by
  linear_combination (3 * z ^ 2 + 24 * k ^ 2) * hc

/-- A single proof for every positive parameter. -/
theorem family_lift (t : ℕ) (ht : 1 ≤ t) :
    ∀ y z x : ℤ, y % 6 = 5 → z % 4 = 3 → 0 ≤ x →
    ∃ u v k : ℤ, 0 < u ∧ 0 < v ∧ u % 6 = 5 ∧ v % 4 = 3 ∧
      u ^ 2 + 3 * v ^ 2 + 24 * k ^ 2 = ((5 * (18 * t ^ 2 + 1) : ℕ) : ℤ) ^ 2 * (y ^ 2 + 3 * z ^ 2 + 24 * x ^ 2) := by
  intro y z x hy hz hx
  obtain ⟨u, k, hu, hu6, hz4, h1⟩ := orient_y y z x hy hz hx
  let T : ℤ := t
  let D := 18 * T ^ 2 + 1
  obtain ⟨c, s, hc4, hs, hcz, hc⟩ := choose_coefficients T (5 * z) (by omega) hz4
  refine ⟨D * u, c * (5 * z) + 24 * s * |k|, c * |k| - 3 * s * (5 * z),
    mul_pos (by unfold D; positivity) hu, add_pos_of_pos_of_nonneg hcz (by positivity),
    ?_, ?_, ?_⟩
  · rw [Int.mul_emod, show D % 6 = 1 by unfold D; omega, hu6]
    decide
  · have hh : c * (5 * z) % 4 = 3 := by
      rw [Int.mul_emod, hc4, hz4]
      decide
    rw [show 24 * s * |k| = 4 * (6 * s * |k|) by ring]
    omega
  · rw [norm_identity u (5 * z) |k| c s D hc]
    rw [sq_abs, h1]
    unfold D T
    push_cast
    ring

theorem family_mod (t : ℕ) : (5 * (18 * t ^ 2 + 1)) ^ 2 % 6 = 1 := by
  have h : (5 * (18 * t ^ 2 + 1)) ^ 2 = 6 * (1350 * t ^ 4 + 150 * t ^ 2 + 4) + 1 := by
    ring
  omega

/-- Positive counts for infinitely many multipliers, uniformly in n. -/
theorem family_positive (t : ℕ) (ht : 1 ≤ t) (n : ℕ)
    (h : (5 * (18 * t ^ 2 + 1)) ^ 2 ∣ 6 * n + 1) : 0 < OeisA160324.a n :=
  positive_of_lift (family_mod t) (family_lift t ht) h

/- ## Integer similarity certificates for 107, 103 and 101 -/

set_option maxHeartbeats 2000000 in
theorem lift_107 :
    ∀ y z x : ℤ, y % 6 = 5 → z % 4 = 3 → 0 ≤ x →
    ∃ u v k : ℤ, 0 < u ∧ 0 < v ∧ u % 6 = 5 ∧ v % 4 = 3 ∧
      u ^ 2 + 3 * v ^ 2 + 24 * k ^ 2 = (107 : ℤ) ^ 2 * (y ^ 2 + 3 * z ^ 2 + 24 * x ^ 2) := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (25 * y + 180 * z + 24 * x) ∧ 0 < (36 * y - 19 * z + 240 * x)
  · exact ⟨(25 * y + 180 * z + 24 * x), (36 * y - 19 * z + 240 * x), (17 * y - 6 * z - 65 * x),
      h0.1, h0.2, by omega, by omega, by ring⟩
  by_cases h1 : 0 < (91 * y + 96 * z + 48 * x) ∧ 0 < (-32 * y + 85 * z + 96 * x)
  · exact ⟨(91 * y + 96 * z + 48 * x), (-32 * y + 85 * z + 96 * x), (2 * y - 12 * z + 101 * x),
      h1.1, h1.2, by omega, by omega, by ring⟩
  by_cases h2 : 0 < (43 * y + 480 * x) ∧ 0 < (-107 * z)
  · exact ⟨(43 * y + 480 * x), (-107 * z), (20 * y - 43 * x),
      h2.1, h2.2, by omega, by omega, by ring⟩
  by_cases h3 : 0 < (-107 * y) ∧ 0 < (89 * z + 168 * x)
  · exact ⟨(-107 * y), (89 * z + 168 * x), (21 * z - 89 * x),
      h3.1, h3.2, by omega, by omega, by ring⟩
  by_cases h4 : 0 < (-107 * y) ∧ 0 < (-107 * z)
  · exact ⟨(-107 * y), (-107 * z), (107 * x),
      h4.1, h4.2, by omega, by omega, by ring⟩
  clear hy hz
  exfalso
  omega

theorem positive_107 (n : ℕ) (h : 107 ^ 2 ∣ 6 * n + 1) : 0 < OeisA160324.a n :=
  positive_of_lift (by decide) lift_107 h

set_option maxHeartbeats 2000000 in
theorem lift_103 :
    ∀ y z x : ℤ, y % 6 = 5 → z % 4 = 3 → 0 ≤ x →
    ∃ u v k : ℤ, 0 < u ∧ 0 < v ∧ u % 6 = 5 ∧ v % 4 = 3 ∧
      u ^ 2 + 3 * v ^ 2 + 24 * k ^ 2 = (103 : ℤ) ^ 2 * (y ^ 2 + 3 * z ^ 2 + 24 * x ^ 2) := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (97 * y - 60 * z) ∧ 0 < (20 * y + 97 * z)
  · exact ⟨(97 * y - 60 * z), (20 * y + 97 * z), (103 * x),
      h0.1, h0.2, by omega, by omega, by ring⟩
  by_cases h1 : 0 < (-59 * y + 72 * z + 360 * x) ∧ 0 < (48 * y + 13 * z + 168 * x)
  · exact ⟨(-59 * y + 72 * z + 360 * x), (48 * y + 13 * z + 168 * x), (3 * y + 33 * z - 41 * x),
      h1.1, h1.2, by omega, by omega, by ring⟩
  by_cases h2 : 0 < (103 * y) ∧ 0 < (-103 * z)
  · exact ⟨(103 * y), (-103 * z), (-103 * x),
      h2.1, h2.2, by omega, by omega, by ring⟩
  by_cases h3 : 0 < (-59 * y + 96 * z + 312 * x) ∧ 0 < (-8 * y - 83 * z + 168 * x)
  · exact ⟨(-59 * y + 96 * z + 312 * x), (-8 * y - 83 * z + 168 * x), (17 * y + 9 * z + 55 * x),
      h3.1, h3.2, by omega, by omega, by ring⟩
  by_cases h4 : 0 < (-95 * y - 12 * z + 192 * x) ∧ 0 < (4 * y + 97 * z + 96 * x)
  · exact ⟨(-95 * y - 12 * z + 192 * x), (4 * y + 97 * z + 96 * x), (-8 * y + 12 * z - 89 * x),
      h4.1, h4.2, by omega, by omega, by ring⟩
  by_cases h5 : 0 < (-5 * y + 504 * x) ∧ 0 < (-103 * z)
  · exact ⟨(-5 * y + 504 * x), (-103 * z), (21 * y + 5 * x),
      h5.1, h5.2, by omega, by omega, by ring⟩
  clear hy hz
  exfalso
  omega

theorem positive_103 (n : ℕ) (h : 103 ^ 2 ∣ 6 * n + 1) : 0 < OeisA160324.a n :=
  positive_of_lift (by decide) lift_103 h

set_option maxHeartbeats 2000000 in
theorem lift_101 :
    ∀ y z x : ℤ, y % 6 = 5 → z % 4 = 3 → 0 ≤ x →
    ∃ u v k : ℤ, 0 < u ∧ 0 < v ∧ u % 6 = 5 ∧ v % 4 = 3 ∧
      u ^ 2 + 3 * v ^ 2 + 24 * k ^ 2 = (101 : ℤ) ^ 2 * (y ^ 2 + 3 * z ^ 2 + 24 * x ^ 2) := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (13 * y + 36 * z + 480 * x) ∧ 0 < (36 * y - 79 * z + 24 * x)
  · exact ⟨(13 * y + 36 * z + 480 * x), (36 * y - 79 * z + 24 * x), (16 * y + 21 * z - 23 * x),
      h0.1, h0.2, by omega, by omega, by ring⟩
  by_cases h1 : 0 < (97 * y - 24 * z + 120 * x) ∧ 0 < (-8 * y + 53 * z + 240 * x)
  · exact ⟨(97 * y - 24 * z + 120 * x), (-8 * y + 53 * z + 240 * x), (-5 * y - 30 * z + 49 * x),
      h1.1, h1.2, by omega, by omega, by ring⟩
  by_cases h2 : 0 < (-77 * y + 108 * z + 96 * x) ∧ 0 < (36 * y + 61 * z + 144 * x)
  · exact ⟨(-77 * y + 108 * z + 96 * x), (36 * y + 61 * z + 144 * x), (4 * y + 18 * z - 85 * x),
      h2.1, h2.2, by omega, by omega, by ring⟩
  by_cases h3 : 0 < (97 * y - 48 * z + 24 * x) ∧ 0 < (-16 * y - 91 * z + 96 * x)
  · exact ⟨(97 * y - 48 * z + 24 * x), (-16 * y - 91 * z + 96 * x), (-y - 12 * z - 95 * x),
      h3.1, h3.2, by omega, by omega, by ring⟩
  by_cases h4 : 0 < (-101 * y) ∧ 0 < (101 * z)
  · exact ⟨(-101 * y), (101 * z), (-101 * x),
      h4.1, h4.2, by omega, by omega, by ring⟩
  by_cases h5 : 0 < (-65 * y - 120 * z + 168 * x) ∧ 0 < (-32 * y + 73 * z + 120 * x)
  · exact ⟨(-65 * y - 120 * z + 168 * x), (-32 * y + 73 * z + 120 * x), (-11 * y + 3 * z - 85 * x),
      h5.1, h5.2, by omega, by omega, by ring⟩
  by_cases h6 : 0 < (13 * y - 36 * z + 480 * x) ∧ 0 < (-36 * y - 79 * z - 24 * x)
  · exact ⟨(13 * y - 36 * z + 480 * x), (-36 * y - 79 * z - 24 * x), (16 * y - 21 * z - 23 * x),
      h6.1, h6.2, by omega, by omega, by ring⟩
  clear hy hz
  exfalso
  omega

theorem positive_101 (n : ℕ) (h : 101 ^ 2 ∣ 6 * n + 1) : 0 < OeisA160324.a n :=
  positive_of_lift (by decide) lift_101 h

/-- Every case removed from the two hypotheses is covered unconditionally. -/
theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture1_R1.H2 := by
  intro hsf hrest n hn
  by_cases hs : Squarefree (6 * n + 1)
  · exact hsf n hn hs
  by_cases h101 : 101 ^ 2 ∣ 6 * n + 1
  · exact positive_101 n h101
  by_cases h103 : 103 ^ 2 ∣ 6 * n + 1
  · exact positive_103 n h103
  by_cases h107 : 107 ^ 2 ∣ 6 * n + 1
  · exact positive_107 n h107
  by_cases h : ∃ t : ℕ, 1 ≤ t ∧ (5 * (18 * t ^ 2 + 1)) ^ 2 ∣ 6 * n + 1
  · obtain ⟨t, ht, hdiv⟩ := h
    exact family_positive t ht n hdiv
  · exact hrest n hn hs h101 h103 h107 (fun t ht hdiv => h ⟨t, ht, hdiv⟩)

end OMA.R_OeisA160324_conjecture1_R1_H2_R1
