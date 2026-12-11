import Mathlib

namespace A397501ExpZeros

open Finset Set

/-- An exponential polynomial with exponents indexed by a finite set of real numbers. -/
noncomputable def expSum (s : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ r ∈ s, c r * Real.exp (r * x)

private theorem mul_exp_shift (s : Finset ℝ) (c : ℝ → ℝ) (a x : ℝ) :
    expSum s c x * Real.exp (-a * x) = ∑ r ∈ s, c r * Real.exp ((r - a) * x) := by
  rw [expSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [sub_mul, sub_eq_add_neg, Real.exp_add, neg_mul, mul_assoc]

private theorem shifted_hasDerivAt (s : Finset ℝ) (c : ℝ → ℝ) (a x : ℝ) :
    HasDerivAt (fun y ↦ ∑ r ∈ s, c r * Real.exp ((r - a) * y))
      (∑ r ∈ s, (c r * (r - a)) * Real.exp ((r - a) * x)) x := by
  apply HasDerivAt.fun_sum
  intro r hr
  have hInner : HasDerivAt (fun y : ℝ ↦ (r - a) * y) (r - a) x := by
    simpa using (hasDerivAt_id x).const_mul (r - a)
  have h := ((Real.hasDerivAt_exp ((r - a) * x)).comp x hInner).const_mul (c r)
  simpa only [Function.comp_apply, mul_comm (Real.exp ((r - a) * x)) (r - a),
    ← mul_assoc] using h

private theorem zeros_of_nonzero_coefficients (s : Finset ℝ) (c : ℝ → ℝ)
    (hs : s.Nonempty) (hc : ∀ r ∈ s, c r ≠ 0) :
    ∃ z : Finset ℝ, (∀ x, x ∈ z ↔ expSum s c x = 0) ∧ z.card < s.card := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · refine ⟨∅, ?_, by simp⟩
      intro x
      simp [expSum, hc a (by simp), Real.exp_ne_zero]
    let d : ℝ → ℝ := fun r ↦ c r * (r - a)
    have hd (r : ℝ) (hr : r ∈ s) : d r ≠ 0 :=
      mul_ne_zero (hc r (mem_insert_of_mem hr)) (sub_ne_zero.mpr (by rintro rfl; exact ha hr))
    obtain ⟨zd, hzd, hcard⟩ := ih d hs' hd
    let f : ℝ → ℝ := fun x ↦ ∑ r ∈ insert a s, c r * Real.exp ((r - a) * x)
    have hf (x : ℝ) :
        HasDerivAt f (expSum s d x * Real.exp (-a * x)) x := by
      rw [mul_exp_shift]
      have h := shifted_hasDerivAt (insert a s) c a x
      rw [Finset.sum_insert ha] at h
      simpa [d, f] using h
    have hbound (z : Finset ℝ) (hz : ∀ x ∈ z, expSum (insert a s) c x = 0) :
        z.card ≤ zd.card + 1 := by
      apply Finset.card_le_of_interleaved
      intro x hx y hy hxy _
      have hx0 : f x = 0 := by rw [show f x = _ from (mul_exp_shift (insert a s) c a x).symm,
        hz x hx, zero_mul]
      have hy0 : f y = 0 := by rw [show f y = _ from (mul_exp_shift (insert a s) c a y).symm,
        hz y hy, zero_mul]
      obtain ⟨w, hinterval, hw⟩ := exists_hasDerivAt_eq_zero hxy
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (hx0.trans hy0.symm)
        (fun x _ ↦ hf x)
      refine ⟨w, (hzd w).mpr ?_, hinterval.1, hinterval.2⟩
      exact (mul_eq_zero.mp hw).resolve_right (Real.exp_ne_zero _)
    let zeros := {x | expSum (insert a s) c x = 0}
    have hfinite : zeros.Finite := by
      by_contra hinf
      obtain ⟨w, hw, hwf, hn⟩ :=
        (show zeros.Infinite from hinf).exists_subset_ncard_eq (zd.card + 2)
      have hb := hbound hwf.toFinset (fun x hx ↦ hw (hwf.mem_toFinset.mp hx))
      rw [Set.ncard_eq_toFinset_card w hwf] at hn
      omega
    refine ⟨hfinite.toFinset, fun x ↦ hfinite.mem_toFinset, ?_⟩
    have hb := hbound hfinite.toFinset (fun x hx ↦ hfinite.mem_toFinset.mp hx)
    rw [Finset.card_insert_of_notMem ha]
    omega

/-- An exponential polynomial that is nonzero at zero has fewer distinct real
zeros than exponents. -/
theorem finite_zeros_lt_card (s : Finset ℝ) (c : ℝ → ℝ)
    (hc : (∑ r ∈ s, c r) ≠ 0) :
    ∃ z : Finset ℝ, (∀ x, x ∈ z ↔ expSum s c x = 0) ∧ z.card < s.card := by
  classical
  let t := s.filter (fun r ↦ c r ≠ 0)
  have ht : t.Nonempty := by
    by_contra he
    apply hc
    apply Finset.sum_eq_zero
    intro r hr
    by_contra h
    exact he ⟨r, Finset.mem_filter.mpr ⟨hr, h⟩⟩
  obtain ⟨z, hz, hcard⟩ := zeros_of_nonzero_coefficients t c ht
    (fun r hr ↦ (Finset.mem_filter.mp hr).2)
  refine ⟨z, fun x ↦ (hz x).trans ?_, hcard.trans_le (Finset.card_filter_le _ _)⟩
  have hsum : expSum t c x = expSum s c x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hrt
    have hr0 : c r = 0 := by
      by_contra he
      exact hrt (Finset.mem_filter.mpr ⟨hr, he⟩)
    simp [hr0]
  rw [hsum]

end A397501ExpZeros

#print axioms A397501ExpZeros.finite_zeros_lt_card
