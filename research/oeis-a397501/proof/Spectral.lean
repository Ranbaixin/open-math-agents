import Mathlib

namespace A397501Spectral

open Finset Filter
open scoped Topology InnerProductSpace

private theorem eventually_ne_zero_sum (s : Finset ℝ) (c : ℝ → ℝ)
    (hpos : ∀ r ∈ s, 0 < r) (hstart : (∑ r ∈ s, c r) ≠ 0) :
    ∀ᶠ m : ℕ in atTop, (∑ r ∈ s, c r * r ^ m) ≠ 0 := by
  classical
  let t := s.filter (fun r => c r ≠ 0)
  have ht : t.Nonempty := by
    by_contra! he
    apply hstart
    refine sum_eq_zero fun r hr => ?_
    by_contra hcr
    exact (notMem_empty r) (he ▸ mem_filter.mpr ⟨hr, hcr⟩)
  let R := t.max' ht
  have hR : R ∈ t := max'_mem t ht
  have hRpos : 0 < R := hpos R (mem_filter.mp hR).1
  have hRne : c R ≠ 0 := (mem_filter.mp hR).2
  have hlimit :
      Tendsto (fun m : ℕ => ∑ r ∈ t, c r * (r / R) ^ m) atTop (𝓝 (c R)) := by
    have hlimit' := tendsto_finsetSum t fun r hr =>
      (show Tendsto (fun m : ℕ => c r * (r / R) ^ m) atTop
          (𝓝 (if r = R then c R else 0)) from by
        by_cases he : r = R
        · subst r
          simp [ne_of_gt hRpos]
        · rw [if_neg he]
          have hp : 0 ≤ r / R := div_nonneg (hpos r (mem_filter.mp hr).1).le hRpos.le
          have hlt : r / R < 1 := (div_lt_one₀ hRpos).mpr
            (lt_of_le_of_ne (le_max' t r hr) he)
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp hlt).const_mul (c r))
    simpa [sum_ite_eq', hR] using hlimit'
  filter_upwards [hlimit.eventually_ne hRne] with m hm
  have hscale : (∑ r ∈ t, c r * (r / R) ^ m) = (∑ r ∈ s, c r * r ^ m) / R ^ m := by
    have hs : (∑ r ∈ t, c r * r ^ m) = ∑ r ∈ s, c r * r ^ m := by
      apply sum_subset (filter_subset _ _)
      intro r hr hnot
      have hc : c r = 0 := by
        by_contra hne
        exact hnot (mem_filter.mpr ⟨hr, hne⟩)
      simp [hc]
    simp_rw [div_pow, ← mul_div_assoc]
    rw [← sum_div, hs]
  exact fun he => hm (by rw [hscale, he, zero_div])

/-- A scalar observation of iterates of a positive self-adjoint map is eventually
nonzero if the initial observation is nonzero and the initial vector has no
component in the kernel. -/
theorem eventually_ne_zero_observation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ)
    (v : E) (hker : ∀ u, T u = 0 → ⟪u, v⟫_ℝ = 0)
    (L : E →ₗ[ℝ] ℝ) (hstart : L v ≠ 0) :
    ∀ᶠ m : ℕ in atTop, L ((T ^ m) v) ≠ 0 := by
  classical
  let n := Module.finrank ℝ E
  let hn : Module.finrank ℝ E = n := rfl
  let B := hT.eigenvectorBasis hn
  let rates := hT.eigenvalues hn
  have hnonneg (i : Fin n) : 0 ≤ rates i := by
    have h := hpos (B i)
    change 0 ≤ ⟪T (hT.eigenvectorBasis hn i), B i⟫_ℝ at h
    rw [hT.apply_eigenvectorBasis, real_inner_smul_left] at h
    simpa [rates, B] using h
  have hvanish (i : Fin n) (hi : rates i = 0) : B.repr v i = 0 := by
    have hz : T (B i) = 0 := by
      change T (hT.eigenvectorBasis hn i) = 0
      simp [hT.apply_eigenvectorBasis, show hT.eigenvalues hn i = 0 from hi]
    simpa [OrthonormalBasis.repr_apply_apply] using hker (B i) hz
  have hiter (m : ℕ) (i : Fin n) : B.repr ((T ^ m) v) i = rates i ^ m * B.repr v i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ']
      change (hT.eigenvectorBasis hn).repr (T ((T ^ m) v)) i = _
      rw [hT.eigenvectorBasis_apply_self_apply]
      change rates i * B.repr ((T ^ m) v) i = _
      rw [ih, mul_assoc]
  let coeff : Fin n → ℝ := fun i => (B.repr v i) * L (B i)
  let inds := univ.filter (fun i : Fin n => 0 < rates i)
  let rset := inds.image rates
  let c : ℝ → ℝ := fun r => ∑ i ∈ inds with rates i = r, coeff i
  have hformula (m : ℕ) : L ((T ^ m) v) = ∑ r ∈ rset, c r * r ^ m := by
    have hexpand (x : E) : x = ∑ i, (B.repr x i) • B i := by
      simpa using (B.sum_repr_symm (B.repr x)).symm
    calc
      L ((T ^ m) v) = ∑ i, coeff i * (rates i) ^ m := by
        conv_lhs => rw [hexpand ((T ^ m) v)]
        simp only [map_sum, map_smul, smul_eq_mul]
        apply Fintype.sum_congr
        intro i
        dsimp only [coeff]
        rw [hiter]
        ring
      _ = ∑ i ∈ inds, coeff i * (rates i) ^ m := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hnot
        have hz : rates i = 0 := by
          by_contra hp
          exact hnot (mem_filter.mpr ⟨hi, lt_of_le_of_ne (hnonneg i) (Ne.symm hp)⟩)
        simp [coeff, hvanish i hz]
      _ = ∑ r ∈ rset, c r * r ^ m := by
        rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem rates hi)]
        apply sum_congr rfl
        intro r hr
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
  have hpos' : ∀ r ∈ rset, 0 < r := by
    intro r hr
    rcases mem_image.mp hr with ⟨i, hi, rfl⟩
    exact (mem_filter.mp hi).2
  have hc : (∑ r ∈ rset, c r) ≠ 0 := by
    have h0 : L v = ∑ r ∈ rset, c r := by simpa using hformula 0
    exact h0 ▸ hstart
  filter_upwards [eventually_ne_zero_sum rset c hpos' hc] with m hm
  exact (hformula m).symm ▸ hm

end A397501Spectral

#print axioms A397501Spectral.eventually_ne_zero_observation
