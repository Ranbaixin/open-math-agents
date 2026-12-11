import ExpZeros

namespace A397501Spectral

open Finset Filter
open scoped Topology InnerProductSpace

private theorem power_sum_representation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ)
    (v : E) (hker : ∀ u, T u = 0 → ⟪u, v⟫_ℝ = 0) (L : E →ₗ[ℝ] ℝ) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), s.card ≤ Module.finrank ℝ E ∧
      (∀ r ∈ s, 0 < r) ∧ ∀ m : ℕ, L ((T ^ m) v) = ∑ r ∈ s, c r * r ^ m := by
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
  have hsize : rset.card ≤ n := by
    calc
      rset.card ≤ inds.card := Finset.card_image_le
      _ ≤ (univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  exact ⟨rset, c, hsize, hpos', hformula⟩

/-- The number of vanishing iterates of a nonzero observation is strictly
less than the ambient dimension. -/
theorem observation_zeros_lt_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ)
    (v : E) (hker : ∀ u, T u = 0 → ⟪u, v⟫_ℝ = 0)
    (L : E →ₗ[ℝ] ℝ) (hstart : L v ≠ 0) :
    ∃ z : Finset ℕ, (∀ m, m ∈ z ↔ L ((T ^ m) v) = 0) ∧
      z.card < Module.finrank ℝ E := by
  classical
  obtain ⟨s, c, hsize, hs, hformula⟩ := power_sum_representation T hT hpos v hker L
  let exponents := s.image Real.log
  let coeff : ℝ → ℝ := fun r ↦ c (Real.exp r)
  have href (m : ℕ) :
      L ((T ^ m) v) = A397501ExpZeros.expSum exponents coeff (m : ℝ) := by
    rw [hformula, A397501ExpZeros.expSum, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro r hr
      dsimp [coeff]
      rw [mul_comm (Real.log r) (m : ℝ), Real.exp_nat_mul, Real.exp_log (hs r hr)]
    · intro r hr u hu he
      exact Real.strictMonoOn_log.injOn (hs r hr) (hs u hu) he
  have hcoeff : (∑ r ∈ exponents, coeff r) ≠ 0 := by
    have he : L v = ∑ r ∈ exponents, coeff r := by
      simpa [A397501ExpZeros.expSum] using href 0
    exact he ▸ hstart
  obtain ⟨z, hz, hcard⟩ := A397501ExpZeros.finite_zeros_lt_card exponents coeff hcoeff
  let f : ℕ → ℝ := fun m ↦ (m : ℝ)
  have hinj : Function.Injective f := Nat.cast_injective
  refine ⟨z.preimage f hinj.injOn, ?_, ?_⟩
  · intro m
    rw [Finset.mem_preimage, hz, href]
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans_lt
      (hcard.trans_le (Finset.card_image_le.trans hsize))

/-- A scalar observation of iterates of a positive self-adjoint map is eventually
nonzero if the initial observation is nonzero and the initial vector has no
component in the kernel. -/
theorem eventually_ne_zero_observation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ)
    (v : E) (hker : ∀ u, T u = 0 → ⟪u, v⟫_ℝ = 0)
    (L : E →ₗ[ℝ] ℝ) (hstart : L v ≠ 0) :
    ∀ᶠ m : ℕ in atTop, L ((T ^ m) v) ≠ 0 := by
  obtain ⟨z, hz, _⟩ := observation_zeros_lt_finrank T hT hpos v hker L hstart
  filter_upwards [eventually_gt_atTop (z.sup id)] with m hm hzero
  exact hm.not_ge (Finset.le_sup (f := id) ((hz m).mpr hzero))

end A397501Spectral

#print axioms A397501Spectral.eventually_ne_zero_observation
#print axioms A397501Spectral.observation_zeros_lt_finrank
