import Spectral

namespace A397501Periodic

open Finset Filter
open scoped InnerProductSpace

variable {q : ℕ} [NeZero q]

private abbrev E (q : ℕ) := EuclideanSpace ℝ (ZMod q)

private noncomputable def move (k : ZMod q) : E q →ₗ[ℝ] E q where
  toFun x := WithLp.toLp 2 fun j => x (j - k)
  map_add' x y := by ext j; rfl
  map_smul' r x := by ext j; rfl

omit [NeZero q] in
@[simp] private theorem move_apply (k : ZMod q) (x : E q) (j : ZMod q) :
    move k x j = x (j - k) := rfl

omit [NeZero q] in
@[simp] private theorem move_zero : move (0 : ZMod q) = 1 := by
  ext x j
  simp

omit [NeZero q] in
private theorem move_mul (a b : ZMod q) : move a * move b = move (a + b) := by
  ext x j
  simp [Module.End.mul_apply, sub_add_eq_sub_sub]

omit [NeZero q] in
private theorem move_pow (a : ZMod q) (n : ℕ) : move a ^ n = move ((n : ZMod q) * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, move_mul, Nat.cast_succ, add_mul, one_mul]

private theorem move_adjoint (a : ZMod q) : (move a).adjoint = move (-a) := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply, move_apply, sub_neg_eq_add, RCLike.inner_apply, RCLike.conj_to_real]
  have h := Equiv.sum_comp (Equiv.addRight a) (fun j => y (j - a) * x j)
  change (∑ j, y (j + a - a) * x (j + a)) = _ at h
  simpa only [add_sub_cancel_right] using h

private noncomputable def M : E q →ₗ[ℝ] E q := move (1 : ZMod q) + 1

private noncomputable def step : E q →ₗ[ℝ] E q :=
  (M (q := q)) * (M (q := q)).adjoint

private noncomputable def delta (j : ZMod q) : E q := EuclideanSpace.single j 1

private noncomputable def start : E q := M (delta (0 : ZMod q))

private noncomputable def observe (c : ZMod q → ℝ) : E q →ₗ[ℝ] ℝ where
  toFun x := ∑ j, c j * x j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [← mul_sum, mul_left_comm]

set_option maxHeartbeats 1000000 in
private theorem step_symmetric : (step (q := q)).IsSymmetric := by
  intro x y
  let A := M (q := q)
  calc
    ⟪step x, y⟫_ℝ = ⟪A.adjoint x, A.adjoint y⟫_ℝ :=
      (LinearMap.adjoint_inner_right A (A.adjoint x) y).symm
    _ = ⟪x, step y⟫_ℝ := LinearMap.adjoint_inner_left A (A.adjoint y) x

private theorem step_nonneg (x : E q) : 0 ≤ ⟪step x, x⟫_ℝ := by
  change 0 ≤ ⟪M (M.adjoint x), x⟫_ℝ
  rw [← LinearMap.adjoint_inner_right]
  exact real_inner_self_nonneg

private theorem start_kernel (x : E q) (h : step x = 0) :
    ⟪x, start⟫_ℝ = 0 := by
  have hz : M.adjoint x = 0 := by
    have hz : ⟪M.adjoint x, M.adjoint x⟫_ℝ = 0 := by
      rw [LinearMap.adjoint_inner_right, show M (M.adjoint x) = 0 from h]
      simp
    exact inner_self_eq_zero.mp hz
  change ⟪x, M (delta 0)⟫_ℝ = 0
  rw [← LinearMap.adjoint_inner_left (M (q := q)) (delta 0) x, hz]
  simp

private theorem observe_delta (c : ZMod q → ℝ) (a b : ZMod q) :
    observe c (move a (delta b)) = c (b + a) := by
  change ∑ j, c j * (move a (delta b)) j = _
  simp only [move_apply, delta, PiLp.single_apply, sub_eq_iff_eq_add]
  simp [mul_ite]

private theorem observe_start (c : ZMod q → ℝ) :
    observe c (start (q := q)) = c 0 + c 1 := by
  change observe c ((move 1 + 1) (delta 0)) = _
  rw [LinearMap.add_apply, map_add, Module.End.one_apply, observe_delta, zero_add]
  have h := observe_delta c 0 0
  rw [move_zero, Module.End.one_apply, zero_add] at h
  rw [h, add_comm]

private theorem step_eq : (step (q := q)) = (move (-1 : ZMod q)) * M ^ 2 := by
  have h : M.adjoint = move (-1 : ZMod q) * M := by
    simp only [M, map_add, move_adjoint, LinearMap.adjoint_one, mul_add, mul_one, move_mul]
    rw [neg_add_cancel, move_zero, add_comm]
  rw [step, h]
  have hcomm : Commute (M (q := q)) (move (-1 : ZMod q)) := by
    refine (show Commute (move (1 : ZMod q)) (move (-1 : ZMod q)) from
      by simp [Commute, SemiconjBy, move_mul, add_comm]).add_left (Commute.one_left _)
  rw [← mul_assoc, hcomm.eq, mul_assoc, pow_two]

private theorem iterate_eq (m : ℕ) :
    (step ^ m) (start (q := q)) = (move (-(m : ZMod q)) * (M (q := q)) ^ (2 * m + 1) : E q →ₗ[ℝ] E q) (delta 0) := by
  have hc : Commute (move (-1 : ZMod q)) (M (q := q)) := by
    refine (show Commute (move (-1 : ZMod q)) (move (1 : ZMod q)) from
      by simp [Commute, SemiconjBy, move_mul, add_comm]).add_right (Commute.one_right _)
  rw [step_eq, (hc.pow_right 2).mul_pow, move_pow, ← pow_mul, mul_neg, mul_one]
  rw [pow_succ (M (q := q)) (2 * m)]
  rfl

omit [NeZero q] in
private theorem binomial (n : ℕ) :
    M (q := q) ^ n = ∑ j ∈ range (n + 1), n.choose j • move (j : ZMod q) := by
  rw [M, (Commute.one_right (move (1 : ZMod q))).add_pow]
  simp only [one_pow, mul_one, move_pow, nsmul_eq_mul]
  apply sum_congr rfl
  intro j hj
  exact (Nat.cast_commute (n.choose j) (move (j : ZMod q))).symm.eq

private theorem observation_formula (c : ZMod q → ℝ) (m : ℕ) :
    observe c ((step ^ m) (start (q := q))) =
      ∑ j ∈ range (2 * m + 2), ((2 * m + 1).choose j : ℝ) * c ((j : ZMod q) - (m : ZMod q)) := by
  rw [iterate_eq, binomial]
  simp only [mul_sum, LinearMap.sum_apply, map_sum]
  apply sum_congr rfl
  intro j hj
  rw [← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, LinearMap.smul_apply, map_smul, smul_eq_mul,
    move_mul, observe_delta, zero_add, neg_add_eq_sub]

/-- Weight of the indices selected by a mask of residue classes in an odd row. -/
noncomputable def residueWeight (m : ℕ) (b : ZMod q → Bool) : ℝ :=
  ∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
    ((2 * m + 1).choose j : ℝ)

private def ratioContrast (ρ : ℝ) (b : ZMod q → Bool) (j : ZMod q) : ℝ :=
  if b j then 1 - ρ else -ρ

private theorem row_total (m : ℕ) :
    (∑ j ∈ range (2 * m + 2), ((2 * m + 1).choose j : ℝ)) = 2 ^ (2 * m + 1) := by
  exact_mod_cast Nat.sum_range_choose (2 * m + 1)

private theorem ratio_observation (ρ : ℝ) (b : ZMod q → Bool) (m : ℕ) :
    observe (ratioContrast ρ (fun a ↦ b (a + (m : ZMod q)))) ((step ^ m) start) =
      residueWeight m b - ρ * 2 ^ (2 * m + 1) := by
  rw [observation_formula, residueWeight, sum_filter, ← row_total m, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [ratioContrast, sub_add_cancel]
  split <;> ring

private theorem initial_ratio_bias (ρ : ℝ) (b : ZMod q → Bool)
    (h0 : 0 < ρ) (h1 : ρ < 1) (hh : ρ ≠ 1 / 2) :
    observe (ratioContrast ρ b) start ≠ 0 := by
  rw [observe_start]
  simp only [ratioContrast]
  split_ifs <;> intro h <;> first | linarith | exact hh (by linarith)

/-- For any ratio strictly between zero and one other than one half, the odd
rows with a residue-class subset of that ratio form a finite set. Its size
is at most the number of nonconstant masks times the dimension minus one. -/
theorem finite_ratio_rows_card_le (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hh : ρ ≠ 1 / 2) :
    ∃ z : Finset ℕ,
      (∀ m, m ∈ z ↔ ∃ b : ZMod q → Bool, residueWeight m b = ρ * 2 ^ (2 * m + 1)) ∧
      z.card ≤ (2 ^ q - 2) * (q - 1) := by
  classical
  have hz (b : ZMod q → Bool) :=
    A397501Spectral.observation_zeros_lt_finrank step step_symmetric step_nonneg
      start start_kernel (observe (ratioContrast ρ b)) (initial_ratio_bias ρ b h0 h1 hh)
  choose roots mem_roots bound_roots using hz
  let b0 : ZMod q → Bool := fun _ ↦ false
  let b1 : ZMod q → Bool := fun _ ↦ true
  let masks : Finset (ZMod q → Bool) := (univ.erase b0).erase b1
  have hmem (b : ZMod q → Bool) : b ∈ masks ↔ b ≠ b0 ∧ b ≠ b1 := by
    simp [masks, and_comm]
  have hnot : b1 ≠ b0 := by
    intro h
    have hv := congrFun h (0 : ZMod q)
    simp [b0, b1] at hv
  have hmasks : masks.card = 2 ^ q - 2 := by
    have hb0 : b0 ∈ (univ : Finset (ZMod q → Bool)) := mem_univ _
    have hb1 : b1 ∈ (univ : Finset (ZMod q → Bool)).erase b0 :=
      mem_erase.mpr ⟨hnot, mem_univ _⟩
    dsimp only [masks]
    rw [card_erase_of_mem hb1, card_erase_of_mem hb0, card_univ]
    simp [ZMod.card, Nat.sub_sub]
  refine ⟨masks.biUnion roots, ?_, ?_⟩
  · intro m
    rw [mem_biUnion]
    constructor
    · rintro ⟨b, hb, hm⟩
      let translated : ZMod q → Bool := fun a ↦ b (a - (m : ZMod q))
      refine ⟨translated, sub_eq_zero.mp ?_⟩
      rw [← ratio_observation]
      have hinverse : (fun a ↦ translated (a + (m : ZMod q))) = b := by
        funext a
        simp [translated]
      rw [hinverse]
      exact (mem_roots b m).mp hm
    · rintro ⟨b, hb⟩
      let shifted : ZMod q → Bool := fun a ↦ b (a + (m : ZMod q))
      refine ⟨shifted, (hmem shifted).mpr ⟨?_, ?_⟩, (mem_roots shifted m).mpr ?_⟩
      · intro h
        have he : b = b0 := by
          funext a
          simpa [shifted, b0] using congrFun h (a - (m : ZMod q))
        have hp : 0 < ρ * (2 : ℝ) ^ (2 * m + 1) := by positivity
        rw [he] at hb
        simp [residueWeight, b0] at hb
        linarith
      · intro h
        have he : b = b1 := by
          funext a
          simpa [shifted, b1] using congrFun h (a - (m : ZMod q))
        have hp : 0 < (2 : ℝ) ^ (2 * m + 1) := by positivity
        rw [he] at hb
        simp [residueWeight, b1, row_total] at hb
        nlinarith [mul_pos (sub_pos.mpr h1) hp]
      · exact (ratio_observation ρ b m).trans (sub_eq_zero.mpr hb)
  · calc
      (masks.biUnion roots).card ≤ masks.card * (q - 1) := by
        apply card_biUnion_le_card_mul
        intro b hb
        have he : (roots b).card < q := by
          simpa [E, finrank_euclideanSpace, ZMod.card] using bound_roots b
        omega
      _ = (2 ^ q - 2) * (q - 1) := by rw [hmasks]

/-- Quantitative version of the fixed-period exclusion for quarter-weight blocks. -/
theorem finite_quarter_rows_card_le :
    ∃ z : Finset ℕ,
      (∀ m, m ∈ z ↔ ∃ b : ZMod q → Bool,
        (∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
          4 * (2 * m + 1).choose j) = 2 ^ (2 * m + 1)) ∧
      z.card ≤ (2 ^ q - 2) * (q - 1) := by
  obtain ⟨z, hm, hz⟩ := finite_ratio_rows_card_le (q := q) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, fun m ↦ (hm m).trans ?_, hz⟩
  apply exists_congr
  intro b
  have he :
      ((∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
        4 * (2 * m + 1).choose j : ℕ) : ℝ) = 4 * residueWeight m b := by
    push_cast
    rw [residueWeight, mul_sum]
  have ht : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 1) := by push_cast; rfl
  constructor
  · intro h
    have hcast : ((∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
        4 * (2 * m + 1).choose j : ℕ) : ℝ) = ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
      rw [he, ht, h]
      ring
    exact_mod_cast hcast
  · intro h
    have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) h
    rw [he, ht] at hc
    linarith

/-- For a fixed period, eventually no odd Pascal row has a quarter-weight block
that is a union of residue classes. The pattern of residue classes can vary with the row. -/
theorem eventually_no_periodic_quarter :
    ∀ᶠ m : ℕ in atTop, ∀ b : ZMod q → Bool,
      (∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ => b (j : ZMod q)),
        4 * (2 * m + 1).choose j) ≠ 2 ^ (2 * m + 1) := by
  obtain ⟨z, hz, _⟩ := finite_quarter_rows_card_le (q := q)
  filter_upwards [eventually_gt_atTop (z.sup id)] with m hm b hb
  exact hm.not_ge (Finset.le_sup (f := id) ((hz m).mpr ⟨b, hb⟩))

end A397501Periodic

#print axioms A397501Periodic.eventually_no_periodic_quarter

#print axioms A397501Periodic.finite_ratio_rows_card_le
#print axioms A397501Periodic.finite_quarter_rows_card_le
