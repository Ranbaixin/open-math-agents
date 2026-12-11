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

private def signs (b : ZMod q → Bool) (j : ZMod q) : ℝ := if b j then 3 else -1

private theorem no_balance_eventually (b : ZMod q → Bool) :
    ∀ᶠ m : ℕ in atTop,
      (∑ j ∈ range (2 * m + 2), ((2 * m + 1).choose j : ℝ) *
        signs b ((j : ZMod q) - (m : ZMod q))) ≠ 0 := by
  have hstart : observe (signs b) (start (q := q)) ≠ 0 := by
    rw [observe_start]
    simp only [signs]
    split_ifs <;> norm_num
  filter_upwards [A397501Spectral.eventually_ne_zero_observation step step_symmetric
    step_nonneg start start_kernel (observe (signs b)) hstart] with m hm
  rwa [observation_formula] at hm

/-- For a fixed period, eventually no odd Pascal row has a quarter-weight block
that is a union of residue classes. The pattern of residue classes can vary with the row. -/
theorem eventually_no_periodic_quarter :
    ∀ᶠ m : ℕ in atTop, ∀ b : ZMod q → Bool,
      (∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ => b (j : ZMod q)),
        4 * (2 * m + 1).choose j) ≠ 2 ^ (2 * m + 1) := by
  filter_upwards [eventually_all.mpr (fun b => no_balance_eventually (q := q) b)] with m hm
  intro b h
  let shifted : ZMod q → Bool := fun a => b (a + (m : ZMod q))
  have h' := hm shifted
  apply h'
  have hCast : (∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ => b (j : ZMod q)),
      (4 : ℝ) * ((2 * m + 1).choose j : ℝ)) = 2 ^ (2 * m + 1) := by exact_mod_cast h
  have hTotal : (∑ j ∈ range (2 * m + 2), ((2 * m + 1).choose j : ℝ)) =
      2 ^ (2 * m + 1) := by exact_mod_cast Nat.sum_range_choose (2 * m + 1)
  rw [sum_filter] at hCast
  rw [← sub_eq_zero.mpr (hCast.trans hTotal.symm), ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [signs, shifted, sub_add_cancel]
  split <;> ring

end A397501Periodic

#print axioms A397501Periodic.eventually_no_periodic_quarter
