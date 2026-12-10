import Mathlib

/-!
# A finite classification and a degree threshold for MathOverflow 139299

The original sum is over all weak compositions, without multinomial weights.
We first compare all positive power sums at fixed first and second moments.
The argument uses a quadratic majorant and the formal Newton identities.
The one-exceptional-coordinate reduction is also known by a different method
(Brazitikos and Pandis, arXiv:2512.12254). No analytic extremum theorem from
that paper is assumed here.
-/

noncomputable section
open Finset

namespace EqualMaximum

variable {n k m : ℕ}

/-- The sum in the question, with nonnegative integer exponents. -/
def H (x : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (univ : Finset (Fin n)).finsuppAntidiag m, ∏ i, x i ^ d i

theorem H_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (m : ℕ) : 0 ≤ H x m :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => pow_nonneg (hx i) _

theorem H_abs (x : Fin n → ℝ) (m : ℕ) : H x m ≤ H (fun i => |x i|) m := by
  apply sum_le_sum
  intro d _
  exact (le_abs_self _).trans (by simp only [Finset.abs_prod, abs_pow, le_refl])

theorem H_scale (x : Fin n → ℝ) (r : ℝ) (m : ℕ) :
    H (fun i => r * x i) m = r ^ m * H x m := by
  unfold H
  rw [Finset.mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, (mem_finsuppAntidiag.mp hd).1]

theorem H_const (n m : ℕ) (a : ℝ) :
    H (fun _ : Fin n => a) m = ((n + m - 1).choose m : ℝ) * a ^ m := by
  unfold H
  have h : ∀ d ∈ (univ : Finset (Fin n)).finsuppAntidiag m,
      (∏ i, a ^ d i) = a ^ m := fun d hd => by
    rw [prod_pow_eq_pow_sum, (mem_finsuppAntidiag.mp hd).1]
  rw [sum_congr rfl h, sum_const, card_finsuppAntidiag_nat_eq_choose]
  simp [nsmul_eq_mul]

section Series
open PowerSeries

private def geom (a : ℝ) : PowerSeries ℝ := PowerSeries.mk fun j => a ^ j
private def shift (a : ℝ) : PowerSeries ℝ := PowerSeries.mk fun j => a ^ (j + 1)

private theorem H_coeff (x : Fin n → ℝ) (m : ℕ) :
    H x m = coeff m (∏ i, geom (x i)) := by
  simp only [H, coeff_prod, geom, coeff_mk]

private theorem geom_deriv (a : ℝ) :
    derivative ℝ (geom a) = geom a * shift a := by
  ext j
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geom, shift, coeff_mk]
  have h : ∀ i ∈ range j.succ, a ^ i * a ^ (j - i + 1) = a ^ (j + 1) := by
    intro i hi
    rw [← pow_add, show i + (j - i + 1) = j + 1 by have := mem_range.mp hi; omega]
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, mul_comm]

private theorem prod_deriv (x : Fin n → ℝ) (s : Finset (Fin n)) :
    derivative ℝ (∏ i ∈ s, geom (x i)) =
      (∏ i ∈ s, geom (x i)) * (∑ i ∈ s, shift (x i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Derivation.leibniz, geom_deriv, ih]
    simp only [smul_eq_mul]
    ring

theorem newton (x : Fin n → ℝ) (m : ℕ) :
    H x (m + 1) * (m + 1 : ℝ) =
      ∑ ij ∈ antidiagonal m, H x ij.1 * (∑ i, x i ^ (ij.2 + 1)) := by
  rw [H_coeff, ← coeff_derivative, prod_deriv, coeff_mul]
  simp only [map_sum, shift, coeff_mk, H_coeff]

end Series

theorem H_zero (x : Fin n → ℝ) : H x 0 = 1 := by
  simp [H_coeff, PowerSeries.coeff_zero_eq_constantCoeff, geom,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem H_compare {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hp : ∀ j : ℕ, ∑ i, x i ^ j ≤ ∑ i, y i ^ j) (m : ℕ) : H x m ≤ H y m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [H_zero]
    | succ m =>
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < m + 1)
      rw [newton, newton]
      refine sum_le_sum fun ij hij => mul_le_mul (ih _ ?_) (hp _)
        (sum_nonneg fun i _ => pow_nonneg (hx i) _) (H_nonneg hy _)
      have := mem_antidiagonal.mp hij
      omega

/-- The extremal competitor has one coordinate b and k copies of a. -/
def spike (k : ℕ) (a b : ℝ) : Fin (k + 1) → ℝ := Fin.cons b fun _ => a

theorem spike_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ∀ i, 0 ≤ spike k a b i := by
  intro i
  cases i using Fin.cases <;> simp [spike, ha, hb]

theorem spike_sum (k j : ℕ) (a b : ℝ) :
    ∑ i, spike k a b i ^ j = b ^ j + k * a ^ j := by
  simp [spike, Fin.sum_univ_succ, nsmul_eq_mul]

/-- Multiplication by z costs only the replacement z ≤ b in the quadratic term.
This maintains equality at both support points, even when they coincide. -/
private theorem majorant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    ∃ v w : ℝ, 0 ≤ v ∧ 0 ≤ w ∧
      b ^ j = a ^ j + v * (b - a) + w * (b - a) ^ 2 ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ b →
        z ^ j ≤ a ^ j + v * (z - a) + w * (z - a) ^ 2 := by
  induction j with
  | zero => exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, w, hv, hw, he, h⟩ := ih
    refine ⟨a ^ j + a * v, v + b * w, by positivity, by positivity, ?_, ?_⟩
    · rw [pow_succ b, he, pow_succ a]
      ring
    · intro z hz hzb
      rw [pow_succ z, pow_succ a]
      have hwz := mul_le_mul_of_nonneg_left hzb (show 0 ≤ w * (z - a)^2 by positivity)
      linarith only [mul_le_mul_of_nonneg_right (h z hz hzb) hz, hwz]

theorem moment_bound {x : Fin (k + 1) → ℝ} {a b : ℝ}
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : ∑ i, x i = b + k * a) (hq : ∑ i, x i ^ 2 = b ^ 2 + k * a ^ 2) :
    ∀ j : ℕ, ∑ i, x i ^ j ≤ ∑ i, spike k a b i ^ j := by
  have h₁ : ∑ i, (x i - a) = b - a := by
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have h₂ : ∑ i, (x i - a) ^ 2 = (b - a) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hq, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hxb (i) : x i ≤ b := by
    have h := single_le_sum (s := univ) (f := fun j => (x j - a)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [h₂] at h
    nlinarith
  intro j
  obtain ⟨v, w, -, -, he, h⟩ := majorant ha (ha.trans hab) j
  rw [spike_sum, he]
  refine (sum_le_sum fun i _ => h (x i) (hx i) (hxb i)).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁, h₂,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Fixed sum and square sum determine the two support points. -/
private theorem support {x : Fin (k + 1) → ℝ} (hk : 0 < k) (hx : ∀ i, 0 ≤ x i)
    (hq : ∑ i, x i ^ 2 = (k : ℝ) + 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ ∑ i, x i = b + k * a ∧
      b ^ 2 + k * a ^ 2 = (k : ℝ) + 1 := by
  let s := ∑ i, x i
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 ≤ s := sum_nonneg fun i _ => hx i
  have hl : (k : ℝ) + 1 ≤ s ^ 2 := hq ▸ sum_sq_le_sq_sum_of_nonneg (s := univ)
    (f := x) (fun i _ => hx i)
  have hu : s ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
    rw [hq] at h
    simpa only [s, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, sq] using h
  let r := Real.sqrt ((((k : ℝ) + 1) ^ 2 - s ^ 2) / k)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : (k : ℝ) * r ^ 2 = (k + 1 : ℝ)^2 - s ^ 2 := by
    rw [show r ^ 2 = _ from Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hu) hk'.le)]
    field_simp
  have hrs : r ≤ s := by
    have h : (k : ℝ) * r ^ 2 ≤ k * s ^ 2 := by
      rw [hr2]
      nlinarith [mul_le_mul_of_nonneg_left hl hk'.le]
    nlinarith [le_of_mul_le_mul_left h hk']
  let a := (s - r) / ((k : ℝ) + 1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hrs) (by positivity)
  refine ⟨a, a + r, ha, by linarith, ?_, ?_⟩
  · change s = _
    unfold a
    field_simp
    ring
  · unfold a
    field_simp
    linear_combination ((k : ℝ) + 1) * hr2

/-- Original question on the unit sphere, including both possible signs of t. -/
def Equal (n m : ℕ) : Prop :=
  ∃ t : ℝ, (∑ _i : Fin n, t ^ 2) = 1 ∧
    ∀ x : Fin n → ℝ, (∑ i, x i ^ 2) = 1 → H x m ≤ H (fun _ : Fin n => t) m

/-- Value at the all-ones vector in dimension k+1. -/
def count (k m : ℕ) : ℝ := (k + m).choose m

theorem count_pos (k m : ℕ) : 0 < count k m := by
  unfold count
  exact_mod_cast Nat.choose_pos (Nat.le_add_left m k)

private theorem H_ones (k m : ℕ) : H (fun _ : Fin (k + 1) => 1) m = count k m := by
  rw [H_const, show k + 1 + m - 1 = k + m by omega, one_pow, mul_one]
  rfl

/-- Rescaled sphere. -/
def Wins (k m : ℕ) : Prop :=
  ∀ x : Fin (k + 1) → ℝ, (∑ i, x i ^ 2) = (k : ℝ) + 1 → H x m ≤ count k m

private theorem sq_scale (x : Fin n → ℝ) (r : ℝ) :
    (∑ i, (r * x i)^2) = r^2 * ∑ i, x i ^ 2 := by
  simp only [mul_pow, Finset.mul_sum]

theorem equal_iff_wins (k m : ℕ) : Equal (k + 1) m ↔ Wins k m := by
  let r := Real.sqrt ((k : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hinv : r⁻¹ ^ 2 * ((k : ℝ) + 1) = 1 := by
    rw [← hr2, inv_pow, inv_mul_cancel₀ (by positivity)]
  constructor
  · rintro ⟨t, ht, h⟩ x hx
    have ht2 : (k + 1 : ℝ) * t ^ 2 = 1 := by simpa [nsmul_eq_mul] using ht
    have ht' : |r * t| = 1 := by
      have hs : |r * t| ^ 2 = 1 := by rw [sq_abs, mul_pow, hr2, ht2]
      nlinarith [abs_nonneg (r * t)]
    have h₁ := h (fun i => r⁻¹ * x i) (by rw [sq_scale, hx, hinv])
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hr.le m)
    rw [H_scale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul,
      ← H_scale] at h₂
    refine h₂.trans ((H_abs _ _).trans ?_)
    simp only [ht', H_ones, le_refl]
  · intro h
    refine ⟨r⁻¹, by simpa [nsmul_eq_mul, mul_comm] using hinv, ?_⟩
    intro x hx
    have h₁ := h (fun i => r * x i) (by rw [sq_scale, hx, mul_one, hr2])
    rw [H_scale] at h₁
    apply le_of_mul_le_mul_left _ (pow_pos hr m)
    rw [← H_scale (fun _ : Fin (k + 1) => r⁻¹), mul_inv_cancel₀ hr.ne', H_ones]
    exact h₁

theorem dimension_one (m : ℕ) : Equal 1 m := by
  refine ⟨1, by simp, ?_⟩
  intro x hx
  have h : x 0 ^ 2 = 1 := by simpa using hx
  have he : (fun i => |x i|) = fun _ : Fin 1 => (1 : ℝ) := by
    funext i
    rw [Subsingleton.elim i 0]
    nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  exact (H_abs x m).trans_eq (congrArg (fun y => H y m) he)

def S (k m : ℕ) (a b : ℝ) : ℝ := H (spike k a b) m

/-- Exact reduction, with the norm constraint retained in both directions. -/
theorem spike_test (hk : 0 < k) (m : ℕ) : Wins k m ↔
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ^ 2 + k * a ^ 2 = (k : ℝ) + 1 →
      S k m a b ≤ count k m := by
  constructor
  · intro h a b _ _ hn
    exact h (spike k a b) (by rw [spike_sum, hn])
  · intro h x hx
    have hp (i) := abs_nonneg (x i)
    have hq : ∑ i, |x i| ^ 2 = (k : ℝ) + 1 := by simp only [sq_abs, hx]
    obtain ⟨a, b, ha, hab, hs, hn⟩ := support hk hp hq
    exact (H_abs x m).trans ((H_compare hp (spike_nonneg ha (ha.trans hab) k)
      (moment_bound hp ha hab hs (hq.trans hn.symm)) m).trans (h a b ha hab hn))

theorem S_formula (k m : ℕ) (a b : ℝ) :
    S k m a b = ∑ j ∈ range (m + 1), ((k + j - 1).choose j : ℝ) * a ^ j * b ^ (m - j) := by
  have hc (j : ℕ) : PowerSeries.coeff j (geom a ^ k) = ((k + j - 1).choose j : ℝ) * a ^ j := by
    simpa only [H_coeff, prod_const, card_univ, Fintype.card_fin] using H_const k j a
  rw [S, H_coeff, Fin.prod_univ_succ]
  simp only [spike, Fin.cons_zero, Fin.cons_succ, prod_const, card_univ, Fintype.card_fin]
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j _
  rw [hc]
  simp only [geom, PowerSeries.coeff_mk]

theorem S_step (k m : ℕ) (a b : ℝ) :
    S k (m + 1) a b = b * S k m a b + ((k + m).choose (m + 1) : ℝ) * a ^ (m + 1) := by
  rw [S_formula, sum_range_succ, S_formula, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one, show k + (m + 1) - 1 = k + m by omega]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [show m + 1 - j = (m - j) + 1 by have := mem_range.mp hj; omega, pow_succ b]
  ring

/-- Drift in the recurrence for S minus its value at the diagonal. -/
def drift (k j : ℕ) (a b : ℝ) : ℝ := j * (b - 1) - k * (1 - a ^ j)

theorem difference_step (k m : ℕ) (a b : ℝ) :
    ((m : ℝ) + 1) * (S k (m + 1) a b - count k (m + 1)) =
    ((m : ℝ) + 1) * b * (S k m a b - count k m) + count k m * drift k (m + 1) a b := by
  have h₁ : count k (m + 1) * (m + 1 : ℝ) = ((k : ℝ) + m + 1) * count k m := by
    unfold count
    rw [← Nat.add_assoc]
    exact_mod_cast (Nat.add_one_mul_choose_eq (k + m) m).symm
  have h₂ : ((k + m).choose (m + 1) : ℝ) * (m + 1 : ℝ) = count k m * k := by
    unfold count
    have h := Nat.choose_succ_right_eq (k + m) m
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  rw [S_step, drift, Nat.cast_add, Nat.cast_one]
  linear_combination a ^ (m + 1) * h₂ - h₁

private theorem geom_bound {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    (j : ℝ) * ((1 - a) * a ^ j) ≤ 1 - a ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : 0 ≤ ((j : ℝ) + 1) * (1 - a) ^ 2 * a ^ j := by positivity
    linarith only [ih, h]

private theorem drift_next {a b : ℝ} (ha : 0 ≤ a)
    (hd : 0 < drift k m a b) : 0 < drift k (m + 1) a b := by
  unfold drift at *
  have h : (k : ℝ) * ((1 - a) * a ^ m) < b - 1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hd, mul_le_mul_of_nonneg_left (geom_bound ha m) (Nat.cast_nonneg (α := ℝ) k)]
  rw [Nat.cast_succ, pow_succ]
  linarith only [hd, h]

theorem loss_drift {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : count k m < S k m a b) : 0 < drift k m a b := by
  induction m with
  | zero => simp [count, S, H_zero] at hl
  | succ m ih =>
    by_cases hp : count k m < S k m a b
    · exact drift_next ha (ih hp)
    · have hn := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ ((m : ℝ) + 1) * b by positivity) (sub_nonpos.mpr (le_of_not_gt hp))
      have hp' := mul_pos (show 0 < (m : ℝ) + 1 by positivity) (sub_pos.mpr hl)
      apply pos_of_mul_pos_right _ (count_pos k m).le
      linarith only [difference_step k m a b, hn, hp']

/-- A strict counterexample of this shape stays a counterexample in all higher degrees. -/
theorem loss_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : count k m < S k m a b) : count k (m + 1) < S k (m + 1) a b := by
  have hd := drift_next ha (loss_drift ha hb hl)
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ (m : ℝ) + 1 by positivity)
  rw [difference_step]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sub_pos.mpr hl).le)
    (mul_pos (count_pos k m) hd)

theorem lose_forever (hk : 0 < k) {j : ℕ} (hl : ¬ Wins k m) (hmj : m ≤ j) :
    ¬ Wins k j := by
  rw [spike_test hk] at hl ⊢
  push Not at hl
  obtain ⟨a, b, ha, hab, hn, hl⟩ := hl
  intro h
  apply (h a b ha hab hn).not_gt
  clear h
  induction j, hmj using Nat.le_induction with
  | base => exact hl
  | succ i _ ih => exact loss_step ha (ha.trans hab) ih

theorem axis (k m : ℕ) (b : ℝ) : S k m 0 b = b ^ m := by
  induction m with
  | zero => simp [S, H_zero]
  | succ m ih => rw [S_step, ih, zero_pow (by omega), mul_zero, add_zero, pow_succ', mul_comm b]

theorem eventually_loses (hk : 0 < k) : ∃ m, ¬ Wins k m := by
  let b := Real.sqrt ((k : ℝ) + 1)
  have hb : 1 < b := by
    have h : (0 : ℝ) < k := by exact_mod_cast hk
    have hsq : b ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ b := Real.sqrt_nonneg _
    nlinarith
  have hb' : 0 < b := by linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k hb
  obtain ⟨j, hj, hu⟩ := ((Filter.eventually_ge_atTop k).and
    (hlim.eventually (gt_mem_nhds (show 0 < (b ^ k)⁻¹ by positivity)))).exists
  have hj' : (j : ℝ) ^ k < b ^ (j - k) := by
    have h := (div_lt_iff₀ (pow_pos hb' j)).mp hu
    rwa [mul_comm _ (b ^ j), ← pow_sub₀ _ hb'.ne' hj] at h
  have hchoose : count k (j - k) ≤ (j : ℝ) ^ k := by
    unfold count
    rw [← Nat.choose_symm_add, Nat.add_sub_of_le hj]
    exact_mod_cast Nat.choose_le_pow j k
  refine ⟨j - k, fun hw => (hchoose.trans_lt hj').not_ge ?_⟩
  have h := (spike_test hk _).mp hw 0 b le_rfl hb'.le (by
    rw [show b ^ 2 = (k : ℝ) + 1 from Real.sq_sqrt (by positivity)]
    ring)
  rwa [axis] at h

open scoped Classical in
/-- First losing degree in dimension k+1, where k is positive. -/
def cutoff (k : ℕ) (hk : 0 < k) : ℕ := Nat.find (eventually_loses hk)

theorem degree_threshold (hk : 0 < k) (m : ℕ) :
    Equal (k + 1) m ↔ m < cutoff k hk := by
  classical
  rw [equal_iff_wins]
  constructor
  · intro hw
    exact lt_of_not_ge fun h => lose_forever hk (Nat.find_spec (eventually_loses hk)) h hw
  · exact fun hm => not_not.mp (Nat.find_min (eventually_loses hk) hm)

theorem degree_zero (n : ℕ) : Equal (n + 1) 0 := by
  rw [equal_iff_wins]
  intro x _
  simp [H_zero, count]

open Polynomial

/-- Slice with exceptional coordinate 1 and the other k coordinates t. -/
def slice (k m : ℕ) : ℝ[X] :=
  ∑ j ∈ range (m + 1), C ((k + j - 1).choose j : ℝ) * X ^ j

theorem slice_eval (k m : ℕ) (t : ℝ) : (slice k m).eval t = S k m t 1 := by
  simp [slice, eval_finsetSum, S_formula]

/-- Integer-coefficient test polynomial, viewed over the reals. -/
def gap (k m : ℕ) : ℝ[X] :=
  C (count k m ^ 2) * (1 + C (k : ℝ) * X ^ 2) ^ m -
    C (((k : ℝ) + 1) ^ m) * slice k m ^ 2

theorem gap_eval (k m : ℕ) (t : ℝ) :
    (gap k m).eval t = count k m ^ 2 * (1 + k * t ^ 2) ^ m -
      ((k : ℝ) + 1) ^ m * S k m t 1 ^ 2 := by
  simp only [gap, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_one, eval_X, slice_eval]

theorem param_test (k m : ℕ) {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hn : b ^ 2 * (1 + k * t ^ 2) = (k : ℝ) + 1) :
    S k m (b * t) b ≤ count k m ↔ 0 ≤ (gap k m).eval t := by
  have hvec : spike k (b * t) b = fun i => b * spike k t 1 i := by
    funext i
    cases i using Fin.cases <;> simp [spike]
  have hsc : S k m (b * t) b = b ^ m * S k m t 1 := by
    unfold S
    rw [hvec, H_scale]
  have hnn : 0 ≤ S k m (b * t) b := H_nonneg (spike_nonneg (by positivity) hb _) _
  rw [← sq_le_sq₀ hnn (count_pos k m).le, hsc, gap_eval, sub_nonneg, ← hn,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
  rw [mul_right_comm (b ^ (m * 2))]
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (1 + (k : ℝ) * t ^ 2) ^ m)).symm

theorem interval_test (hk : 0 < k) (m : ℕ) :
    Equal (k + 1) m ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (gap k m).eval t := by
  rw [equal_iff_wins, spike_test hk]
  constructor
  · intro h t ht
    let d := 1 + (k : ℝ) * t ^ 2
    have hd : 0 < d := by unfold d; positivity
    let b := Real.sqrt (((k : ℝ) + 1) / d)
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hn : b ^ 2 * d = (k : ℝ) + 1 := by
      unfold b
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hd.ne']
    refine (param_test k m ht.1 hb hn).mp
      (h _ _ (mul_nonneg hb ht.1) (mul_le_of_le_one_right hb ht.2) ?_)
    unfold d at hn
    linarith only [hn]
  · intro h a b ha hab hn
    have hb : 0 < b := by
      by_contra! hle
      have hb0 := le_antisymm hle (ha.trans hab)
      have ha0 := le_antisymm (hab.trans hle) ha
      rw [hb0, ha0] at hn
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have ht := div_nonneg ha hb.le
    have hbt : b * (a / b) = a := by field_simp
    have he : b ^ 2 * (1 + k * (a / b) ^ 2) = (k : ℝ) + 1 := by
      rw [← hn, mul_add, mul_one, mul_left_comm (b ^ 2), ← mul_pow, hbt]
    simpa only [hbt] using (param_test k m ht hb.le he).mpr
      (h (a / b) ⟨ht, (div_le_one hb).mpr hab⟩)

/-- Endpoints and real interior critical points. The roots of the zero
polynomial form the empty multiset by convention. -/
def tests (p : ℝ[X]) : Finset ℝ := by
  classical
  exact insert 0 (insert 1 (p.derivative.roots.toFinset.filter fun t => 0 < t ∧ t < 1))

theorem finite_test (p : ℝ[X]) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval t) ↔ ∀ t ∈ tests p, 0 ≤ p.eval t := by
  classical
  constructor
  · intro h t ht
    apply h t
    simp only [tests, mem_insert, mem_filter] at ht
    rcases ht with rfl | rfl | ⟨_, hl, hu⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hl.le, hu.le⟩
  · intro h t ht
    have h₀ := h 0 (by simp [tests])
    by_cases hz : p.derivative = 0
    · rw [eq_C_of_derivative_eq_zero hz, eval_C] at h₀ ⊢
      exact h₀
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) p.continuous.continuousOn
    apply le_trans _ (hmin ht)
    apply h u
    rcases hu.1.eq_or_lt with he | hl
    · simp [tests, ← he]
    rcases hu.2.eq_or_lt with he | hr
    · simp [tests, he]
    have hroot := (hmin.isLocalMin (Icc_mem_nhds hl hr)).hasDerivAt_eq_zero (p.hasDerivAt u)
    have hmem := (mem_roots hz).mpr (show p.derivative.IsRoot u from hroot)
    simp [tests, hmem, hl, hr]

/-- All dimensions ≥ 2 and all degrees, with no sign hypothesis on the input. -/
theorem classification (hk : 0 < k) (m : ℕ) :
    Equal (k + 1) m ↔ ∀ t ∈ tests (gap k m), 0 ≤ (gap k m).eval t :=
  (interval_test hk m).trans (finite_test _)

theorem cutoff_test (hk : 0 < k) (m : ℕ) :
    m < cutoff k hk ↔ ∀ t ∈ tests (gap k m), 0 ≤ (gap k m).eval t :=
  (degree_threshold hk m).symm.trans (classification hk m)

end EqualMaximum
