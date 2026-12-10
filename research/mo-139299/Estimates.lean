import Classification

/-!
# Uniform exponential bounds for the threshold problem

Partial exponential sums between a linear fraction of the exponential and
the full exponential suffice. No exchange of a limit and an extremum is used.
-/
noncomputable section
open Finset Filter Real
open scoped Topology

namespace EqualMaximum

variable {k m j : ℕ} {r y : ℝ}

private def term (y : ℝ) (j : ℕ) : ℝ := y ^ j / j.factorial

private def truncExp (y : ℝ) (m : ℕ) := ∑ j ∈ range (m + 1), term y j

private theorem term_step (y : ℝ) (j : ℕ) :
    term y (j + 1) * (j + 1 : ℝ) = y * term y j := by
  simp only [term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private theorem trunc_lower (hy : 0 ≤ y) (hr : 0 ≤ r) (h : y ≤ m * r) :
    (1 - r) * exp y ≤ truncExp y m := by
  have hb : ∀ j, m ≤ j → truncExp y (j + 1) ≤ truncExp y m + r * truncExp y j := by
    have ht (i : ℕ) (hi : m ≤ i) : term y (i + 1) ≤ r * term y i := by
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < i + 1)
      rw [term_step]
      have hc : (m : ℝ) ≤ i := by exact_mod_cast hi
      have ht' : 0 ≤ term y i := by unfold term; positivity
      have h' : y ≤ ((i : ℝ) + 1) * r := h.trans
        (mul_le_mul_of_nonneg_right (by linarith) hr)
      linarith only [mul_le_mul_of_nonneg_right h' ht']
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      have ht' : term y m ≤ truncExp y m := single_le_sum
        (f := term y) (fun i _ => by unfold term; positivity) (mem_range.mpr (by omega))
      unfold truncExp
      rw [sum_range_succ]
      exact add_le_add le_rfl ((ht m le_rfl).trans (mul_le_mul_of_nonneg_left ht' hr))
    | succ i hi ih =>
      have hp := ht (i + 1) (by omega)
      unfold truncExp at *
      rw [sum_range_succ _ (i + 1 + 1), sum_range_succ _ (i + 1)]
      rw [sum_range_succ _ (i + 1)] at ih
      linarith
  have hsum : Tendsto (fun j => ∑ i ∈ range j, term y i) atTop (𝓝 (exp y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp y).tendsto_sum_nat
  have hu : Tendsto (truncExp y) atTop (𝓝 (exp y)) :=
    hsum.comp (tendsto_add_atTop_nat 1)
  have hv := le_of_tendsto_of_tendsto
    (hu.comp (tendsto_add_atTop_nat 1)) (tendsto_const_nhds.add (tendsto_const_nhds.mul hu))
    ((eventually_ge_atTop m).mono (fun i hi => hb i hi))
  linarith

private theorem term_mode (m j : ℕ) : term m j ≤ term m m := by
  have hn (i : ℕ) : 0 ≤ term m i := by unfold term; positivity
  rcases le_total j m with hj | hj
  · induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < i + 1)
      rw [term_step, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (hn i)
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < i + 1)
      rw [term_step, mul_comm (term _ _)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hi) (hn i)

private theorem exp_mode (m : ℕ) :
    exp m ≤ (4 * (m : ℝ) + 2) * ((m : ℝ) ^ m / m.factorial) := by
  have h := trunc_lower (Nat.cast_nonneg (α := ℝ) m) (by norm_num : (0 : ℝ) ≤ 1/2)
    (m := 2*m) (by push_cast; linarith)
  have hb : truncExp m (2*m) ≤ ∑ _i ∈ range (2*m + 1), term m m :=
    sum_le_sum fun j _ => term_mode m j
  rw [sum_const, card_range, nsmul_eq_mul] at hb
  push_cast at hb
  unfold term at hb
  linarith

private theorem choose_lower (k j : ℕ) :
    (k : ℝ) ^ j / j.factorial ≤ ((k + j - 1).choose j : ℝ) := by
  apply (div_le_iff₀' (by positivity : (0 : ℝ) < j.factorial)).mpr
  have h := Nat.pow_succ_le_ascFactorial k j
  rw [Nat.ascFactorial_eq_factorial_mul_choose'] at h
  exact_mod_cast h

theorem slice_upper (k m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    S k m t 1 ≤ exp (((k : ℝ) + m) * t) := by
  rw [S_formula]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
  refine sum_le_sum fun j hj => ?_
  rw [one_pow, mul_one, mul_pow, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (Nat.choose_le_pow_div j (k + j - 1)).trans ?_
  have hu : ((k + j - 1 : ℕ) : ℝ) ≤ (k : ℝ) + m := by
    exact_mod_cast (show k + j - 1 ≤ k + m by have := mem_range.mp hj; omega)
  gcongr

theorem slice_lower {t : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (h : k * t ≤ m * r) :
    (1 - r) * exp (k * t) ≤ S k m t 1 := by
  rw [S_formula]
  refine (trunc_lower (by positivity) hr h).trans (sum_le_sum fun j _ => ?_)
  rw [term, one_pow, mul_one, mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (choose_lower _ _) (by positivity)

theorem count_upper (k : ℕ) (hm : 0 < m) :
    count k m ≤ ((((k : ℝ) + m) / m) * exp 1) ^ m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have h : count k m ≤ ((k : ℝ) + m) ^ m / m.factorial := by
    simpa only [count, Nat.cast_add] using Nat.choose_le_pow_div (α := ℝ) m (k + m)
  refine h.trans ?_
  rw [mul_pow, exp_one_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m) (by positivity))
  rw [div_pow]
  apply le_of_eq
  field_simp

theorem count_lower (hk : 0 < k) (hm : 0 < m) :
    (((k : ℝ) / m) * exp 1) ^ m ≤ (4 * (m : ℝ) + 2) * count k m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (k : ℝ) ^ m / m.factorial ≤ count k m := by
    unfold count
    apply (choose_lower k m).trans
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [show l.succ + m - 1 = l + m by omega]
    exact_mod_cast Nat.choose_le_choose m (show l + m ≤ l.succ + m by omega)
  rw [mul_pow, exp_one_pow]
  refine (mul_le_mul_of_nonneg_left (exp_mode m) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [div_pow]
  apply le_of_eq
  field_simp

/-- A strict loss forces the exceptional entry to be genuinely large. -/
theorem loss_location {a b : ℝ} (hk : 0 < k) (hm : 0 < m) (ha : 0 ≤ a)
    (hab : a ≤ b) (hn : b ^ 2 + k * a ^ 2 = (k : ℝ) + 1)
    (hl : count k m < S k m a b) :
    1 < b ∧ a ≤ 1 ∧ (k : ℝ) < m * (b + 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha' : a ≤ 1 := by
    have h : ((k : ℝ) + 1) * a ^ 2 ≤ (k + 1 : ℝ) * 1 := by nlinarith
    nlinarith [le_of_mul_le_mul_left h (by positivity : 0 < (k : ℝ) + 1)]
  have hd := sub_pos.mp (show 0 < (m : ℝ) * (b - 1) - k * (1 - a ^ m) from
    loss_drift ha (ha.trans hab) hl)
  have hb : 1 < b := by
    have h := mul_nonneg hk'.le (sub_nonneg.mpr (pow_le_one₀ ha ha' (n := m)))
    exact sub_pos.mp (pos_of_mul_pos_right (h.trans_lt hd) hm'.le)
  refine ⟨hb, ha', ?_⟩
  have hg (j : ℕ) : (1 + j * (1 - a)) * a ^ j ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have h : 0 ≤ ((j : ℝ) + 1) * (1 - a) ^ 2 * a ^ j := by positivity
      linarith only [ih, h]
  have he : 0 < 1 + (m : ℝ) * (1 - a) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hm'.le (sub_nonneg.mpr ha'))
  have hf : (k : ℝ) * (1 - a) < (1 + (m : ℝ) * (1 - a)) * (b - 1) := by
    apply lt_of_mul_lt_mul_left _ hm'.le
    linarith only [mul_lt_mul_of_pos_left hd he, mul_le_mul_of_nonneg_left (hg m) hk'.le]
  have h₁ : b - a < (m : ℝ) * (1 - a ^ 2) := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hb.le)
    linear_combination (1 + a) * hf + hn
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hb.le)
  have ht := mul_lt_mul_of_pos_left h₁ hk'
  linarith only [ht, mul_le_mul_of_nonneg_left ha' hk'.le, congrArg (fun x => (m : ℝ) * x) hn]

theorem S_rescale (k m : ℕ) (t b : ℝ) : S k m (b * t) b = b ^ m * S k m t 1 := by
  have he : spike k (b * t) b = fun i => b * spike k t 1 i := by
    funext i
    cases i using Fin.cases <;> simp [spike]
  unfold S
  rw [he, H_scale]

/-- The profile whose maximum determines the degree scale. -/
def profile (r : ℝ) := exp (r - 1) ^ 2 - r ^ 2

def Peak (r : ℝ) : Prop :=
  0 ≤ r ∧ r < 1 ∧ 0 < profile r ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, profile u ≤ profile r

theorem peak_exists : ∃ r : ℝ, Peak r := by
  have hc : Continuous profile := by unfold profile; fun_prop
  obtain ⟨r, hr, h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  have hp : 0 < profile r := lt_of_lt_of_le (by simp [profile]; positivity)
    (h (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩))
  refine ⟨r, hr.1, lt_of_le_of_ne hr.2 ?_, hp, fun _ hu => h hu⟩
  rintro rfl
  simp [profile] at hp

/-- An explicit factor tending to one that absorbs the polynomial losses. -/
def slack (m : ℕ) : ℝ := (4 * (m : ℝ) + 2) ^ ((m : ℝ)⁻¹)

theorem slack_ge (m : ℕ) : 1 ≤ slack m := by
  unfold slack
  exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)

theorem slack_pow (hm : 0 < m) : slack m ^ m = 4 * (m : ℝ) + 2 :=
  Real.rpow_inv_natCast_pow (by positivity) hm.ne'

theorem slack_tendsto : Tendsto slack atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun m => ha.trans_le (slack_ge m)), ?_⟩
  intro b hb
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  filter_upwards [eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/7))] with m hm hl
  have hb' : 0 < b := by linarith
  apply lt_of_pow_lt_pow_left₀ m hb'.le
  rw [slack_pow hm]
  have h := (div_lt_iff₀ (pow_pos hb' m)).mp hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [pow_one] at h
  linarith

end EqualMaximum
