import Bounds

/-!
# Sharp square-root growth of the first losing degree

The integer switch in dimension n is asymptotic to C √n with
C = 1 / √(max_{0 ≤ r ≤ 1} (exp(2(r−1)) − r²)).
-/
noncomputable section
open Filter Real
open scoped Topology
namespace EqualMaximum

variable {c r : ℝ} {k m : ℕ}

/-- First losing degree in dimension n. Values below dimension two are unused. -/
def firstLoss (n : ℕ) : ℕ :=
  if h : 0 < n - 1 then cutoff (n - 1) h else 0

theorem firstLoss_iff (hk : 0 < k) (m : ℕ) :
    Equal (k + 1) m ↔ m < firstLoss (k + 1) := by
  simpa [firstLoss, hk] using degree_threshold hk m

def trial (c : ℝ) (k : ℕ) := ⌊c * √(k : ℝ)⌋₊

private theorem root_top : Tendsto (fun k : ℕ => √(k : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem trial_top (hc : 0 < c) : Tendsto (trial c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (root_top.const_mul_atTop hc)

theorem trial_ratio (hc : 0 < c) :
    Tendsto (fun k => (trial c k : ℝ) / √(k : ℝ)) atTop (𝓝 c) := by
  have h := (tendsto_nat_floor_div_atTop.comp (root_top.const_mul_atTop hc)).mul_const c
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply, trial]
  field_simp

theorem trial_small (hc : 0 < c) :
    Tendsto (fun k => (trial c k : ℝ) / k) atTop (𝓝 0) := by
  apply ((trial_ratio hc).div_atTop root_top).congr'
  exact Eventually.of_forall fun k => by
    simp only [div_div, ← sq, sq_sqrt (Nat.cast_nonneg k)]

theorem trial_inverse (hc : 0 < c) :
    Tendsto (fun k : ℕ => (k : ℝ) / (trial c k : ℝ) ^ 2) atTop (𝓝 (1 / c ^ 2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div ((trial_ratio hc).pow 2)
    (by positivity)
  apply h.congr'
  exact Eventually.of_forall fun k => by
    simp only [Pi.div_apply, div_pow, sq_sqrt (Nat.cast_nonneg k), one_div, inv_div]

theorem trial_upper (hc : 0 < c) (r : ℝ) :
    Tendsto (fun k => upperBound k (trial c k) r) atTop (𝓝 (profile r)) := by
  have hd := slack_tendsto.comp (trial_top hc)
  have he := (Real.continuous_exp.tendsto (4 * 0)).comp ((trial_small hc).const_mul 4)
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have h := ((((hd.mul he).pow 2).mul (hi.const_add 1)).sub_const 1).const_add (profile r)
  simpa only [upperBound, Function.comp_def, mul_zero, exp_zero, mul_one, one_pow, add_zero,
    sub_self] using h

theorem trial_lower (hc : 0 < c) (r : ℝ) :
    Tendsto (fun k => lowerBound k (trial c k) r) atTop (𝓝 (profile r)) := by
  have hd := slack_tendsto.comp (trial_top hc)
  have h := (((tendsto_const_nhds (x := exp (r - 1))).div
    (hd.mul ((trial_small hc).const_add 1)) (by norm_num)).pow 2).sub_const (r ^ 2)
  simpa only [lowerBound, Pi.div_apply, Function.comp_def, profile, add_zero, mul_one, div_one] using h

/-- Sharp transition on both sides of the limiting constant. -/
theorem below (hr : Peak r) (hc : 0 < c) (hsmall : c < 1 / √(profile r)) :
    ∀ᶠ k in atTop, Equal (k + 1) (trial c k) := by
  have hp := hr.2.2.1
  have hs : profile r < 1 / c ^ 2 := by
    have h : c * √(profile r) < 1 := (lt_div_iff₀ (by positivity)).mp hsmall
    have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, sq_sqrt hp.le, one_pow] at hh
    exact (lt_div_iff₀' (by positivity)).mpr hh
  filter_upwards [eventually_gt_atTop 0, (trial_top hc).eventually (eventually_gt_atTop 0),
    (trial_small hc).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    (trial_upper hc r).eventually_lt (trial_inverse hc) hs] with k hk hm hx hh
  by_contra hl
  apply hh.not_ge (loss_bound hr hk hm _ hl)
  have h := (div_lt_iff₀ (by positivity : 0 < (k : ℝ))).mp hx
  exact_mod_cast (show 2 * (trial c k : ℝ) ≤ k by linarith)

/-- Beyond the transition one explicit spike beats the diagonal. -/
theorem above (hr : Peak r) (hlarge : 1 / √(profile r) < c) :
    ∀ᶠ k in atTop, ¬ Equal (k + 1) (trial c k) := by
  have hp := hr.2.2.1
  have hc : 0 < c := lt_trans (by positivity) hlarge
  have hs : 1 / c ^ 2 < profile r := by
    have h : 1 < c * √(profile r) := (div_lt_iff₀ (by positivity)).mp hlarge
    have hh := pow_lt_pow_left₀ h zero_le_one (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, sq_sqrt hp.le, one_pow] at hh
    exact (div_lt_iff₀' (by positivity)).mpr hh
  have htop : Tendsto (fun k => (trial c k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (trial_top hc)
  have h₀ : 0 < 1 - r := sub_pos.mpr hr.2.1
  filter_upwards [eventually_gt_atTop 0, (trial_top hc).eventually (eventually_gt_atTop 0),
    htop.eventually (eventually_ge_atTop (1 / (1 - r))),
    (trial_inverse hc).eventually_lt (trial_lower hc r) hs] with k hk hm hx hh
  intro hw
  apply hh.not_ge (win_bound hr hk hm _ hw)
  exact (div_le_iff₀' h₀).mp (hx.trans (by linarith [Nat.cast_nonneg (α := ℝ) (trial c k)]))

theorem growth_aux (hr : Peak r) :
    Tendsto (fun k : ℕ => (firstLoss (k + 1) : ℝ) / √(k : ℝ)) atTop
      (𝓝 (1 / √(profile r))) := by
  have hp := hr.2.2.1
  have h₀ : 0 < 1 / √(profile r) := by positivity
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, hsmall⟩ := exists_between (max_lt h₀ hx)
    have hpos := (max_lt_iff.mp hc).1
    have hxc := (max_lt_iff.mp hc).2
    filter_upwards [eventually_gt_atTop 0, below hr hpos hsmall,
      (trial_ratio hpos).eventually_const_lt hxc] with k hk hw h
    have hlt := (firstLoss_iff hk _).mp hw
    exact lt_of_lt_of_le h (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by positivity))
  · intro x hx
    obtain ⟨c, hlarge, hc⟩ := exists_between hx
    have hpos := h₀.trans hlarge
    filter_upwards [eventually_gt_atTop 0, above hr hlarge,
      (trial_ratio hpos).eventually (gt_mem_nhds hc)] with k hk hl h
    have hle := le_of_not_gt (mt (firstLoss_iff hk _).mpr hl)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)) h

/-- The sharp asymptotic uses the original dimension n in the denominator. -/
theorem growth (hr : Peak r) :
    Tendsto (fun n : ℕ => (firstLoss n : ℝ) / √(n : ℝ)) atTop
      (𝓝 (1 / √(profile r))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (growth_aux hr).mul (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
  rw [sqrt_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [sqrt_div (Nat.cast_nonneg k), Nat.cast_add, Nat.cast_one]
  field_simp

/-- An unconditional formulation combining the definition of the switch with its limit. -/
theorem sharp_threshold :
    ∃ r : ℝ, Peak r ∧
      (∀ k : ℕ, 0 < k → ∀ m : ℕ, Equal (k + 1) m ↔ m < firstLoss (k + 1)) ∧
      Tendsto (fun n : ℕ => (firstLoss n : ℝ) / √(n : ℝ)) atTop
        (𝓝 (1 / √(profile r))) := by
  obtain ⟨r, hr⟩ := peak_exists
  exact ⟨r, hr, fun _ hk => firstLoss_iff hk, growth hr⟩


/-- The smaller of the two solutions of the scalar critical equation. -/
def Root (r : ℝ) : Prop := 0 < r ∧ r < 1 / 2 ∧ exp (2 * (r - 1)) = r

theorem peak_root (hr : Peak r) : Root r := by
  have hr₀ : 0 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    rintro rfl
    let u := exp (-2)
    have hu : 0 < u := exp_pos _
    have hu' : u ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    have hh := hr.2.2.2 u ⟨hu.le, hu'⟩
    have he (x : ℝ) : profile x = exp (2*x) * u - x ^ 2 := by
      unfold profile u
      rw [← exp_add, sq, ← exp_add]
      ring_nf
    rw [he, he, mul_zero, exp_zero, one_mul, zero_pow (by decide), sub_zero] at hh
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*u)) hu.le]
  have hmax : IsMaxOn profile (Set.Icc 0 1) r := fun x hx => hr.2.2.2 x hx
  have hd := (hmax.isLocalMax (Icc_mem_nhds hr₀ hr.2.1)).hasDerivAt_eq_zero
    ((((hasDerivAt_id' r).sub_const 1).exp.pow 2).sub ((hasDerivAt_id' r).pow 2))
  norm_num at hd
  have he : exp (2 * (r - 1)) = r := by
    rw [two_mul, exp_add]
    nlinarith
  refine ⟨hr₀, ?_, he⟩
  have hh := mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (show -(2 * (r - 1)) ≠ 0 by linarith [hr.2.1])) hr₀
  rw [exp_neg, he, mul_inv_cancel₀ hr₀.ne'] at hh
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr.2.1.le)]

theorem root_unique {u v : ℝ} (hu : Root u) (hv : Root v) : u = v := by
  have h (x y : ℝ) (hx : Root x) (hy : Root y) : y ≤ x := by
    by_contra! hlt
    have he : exp (2 * (x - y)) * y = x := by
      calc
        _ = exp (2 * (x - y)) * exp (2 * (y - 1)) := congrArg _ hy.2.2.symm
        _ = _ := by rw [← exp_add, show 2*(x-y) + 2*(y-1) = 2*(x-1) by ring, hx.2.2]
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (x - y))) hy.1.le
    rw [he] at hh
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hy.2.1)]
  exact le_antisymm (h v u hv hu) (h u v hu hv)

/-- Closed characterization of the leading constant, with existence and uniqueness. -/
theorem sharp_constant :
    (∃! r : ℝ, Root r) ∧ ∀ r : ℝ, Root r →
      Tendsto (fun n : ℕ => (firstLoss n : ℝ) / √(n : ℝ)) atTop
        (𝓝 (1 / √(r * (1 - r)))) := by
  obtain ⟨r, hr⟩ := peak_exists
  have h := peak_root hr
  refine ⟨⟨r, h, fun _ hu => root_unique hu h⟩, ?_⟩
  intro u hu
  rw [root_unique hu h]
  have he : profile r = r * (1 - r) := by
    unfold profile
    rw [sq, ← exp_add, ← two_mul, h.2.2]
    ring
  simpa only [he] using growth hr

end EqualMaximum
