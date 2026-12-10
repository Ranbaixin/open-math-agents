import Estimates

/-!
# Two-sided finite bounds

For m on the square-root scale the upper and lower bounds for k/m²
have the same limit. The estimate for a loss is uniform over all inputs.
-/
noncomputable section
open Filter Real
open scoped Topology
namespace EqualMaximum

variable {k m : ℕ} {a b t u r : ℝ}

private theorem norm_id (hk : 0 < k) (hm : 0 < m) (hb : 0 < b)
    (hn : b ^ 2 + k * (b * t) ^ 2 = (k : ℝ) + 1) :
    ((k : ℝ) / m / b) ^ 2 * (1 + 1 / (k : ℝ)) =
      (k : ℝ) / (m : ℝ)^2 + (k * t / m) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp
  linear_combination -hn

private theorem loss_exp (hk : 0 < k) (hm : 0 < m) (hb : 0 < b) (ht : 0 ≤ t)
    (hl : count k m < S k m (b * t) b) (hu : u = ((k : ℝ) - m) * t / m) :
    (k : ℝ) / m / b ≤ slack m * exp (2 * t) * exp (u - 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le (slack_ge m)
  have h : (((k : ℝ) / m) * exp 1) ^ m ≤ (b * (slack m * exp (u + 2 * t))) ^ m := by
    have he : (m : ℝ) * (u + 2 * t) = (k + (m : ℝ)) * t := by rw [hu]; field_simp; ring
    rw [mul_pow b, mul_pow (slack m), slack_pow hm, ← exp_nat_mul, he]
    rw [S_rescale] at hl
    refine (count_lower hk hm).trans ?_
    have hh := hl.le.trans (mul_le_mul_of_nonneg_left (slice_upper k m ht) (pow_pos hb m).le)
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * (m : ℝ) + 2)]
  have h₁ := le_of_pow_le_pow_left₀ hm.ne' (by positivity) h
  rw [exp_add] at h₁
  rw [exp_sub, ← mul_div_assoc]
  apply (le_div_iff₀ (exp_pos 1)).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  linarith only [h₁]

/-- A bound that applies as soon as one strict counterexample exists. -/
def upperBound (k m : ℕ) (r : ℝ) :=
  profile r + ((slack m * exp (4 * ((m : ℝ) / k))) ^ 2 * (1 + 1 / (k : ℝ)) - 1)

theorem loss_bound (hr : Peak r) (hk : 0 < k) (hm : 0 < m) (hkm : 2 * m ≤ k)
    (hl : ¬ Equal (k + 1) m) : (k : ℝ) / (m : ℝ)^2 ≤ upperBound k m r := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hkm' : 2 * (m : ℝ) ≤ k := by exact_mod_cast hkm
  rw [equal_iff_wins, spike_test hk] at hl
  push Not at hl
  obtain ⟨a, b, ha, hab, hn, hl⟩ := hl
  obtain ⟨hb₁, ha₁, hloc⟩ := loss_location hk hm ha hab hn hl
  have hb : 0 < b := by linarith
  let t := a / b
  have ht : 0 ≤ t := div_nonneg ha hb.le
  have hbt : b * t = a := by unfold t; field_simp
  have hkt : (k : ℝ) * t ≤ m * (1 + t) := by
    have h₁ := mul_le_mul_of_nonneg_right hloc.le ht
    have h₂ := mul_le_mul_of_nonneg_left (show (b+1)*t ≤ 1+t by linarith only [hbt, ha₁]) hmr.le
    linarith only [h₁, h₂]
  have htt : 2 * t ≤ 4 * ((m : ℝ) / k) := by
    rw [← mul_div_assoc (4 : ℝ), le_div_iff₀ hkr]
    linarith only [hkt, mul_le_mul_of_nonneg_right hkm' ht]
  let u := ((k : ℝ) - m) * t / m
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) ht) hmr.le
  have hu₁ : u ≤ 1 := (div_le_iff₀ hmr).mpr (by linarith only [hkt])
  have hu₂ : u ≤ k * t / m := by
    unfold u
    gcongr
    linarith
  have hp := zero_lt_one.trans_le (slack_ge m)
  let d := slack m * exp (4 * ((m : ℝ) / k))
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le (slack_ge m)
    (Real.one_le_exp_iff.mpr (by positivity))
  have he : (k : ℝ) / m / b ≤ d * exp (u - 1) := by
    refine (loss_exp hk hm hb ht (by rw [hbt]; exact hl) rfl).trans ?_
    unfold d
    gcongr
  have hf := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he 2) (by positivity : 0 ≤ 1 + 1 / (k : ℝ))
  rw [norm_id hk hm hb (t := t) (by rw [hbt]; exact hn), mul_pow] at hf
  have hc : 1 ≤ d^2 * (1 + 1 / (k : ℝ)) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hd) (by simp [one_div, inv_nonneg.mpr hkr.le])
  have hu₃ : exp (u - 1) ^ 2 ≤ 1 := pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith))
  have hg := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu₃)
  have hr' := hr.2.2.2 u ⟨hu, hu₁⟩
  unfold profile at hr'
  change _ ≤ profile r + (d ^ 2 * (1 + 1 / (k : ℝ)) - 1)
  unfold profile
  linarith only [hf, hg, hr', pow_le_pow_left₀ hu hu₂ 2]

private theorem win_exp (hk : 0 < k) (hm : 0 < m) (hr : Peak r)
    (hs : 1 ≤ (1 - r) * (4 * (m : ℝ) + 2))
    (hb : 0 < b) (ht : 0 ≤ t) (ht' : (k : ℝ) * t = m * r)
    (hn : b ^ 2 + k * (b * t) ^ 2 = (k : ℝ) + 1) (hw : Equal (k + 1) m) :
    exp (r - 1) / (slack m * (1 + (m : ℝ) / k)) ≤ (k : ℝ) / m / b := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le (slack_ge m)
  have h₀ : S k m (b * t) b ≤ count k m :=
    (equal_iff_wins k m).mp hw _ (by rw [spike_sum]; exact hn)
  rw [S_rescale] at h₀
  have h₁ := (mul_le_mul_of_nonneg_left (slice_lower ht hr.1 ht'.le)
    (pow_pos hb m).le).trans (h₀.trans (count_upper k hm))
  rw [ht', exp_nat_mul] at h₁
  have h₂ : (b * exp r) ^ m ≤ (slack m * (((k + (m : ℝ)) / m) * exp 1)) ^ m := by
    rw [mul_pow, mul_pow (slack m), slack_pow hm]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * (m : ℝ) + 2)
    linarith only [h₃, mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ b ^ m * exp r ^ m)]
  have h₄ := le_of_pow_le_pow_left₀ hm.ne' (by positivity) h₂
  rw [exp_sub]
  field_simp
  field_simp at h₄
  linarith only [h₄]

def lowerBound (k m : ℕ) (r : ℝ) :=
  (exp (r - 1) / (slack m * (1 + (m : ℝ) / k))) ^ 2 - r ^ 2

/-- One explicit competitor is sufficient to bound the winning side. -/
theorem win_bound (hr : Peak r) (hk : 0 < k) (hm : 0 < m)
    (hs : 1 ≤ (1 - r) * (4 * (m : ℝ) + 2))
    (hw : Equal (k + 1) m) : lowerBound k m r ≤ (k : ℝ) / (m : ℝ)^2 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le (slack_ge m)
  have hr₀ := hr.1
  let t := m * r / (k : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : (k : ℝ) * t = m * r := by unfold t; field_simp
  let b := Real.sqrt (((k : ℝ) + 1) / (1 + k * t ^ 2))
  have hb : 0 < b := by unfold b; positivity
  have hn : b ^ 2 + k * (b * t) ^ 2 = (k : ℝ) + 1 := by
    rw [mul_pow]
    unfold b
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hu := pow_le_pow_left₀ (by positivity) (win_exp hk hm hr hs hb ht ht' hn hw) 2
  have he := norm_id hk hm hb hn
  rw [ht', mul_div_cancel_left₀ _ hmr.ne'] at he
  unfold lowerBound
  linarith only [hu, he, show 0 ≤ ((k : ℝ) / m / b)^2 * (1 / (k : ℝ)) by positivity]

end EqualMaximum
