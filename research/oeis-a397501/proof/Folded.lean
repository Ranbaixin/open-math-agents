import Mathlib

namespace A397501Folded

open Finset

variable {ι : Type*} [Fintype ι]

/-- The weight of a signed vector for a list of integer weights. -/
def weight (w v : ι → ℤ) : ℤ := ∑ i, v i * w i

private theorem weight_union (w a b : ι → ℤ) :
    weight w (fun i => a i + b i - 1) =
      weight w a + weight w b - weight w (fun _ => 1) := by
  simp [weight, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]

private theorem weight_difference (w a b : ι → ℤ) :
    weight w (fun i => a i - b i) = weight w a - weight w b := by
  simp [weight, sub_mul, sum_sub_distrib]

private theorem weight_double (w a : ι → ℤ) :
    weight w (fun i => 2 * a i - 1) = 2 * weight w a - weight w (fun _ => 1) := by
  simp [weight, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

/-- A split of the doubled row gives a split of one specific half-weight union. -/
theorem quarter_pair_iff_bisected_union (w : ι → ℤ) (t : ℤ)
    (ht : weight w (fun _ => 1) = 2 * t) :
    (∃ a b : ι → ℤ, (∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 2) ∧
      weight w a = t ∧ weight w b = t) ↔
    (∃ f a : ι → ℤ, (∀ i, -1 ≤ f i ∧ f i ≤ 1 ∧ 0 ≤ a i ∧ a i ≤ 1 + f i) ∧
      weight w f = 0 ∧ weight w a = t) := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    refine ⟨fun i => a i + b i - 1, a, fun i => ?_, ?_, ha⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h i
      dsimp only
      omega
    · rw [weight_union, ha, hb, ht]
      omega
  · rintro ⟨f, a, h, hf, ha⟩
    refine ⟨a, fun i => 1 + f i - a i, fun i => ?_, ha, ?_⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h i
      dsimp only
      omega
    · rw [weight_difference]
      simp only [weight, add_mul, sum_add_distrib, one_mul] at ht hf ha ⊢
      omega

/-- A quarter pair forces a nonzero balanced ternary relation on a nonempty half-row. -/
theorem quarter_pair_forces_relation [Nonempty ι] (w a b : ι → ℤ) (t : ℤ)
    (ht : weight w (fun _ => 1) = 2 * t)
    (h : ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 2)
    (ha : weight w a = t) (hb : weight w b = t) :
    ∃ f : ι → ℤ, f ≠ 0 ∧ (∀ i, -1 ≤ f i ∧ f i ≤ 1) ∧ weight w f = 0 := by
  let f : ι → ℤ := fun i => a i + b i - 1
  by_cases hf : f = 0
  · refine ⟨fun i => 2 * a i - 1, ?_, fun i => ?_, ?_⟩
    · intro hzero
      obtain ⟨i⟩ := ‹Nonempty ι›
      have hi : 2 * a i - 1 = 0 := congrFun hzero i
      omega
    · have hzero : a i + b i - 1 = 0 := congrFun hf i
      obtain ⟨h₁, h₂, h₃⟩ := h i
      dsimp only
      omega
    · rw [weight_double, ha, ht, sub_self]
  · refine ⟨f, hf, fun i => ?_, ?_⟩
    · dsimp [f]
      obtain ⟨h₁, h₂, h₃⟩ := h i
      omega
    · dsimp [f]
      rw [weight_union, ha, hb, ht]
      omega


/-- Two sign-compatible relations are exactly the differences from a common element
of a three-element fiber of subset sums. -/
theorem triple_iff_compatible (w : ι → ℤ) :
    (∃ x y z : ι → ℤ, (∀ i, (x i = 0 ∨ x i = 1) ∧
      (y i = 0 ∨ y i = 1) ∧ (z i = 0 ∨ z i = 1)) ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ weight w x = weight w y ∧ weight w x = weight w z) ↔
    (∃ f g : ι → ℤ, (∀ i, -1 ≤ f i ∧ f i ≤ 1 ∧ -1 ≤ g i ∧ g i ≤ 1 ∧
      ((0 ≤ f i ∧ 0 ≤ g i) ∨ (f i ≤ 0 ∧ g i ≤ 0))) ∧
      f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g ∧ weight w f = 0 ∧ weight w g = 0) := by
  constructor
  · rintro ⟨x, y, z, h, hxy, hxz, hyz, wxy, wxz⟩
    refine ⟨fun i => x i - y i, fun i => x i - z i, fun i => ?_,
      fun heq => hxy (funext fun i => ?_), fun heq => hxz (funext fun i => ?_),
      fun heq => hyz (funext fun i => ?_), ?_, ?_⟩
    · dsimp only
      obtain ⟨hx, hy, hz⟩ := h i
      rcases hx with hx | hx <;> omega
    · have hi : x i - y i = 0 := congrFun heq i
      omega
    · have hi : x i - z i = 0 := congrFun heq i
      omega
    · have hi : x i - y i = x i - z i := congrFun heq i
      omega
    · rw [weight_difference, wxy, sub_self]
    · rw [weight_difference, wxz, sub_self]
  · rintro ⟨f, g, h, hf, hg, hfg, wf, wg⟩
    let x : ι → ℤ := fun i => if f i = 1 ∨ g i = 1 then 1 else 0
    let y : ι → ℤ := fun i => x i - f i
    let z : ι → ℤ := fun i => x i - g i
    refine ⟨x, y, z, fun i => ?_, fun heq => hf (funext fun i => ?_),
      fun heq => hg (funext fun i => ?_), fun heq => hfg (funext fun i => ?_), ?_, ?_⟩
    · dsimp [x, y, z]
      have hi := h i
      split_ifs with hs <;> omega
    · have hi : x i = x i - f i := congrFun heq i
      change f i = 0
      omega
    · have hi : x i = x i - g i := congrFun heq i
      change g i = 0
      omega
    · have hi : x i - f i = x i - g i := congrFun heq i
      omega
    · rw [show weight w y = weight w x - weight w f from weight_difference w x f, wf, sub_zero]
    · rw [show weight w z = weight w x - weight w g from weight_difference w x g, wg, sub_zero]

end A397501Folded

#print axioms A397501Folded.quarter_pair_iff_bisected_union
#print axioms A397501Folded.quarter_pair_forces_relation
#print axioms A397501Folded.triple_iff_compatible
