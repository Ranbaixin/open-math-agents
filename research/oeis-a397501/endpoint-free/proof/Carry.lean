import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic

/-! Addition of independent subset weights at one prime-adic digit. -/

open Finset
open scoped Pointwise

namespace A397501Interior

private def subsetSums {α : Type*} [DecidableEq α] {p : ℕ}
    (w : α → ZMod p) (S : Finset α) : Finset (ZMod p) :=
  S.powerset.image (fun T => ∑ i ∈ T, w i)

private theorem zero_mem_subsetSums {α : Type*} [DecidableEq α] {p : ℕ}
    (w : α → ZMod p) (S : Finset α) : 0 ∈ subsetSums w S :=
  mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _), sum_empty⟩

private theorem add_subsetSums_insert {α : Type*} [DecidableEq α] {p : ℕ}
    {w : α → ZMod p} {S : Finset α} {a : α} (ha : a ∉ S) :
    subsetSums w S + ({0, w a} : Finset (ZMod p)) ⊆ subsetSums w (insert a S) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
  have hsub := mem_powerset.mp hT
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact mem_image.mpr ⟨T, mem_powerset.mpr (hsub.trans (subset_insert _ _)), (add_zero _).symm⟩
  · refine mem_image.mpr ⟨insert a T, mem_powerset.mpr (insert_subset_insert _ hsub), ?_⟩
    rw [sum_insert (fun haT => ha (hsub haT)), add_comm]

private theorem card_subsetSums {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (w : α → ZMod p) (S : Finset α) (h : ∀ i ∈ S, w i ≠ 0) :
    min p (S.card + 1) ≤ (subsetSums w S).card := by
  induction S using Finset.induction_on with
  | empty => simp [subsetSums]
  | @insert a S ha ih =>
    have hcard : ({0, w a} : Finset (ZMod p)).card = 2 := by
      simp [Ne.symm (h a (mem_insert_self _ _))]
    have hcd := ZMod.cauchy_davenport hp (⟨0, zero_mem_subsetSums w S⟩ :
      (subsetSums w S).Nonempty) (⟨0, mem_insert_self _ _⟩ :
      ({0, w a} : Finset (ZMod p)).Nonempty)
    rw [hcard] at hcd
    have hincl := card_le_card (add_subsetSums_insert (w := w) ha)
    have hprev := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [card_insert_of_notMem ha]
    omega

/-- At least p − 1 nonzero residues permit every residue as a subset sum. -/
theorem exists_subset_sum_zmod {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (w : α → ZMod p) (S : Finset α) (hcard : p ≤ S.card + 1)
    (h : ∀ i ∈ S, w i ≠ 0) (v : ZMod p) :
    ∃ T ⊆ S, ∑ i ∈ T, w i = v := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hlo := card_subsetSums hp w S h
  rw [min_eq_left hcard] at hlo
  have hhi := card_le_univ (subsetSums w S)
  rw [ZMod.card] at hhi
  have hu := eq_univ_of_card (subsetSums w S) (by rw [ZMod.card]; omega)
  have hv : v ∈ subsetSums w S := hu.symm ▸ mem_univ v
  obtain ⟨T, hT, hw⟩ := mem_image.mp hv
  exact ⟨T, mem_powerset.mp hT, hw⟩

/-- Use a fresh set of unit quotients to satisfy one additional prime-adic digit. -/
theorem lift_sum_one_power {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime) (e : ℕ)
    (w : α → ℕ) (S : Finset α) (hcard : p ≤ S.card + 1)
    (hdiv : ∀ i ∈ S, p ^ e ∣ w i) (hunit : ∀ i ∈ S, ¬ p ∣ w i / p ^ e)
    {u t : ℕ} (hu : u ≡ t [MOD p ^ e]) :
    ∃ T ⊆ S, u + (∑ i ∈ T, w i) ≡ t [MOD p ^ (e + 1)] := by
  let q := p ^ e
  obtain ⟨T, hT, hsum⟩ := exists_subset_sum_zmod hp
    (fun i => ((w i / q : ℕ) : ZMod p)) S hcard
    (fun i hi h0 => hunit i hi ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    (((t / q : ℕ) : ZMod p) - ((u / q : ℕ) : ZMod p))
  have hmod : u / q + (∑ i ∈ T, w i / q) ≡ t / q [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    push_cast
    rw [hsum]
    ring
  have hweighted : (∑ i ∈ T, w i) = q * (∑ i ∈ T, w i / q) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => (Nat.mul_div_cancel' (hdiv i (hT hi))).symm)
  have hrem : u % q = t % q := hu
  refine ⟨T, hT, ?_⟩
  calc
    u + (∑ i ∈ T, w i) = u % q + q * (u / q + (∑ i ∈ T, w i / q)) := by
      rw [Nat.mul_add, ← hweighted, ← Nat.add_assoc, Nat.mod_add_div]
    _ ≡ t % q + q * (t / q) [MOD p ^ (e + 1)] := by
      rw [pow_succ, hrem]
      exact (Nat.ModEq.refl _).add (hmod.mul_left' q)
    _ = t := Nat.mod_add_div _ _

end A397501Interior
