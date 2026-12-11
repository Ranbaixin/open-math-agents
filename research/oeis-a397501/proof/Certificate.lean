import OMAReductions.R_oeis_a397501_R1
import Folded

/-!
Witness interfaces for the fixed A397501 statement. The counting step is the
upstream row_criterion, introduced in lefttosolve2/open-math-agents#111060.
-/

namespace A397501Certificate

open Finset OMA.S_oeis_a397501

/-- Three distinct subsets in one fiber refute the registered odd-row claim. -/
theorem triple_refutes (m : ℕ) (A B C : Finset ℕ)
    (hA : A ⊆ range (m + 1)) (hB : B ⊆ range (m + 1)) (hC : C ⊆ range (m + 1))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (wAB : ssum (2 * m + 1) A = ssum (2 * m + 1) B)
    (wAC : ssum (2 * m + 1) A = ssum (2 * m + 1) C) :
    ¬ (type_of% @OMA.S_oeis_a397501.main) := by
  intro claim
  have h := (OMA.R_oeis_a397501_R1.row_criterion m).mp
    (by simpa using claim (2 * m + 1) ⟨m, by omega⟩)
  have hm := h.1 (ssum (2 * m + 1) A)
  have hc : 2 < (((range (m + 1)).powerset).filter
      (fun S => ssum (2 * m + 1) S = ssum (2 * m + 1) A)).card := by
    exact two_lt_card_iff.mpr ⟨A, B, C, mem_filter.mpr ⟨mem_powerset.mpr hA, rfl⟩,
      mem_filter.mpr ⟨mem_powerset.mpr hB, wAB.symm⟩,
      mem_filter.mpr ⟨mem_powerset.mpr hC, wAC.symm⟩, hAB, hAC, hBC⟩
  exact (not_lt_of_ge hm) hc

/-- A certified three-block partition refutes the registered odd-row claim. -/
theorem partition_refutes (m : ℕ) (P : Finpartition (range (2 * m + 1 + 1)))
    (hP : ∀ S ∈ P.parts, ∃ e : ℕ, ssum (2 * m + 1) S = 2 ^ e)
    (hthree : 2 < P.parts.card) : ¬ (type_of% @OMA.S_oeis_a397501.main) := by
  intro claim
  have h := (OMA.R_oeis_a397501_R1.row_criterion m).mp
    (by simpa using claim (2 * m + 1) ⟨m, by omega⟩)
  exact (not_lt_of_ge (h.2 P hP)) hthree


private def support {m : ℕ} (x : Fin (m + 1) → ℤ) : Finset ℕ :=
  (univ.filter (fun i => x i = 1)).map Fin.valEmbedding

/-- The signed relation check used by the exact searches closes the actual root negation
as soon as a pair of compatible relations is given. -/
theorem compatible_refutes (m : ℕ) (f g : Fin (m + 1) → ℤ)
    (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1 ∧ -1 ≤ g i ∧ g i ≤ 1 ∧
      ((0 ≤ f i ∧ 0 ≤ g i) ∨ (f i ≤ 0 ∧ g i ≤ 0)))
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f ≠ g)
    (wf : A397501Folded.weight (fun i : Fin (m + 1) => ((2 * m + 1).choose i : ℤ)) f = 0)
    (wg : A397501Folded.weight (fun i : Fin (m + 1) => ((2 * m + 1).choose i : ℤ)) g = 0) :
    ¬ (type_of% @OMA.S_oeis_a397501.main) := by
  let w : Fin (m + 1) → ℤ := fun i => ((2 * m + 1).choose i : ℤ)
  obtain ⟨x, y, z, hx, hxy, hxz, hyz, wxy, wxz⟩ :=
    (A397501Folded.triple_iff_compatible w).mpr ⟨f, g, h, hf, hg, hfg, wf, wg⟩
  have sub (t : Fin (m + 1) → ℤ) : support t ⊆ range (m + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact mem_range.mpr j.isLt
  have wt (t : Fin (m + 1) → ℤ) (ht : ∀ i, t i = 0 ∨ t i = 1) :
      (ssum (2 * m + 1) (support t) : ℤ) = A397501Folded.weight w t := by
    simp only [ssum, support, sum_map, Nat.cast_sum, sum_filter, A397501Folded.weight]
    apply sum_congr rfl
    intro i hi
    rcases ht i with he | he <;> simp [w, he]
  have neq (u v : Fin (m + 1) → ℤ) (hu : ∀ i, u i = 0 ∨ u i = 1)
      (hv : ∀ i, v i = 0 ∨ v i = 1) (hneq : u ≠ v) : support u ≠ support v := by
    intro hsame
    have heq := (map_injective _ hsame)
    apply hneq
    funext i
    have hiff : u i = 1 ↔ v i = 1 := by
      simpa only [mem_filter, mem_univ, true_and] using (Finset.ext_iff.mp heq i)
    have hx0 := hu i
    have hy0 := hv i
    omega
  have hx0 i := (hx i).1
  have hy0 i := (hx i).2.1
  have hz0 i := (hx i).2.2
  have wxy' := (wt x hx0).trans (wxy.trans (wt y hy0).symm)
  have wxz' := (wt x hx0).trans (wxz.trans (wt z hz0).symm)
  exact triple_refutes m _ _ _ (sub _) (sub _) (sub _)
    (neq _ _ hx0 hy0 hxy) (neq _ _ hx0 hz0 hxz) (neq _ _ hy0 hz0 hyz)
    (by exact_mod_cast wxy') (by exact_mod_cast wxz')

/-- A and B determine the remaining block, as in the quarter-pair reduction
of lefttosolve2/open-math-agents#159238. -/
theorem quarter_refutes (m : ℕ) (hm : 1 ≤ m) (A B : Finset ℕ)
    (hA : A ⊆ range (2 * m + 1 + 1)) (hB : B ⊆ range (2 * m + 1 + 1))
    (hd : Disjoint A B) (wa : ssum (2 * m + 1) A = 2 ^ (2 * m + 1 - 2))
    (wb : ssum (2 * m + 1) B = 2 ^ (2 * m + 1 - 2)) :
    ¬ (type_of% @OMA.S_oeis_a397501.main) := by
  let n := 2 * m + 1
  let C := SDiff.sdiff (range (n + 1)) (A ∪ B)
  have hcA : Disjoint A C := disjoint_left.mpr fun i hi hc =>
    (mem_sdiff.mp hc).2 (mem_union_left B hi)
  have hcB : Disjoint B C := disjoint_left.mpr fun i hi hc =>
    (mem_sdiff.mp hc).2 (mem_union_right A hi)
  have wc : ssum n C = 2 ^ (n - 2 + 1) := by
    have hu : ssum n (A ∪ B) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
      rw [ssum, sum_union hd]
      exact congrArg₂ (· + ·) wa wb
    have hs := sum_sdiff (f := n.choose) (union_subset hA hB)
    change ssum n C + ssum n (A ∪ B) = ∑ i ∈ range (n + 1), n.choose i at hs
    rw [hu, Nat.sum_range_choose, show (2:ℕ)^n = 2^(n-2+2) by congr 1; dsimp [n]; omega,
      pow_succ, pow_succ, Nat.mul_two, Nat.mul_two] at hs
    rw [pow_succ, Nat.mul_two]
    omega
  have nonempty {S : Finset ℕ} {e : ℕ} (hS : ssum n S = 2 ^ e) : S.Nonempty := by
    by_contra! he
    have hp : 0 < (2 : ℕ)^e := by positivity
    simp [he, ssum] at hS
    omega
  have hNA := nonempty wa
  have hNB := nonempty wb
  have hNC := nonempty wc
  have neAB : A ≠ B := fun h => hNA.ne_empty (disjoint_self.mp (h ▸ hd))
  have neAC : A ≠ C := fun h => hNA.ne_empty (disjoint_self.mp (h ▸ hcA))
  have neBC : B ≠ C := fun h => hNB.ne_empty (disjoint_self.mp (h ▸ hcB))
  let parts : Finset (Finset ℕ) := {A, B, C}
  have hp : (parts : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro x hx y hy hxy
    change x ∈ parts at hx
    change y ∈ parts at hy
    simp only [parts, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (hxy rfl)
      | exact hd
      | exact hd.symm
      | exact hcA
      | exact hcA.symm
      | exact hcB
      | exact hcB.symm
  have hcover : parts.sup id = range (n + 1) := by
    simp only [parts, sup_insert, sup_singleton, id_eq, sup_eq_union]
    rw [← union_assoc]
    exact union_sdiff_of_subset (union_subset hA hB)
  let P := (Finpartition.ofPairwiseDisjoint parts hp).copy hcover
  have hex : (⊥ : Finset ℕ) ∉ parts := by
    simp [parts, hNA.ne_empty.symm, hNB.ne_empty.symm, hNC.ne_empty.symm]
  have pparts : P.parts = parts := by
    simp [P, show (∅ : Finset ℕ) ∉ parts from hex]
  apply partition_refutes m P
  · rw [pparts]
    intro S hS
    simp only [parts, mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact ⟨_, wa⟩
    · exact ⟨_, wb⟩
    · exact ⟨_, wc⟩
  · rw [pparts]
    simp [parts, neAB, neAC, neBC]

end A397501Certificate

#print axioms A397501Certificate.triple_refutes
#print axioms A397501Certificate.partition_refutes
#print axioms A397501Certificate.compatible_refutes
#print axioms A397501Certificate.quarter_refutes
