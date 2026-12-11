import OMAReductions.R_oeis_a397501_R1_H2_R1
import CofactorCertificates

/-! Relate the exclusion criterion to the exact official endpoint-free leaf. -/

open Finset Nat

namespace A397501Interior

def OriginalModularPair (p b : ℕ) : Prop :=
  ∃ U V : Finset ℕ, U ⊆ range (b + 1) ∧ V ⊆ range (b + 1) ∧ Disjoint U V ∧
    weight b U ≡ 2 ^ (b - 2) [MOD p] ∧ weight b V ≡ 2 ^ (b - 2) [MOD p]

def RemainingRow (n : ℕ) : Prop :=
  2 ≤ n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    ∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p ^ e * b →
      p ≤ 2 ^ (b - 1) ∧ OriginalModularPair p b

private def RowQuarterPair (n : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ range (n + 1) ∧ B ⊆ range (n + 1) ∧ Disjoint A B ∧
    weight n A = 2 ^ (n - 2) ∧ weight n B = 2 ^ (n - 2)

private theorem interior_of_bounds {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range (n + 1))
    (h0 : 0 ∉ S) (hn : n ∉ S) : S ⊆ Ioo 0 n :=
  fun _ hi => mem_Ioo.mpr
    ⟨Nat.pos_of_ne_zero (fun h => h0 (h ▸ hi)),
      lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (hS hi))) (fun h => hn (h ▸ hi))⟩

private theorem interior_bounds {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    S ⊆ range (n + 1) ∧ 0 ∉ S ∧ n ∉ S :=
  ⟨fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt (mem_Ioo.mp (hS hi)).2)),
   fun hi => (lt_irrefl 0) (mem_Ioo.mp (hS hi)).1,
   fun hi => (lt_irrefl n) (mem_Ioo.mp (hS hi)).2⟩

theorem official_leaf_iff :
    OMA.R_oeis_a397501_R1_H2_R1.H2 ↔ ∀ n, RemainingRow n → ¬ InteriorPair n := by
  change (∀ n, RemainingRow n → ∀ A B, RowQuarterPair n A B →
    0 ∉ A ∪ B → n ∉ A ∪ B → False) ↔ _
  constructor
  · intro h n hn hpair
    obtain ⟨A, B, hA, hB, hab, hwa, hwb⟩ := hpair
    obtain ⟨hA', hA0, hAn⟩ := interior_bounds hA
    obtain ⟨hB', hB0, hBn⟩ := interior_bounds hB
    exact h n hn A B ⟨hA', hB', hab, hwa, hwb⟩
      (fun hi => (mem_union.mp hi).elim hA0 hB0)
      (fun hi => (mem_union.mp hi).elim hAn hBn)
  · intro h n hn A B ⟨hA, hB, hab, hwa, hwb⟩ h0 hlast
    exact h n hn ⟨A, B, interior_of_bounds hA
      (fun hi => h0 (mem_union_left _ hi)) (fun hi => hlast (mem_union_left _ hi)),
      interior_of_bounds hB (fun hi => h0 (mem_union_right _ hi))
        (fun hi => hlast (mem_union_right _ hi)), hab, hwa, hwb⟩

def InCertifiedFamily (n : ℕ) : Prop :=
  ∃ b p e, (b, p) ∈ certifiedParameters ∧ n = p ^ e * b

theorem official_leaf_iff_residual :
    OMA.R_oeis_a397501_R1_H2_R1.H2 ↔
      ∀ n, RemainingRow n → ¬ InCertifiedFamily n → ¬ InteriorPair n := by
  rw [official_leaf_iff]
  constructor
  · exact fun h n hn _ => h n hn
  · intro h n hn
    by_cases hf : InCertifiedFamily n
    · obtain ⟨b, p, e, hlist, rfl⟩ := hf
      exact no_interior_pair_certified_family e hlist
    · exact h n hn hf

/-- Every prime-power factor must leave an interior modular pair in the cofactor. -/
def PassesInteriorCompression (n : ℕ) : Prop :=
  ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p ^ e * b →
    (interiorModularPairs p b).Nonempty

theorem official_leaf_iff_after_interior_compression :
    OMA.R_oeis_a397501_R1_H2_R1.H2 ↔
      ∀ n, RemainingRow n → PassesInteriorCompression n → ¬ InteriorPair n := by
  rw [official_leaf_iff]
  exact ⟨fun h n hn _ => h n hn, fun h n hn hpair =>
    h n hn (fun p e b hp hp2 _ hb hn' => cofactor_pairs_nonempty hp hp2 hb e (hn' ▸ hpair)) hpair⟩

private theorem remaining_133 : RemainingRow 133 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro h
    obtain ⟨q, e, hq, _, hpow⟩ := (isPrimePow_nat_iff 133).mp h
    have hd7 : 7 ∣ q ^ e := hpow.symm ▸ (by decide : 7 ∣ 133)
    have hd19 : 19 ∣ q ^ e := hpow.symm ▸ (by decide : 19 ∣ 133)
    have h7 := (prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp
      (Nat.Prime.dvd_of_dvd_pow (by decide) hd7)
    have h19 := (prime_dvd_prime_iff_eq (by decide : Nat.Prime 19) hq).mp
      (Nat.Prime.dvd_of_dvd_pow (by decide) hd19)
    omega
  · intro p e b hp he _ h
    have hp133 : p ∣ 7 * 19 := by
      change p ∣ 133
      rw [h]
      exact dvd_trans (dvd_pow_self p (Nat.ne_of_gt he)) (dvd_mul_right (p ^ e) b)
    have hprime : p = 7 ∨ p = 19 :=
      (hp.dvd_mul.mp hp133).imp
        (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
        (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp
    have he' : e = 1 := by
      by_contra hne
      have hp2 : p ^ 2 ∣ 133 := h.symm ▸
        dvd_trans (pow_dvd_pow p (by omega : 2 ≤ e)) (dvd_mul_right (p ^ e) b)
      rcases hprime with rfl | rfl
      · exact (by decide : ¬7 ^ 2 ∣ 133) hp2
      · exact (by decide : ¬19 ^ 2 ∣ 133) hp2
    subst e
    rcases hprime with rfl | rfl
    · have hb : b = 19 := by simp only [pow_one] at h; omega
      subst b
      exact ⟨by decide, ⟨{1, 2, 3}, {5, 8}, by decide, by decide, by decide, by decide, by decide⟩⟩
    · have hb : b = 7 := by simp only [pow_one] at h; omega
      subst b
      exact ⟨by decide, ⟨{0, 1, 2, 5, 7}, {3, 4}, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Row 133 satisfies the upstream preconditions and is excluded by the interior test. -/
theorem example_strict_133 : RemainingRow 133 ∧ ¬ InteriorPair 133 :=
  ⟨remaining_133, no_interior_pair_certified_family 1 (by decide : (7, 19) ∈ certifiedParameters)⟩

end A397501Interior
