import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Interior quarter pairs in Pascal rows

The compression lemmas are adapted from the parent reduction by NicholasWierenga
(Left to Solve PR #159238, blob 3bdb00def2e88365e1f7caed0a1ca78d5f399b3d).
-/

open Finset Nat

namespace A397501Interior

private abbrev row (n : ℕ) := range (n + 1)

def weight (n : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, n.choose j

def InteriorPair (n : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ Ioo 0 n ∧ B ⊆ Ioo 0 n ∧ Disjoint A B ∧
    weight n A = 2 ^ (n - 2) ∧ weight n B = 2 ^ (n - 2)

/-- Compress a row divisible by a prime power to its nonzero base positions modulo p. -/
theorem choose_modEq_compressed {p : ℕ} (hp : p.Prime) (b e i : ℕ) :
    (p^e*b).choose i ≡ (if p^e ∣ i then b.choose (i/p^e) else 0) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction e generalizing i with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := p * (p^e*b)) (k := i)
    have hmod : (p * (p^e*b)) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    rw [hmod, Nat.mul_div_cancel_left _ hp.pos] at h
    rw [pow_succ', mul_assoc]
    by_cases hd : p ∣ i
    · have hd' : p * p^e ∣ i ↔ p^e ∣ i/p := (Nat.dvd_div_iff_mul_dvd hd).symm
      have hx : (p * (p^e*b)).choose i ≡ (p^e*b).choose (i/p) [MOD p] := by
        simpa only [Nat.mod_eq_zero_of_dvd hd, Nat.choose_zero_right, one_mul] using h
      apply hx.trans
      simpa only [Nat.div_div_eq_div_mul, ← hd'] using ih (i/p)
    · have hz : 0 < i % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
      have hv : ¬ p * p^e ∣ i := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
      rw [if_neg hv]
      simpa only [Nat.choose_eq_zero_of_lt hz, zero_mul] using h

private def compressed (p e b : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (row b).filter (fun j => p^e*j ∈ A)

private theorem weight_compressed {p : ℕ} (hp : p.Prime) (e b : ℕ) {A : Finset ℕ}
    (hA : A ⊆ row (p^e*b)) : weight (p^e*b) A ≡ weight b (compressed p e b A) [MOD p] := by
  have hpos : 0 < p^e := pow_pos hp.pos _
  have heq : (A.filter (fun i => p^e ∣ i)) = (compressed p e b A).image (fun j => p^e*j) := by
    ext i
    simp only [mem_filter, mem_image, compressed, mem_range]
    constructor
    · rintro ⟨hi, k, rfl⟩
      have hle : p^e*k ≤ p^e*b := Nat.lt_succ_iff.mp (mem_range.mp (hA hi))
      exact ⟨k, ⟨Nat.lt_succ_iff.mpr (Nat.le_of_mul_le_mul_left hle hpos), hi⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hka⟩, rfl⟩
      exact ⟨hka, dvd_mul_right _ _⟩
  unfold weight
  have hf := Nat.ModEq.sum (s := A) (fun i _ => choose_modEq_compressed hp b e i)
  rw [← Finset.sum_filter, heq, Finset.sum_image] at hf
  · simpa only [Nat.mul_div_cancel_left _ hpos] using hf
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hpos hxy

private theorem quarter_power_modEq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (e k : ℕ) :
    (2:ℕ)^(p^e*(k+2)-2) ≡ 2^k [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  push_cast
  have hn : 2 ≤ p^e * (k+2) := by
    have hp_pos : 0 < p^e := pow_pos hp.pos _
    nlinarith
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  apply mul_right_cancel₀ (pow_ne_zero 2 h2)
  rw [← pow_add, ← pow_add, Nat.sub_add_cancel hn, pow_mul, ZMod.pow_card_pow]

private theorem interior_subset_row {n : ℕ} : Ioo 0 n ⊆ row n :=
  fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt (mem_Ioo.mp hi).2))

private theorem compressed_interior {p e b : ℕ} {S : Finset ℕ} (hpow : 0 < p ^ e)
    (hS : S ⊆ Ioo 0 (p ^ e * b)) : compressed p e b S ⊆ Ioo 0 b :=
  fun j hj =>
    let h := mem_Ioo.mp (hS (mem_filter.mp hj).2)
    mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h0 => by simpa [h0] using h.1),
      (Nat.mul_lt_mul_left hpow).mp h.2⟩

/-- Compress an interior pair while retaining both endpoint exclusions. -/
theorem cofactor_congruences {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hb : 2 ≤ b)
    (e : ℕ) (h : InteriorPair (p ^ e * b)) :
    ∃ A B : Finset ℕ, A ⊆ Ioo 0 b ∧ B ⊆ Ioo 0 b ∧ Disjoint A B ∧
      weight b A ≡ 2 ^ (b - 2) [MOD p] ∧ weight b B ≡ 2 ^ (b - 2) [MOD p] := by
  obtain ⟨A, B, hA, hB, hdis, hwa, hwb⟩ := h
  have hpow := quarter_power_modEq hp hp2 e (b - 2)
  rw [Nat.sub_add_cancel hb] at hpow
  exact ⟨compressed p e b A, compressed p e b B, compressed_interior (pow_pos hp.pos _) hA,
    compressed_interior (pow_pos hp.pos _) hB,
    disjoint_left.mpr (fun j hj hk => disjoint_left.mp hdis (mem_filter.mp hj).2 (mem_filter.mp hk).2),
    (weight_compressed hp e b (hA.trans interior_subset_row)).symm.trans (hwa.symm ▸ hpow),
    (weight_compressed hp e b (hB.trans interior_subset_row)).symm.trans (hwb.symm ▸ hpow)⟩

private theorem weight_interior_add_two {b : ℕ} (hb : 0 < b) :
    weight b (Ioo 0 b) + 2 = 2 ^ b := by
  have hrow : Ioo 0 b ∪ ({0, b} : Finset ℕ) = row b := by
    ext i
    simp only [mem_union, mem_Ioo, mem_insert, mem_singleton, mem_range]
    omega
  have hdis : Disjoint (Ioo 0 b) ({0, b} : Finset ℕ) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_Ioo] at hi
    simp only [mem_insert, mem_singleton] at hj
    omega
  have hends : weight b {0, b} = 2 := by
    simp [weight, (Nat.ne_of_gt hb).symm]
  calc
    weight b (Ioo 0 b) + 2 = weight b (Ioo 0 b) + weight b {0, b} := congrArg _ hends.symm
    _ = weight b (Ioo 0 b ∪ {0, b}) := (sum_union hdis).symm
    _ = 2 ^ b := hrow ▸ Nat.sum_range_choose b

/-- One of the two compressed blocks uses strictly less than half the row weight. -/
theorem cofactor_small_weight {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hb : 2 ≤ b)
    (e : ℕ) (h : InteriorPair (p ^ e * b)) :
    ∃ U : Finset ℕ, U ⊆ Ioo 0 b ∧ weight b U < 2 ^ (b - 1) ∧
      weight b U ≡ 2 ^ (b - 2) [MOD p] := by
  obtain ⟨U, V, hU, hV, hdis, hmodU, hmodV⟩ := cofactor_congruences hp hp2 hb e h
  have hsum : weight b U + weight b V ≤ weight b (Ioo 0 b) :=
    (sum_union (f := b.choose) hdis) ▸ sum_le_sum_of_subset (f := b.choose) (union_subset hU hV)
  have htotal := weight_interior_add_two (b := b) (by omega)
  have hpow : (2 : ℕ) ^ b = (2 : ℕ) ^ (b - 1) * 2 :=
    (congrArg (fun k => (2 : ℕ)^k) (Nat.sub_add_cancel (by omega : 1 ≤ b))).symm.trans (pow_succ _ _)
  have hsmall : weight b U < 2 ^ (b - 1) ∨ weight b V < 2 ^ (b - 1) := by omega
  exact hsmall.elim (fun hu => ⟨U, hU, hu, hmodU⟩) (fun hv => ⟨V, hV, hv, hmodV⟩)

/-- A sufficiently large factor forces an exact quarter block in the cofactor. -/
theorem cofactor_exact_quarter {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hb : 2 ≤ b)
    (hlarge : 2 ^ (b - 2) < p) (e : ℕ) (h : InteriorPair (p ^ e * b)) :
    ∃ U : Finset ℕ, U ⊆ Ioo 0 b ∧ weight b U = 2 ^ (b - 2) := by
  obtain ⟨U, hU, hsmall, hmod⟩ := cofactor_small_weight hp hp2 hb e h
  have hweight := Nat.mod_add_div (weight b U) p
  rw [show weight b U % p = 2 ^ (b - 2) % p from hmod, Nat.mod_eq_of_lt hlarge] at hweight
  have hhalf : (2 : ℕ) ^ (b - 1) = 2 ^ (b - 2) * 2 :=
    (congrArg (fun k => (2 : ℕ)^k) (by omega : b - 2 + 1 = b - 1)).symm.trans (pow_succ _ _)
  have hdiv : weight b U / p = 0 := by
    by_contra hne
    have hle := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hne)
    simp only [Nat.mul_one] at hle
    omega
  exact ⟨U, hU, by simpa [hdiv] using hweight.symm⟩

/-- Exclude an entire prime-power tower over an odd prime-power cofactor. -/
theorem no_interior_pair_prime_power_cofactor {p q k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hq2 : 2 < q) (hb : 2 ≤ q ^ k)
    (hlarge : 2 ^ (q ^ k - 2) < p) (e : ℕ) :
    ¬ InteriorPair (p ^ e * q ^ k) := by
  intro h
  obtain ⟨U, hU, hw⟩ := cofactor_exact_quarter hp hp2 hb hlarge e h
  have hdvd : q ∣ weight (q ^ k) U :=
    Finset.dvd_sum (fun i hi =>
      hq.dvd_choose_pow (Nat.ne_of_gt (mem_Ioo.mp (hU hi)).1) (Nat.ne_of_lt (mem_Ioo.mp (hU hi)).2))
  exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow (hw ▸ hdvd)))

end A397501Interior
