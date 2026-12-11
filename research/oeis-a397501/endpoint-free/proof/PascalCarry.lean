import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Carry
import Interior

/-! Prime-adic unit quotients for the two ends of a Pascal row. -/

open Finset Nat

namespace A397501Interior

private theorem not_dvd_choose_of_lt_prime {p n i : ℕ} (hp : p.Prime) (hn : n < p)
    (hi : i ≤ n) : ¬ p ∣ n.choose i :=
  fun hd => (not_le_of_gt hn) (hp.dvd_factorial.mp
    (dvd_trans hd ⟨i.factorial * (n-i).factorial, by
      simpa only [mul_assoc] using (Nat.choose_mul_factorial_mul_factorial hi).symm⟩))

private theorem choose_before_power_unit {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (e i : ℕ) (hi : i < p ^ e) : ¬ p ∣ (p ^ e * b - 1).choose i := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction e generalizing i with
  | zero =>
    have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
    simpa [hi0] using hp.not_dvd_one
  | succ e ih =>
    have hpow : p ^ (e + 1) * b - 1 = p * (p ^ e * b - 1) + (p - 1) := by
      rw [pow_succ', mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hx := Nat.le_mul_of_pos_right p (Nat.mul_pos (pow_pos hp.pos e) hb)
      have hp0 := hp.pos
      omega
    have hp1 : p - 1 < p := Nat.sub_lt hp.pos (by decide)
    have hm : (p ^ (e+1) * b - 1) % p = p - 1 := by
      rw [hpow, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
    have hd : (p ^ (e+1) * b - 1) / p = p ^ e * b - 1 := by
      rw [hpow, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hp1, Nat.add_zero]
    have hdigit : i / p < p ^ e :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [← pow_succ] using hi)
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := p ^ (e+1) * b - 1) (k := i)
    rw [hm, hd] at hlucas
    intro h
    exact (hp.dvd_mul.mp ((hlucas.dvd_iff (dvd_refl p)).mp h)).elim
      (not_dvd_choose_of_lt_prime hp hp1 (Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos)))
      (ih _ hdigit)

/-- At indices p^j*l with 0 < l < p, weights have valuation k in row p^(j+k)*b. -/
theorem choose_fresh_layer_unit {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : ¬ p ∣ b)
    (j k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hlt : l < p) :
    p ^ k ∣ (p ^ (j + k) * b).choose (p ^ j * l) ∧
      ¬ p ∣ (p ^ (j + k) * b).choose (p ^ j * l) / p ^ k := by
  let n := p ^ (j + k) * b
  let i := p ^ j * l
  have hn : 0 < n := Nat.mul_pos (pow_pos hp.pos _) hb
  have hi : 0 < i := Nat.mul_pos (pow_pos hp.pos _) hl
  have hil : i < p ^ (j + k) := calc
    i < p ^ j * p := Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos _)
    _ = p ^ (j + 1) := (pow_succ _ _).symm
    _ ≤ p ^ (j + k) := Nat.pow_le_pow_right hp.pos (Nat.add_le_add_left hk j)
  have hchoose := Nat.add_one_mul_choose_eq (n-1) (i-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hi] at hchoose
  have hscaled : p ^ j * (l * n.choose i) = p ^ j * (p ^ k * (b * (n-1).choose (i-1))) := by
    have hc : i * n.choose i = n * (n-1).choose (i-1) := (mul_comm _ _).trans hchoose.symm
    simpa only [i, n, pow_add, mul_assoc] using hc
  have heq := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hscaled
  have hdl : ¬ p ∣ l := fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hl h)
  have hdiv : p ^ k ∣ n.choose i :=
    ((hp.coprime_iff_not_dvd.mpr hdl).pow_left k).dvd_of_dvd_mul_left
      (heq.symm ▸ dvd_mul_right _ _)
  refine ⟨hdiv, ?_⟩
  obtain ⟨a, ha⟩ := hdiv
  rw [ha, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hac : p ^ k * (l * a) = p ^ k * (b * (n-1).choose (i-1)) := calc
    _ = l * (p ^ k * a) := mul_left_comm _ _ _
    _ = l * n.choose i := congrArg _ ha.symm
    _ = _ := heq
  have hequal := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hac
  intro h
  exact (hp.dvd_mul.mp (hequal ▸ dvd_mul_of_dvd_right h l)).elim hbp
    (choose_before_power_unit hp hb (j + k) (i-1) (lt_of_le_of_lt (Nat.sub_le _ _) hil))

/-- Two disjoint interior blocks with given modular weights. -/
def InteriorCongruences (n M t : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ Ioo 0 n ∧ B ⊆ Ioo 0 n ∧ Disjoint A B ∧
    weight n A ≡ t [MOD M] ∧ weight n B ≡ t [MOD M]

/-- Add one digit to both congruences using the two disjoint ends of the row. -/
private theorem lift_pair_one_digit {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : ¬ p ∣ b)
    {j k n t : ℕ} (hk : 0 < k) (hn : n = p ^ (j + k) * b)
    {A B : Finset ℕ} (h : InteriorCongruences n (p ^ k) t A B)
    (hsupport : ∀ i ∈ A ∪ B, p ^ (j + 1) ∣ i) :
    ∃ U V, InteriorCongruences n (p ^ (k + 1)) t U V ∧ ∀ i ∈ U ∪ V, p ^ j ∣ i := by
  subst n
  let n := p ^ (j + k) * b
  let d := p ^ (j + 1)
  let L := (range (p - 1)).image (fun l => p ^ j * (l + 1))
  have hdn : d * 2 ≤ n :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (Nat.add_le_add_left hk j)) hb
  have hdivs : (d ∣ n) ∧ (p ^ j ∣ n) :=
    ⟨dvd_trans (pow_dvd_pow _ (Nat.add_le_add_left hk j)) (dvd_mul_right _ _),
      dvd_trans (pow_dvd_pow _ (Nat.le_add_right j k)) (dvd_mul_right _ _)⟩
  have hLcard : p ≤ L.card + 1 := by
    unfold L
    rw [card_image_of_injective _ (fun x y hxy =>
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hxy)), card_range]
    exact (Nat.sub_add_cancel hp.one_lt.le).ge
  have hL {i : ℕ} (hi : i ∈ L) :
      0 < i ∧ i < d ∧ p ^ j ∣ i ∧ (p ^ k ∣ n.choose i ∧ ¬ p ∣ n.choose i / p ^ k) := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    have hlt : l + 1 < p := by
      have hl' := mem_range.mp hl
      omega
    exact ⟨Nat.mul_pos (pow_pos hp.pos _) (by omega),
      (by simpa only [d, pow_succ] using Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos j)),
      dvd_mul_right _ _,
      choose_fresh_layer_unit hp (by omega) hbp j k (l+1) hk (by omega) hlt⟩
  obtain ⟨hA, hB, hAB, hma, hmb⟩ := h
  obtain ⟨C, hC, hma'⟩ := lift_sum_one_power hp k n.choose L hLcard
    (fun _ hi => (hL hi).2.2.2.1) (fun _ hi => (hL hi).2.2.2.2) hma
  obtain ⟨D, hD, hmb'⟩ := lift_sum_one_power hp k n.choose L hLcard
    (fun _ hi => (hL hi).2.2.2.1) (fun _ hi => (hL hi).2.2.2.2) hmb
  let E := D.image (fun i => n - i)
  have hleft {i : ℕ} (hi : i ∈ C) : 0 < i ∧ i < d ∧ p ^ j ∣ i :=
    let hi' := hL (hC hi)
    ⟨hi'.1, hi'.2.1, hi'.2.2.1⟩
  have hright {i : ℕ} (hi : i ∈ E) :
      d < i ∧ i < n ∧ p ^ j ∣ i ∧ ¬ d ∣ i := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    obtain ⟨hpos, hlt, hpj, _⟩ := hL (hD hl)
    refine ⟨by omega, by omega, Nat.dvd_sub hdivs.2 hpj, ?_⟩
    intro hdiv
    have hback : n - (n - l) = l := by omega
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos (hback ▸ Nat.dvd_sub hdivs.1 hdiv))
  have hfresh {S : Finset ℕ} (hS : S ⊆ A ∪ B) : Disjoint S C ∧ Disjoint S E :=
    ⟨disjoint_left.mpr (fun i hSi hCi =>
      (not_le_of_gt (hleft hCi).2.1) (Nat.le_of_dvd (hleft hCi).1 (hsupport i (hS hSi)))),
     disjoint_left.mpr (fun i hSi hEi => (hright hEi).2.2.2 (hsupport i (hS hSi)))⟩
  have hAfresh : Disjoint A C ∧ Disjoint A E := hfresh subset_union_left
  have hBfresh : Disjoint B C ∧ Disjoint B E := hfresh subset_union_right
  have hCE : Disjoint C E := disjoint_left.mpr (fun _ hc he =>
    (not_lt_of_ge (le_of_lt (hright he).1)) (hleft hc).2.1)
  have hInsC : C ⊆ Ioo 0 n := fun _ hi => mem_Ioo.mpr
    ⟨(hleft hi).1, by have hlt := (hleft hi).2.1; omega⟩
  have hInsE : E ⊆ Ioo 0 n := fun _ hi => mem_Ioo.mpr
    ⟨lt_of_le_of_lt (Nat.zero_le d) (hright hi).1, (hright hi).2.1⟩
  have hEweight : weight n E = weight n D := by
    unfold weight E
    rw [sum_image]
    · exact sum_congr rfl (fun _ hi => Nat.choose_symm (by have hlt := (hL (hD hi)).2.1; omega))
    · intro x hx y hy heq
      have hxl := (hL (hD hx)).2.1
      have hyl := (hL (hD hy)).2.1
      change n - x = n - y at heq
      omega
  have hma'' : weight n (A ∪ C) ≡ t [MOD p ^ (k + 1)] := by
    rw [show weight n (A ∪ C) = weight n A + weight n C from sum_union hAfresh.1]
    exact hma'
  have hmb'' : weight n (B ∪ E) ≡ t [MOD p ^ (k + 1)] := by
    rw [show weight n (B ∪ E) = weight n B + weight n E from sum_union hBfresh.2, hEweight]
    exact hmb'
  have hdis : Disjoint (A ∪ C) (B ∪ E) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hAB, hAfresh.2⟩, disjoint_union_right.mpr ⟨hBfresh.1.symm, hCE⟩⟩
  have hpowdiv : p ^ j ∣ d := pow_dvd_pow _ (Nat.le_succ j)
  refine ⟨A ∪ C, B ∪ E, ⟨union_subset hA hInsC, union_subset hB hInsE, hdis, hma'', hmb''⟩, ?_⟩
  intro i hi
  rcases mem_union.mp hi with hAC | hBE
  · exact (mem_union.mp hAC).elim
      (fun ha => dvd_trans hpowdiv (hsupport i (mem_union_left _ ha))) (fun hc => (hleft hc).2.2)
  · exact (mem_union.mp hBE).elim
      (fun hb' => dvd_trans hpowdiv (hsupport i (mem_union_right _ hb'))) (fun he => (hright he).2.2.1)

private theorem lift_from_supported_pair {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : ¬ p ∣ b)
    {j k n t : ℕ} (hk : 0 < k) (hn : n = p ^ (j + k) * b)
    {A B : Finset ℕ} (h : InteriorCongruences n (p ^ k) t A B)
    (hsupport : ∀ i ∈ A ∪ B, p ^ (j + 1) ∣ i) :
    ∃ U V, InteriorCongruences n (p ^ (j + k + 1)) t U V := by
  induction j generalizing k A B with
  | zero =>
    obtain ⟨U, V, hUV, _⟩ := lift_pair_one_digit hp hb hbp hk hn h hsupport
    exact ⟨U, V, by simpa only [zero_add] using hUV⟩
  | succ j ih =>
    obtain ⟨U, V, hUV, hsupport'⟩ := lift_pair_one_digit hp hb hbp hk hn h hsupport
    rw [show j + 1 + k = j + (k + 1) by omega] at hn ⊢
    exact ih (Nat.succ_pos k) hn hUV hsupport'

private theorem weight_filter_prime_power {p : ℕ} (hp : p.Prime) (e b : ℕ) (A : Finset ℕ) :
    weight (p ^ e * b) (A.filter (fun i => p ^ e ∣ i)) ≡ weight (p ^ e * b) A [MOD p] := by
  unfold weight
  rw [sum_filter]
  apply Nat.ModEq.sum
  intro i _
  by_cases h : p ^ e ∣ i
  · rw [if_pos h]
  · simpa only [if_neg h] using (choose_modEq_compressed hp b e i).symm

/-- For two interior blocks, modulo p^(e+1) is feasible exactly when modulo p is feasible. -/
theorem interior_mod_prime_pow_iff {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : ¬ p ∣ b)
    (e t : ℕ) :
    (∃ A B, InteriorCongruences (p ^ e * b) (p ^ (e + 1)) t A B) ↔
      ∃ A B, InteriorCongruences (p ^ e * b) p t A B := by
  constructor
  · rintro ⟨A, B, hA, hB, hd, hma, hmb⟩
    have hdiv : p ∣ p ^ (e+1) := dvd_pow_self p (Nat.succ_ne_zero e)
    exact ⟨A, B, hA, hB, hd, Nat.ModEq.of_dvd hdiv hma, Nat.ModEq.of_dvd hdiv hmb⟩
  · rintro ⟨A, B, hA, hB, hd, hma, hmb⟩
    cases e with
    | zero => simpa only [zero_add, pow_one] using
        (show ∃ U V, InteriorCongruences (p ^ 0 * b) p t U V from ⟨A, B, hA, hB, hd, hma, hmb⟩)
    | succ j =>
      let A' := A.filter (fun i => p ^ (j+1) ∣ i)
      let B' := B.filter (fun i => p ^ (j+1) ∣ i)
      have ha' : A' ⊆ A := filter_subset _ _
      have hb' : B' ⊆ B := filter_subset _ _
      have hbase : InteriorCongruences (p ^ (j+1) * b) (p^1) t A' B' :=
        ⟨ha'.trans hA, hb'.trans hB, hd.mono ha' hb',
        (pow_one p).symm ▸ ((weight_filter_prime_power hp (j+1) b A).trans hma),
        (pow_one p).symm ▸ ((weight_filter_prime_power hp (j+1) b B).trans hmb)⟩
      exact lift_from_supported_pair hp hb hbp (j := j) (k := 1) (by decide) rfl hbase
        (fun _ hi => (mem_union.mp hi).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2))

end A397501Interior
