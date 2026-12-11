import Interior
import Mathlib.FieldTheory.Finite.Basic

/-! Common assignments in two Lucas projections of an odd Pascal row. -/

open Finset Nat

namespace A397501Interior

def foldedCount (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  (if i ∈ S then 1 else 0) + (if n-i ∈ S then 1 else 0)

theorem folded_count_add_le_two {n : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) (i : ℕ) :
    foldedCount n A i + foldedCount n B i ≤ 2 := by
  have at_most_one (j : ℕ) : (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) ≤ 1 := by
    by_cases hA : j ∈ A
    · simp [hA, fun hB => disjoint_left.mp hd hA hB]
    · by_cases hB : j ∈ B <;> simp [hA, hB]
  have h := Nat.add_le_add (at_most_one i) (at_most_one (n-i))
  simpa only [foldedCount, add_add_add_comm] using h

theorem folded_count_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    foldedCount n S 0 = 0 := by
  have h0 : 0 ∉ S := fun h => (lt_irrefl 0) (mem_Ioo.mp (hS h)).1
  have hn : n ∉ S := fun h => (lt_irrefl n) (mem_Ioo.mp (hS h)).2
  simp [foldedCount, h0, hn]

theorem weight_eq_folded {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2*m+2)) :
    weight (2*m+1) S =
      ∑ i ∈ range (m+1), foldedCount (2*m+1) S i * (2*m+1).choose i := by
  let n := 2*m+1
  have hlo : S.filter (fun i => i ≤ m) = (range (m+1)).filter (fun i => i ∈ S) := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun ⟨h, hm⟩ => ⟨Nat.lt_succ_of_le hm, h⟩,
      fun ⟨hm, h⟩ => ⟨h, Nat.le_of_lt_succ hm⟩⟩
  have hhi : S.filter (fun i => ¬i ≤ m) =
      ((range (m+1)).filter (fun i => n-i ∈ S)).image (fun i => n-i) := by
    ext i
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hi, him⟩
      have hn : i ≤ n := by have := mem_range.mp (hS hi); dsimp [n]; omega
      have hrefl : n - (n-i) = i := by omega
      exact ⟨n-i, ⟨by dsimp [n] at *; omega, by rwa [hrefl]⟩, hrefl⟩
    · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
      exact ⟨hmem, by dsimp [n]; omega⟩
  have hfold : ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose (n-i) =
      ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose i := by
    exact sum_congr rfl (fun i hi => Nat.choose_symm (by
      have := mem_range.mp (mem_filter.mp hi).1
      dsimp [n]
      omega))
  have hinj : Set.InjOn (fun i => n-i) ((range (m+1)).filter (fun i => n-i ∈ S)) := by
    intro i hi j hj h
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change n-i = n-j at h
    dsimp [n] at *
    omega
  change (∑ j ∈ S, n.choose j) = _
  rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ m), hlo, hhi,
    sum_image hinj, hfold, sum_filter, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by simp [n, foldedCount, add_mul, ite_mul])

private theorem incompatible_counts {a b c d e a' b' c' d' e' : ℕ}
    (h2 : b+b' ≤ 2) (h3 : c+c' ≤ 2) (h4 : d+d' ≤ 2)
    (hP : 2*a+b = 2) (hP' : 2*a'+b' = 2)
    (hQ : 3*a+3*b+c+2*d+6*e = 8)
    (hQ' : 3*a'+3*b'+c'+2*d'+6*e' = 8) : False := by
  have hsum : 1 ≤ a + b := by omega
  have hsum' : 1 ≤ a' + b' := by omega
  have he : e = 0 := by omega
  have he' : e' = 0 := by omega
  omega

private theorem div_mod_digit (n : ℕ) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    n / k % p = (n % (k*p)) / k := by
  have hlt : (n % (k*p)) / k < p := (Nat.div_lt_iff_lt_mul hk).mpr
    (by simpa only [mul_comm p k] using Nat.mod_lt n (Nat.mul_pos hk hp))
  have heq : n / k = (n % (k*p)) / k + p * (n / (k*p)) := by
    nth_rw 1 [← Nat.mod_add_div n (k*p)]
    rw [mul_assoc, Nat.add_mul_div_left _ _ hk]
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem lower_digit_at_mod_pow {p : ℕ} (hp : 0 < p) {j a : ℕ} (hj : j < a) (n : ℕ) :
    (n % p ^ a) / p ^ j % p = n / p ^ j % p := by
  rw [div_mod_digit _ (pow_pos hp j) hp, div_mod_digit _ (pow_pos hp j) hp,
    ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.succ_le_of_lt hj))]

/-- Split Lucas's congruence into a lower block of a digits and the upper part. -/
theorem choose_modEq_split_pow {p : ℕ} (hp : p.Prime) (a n i : ℕ) :
    n.choose i ≡ (n % p ^ a).choose (i % p ^ a) *
      (n / p ^ a).choose (i / p ^ a) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hhi : n.choose i ≡ (n / p ^ a).choose (i / p ^ a) *
      ∏ j ∈ range a, (n / p ^ j % p).choose (i / p ^ j % p) [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    exact_mod_cast Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := n) (k := i) a
  have hlo := Choose.choose_modEq_prod_range_choose_nat (p := p)
    (Nat.mod_lt n (pow_pos hp.pos a)) (Nat.mod_lt i (pow_pos hp.pos a))
  have hprod : (∏ j ∈ range a, (((n % p ^ a) / p ^ j) % p).choose (((i % p ^ a) / p ^ j) % p)) =
      ∏ j ∈ range a, (n / p ^ j % p).choose (i / p ^ j % p) :=
    prod_congr rfl (fun _ hj => by
      rw [lower_digit_at_mod_pow hp.pos (mem_range.mp hj),
        lower_digit_at_mod_pow hp.pos (mem_range.mp hj)])
  rw [hprod] at hlo
  rw [mul_comm]
  exact hhi.trans (hlo.symm.mul_left _)

theorem choose_modEq_affine {p : ℕ} (hp : p.Prime) (a c r i : ℕ) (hr : r < p ^ a) :
    (p ^ a*c+r).choose i ≡ r.choose (i % p ^ a) * c.choose (i / p ^ a) [MOD p] := by
  have h := choose_modEq_split_pow hp a (p ^ a*c+r) i
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (pow_pos hp.pos _),
    Nat.div_eq_of_lt hr, Nat.add_zero] at h
  exact h

private theorem weight_modEq_folded {m p : ℕ} {A : Finset ℕ} (hA : A ⊆ Ioo 0 (2*m+1))
    (w : ℕ → ℕ) (h : ∀ i < m+1, (2*m+1).choose i ≡ w i [MOD p]) :
    weight (2*m+1) A ≡ ∑ i ∈ range (m+1), foldedCount (2*m+1) A i * w i [MOD p] := by
  rw [weight_eq_folded (fun i hi => mem_range.mpr (by
    have := (mem_Ioo.mp (hA hi)).2
    omega))]
  exact Nat.ModEq.sum (fun i hi => (h i (mem_range.mp hi)).mul_left _)

private theorem sum_choose_truncate {N k : ℕ} (h : k+1 ≤ N) (f : ℕ → ℕ) :
    ∑ i ∈ range N, f i * k.choose i = ∑ i ∈ range (k+1), f i * k.choose i := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hn
  have hi : k < i := by simpa [mem_range] using hn
  rw [Nat.choose_eq_zero_of_lt hi, mul_zero]

private def coeffRight (Q i : ℕ) : ℕ :=
  if i < Q then (3 : ℕ).choose i else 2 * (3 : ℕ).choose (i-Q)

private theorem mod_left {p a Q i : ℕ} (hp : p.Prime) (hP : p^a = 2*Q+1)
    (hQ : 0 < Q) (hi : i < Q+2) :
    (2*Q+3).choose i ≡ (2:ℕ).choose i [MOD p] := by
  have h := choose_modEq_affine hp a 1 2 i (by omega : 2 < p ^ a)
  rw [mul_one, hP, Nat.mod_eq_of_lt (by omega : i < 2*Q+1),
    Nat.div_eq_of_lt (by omega : i < 2*Q+1), Nat.choose_zero_right, mul_one] at h
  exact h

private theorem mod_right {q b Q i : ℕ} (hq : q.Prime) (hQ : q^b = Q)
    (hbig : 3 < Q) (hi : i < Q+2) :
    (2*Q+3).choose i ≡ coeffRight Q i [MOD q] := by
  have h := choose_modEq_affine hq b 2 3 i (by omega : 3 < q ^ b)
  rw [hQ, mul_comm Q 2] at h
  by_cases hil : i < Q
  · simpa only [coeffRight, if_pos hil, Nat.mod_eq_of_lt hil,
      Nat.div_eq_of_lt hil, Nat.choose_zero_right, mul_one] using h
  · have hilt : i - Q < Q := by omega
    have hi' : Q * 1 + (i-Q) = i := by omega
    have hr : i % Q = i-Q := by
      nth_rw 1 [← hi']
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
    have hd : i / Q = 1 := by
      nth_rw 1 [← hi']
      rw [Nat.mul_add_div (by omega : 0<Q), Nat.div_eq_of_lt hilt, Nat.add_zero]
    simpa only [coeffRight, if_neg hil, hr, hd, Nat.choose_one_right, mul_comm 2] using h

def leftMass (f : ℕ → ℕ) : ℕ := 2*f 1+f 2
private def rightMass (Q : ℕ) (f : ℕ → ℕ) : ℕ := 3*f 1+3*f 2+f 3+2*f Q+6*f (Q+1)

private theorem sum_mass_left {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ i ∈ range (Q+2), f i * (2 : ℕ).choose i = leftMass f := by
  rw [sum_choose_truncate (by omega : 2+1 ≤ Q+2)]
  norm_num [sum_range_succ, hf, leftMass, Nat.choose_succ_succ, mul_comm]

private theorem sum_mass_right {Q : ℕ} (hQ : 3 < Q) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ i ∈ range (Q+2), f i * coeffRight Q i = rightMass Q f := by
  rw [sum_range_add]
  have hlo : ∑ i ∈ range Q, f i * coeffRight Q i = ∑ i ∈ range 4, f i * (3:ℕ).choose i :=
    (sum_congr rfl (fun i hi => by simp [coeffRight, mem_range.mp hi])).trans
      (sum_choose_truncate (by omega : 3+1 ≤ Q) _)
  rw [hlo]
  norm_num [coeffRight, sum_range_succ, hf, rightMass, Nat.choose_succ_succ, mul_comm,
    Nat.add_sub_cancel_left, add_assoc]

theorem same_target_of_small_total {p x y t : ℕ} (ht : t < p)
    (hx : x ≡ t [MOD p]) (hy : y ≡ t [MOD p]) (hs : x+y < 2*t+p) :
    x = t ∧ y = t := by
  have hrx : x % p = t := (show x % p = t % p from hx).trans (Nat.mod_eq_of_lt ht)
  have hry : y % p = t := (show y % p = t % p from hy).trans (Nat.mod_eq_of_lt ht)
  have hx' := Nat.mod_add_div x p
  have hy' := Nat.mod_add_div y p
  rw [hrx] at hx'
  rw [hry] at hy'
  have hd : x / p + y / p = 0 := by
    by_contra hn
    have hp := Nat.mul_le_mul_left p (show 1 ≤ x / p + y / p from Nat.pos_of_ne_zero hn)
    simp only [mul_one, mul_add] at hp
    omega
  have hx0 : x / p = 0 := Nat.eq_zero_of_add_eq_zero_right hd
  have hy0 : y / p = 0 := Nat.eq_zero_of_add_eq_zero_left hd
  exact ⟨by simpa [hx0] using hx'.symm, by simpa [hy0] using hy'.symm⟩

/-- The projection at p^a=n-2 forces two exact equations on the first mirror pairs. -/
theorem first_two_counts {m p a : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : 2 ≤ m)
    (hP : p^a = 2*m-1) {A B : Finset ℕ} (hA : A ⊆ Ioo 0 (2*m+1))
    (hB : B ⊆ Ioo 0 (2*m+1)) (hAB : Disjoint A B)
    (hWA : weight (2*m+1) A = 2^(2*m+1-2))
    (hWB : weight (2*m+1) B = 2^(2*m+1-2)) :
    leftMass (foldedCount (2*m+1) A) = 2 ∧ leftMass (foldedCount (2*m+1) B) = 2 := by
  obtain ⟨Q, rfl⟩ : ∃ Q, m = Q+1 := ⟨m-1, (Nat.sub_add_cancel (by omega)).symm⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hpPow : p^a = 2*Q+1 := by omega
  have ht : ((2:ℕ)^(2*(Q+1)+1-2)) ≡ 2 [MOD p] := by
    rw [show 2*(Q+1)+1-2 = 2*Q+1 by omega, ← hpPow]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by
      push_cast
      exact ZMod.pow_card_pow (2:ZMod p))
  have hmass {S : Finset ℕ} (hS : S ⊆ Ioo 0 (2*(Q+1)+1))
      (hWt : weight (2*(Q+1)+1) S = 2^(2*(Q+1)+1-2)) :
      leftMass (foldedCount (2*(Q+1)+1) S) ≡ 2 [MOD p] := by
    have h := weight_modEq_folded (m := Q+1) hS ((2:ℕ).choose)
      (fun _ hi => mod_left hp hpPow (by omega) hi)
    rw [sum_mass_left (by omega) _ (folded_count_zero hS), hWt] at h
    exact h.symm.trans ht
  have hc1 := folded_count_add_le_two (n := 2*(Q+1)+1) hAB 1
  have hc2 := folded_count_add_le_two (n := 2*(Q+1)+1) hAB 2
  exact same_target_of_small_total hp2 (hmass hA hWA) (hmass hB hWB) (by unfold leftMass; omega)

/-- The projections for p^a = 2*q^b+1 cannot be satisfied by the same two blocks. -/
theorem no_interior_pair_two_prime_powers {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq14 : 14 < q)
    (hb : 0 < b) (hP : p^a = 2*q^b+1) :
    ¬ InteriorPair (2*q^b+3) := by
  let Q := q^b
  let n := 2*Q+3
  let t := (2:ℕ)^(2*Q+1)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hbig : 3 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hqTarget : t ≡ 8 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    dsimp only [t]
    push_cast
    rw [show 2*Q+1 = Q+Q+1 by omega, pow_add, pow_add,
      show (2:ZMod q)^Q = 2 from ZMod.pow_card_pow (2:ZMod q)]
    norm_num
  have hn₂ : n-2 = 2*Q+1 := by dsimp [n]; omega
  have hqMass {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) (hWt : weight n S = 2^(n-2)) :
      rightMass Q (foldedCount n S) ≡ 8 [MOD q] := by
    have h := weight_modEq_folded (m := Q+1) hS (coeffRight Q)
      (fun _ hi => mod_right hq (rfl : q^b=Q) hbig hi)
    change weight n S ≡ ∑ i ∈ range (Q+2), foldedCount n S i * coeffRight Q i [MOD q] at h
    rw [sum_mass_right hbig _ (folded_count_zero hS), hWt, hn₂] at h
    exact h.symm.trans hqTarget
  rintro ⟨A, B, hA, hB, hDis, hWA, hWB⟩
  let f := foldedCount n A
  let g := foldedCount n B
  have hcounts (i : ℕ) : f i + g i ≤ 2 := folded_count_add_le_two hDis i
  have hqBound : rightMass Q f + rightMass Q g < 2*8+q := by
    have h1 := hcounts 1
    have h2 := hcounts 2
    have h3 := hcounts 3
    have h4 := hcounts Q
    have h5 := hcounts (Q+1)
    unfold rightMass
    omega
  obtain ⟨hP1, hP2⟩ := first_two_counts (m := Q+1) hp hp2 (by omega)
    (show p^a = 2*(Q+1)-1 by omega) hA hB hDis hWA hWB
  obtain ⟨hQ1, hQ2⟩ := same_target_of_small_total (show 8<q by omega)
    (hqMass hA hWA) (hqMass hB hWB) hqBound
  exact incompatible_counts (hcounts 2) (hcounts 3) (hcounts Q) hP1 hP2 hQ1 hQ2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_interior_pair_1189 : ¬ InteriorPair 1189 :=
  no_interior_pair_two_prime_powers (p := 1187) (q := 593) (a := 1) (b := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end A397501Interior
