import PrimeInteraction

/-! For upper digit 2^k, a second projection forces the first pair to be unused. -/

open Finset Nat

namespace A397501Interior

def digitProjection (Q K r i : ℕ) : ℕ :=
  r.choose (i % Q) * K.choose (i / Q)

private abbrev digitWeight (Q K : ℕ) : ℕ → ℕ := digitProjection Q K 1

private theorem digits_of_pair {Q j d : ℕ} (hQ : 0 < Q) (hd : d < Q) :
    (Q*j+d) % Q = d ∧ (Q*j+d) / Q = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd, Nat.mul_add_div hQ, Nat.div_eq_of_lt hd, add_zero]
  exact ⟨rfl, rfl⟩

theorem sum_digit_projection {Q K r : ℕ} (hQ : r < Q) :
    ∑ i ∈ range (Q*K+r+1), digitProjection Q K r i = 2 ^ (K+r) := by
  let S := (range (K+1)) ×ˢ (range (r+1))
  let g : ℕ × ℕ → ℕ := fun x => Q*x.1+x.2
  have hQ0 : 0 < Q := by omega
  have hd (x : ℕ × ℕ) (hx : x ∈ S) : x.2 < Q := by
    have h := mem_range.mp (mem_product.mp hx).2
    omega
  have hIJ {i : ℕ} (hi : i < Q*K+r+1) : i / Q < K+1 := by
    apply (Nat.div_lt_iff_lt_mul hQ0).mpr
    rw [Nat.add_mul, one_mul, mul_comm K Q]
    omega
  have heq : (range (Q*K+r+1)).filter (fun i => i % Q < r+1) = S.image g := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi, him⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨(i/Q, i%Q), mem_product.mpr
        ⟨mem_range.mpr (hIJ (mem_range.mp hi)), mem_range.mpr him⟩,
        by simpa only [g, add_comm] using Nat.mod_add_div i Q⟩
    · intro hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨hxj, hxd⟩ := mem_product.mp hx
      have hxj' := Nat.le_of_lt_succ (mem_range.mp hxj)
      have hxd' := mem_range.mp hxd
      have hmul := Nat.mul_le_mul_left Q hxj'
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [g]; omega),
        (digits_of_pair (j := x.1) hQ0 (hd x hx)).1.symm ▸ hxd'⟩
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    have hx' := digits_of_pair (j := x.1) hQ0 (hd x hx)
    have hy' := digits_of_pair (j := y.1) hQ0 (hd y hy)
    exact Prod.ext (hx'.2.symm.trans ((congrArg (· / Q) hxy).trans hy'.2))
      (hx'.1.symm.trans ((congrArg (· % Q) hxy).trans hy'.1))
  have hfilter : ∑ i ∈ (range (Q*K+r+1)).filter (fun i => i % Q < r+1), digitProjection Q K r i =
      ∑ i ∈ range (Q*K+r+1), digitProjection Q K r i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hh : r < i % Q := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hi, by omega⟩)
    simp [digitProjection, Nat.choose_eq_zero_of_lt hh]
  rw [← hfilter, heq, sum_image hinj]
  have hterm : ∑ x ∈ S, digitProjection Q K r (g x) =
      ∑ x ∈ S, K.choose x.1 * r.choose x.2 :=
    sum_congr rfl (fun x hx => by
      have h := digits_of_pair (j := x.1) hQ0 (hd x hx)
      simp [g, digitProjection, h.1, h.2, mul_comm])
  rw [hterm]
  unfold S
  simp only [sum_product, ← mul_sum, Nat.sum_range_choose, ← sum_mul, pow_add]

theorem sum_digit_projection_interior {Q K r : ℕ} (hQ : r < Q) (hn : 0 < Q*K+r) :
    (∑ i ∈ Ioo 0 (Q*K+r), digitProjection Q K r i) + 2 = 2 ^ (K+r) := by
  let n := Q*K+r
  have hdis : Disjoint (Ioo 0 n) ({0,n} : Finset ℕ) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_Ioo] at hi
    simp only [mem_insert, mem_singleton] at hj
    omega
  have hu : Ioo 0 n ∪ ({0,n} : Finset ℕ) = range (n+1) := by
    ext i
    simp only [mem_union, mem_Ioo, mem_insert, mem_singleton, mem_range]
    omega
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hlast : digitProjection Q K r n = 1 := by
    obtain ⟨hr,hd⟩ := digits_of_pair (show 0<Q by omega) hQ (j := K) (d := r)
    simp [n, digitProjection, hr, hd]
  have hzero : digitProjection Q K r 0 = 1 := by simp [digitProjection]
  have hend : ∑ i ∈ ({0,n} : Finset ℕ), digitProjection Q K r i = 2 := by
    simp [Ne.symm hn0, hlast, hzero]
  have hsplit := sum_union (f := digitProjection Q K r) hdis
  rw [hu, hend] at hsplit
  exact hsplit.symm.trans (sum_digit_projection hQ)

private theorem digit_weight_parity {Q k i : ℕ} (hQ : 1 < Q)
    (hi : i ∈ Ioo 0 (Q*2^(k+1)+1)) :
    digitWeight Q (2^(k+1)) i ≡
      (if i=1 then 1 else 0) + (if i=Q*2^(k+1) then 1 else 0) [MOD 2] := by
  let K : ℕ := 2^(k+1)
  change digitWeight Q K i ≡ (if i=1 then 1 else 0) + (if i=Q*K then 1 else 0) [MOD 2]
  have hK : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
  have hQK : 1 < Q*K := by
    have h := Nat.mul_le_mul (show 2≤Q by omega) (show 1≤K by omega)
    omega
  have hI : 0 < i ∧ i < Q*K+1 := mem_Ioo.mp hi
  by_cases h1 : i = 1
  · subst i
    simp [digitProjection, Nat.mod_eq_of_lt hQ, Nat.div_eq_of_lt hQ, Nat.ne_of_lt hQK, Nat.ModEq]
  by_cases hl : i = Q*K
  · have hp := digits_of_pair (j := K) (d := 0) (show 0<Q by omega) (by omega)
    simp only [add_zero] at hp
    simp [hl, digitProjection, hp.1, hp.2, ne_of_gt hQK, Nat.ModEq]
  have hr : (if i=1 then 1 else 0) + (if i=Q*K then 1 else 0) = 0 := by simp [h1,hl]
  rw [hr, Nat.modEq_zero_iff_dvd]
  by_cases hs : i%Q < 2
  · have heq := Nat.mod_add_div i Q
    have hnz : i/Q ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at heq
      omega
    have hneq : i/Q ≠ K := by
      intro h
      rw [h] at heq
      omega
    exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_choose_pow hnz hneq) _
  · have hz : (1 : ℕ).choose (i % Q) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [digitProjection, hz]

private theorem sum_digit_weight_parity {Q k : ℕ} (hQ : 1 < Q) {A : Finset ℕ}
    (hA : A ⊆ Ioo 0 (Q*2^(k+1)+1)) :
    (∑ i ∈ A, digitWeight Q (2^(k+1)) i) ≡ foldedCount (Q*2^(k+1)+1) A 1 [MOD 2] := by
  have h := Nat.ModEq.sum (s := A) (fun _ hi => digit_weight_parity hQ (hA hi))
  simpa [foldedCount, sum_add_distrib, sum_ite_eq'] using h

/-- The projection with upper digit 2^(k+1) and low digit 1 forces the first
interior mirror count of each block to be even. -/
theorem first_count_even_binary_upper_digit {q b k : ℕ}
    (hq : q.Prime) (hb : 0<b) (hqBig : 2^(2^(k+1))-2<q)
    {A B : Finset ℕ} (hA : A ⊆ Ioo 0 (q^b*2^(k+1)+1))
    (hB : B ⊆ Ioo 0 (q^b*2^(k+1)+1)) (hAB : Disjoint A B)
    (hWA : weight (q^b*2^(k+1)+1) A = 2^(q^b*2^(k+1)+1-2))
    (hWB : weight (q^b*2^(k+1)+1) B = 2^(q^b*2^(k+1)+1-2)) :
    2 ∣ foldedCount (q^b*2^(k+1)+1) A 1 ∧
      2 ∣ foldedCount (q^b*2^(k+1)+1) B 1 := by
  let Q := q^b
  let K : ℕ := 2^(k+1)
  let n := Q*K+1
  let t : ℕ := 2^(K-1)
  let _ : Fact q.Prime := ⟨hq⟩
  have hK : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
  have ht : 2 ≤ t := Nat.le_pow (show 0<K-1 by omega)
  have hHalf : (2:ℕ)^K = 2*t := by
    change (2:ℕ)^K = 2 * 2^(K-1)
    nth_rw 1 [← Nat.sub_add_cancel (show 1≤K by omega)]
    rw [pow_succ']
  have hq2 : 2 < q := by
    change (2:ℕ)^K-2<q at hqBig
    rw [hHalf] at hqBig
    omega
  have hQ : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hQK : 0 < Q*K := Nat.mul_pos (by omega) (by omega)
  have hcard : (2:ZMod q)^Q = 2 := ZMod.pow_card_pow _
  have htMod : (2:ℕ)^(n-2) ≡ t [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    have h2 : (2:ZMod q) ≠ 0 := fun h =>
      (not_le_of_gt hq2) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 q).mp h))
    apply mul_right_cancel₀ h2
    dsimp only [t]
    push_cast
    rw [show n-2 = Q*K-1 by dsimp [n]; omega,
      ← pow_succ, ← pow_succ, Nat.sub_add_cancel hQK,
      Nat.sub_add_cancel (by omega : 1≤K), pow_mul, hcard]
  have hproj {A : Finset ℕ} (hA : weight n A = 2^(n-2)) :
      (∑ i ∈ A, digitWeight Q K i) ≡ t [MOD q] := by
    have h := Nat.ModEq.sum (s := A) (fun i _ =>
      choose_modEq_affine hq b K 1 i hQ)
    change weight n A ≡ ∑ i ∈ A, digitWeight Q K i [MOD q] at h
    rw [hA] at h
    exact h.symm.trans htMod
  have hmass := sum_le_sum_of_subset (f := digitWeight Q K) (union_subset hA hB)
  rw [sum_union hAB] at hmass
  change (∑ i ∈ A, digitWeight Q K i)+(∑ i ∈ B, digitWeight Q K i) ≤
    ∑ i ∈ Ioo 0 n, digitWeight Q K i at hmass
  have htotal := sum_digit_projection_interior (K := K) hQ (by omega : 0 < Q*K+1)
  rw [pow_succ, hHalf] at htotal
  have hs : (∑ i ∈ A, digitWeight Q K i) + ∑ i ∈ B, digitWeight Q K i < 2*t+q := by
    change (2:ℕ)^K-2<q at hqBig
    rw [hHalf] at hqBig
    change (∑ i ∈ Ioo 0 n, digitWeight Q K i) + 2 = 2*t*2 at htotal
    omega
  obtain ⟨ha,hb'⟩ := same_target_of_small_total (show t<q by
    change (2:ℕ)^K-2<q at hqBig
    rw [hHalf] at hqBig
    omega) (hproj hWA) (hproj hWB) hs
  have even_t : t ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
  have hmA := sum_digit_weight_parity (k := k) hQ hA
  have hmB := sum_digit_weight_parity (k := k) hQ hB
  change (∑ i ∈ A, digitWeight Q K i) ≡ foldedCount n A 1 [MOD 2] at hmA
  change (∑ i ∈ B, digitWeight Q K i) ≡ foldedCount n B 1 [MOD 2] at hmB
  rw [ha] at hmA
  rw [hb'] at hmB
  exact ⟨Nat.modEq_zero_iff_dvd.mp (hmA.symm.trans even_t),
    Nat.modEq_zero_iff_dvd.mp (hmB.symm.trans even_t)⟩

/-- The upper binary digit 2^(k+1) gives a parity constraint incompatible with the first
two mirror pairs whenever p^a=n-2 and the two projected weights at q agree as integers. -/
theorem no_interior_pair_binary_upper_digit {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hb : 0 < b)
    (hqBig : 2 ^ (2^(k+1)) - 2 < q) (hpPow : p^a = q^b * 2^(k+1) - 1) :
    ¬ InteriorPair (q^b * 2^(k+1) + 1) := by
  let Q := q^b
  let K : ℕ := 2^(k+1)
  let n := Q*K+1
  let m := Q*2^k
  have hq2 : 2 < q := by
    have h2K : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
    have h4 : 2^2 ≤ (2:ℕ)^K := Nat.pow_le_pow_right (by decide) h2K
    change (2:ℕ)^K-2<q at hqBig
    omega
  have hQ : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hm : 2 ≤ m := by
    have h := Nat.mul_le_mul (show 2≤Q by omega) (Nat.one_le_pow k 2 (by decide))
    simpa only [mul_one] using h
  have hQK : Q*K = 2*m := by simp [Q,K,m,pow_succ,mul_left_comm,mul_comm]
  have hn : n = 2*m+1 := congrArg (·+1) hQK
  have hpEq : p^a = 2*m-1 := by simpa only [hQK] using (show p^a=Q*K-1 from hpPow)
  change ¬ InteriorPair n
  rintro ⟨A,B,hA,hB,hAB,hWA,hWB⟩
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := first_count_even_binary_upper_digit hq hb hqBig hA hB hAB hWA hWB
  have hleft := first_two_counts hp hp2 hm hpEq (A := A) (B := B)
    (by simpa only [hn] using hA) (by simpa only [hn] using hB) hAB
    (by simpa only [hn] using hWA) (by simpa only [hn] using hWB)
  rw [← hn] at hleft
  have hcounts := folded_count_add_le_two (n := n) hAB 2
  unfold leftMass at hleft
  change foldedCount n A 1 = 2*u at hu
  change foldedCount n B 1 = 2*v at hv
  omega

end A397501Interior
