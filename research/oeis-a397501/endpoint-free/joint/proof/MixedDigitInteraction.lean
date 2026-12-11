import PowerOfTwoInteraction

/-! A projection with low digit 2 can be tested against the parity from a second one. -/

open Finset Nat

namespace A397501Interior

private theorem projection_mod_upper_prime {P ell c i : ℕ}
    (hP : 2 < P) (hell : ell.Prime) (hi : i ∈ Ioo 0 (P*ell^c+2)) :
    digitProjection P (ell^c) 2 i ≡
      2*((if i=1 then 1 else 0)+(if i=P*ell^c+1 then 1 else 0)) +
        ((if i=2 then 1 else 0)+(if i=P*ell^c then 1 else 0)) [MOD ell] := by
  let C := ell^c
  change digitProjection P C 2 i ≡
    2*((if i=1 then 1 else 0)+(if i=P*C+1 then 1 else 0)) +
      ((if i=2 then 1 else 0)+(if i=P*C then 1 else 0)) [MOD ell]
  have hP0 : 0 < P := by omega
  have hC : 0 < C := pow_pos hell.pos _
  have hPC : P ≤ P*C := Nat.le_mul_of_pos_right _ hC
  have hI : 0 < i ∧ i < P*C+2 := mem_Ioo.mp hi
  have heq := Nat.mod_add_div i P
  have rem0 : P*C % P = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have div0 : P*C / P = C := Nat.mul_div_cancel_left _ hP0
  have rem1 : (P*C+1) % P = 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1<P)]
  have div1 : (P*C+1) / P = C := by
    rw [Nat.mul_add_div hP0, Nat.div_eq_of_lt (by omega : 1<P), add_zero]
  by_cases h0 : i/P = 0
  · have hir : i%P = i := by simpa only [h0,mul_zero,add_zero] using heq
    have hil : i < P := by rw [← hir]; exact Nat.mod_lt _ hP0
    have hpc : i ≠ P*C := by omega
    have hpc' : i ≠ P*C+1 := by omega
    simp only [digitProjection, hir, h0, choose_zero_right, mul_one, if_neg hpc, if_neg hpc',
      add_zero]
    by_cases h1 : i=1
    · simp [h1, Nat.ModEq]
    by_cases h2 : i=2
    · simp [h2, Nat.ModEq]
    have hz : 2 < i := by omega
    simp [h1, h2, Nat.ModEq, Nat.choose_eq_zero_of_lt hz]
  by_cases htop : i/P = C
  · rw [htop] at heq
    have hcases : i = P*C ∨ i = P*C+1 := by omega
    rcases hcases with rfl | rfl
    · have hz1 : P*C ≠ 1 := by omega
      have hz2 : P*C ≠ 2 := by omega
      simp [digitProjection, rem0, div0, hz1, hz2, Nat.ModEq]
    · have hz2 : P*C+1 ≠ 2 := by omega
      simp [digitProjection, rem1, div1, hz2, hP0.ne', hC.ne', Nat.ModEq]
  have hi1 : i ≠ 1 := fun h => h0 (h.symm ▸ Nat.div_eq_of_lt (by omega : 1<P))
  have hi2 : i ≠ 2 := fun h => h0 (h.symm ▸ Nat.div_eq_of_lt hP)
  have hiC : i ≠ P*C := fun h => htop (h.symm ▸ div0)
  have hiC' : i ≠ P*C+1 := fun h => htop (h.symm ▸ div1)
  simp only [hi1, hi2, hiC, hiC', if_false, add_zero, mul_zero, Nat.modEq_zero_iff_dvd,
    digitProjection]
  exact dvd_mul_of_dvd_right (hell.dvd_choose_pow h0 htop) _

private theorem sum_projection_mod_upper_prime {P ell c : ℕ} (hP : 2<P)
    (hell : ell.Prime) {A : Finset ℕ} (hA : A ⊆ Ioo 0 (P*ell^c+2)) :
    (∑ i ∈ A, digitProjection P (ell^c) 2 i) ≡
      leftMass (foldedCount (P*ell^c+2) A) [MOD ell] := by
  have h := Nat.ModEq.sum (s := A) (fun _ hi => projection_mod_upper_prime hP hell (hA hi))
  have h1 : P*ell^c+2-1 = P*ell^c+1 := by omega
  have h2 : P*ell^c+2-2 = P*ell^c := by omega
  simpa only [leftMass, foldedCount, h1, h2, sum_add_distrib, ← mul_sum, sum_ite_eq'] using h

private theorem incompatible_even_counts {ell a₁ a₂ b₁ b₂ : ℕ}
    (hell : ell.Prime) (hell2 : 2 < ell) (h₁ : a₁+b₁ ≤ 2) (h₂ : a₂+b₂ ≤ 2)
    (ha : 2 ∣ a₁) (hb : 2 ∣ b₁)
    (ham : 2*a₁+a₂ ≡ 2 [MOD ell]) (hbm : 2*b₁+b₂ ≡ 2 [MOD ell]) : False := by
  have hcop : ell.gcd 2 = 1 :=
    hell.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hell2) (Nat.le_of_dvd (by decide) h))
  have hzero {x y u v : ℕ} (hx : x = 0) (hy : 2 ∣ y)
      (hcap : x+y ≤ 2) (hcap' : u+v ≤ 2)
      (hm : 2*x+u ≡ 2 [MOD ell]) (hm' : 2*y+v ≡ 2 [MOD ell]) : False := by
    have hmod : u ≡ 2 [MOD ell] := by simpa only [hx, mul_zero, zero_add] using hm
    have hu := hmod.eq_of_lt_of_lt (by omega) hell2
    have hv : v = 0 := by omega
    have hmod' : 2*y ≡ 2*1 [MOD ell] := by simpa only [hv, add_zero, mul_one] using hm'
    have hy1 := (hmod'.cancel_left_of_coprime hcop).eq_of_lt_of_lt (by omega) (by omega)
    omega
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hcases : a₁ = 0 ∨ b₁ = 0 := by omega
  rcases hcases with h | h
  · exact hzero h ⟨v,hv⟩ h₁ h₂ ham hbm
  · exact hzero h ⟨u,hu⟩ (by omega) (by omega) hbm ham

/-- Interact an offset-2 projection with a prime-power upper digit and the binary
upper digit of an offset-1 projection. The two primes need not divide the row. -/
theorem no_interior_pair_mixed_digits {p q ell a b c k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hell : ell.Prime) (hell2 : 2<ell)
    (ha : 0<a) (hb : 0<b)
    (hpBig : 2^(ell^c+1)-2<p) (hqBig : 2^(2^(k+1))-2<q)
    (hLink : p^a * ell^c + 2 = q^b * 2^(k+1) + 1) :
    ¬ InteriorPair (p^a * ell^c + 2) := by
  let P := p^a
  let C := ell^c
  let n := P*C+2
  let t : ℕ := 2^C
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact ell.Prime := ⟨hell⟩
  have hC : 0<C := pow_pos hell.pos _
  have ht : 2 ≤ t := Nat.le_pow hC
  have hthreshold : t*2-2 < p := by
    simpa only [pow_succ] using hpBig
  have hP : 2<P := lt_of_lt_of_le (by omega) (Nat.le_pow ha)
  have hEq : n = q^b * 2^(k+1) + 1 := hLink
  have hpTarget : (2:ℕ)^(n-2) ≡ t [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [show n-2=P*C by dsimp only [n]; omega]
    dsimp only [t]
    push_cast
    rw [pow_mul, show (2:ZMod p)^P=2 from ZMod.pow_card_pow _]
  have hproj {A : Finset ℕ} (ha : weight n A = 2^(n-2)) :
      (∑ i ∈ A, digitProjection P C 2 i) ≡ t [MOD p] := by
    have h := Nat.ModEq.sum (s := A) (fun i _ => choose_modEq_affine hp a C 2 i hP)
    change weight n A ≡ ∑ i ∈ A, digitProjection P C 2 i [MOD p] at h
    rw [ha] at h
    exact h.symm.trans hpTarget
  change ¬ InteriorPair n
  rintro ⟨A,B,hA,hB,hdis,hWA,hWB⟩
  obtain ⟨hEvenA,hEvenB⟩ := first_count_even_binary_upper_digit hq hb hqBig
    (A := A) (B := B) (by rwa [← hEq]) (by rwa [← hEq]) hdis
    (by rwa [← hEq]) (by rwa [← hEq])
  rw [← hEq] at hEvenA hEvenB
  have hmass := sum_le_sum_of_subset (f := digitProjection P C 2) (union_subset hA hB)
  rw [sum_union hdis] at hmass
  have htotal := sum_digit_projection_interior (K := C) hP (by omega : 0<P*C+2)
  have hPow : (2:ℕ)^(C+2) = 4*t := by dsimp only [t]; rw [pow_add]; norm_num; rw [mul_comm]
  rw [hPow] at htotal
  change (∑ i ∈ Ioo 0 n, digitProjection P C 2 i) + 2 = 4*t at htotal
  obtain ⟨ha,hb'⟩ := same_target_of_small_total (show t<p by omega) (hproj hWA) (hproj hWB)
    (by omega)
  have hModEll : t ≡ 2 [MOD ell] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ ell).mp
    dsimp only [t]
    push_cast
    exact ZMod.pow_card_pow (2:ZMod ell)
  have ham := sum_projection_mod_upper_prime (c := c) hP hell hA
  have hbm := sum_projection_mod_upper_prime (c := c) hP hell hB
  rw [ha] at ham
  rw [hb'] at hbm
  have hcap (i : ℕ) := folded_count_add_le_two (n := n) hdis i
  exact incompatible_even_counts hell hell2 (hcap 1) (hcap 2) hEvenA hEvenB
    (ham.symm.trans hModEll) (hbm.symm.trans hModEll)

set_option maxRecDepth 8192 in
theorem no_interior_pair_747_two_primes : ¬ InteriorPair 747 :=
  no_interior_pair_mixed_digits (p := 149) (q := 373) (ell := 5)
    (a := 1) (b := 1) (c := 1) (k := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end A397501Interior
