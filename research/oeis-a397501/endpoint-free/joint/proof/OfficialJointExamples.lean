import OfficialBridge
import MixedDigitInteraction

/-! Two rows that passed the separate interior projections and fail joint compatibility. -/

open Finset Nat

namespace A397501Interior

private def cofactorConditions (p b : ℕ) : Prop :=
  p ≤ 2 ^ (b-1) ∧ OriginalModularPair p b ∧ (interiorModularPairs p b).Nonempty

private theorem conditions_of_witness {p b : ℕ} (hp : p ≤ 2 ^ (b-1))
    (A B : Finset ℕ) (hA : A ⊆ Ioo 0 b) (hB : B ⊆ Ioo 0 b) (hd : Disjoint A B)
    (ha : ∑ i ∈ A, b.fast_choose i ≡ 2^(b-2) [MOD p])
    (hb : ∑ i ∈ B, b.fast_choose i ≡ 2^(b-2) [MOD p]) : cofactorConditions p b := by
  have ha' : weight b A ≡ 2^(b-2) [MOD p] := by rwa [weight, Nat.choose_eq_fast_choose]
  have hb' : weight b B ≡ 2^(b-2) [MOD p] := by rwa [weight, Nat.choose_eq_fast_choose]
  have hsub : Ioo 0 b ⊆ range (b+1) :=
    fun _ h => mem_range.mpr (lt_trans (mem_Ioo.mp h).2 (lt_succ_self _))
  have ham : A ∈ (Ioo 0 b).powerset.filter (fun S => weight b S % p = 2^(b-2) % p) :=
    mem_filter.mpr ⟨mem_powerset.mpr hA, ha'⟩
  have hbm : B ∈ (Ioo 0 b).powerset.filter (fun S => weight b S % p = 2^(b-2) % p) :=
    mem_filter.mpr ⟨mem_powerset.mpr hB, hb'⟩
  exact ⟨hp, ⟨A,B,hA.trans hsub,hB.trans hsub,hd,ha',hb'⟩,
    ⟨(A,B), mem_filter.mpr ⟨mem_product.mpr ⟨ham,hbm⟩, disjoint_iff_inter_eq_empty.mp hd⟩⟩⟩

private theorem not_prime_power_of_two_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hdp : p ∣ n) (hdq : q ∣ n) : ¬ IsPrimePow n := by
  intro h
  obtain ⟨r,e,hr,_,he⟩ := (isPrimePow_nat_iff n).mp h
  have hpr := (prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (he.symm ▸ hdp))
  have hqr := (prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow (he.symm ▸ hdq))
  exact hne (hpr.trans hqr.symm)

private theorem previous_conditions {n : ℕ} (h2 : 2≤n) (ho : Odd n)
    (hn : ¬ IsPrimePow n)
    (h : ∀ p e b : ℕ, p.Prime → 0<e → 2≤b → n = p^e*b → cofactorConditions p b) :
    RemainingRow n ∧ PassesInteriorCompression n :=
  ⟨⟨h2, ho, hn, fun p e b hp he hb hf => ⟨(h p e b hp he hb hf).1,(h p e b hp he hb hf).2.1⟩⟩,
   fun p e b hp _ he hb hf => (h p e b hp he hb hf).2.2⟩

private theorem before_joint_1189 : RemainingRow 1189 ∧ PassesInteriorCompression 1189 := by
  apply previous_conditions (by decide) (by decide)
    (not_prime_power_of_two_primes
      (by decide : Nat.Prime 29) (by decide : Nat.Prime 41) (by decide) (by decide) (by decide))
  intro p e b hp he _ h
  have hdvd : p ∣ 29*41 := by
    change p ∣ 1189
    rw [h]
    exact dvd_trans (dvd_pow_self p (Nat.ne_of_gt he)) (dvd_mul_right _ _)
  have hcase : p = 29 ∨ p = 41 :=
    (hp.dvd_mul.mp hdvd).imp
      (prime_dvd_prime_iff_eq hp (by decide)).mp (prime_dvd_prime_iff_eq hp (by decide)).mp
  have he' : e = 1 := by
    by_contra hn
    have hpow : p^2 ∣ 1189 := h.symm ▸
      dvd_trans (pow_dvd_pow p (by omega : 2≤e)) (dvd_mul_right (p^e) b)
    rcases hcase with rfl | rfl
    · exact (by decide : ¬29^2 ∣ 1189) hpow
    · exact (by decide : ¬41^2 ∣ 1189) hpow
  subst e
  rcases hcase with rfl | rfl
  · have hb : b=41 := by simp only [pow_one] at h; omega
    subst b
    exact conditions_of_witness (by decide) {1,2,4,6} {5,7}
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hb : b=29 := by simp only [pow_one] at h; omega
    subst b
    exact conditions_of_witness (by decide) {3} {5,6,7}
      (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem before_joint_747 : RemainingRow 747 ∧ PassesInteriorCompression 747 := by
  apply previous_conditions (by decide) (by decide)
    (not_prime_power_of_two_primes
      (by decide : Nat.Prime 3) (by decide : Nat.Prime 83) (by decide) (by decide) (by decide))
  intro p e b hp he _ h
  have hdvd : p ∣ 3^2*83 := by
    change p ∣ 747
    rw [h]
    exact dvd_trans (dvd_pow_self p (Nat.ne_of_gt he)) (dvd_mul_right _ _)
  have hcase : p = 3 ∨ p = 83 :=
    (hp.dvd_mul.mp hdvd).imp
      (fun hpp => (prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hpp))
      (prime_dvd_prime_iff_eq hp (by decide)).mp
  rcases hcase with rfl | rfl
  · have hel : e ≤ 2 := by
      by_contra! hn
      exact (by decide : ¬3^3∣747) (h.symm ▸
        dvd_trans (pow_dvd_pow 3 hn) (dvd_mul_right (3^e) b))
    interval_cases e
    · have hb : b=249 := by simp only [pow_one] at h; omega
      subst b
      exact conditions_of_witness (by decide) {3} {6,243}
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hb : b=83 := by norm_num at h; omega
      subst b
      exact conditions_of_witness (by decide) {1} {2,81}
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · have he' : e = 1 := by
      by_contra hn
      exact (by decide : ¬83^2∣747) (h.symm ▸
        dvd_trans (pow_dvd_pow 83 (by omega : 2≤e)) (dvd_mul_right (83^e) b))
    subst e
    have hb : b=9 := by simp only [pow_one] at h; omega
    subst b
    exact conditions_of_witness (by decide) {1,2} {3,4,6}
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem strict_joint_example_1189 :
    RemainingRow 1189 ∧ PassesInteriorCompression 1189 ∧ ¬ InteriorPair 1189 :=
  ⟨before_joint_1189.1, before_joint_1189.2, no_interior_pair_1189⟩

theorem strict_joint_example_747 :
    RemainingRow 747 ∧ PassesInteriorCompression 747 ∧ ¬ InteriorPair 747 :=
  ⟨before_joint_747.1, before_joint_747.2, no_interior_pair_747_two_primes⟩

def ExcludedByJointProjections (n : ℕ) : Prop :=
  (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 2<p ∧ 14<q ∧ 0<b ∧
    p^a = 2*q^b+1 ∧ n = 2*q^b+3) ∨
  (∃ p q a b k : ℕ, p.Prime ∧ q.Prime ∧ 2<p ∧ 0<b ∧ 2^(2^(k+1))-2<q ∧
    p^a = q^b*2^(k+1)-1 ∧ n = q^b*2^(k+1)+1) ∨
  (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2<ell ∧ 0<a ∧ 0<b ∧
    2^(ell^c+1)-2<p ∧ 2^(2^(k+1))-2<q ∧ n = p^a*ell^c+2 ∧ n = q^b*2^(k+1)+1)

theorem no_interior_pair_of_joint_projections {n : ℕ} (h : ExcludedByJointProjections n) :
    ¬ InteriorPair n := by
  rcases h with ⟨p,q,a,b,hp,hq,hp2,hq14,hb,hf,rfl⟩ |
    ⟨p,q,a,b,k,hp,hq,hp2,hb,hqBig,hf,rfl⟩ |
    ⟨p,q,ell,a,b,c,k,hp,hq,hell,hell2,ha,hb,hpBig,hqBig,rfl,hEq⟩
  · exact no_interior_pair_two_prime_powers hp hq hp2 hq14 hb hf
  · exact no_interior_pair_binary_upper_digit hp hq hp2 hb hqBig hf
  · exact no_interior_pair_mixed_digits hp hq hell hell2 ha hb hpBig hqBig hEq

theorem official_leaf_iff_after_joint_projections :
    OMA.R_oeis_a397501_R1_H2_R1.H2 ↔
      ∀ n, RemainingRow n → PassesInteriorCompression n →
        ¬ ExcludedByJointProjections n → ¬ InteriorPair n := by
  rw [official_leaf_iff_after_interior_compression]
  constructor
  · exact fun h n hn hm _ => h n hn hm
  · intro h n hn hm
    by_cases hjoint : ExcludedByJointProjections n
    · exact no_interior_pair_of_joint_projections hjoint
    · exact h n hn hm hjoint

end A397501Interior
