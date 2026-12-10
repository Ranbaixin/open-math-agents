import OMAReductions.R_oeis_a377157_R1

/-!
# Robustness of the A377157 permutation

Scott R. Shannon's sequence and Sudharsan Rajendiran's formal definitions.
The exact-greedy case is also addressed in open-math-agents PR #198341
(bufoproover). See also the prime-term reduction by perturbedmuffin,
and the disjoint dilates in reductions/oeis-a352968.R2.lean. Here we allow
multiplicative error, use cofactors at records, and count by a harmonic sum.
PR #198341 also proves the prime-occurrence conclusion in cofinal_primes.
This step uses the modulus-power idea from that proof.
Indices for the general path start at zero. Its values are positive.
-/

namespace Robust377157
open OMA.S_oeis_a377157 Finset

def Available (b : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i < n + 2, b i ≠ x) ∧ Ok x (b (n + 1)) (b n)

/-- Only the upper comparison with eligible alternatives is imposed here. -/
def Compared (b : ℕ → ℕ) (C n : ℕ) : Prop :=
  ∀ x, Available b n x → b (n + 2) ≤ C * x

/-- A fixed finite set of permanently missing values eventually has no eligible member. -/
def Fair (b : ℕ → ℕ) : Prop :=
  ∀ M, ∃ N, ∀ n ≥ N, ∀ x, 0 < x → x ≤ M → (∀ j, b j ≠ x) → ¬ Ok x (b (n + 1)) (b n)

/-- Restrictions on a tail only. In particular, a record comparison is needed
only after two nonprimes, and the selected value need only touch the latest one. -/
structure Path (b : ℕ → ℕ) (C K : ℕ) : Prop where
  pos : ∀ i, 0 < b i
  inj : Function.Injective b
  fair : Fair b
  touch : ∀ n ≥ K, ¬ (b n).Prime → ¬ (b (n + 1)).Prime →
    1 < Nat.gcd (b (n + 2)) (b (n + 1))
  record : ∀ n ≥ K, ¬ (b n).Prime → ¬ (b (n + 1)).Prime →
    (∀ i < n + 2, b i < b (n + 2)) → Compared b C n

variable {b : ℕ → ℕ} {C K : ℕ}

theorem escape (hinj : Function.Injective b) (m : ℕ) : ∃ N, ∀ i ≥ N, m < b i :=
  Filter.eventually_atTop.mp (hinj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))

theorem of_comparison (pos : ∀ i, 0 < b i) (inj : Function.Injective b)
    (rule : ∀ n ≥ K, Ok (b (n + 2)) (b (n + 1)) (b n) ∧ Compared b C n) : Path b C K where
  pos := pos
  inj := inj
  fair M :=
    (escape inj (C * M)).elim fun T hT =>
      ⟨max T K, fun n hn x hx hxm absent ok =>
        (hT (n + 2) (le_trans (le_trans (le_max_left _ _) hn) (Nat.le_add_right _ _))).not_ge
          (((rule n (le_trans (le_max_right _ _) hn)).2 x
            ⟨hx, fun j _ => absent j, ok⟩).trans (Nat.mul_le_mul_left C hxm))⟩
  touch n hn h₀ h₁ := ((rule n hn).1.2.2 h₁ h₀).1
  record n hn _ _ _ := (rule n hn).2

private theorem share {x y d : ℕ} (hx : 0 < x) (hd : 1 < d) (h₁ : d ∣ x) (h₂ : d ∣ y) :
    1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd h₁ h₂))

private theorem both {x u v : ℕ} (hu : ¬ u.Prime) (hv : ¬ v.Prime)
    (h₁ : 1 < Nat.gcd x u) (h₂ : 1 < Nat.gcd x v) : Ok x u v :=
  ⟨fun h => (hu h).elim, fun h => (hv h).elim, fun _ _ => ⟨h₁, h₂⟩⟩

private theorem smaller {x u : ℕ} (hx : 0 < x) (h : x < u) (hp : u.Prime) :
    x.Coprime u :=
  (hp.coprime_iff_not_dvd.mpr fun hd => h.not_ge (Nat.le_of_dvd hx hd)).symm

/-- It suffices that prime values occur arbitrarily late. -/
theorem covers_of_primes (h : Path b C K) (hp : ∀ N, ∃ i ≥ N, (b (i + 1)).Prime) :
    ∀ m, 0 < m → ∃ i, b i = m :=
  fun m hm => Classical.byContradiction fun missing =>
    (h.fair m).elim fun T hT =>
    (escape h.inj m).elim fun U hU =>
    (hp (max T U)).elim fun i hi =>
    let hl := (le_max_right T U).trans hi.1
    hT i ((le_max_left T U).trans hi.1) m hm le_rfl (fun j e => missing ⟨j, e⟩)
      ⟨smaller hm (hU _ (hl.trans (Nat.le_succ i))), smaller hm (hU i hl),
        fun hn => (hn hi.2).elim⟩

private theorem free_multiple (b : ℕ → ℕ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ k, 0 < k ∧ k ≤ n + 1 ∧ ∀ j < n, b j ≠ d * k :=
  let f := fun i : ℕ => d * (i + 1)
  let inj : Function.Injective f := fun _ _ e => Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd e)
  let hc : ((range n).image b).card < ((range (n+1)).image f).card :=
    (card_image_le.trans (card_range n).le).trans_lt
      ((Nat.lt_succ_self n).trans_le ((card_image_of_injective _ inj).trans (card_range _)).ge)
  (exists_mem_notMem_of_card_lt_card hc).elim fun _ h =>
    (mem_image.mp h.1).elim fun i hi =>
      ⟨i+1, Nat.succ_pos _, mem_range.mp hi.1,
        fun j hj e => h.2 (mem_image.mpr ⟨j, mem_range.mpr hj, e.trans hi.2⟩)⟩

private theorem shared_prime {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y :=
  (Nat.exists_prime_and_dvd h.ne').elim fun p hp =>
    ⟨p, hp.1, hp.2.trans (Nat.gcd_dvd_left _ _), hp.2.trans (Nat.gcd_dvd_right _ _)⟩

/-- The cofactor of a composite predecessor is a small nontrivial divisor
if a bigger record has just been chosen in preference to the prime itself. -/
private theorem cofactor {p u : ℕ} (hp : p.Prime) (hu : 0 < u) (hn : ¬ u.Prime)
    (hd : p ∣ u) (hlt : u < C * p) : ∃ q, 1 < q ∧ q ≤ C ∧ q ∣ u :=
  hd.elim fun q eq =>
    let hpu := (Nat.le_of_dvd hu hd).lt_of_ne (fun e => hn (e ▸ hp))
    ⟨q, Nat.lt_of_mul_lt_mul_left ((mul_one p).trans_lt (hpu.trans_eq eq)),
      (Nat.lt_of_mul_lt_mul_left (eq.symm.trans_lt (hlt.trans_eq (mul_comm C p)))).le,
      dvd_of_mul_left_eq p eq.symm⟩

/-- Find a small common candidate base. When the shared prime has been used it
is bounded by B. Otherwise the product of the two cofactors replaces it. -/
private theorem base_of_record (h : Path b C K) {B n : ℕ}
    (small : ∀ i, (b i).Prime → b i ≤ B)
    (hv : ¬ (b n).Prime) (hu : ¬ (b (n+1)).Prime)
    (overlap : 1 < Nat.gcd (b (n+1)) (b n)) (step : Compared b C n)
    (new : ∀ i < n+2, b i < b (n+2)) :
    ∃ d, 0 < d ∧ d ≤ max B (C*C) ∧ ∀ k, 0 < k → Ok (d*k) (b (n+1)) (b n) :=
  (shared_prime overlap).elim fun p hp =>
    let good := fun {x : ℕ} (hx : 0 < x) (hd : p ∣ x) =>
      both hu hv (share hx hp.1.one_lt hd hp.2.1) (share hx hp.1.one_lt hd hp.2.2)
    letI := Classical.propDecidable (∃ i, b i = p)
    if used : ∃ i, b i = p then
      used.elim fun i e =>
        ⟨p, hp.1.pos, le_max_of_le_left (e ▸ small i (e.symm ▸ hp.1)),
          fun _ hk => good (Nat.mul_pos hp.1.pos hk) (dvd_mul_right _ _)⟩
    else
      let bound := step p ⟨hp.1.pos, fun i _ e => used ⟨i, e⟩, good hp.1.pos dvd_rfl⟩
      (cofactor hp.1 (h.pos _) hu hp.2.1 ((new _ (Nat.lt_succ_self _)).trans_le bound)).elim
        fun r hr =>
      (cofactor hp.1 (h.pos _) hv hp.2.2
        ((new _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))).trans_le bound)).elim fun s hs =>
      let hd := Nat.mul_pos (Nat.zero_lt_of_lt hr.1) (Nat.zero_lt_of_lt hs.1)
      ⟨r*s, hd, le_max_of_le_right (Nat.mul_le_mul hr.2.1 hs.2.1), fun _ hk =>
        both hu hv
          (share (Nat.mul_pos hd hk) hr.1 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hr.2.2)
          (share (Nat.mul_pos hd hk) hs.1 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hs.2.2)⟩

private theorem prime_bound {T : ℕ} (tail : ∀ i ≥ T, ¬ (b i).Prime) :
    ∀ i, (b i).Prime → b i ≤ (range T).sup b :=
  fun i hp => Finset.le_sup (mem_range.mpr (lt_of_not_ge fun hi => tail i hi hp))

private theorem touch_tail (h : Path b C K) {T : ℕ} (tail : ∀ i ≥ T, ¬ (b i).Prime)
    (n : ℕ) (hn : max T K ≤ n) : 1 < Nat.gcd (b (n+2)) (b (n+1)) :=
  let ht := (le_max_left T K).trans hn
  h.touch n ((le_max_right T K).trans hn) (tail n ht) (tail _ (ht.trans (Nat.le_succ _)))

private theorem linear_of_records {D W : ℕ}
    (early : ∀ i < W, b i ≤ D)
    (late : ∀ i ≥ W, (∀ j < i, b j < b i) → b i ≤ D * (i+1)) :
    ∀ i, b i ≤ D * (i+1) :=
  fun i => Nat.strong_induction_on i fun k ih =>
    if hk : k < W then
      (early k hk).trans (Nat.le_mul_of_pos_right D (Nat.succ_pos k))
    else
      Classical.byContradiction fun big =>
        big (late k (le_of_not_gt hk) fun j hj =>
          (ih j hj).trans_lt ((Nat.mul_le_mul_left D (Nat.succ_le_succ hj.le)).trans_lt
            (lt_of_not_ge big)))

theorem linear {T : ℕ} (h : Path b C K) (tail : ∀ n ≥ T, ¬ (b n).Prime) :
    ∃ D, ∀ i, b i ≤ D * (i+1) :=
  let W := max T K + 3
  let B := (range T).sup b
  let D := max ((range W).sup b) (C * max B (C*C))
  let large : ∀ m ≥ max T K, (∀ j < m+3, b j < b (m+3)) → b (m+3) ≤ D * (m+4) :=
    fun m hm new =>
      let ht := ((le_max_left T K).trans hm).trans (Nat.le_succ m)
      let hk := ((le_max_right T K).trans hm).trans (Nat.le_succ m)
      let hv := tail _ ht
      let hu := tail _ (ht.trans (Nat.le_succ _))
      let step := h.record _ hk hv hu new
      (base_of_record h (prime_bound tail) hv hu (touch_tail h tail m hm) step new).elim
        fun d hd =>
      (free_multiple b (m+3) hd.1).elim fun k hfree =>
        (step (d*k) ⟨Nat.mul_pos hd.1 hfree.1, hfree.2.2, hd.2.2 _ hfree.1⟩).trans
          ((mul_assoc C d k).ge.trans (Nat.mul_le_mul
            (le_max_of_le_right (Nat.mul_le_mul_left C hd.2.1)) hfree.2.1))
  ⟨D, linear_of_records (W := W) (fun _ hi => le_max_of_le_left (Finset.le_sup (mem_range.mpr hi)))
    fun _ hi =>
      (Nat.exists_eq_add_of_le' ((Nat.le_add_left 3 (max T K)).trans hi)).elim fun m e =>
        e.symm ▸ large m (Nat.le_of_add_le_add_right (e ▸ hi))⟩

/-- A late power of L would force an absent prime divisor of L to be eligible.
This only needs fairness for the fixed finite interval [1,L]. -/
private theorem missing_power {T L : ℕ} (h : Path b C K) (tail : ∀ n ≥ T, ¬ (b n).Prime)
    (hL : 1 < L) (cop : ((range T).sup b).factorial.Coprime L) :
    ∃ M, 0 < M ∧ L ∣ M ∧ ∀ i, b i ≠ M :=
  (h.fair L).elim fun U hu =>
    let W := max (max T K) U
    let e := (range (W+2)).sup b
    let M := L ^ (e+1)
    let late : ∀ n ≥ W, b (n+2) ≠ M := fun n hn eq =>
      let ht := (le_max_left T K).trans ((le_max_left _ _).trans hn)
      (shared_prime (touch_tail h tail n ((le_max_left _ _).trans hn))).elim fun p hp =>
        let hd := hp.1.dvd_of_dvd_pow (show p ∣ L ^ (e+1) from hp.2.1.trans eq.dvd)
        let fresh : ∀ i, b i ≠ p := fun i hpi =>
          let hs : p ≤ (range T).sup b := hpi ▸ prime_bound tail i (hpi.symm ▸ hp.1)
          hp.1.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_factorial hp.1.pos hs) hd)
        let ht' := ht.trans (Nat.le_succ n)
        hu (n+1) (((le_max_right _ _).trans hn).trans (Nat.le_succ n))
          p hp.1.pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hL) hd) fresh
          (both (tail _ (ht'.trans (Nat.le_succ _))) (tail _ ht')
            (share hp.1.pos hp.1.one_lt dvd_rfl hp.2.1)
            (share hp.1.pos hp.1.one_lt dvd_rfl hp.2.2))
    ⟨M, Nat.pow_pos (Nat.zero_lt_of_lt hL), dvd_pow_self L (Nat.succ_ne_zero _), fun i =>
      if hi : i < W+2 then
        ((show b i ≤ e from Finset.le_sup (mem_range.mpr hi)).trans_lt
          ((Nat.lt_succ_self e).trans (Nat.lt_pow_self hL))).ne
      else
        let hw := le_of_not_gt hi
        (Nat.exists_eq_add_of_le' ((Nat.le_add_left 2 W).trans hw)).elim fun n eq =>
          eq.symm ▸ late n (Nat.le_of_add_le_add_right (eq ▸ hw))⟩

private theorem lift_factor {v L M : ℕ} (hm : 0 < M) (hd : L ∣ M) (bad : ¬ v.Coprime L) :
    1 < Nat.gcd M v :=
  (Nat.Prime.not_coprime_iff_dvd.mp bad).elim fun _ hp =>
    share hm hp.1.one_lt (hp.2.2.trans hd) hp.2.1

theorem avoid {T : ℕ} (h : Path b C K) (tail : ∀ n ≥ T, ¬ (b n).Prime) :
    ∃ F, 0 < F ∧ ∀ L, 1 < L → F.Coprime L → ∃ N, ∀ i ≥ N,
      (b i).Coprime L ∨ (b (i + 1)).Coprime L :=
  ⟨((range T).sup b).factorial, Nat.factorial_pos _, fun _ hL cop =>
    (missing_power h tail hL cop).elim fun M hm =>
    (h.fair M).elim fun N hN =>
    ⟨max T N, fun i hi =>
      let ht := (le_max_left T N).trans hi
      or_iff_not_imp_left.mpr fun hv => Classical.byContradiction fun hu =>
        hN i ((le_max_right _ _).trans hi) M hm.1 le_rfl hm.2.2
          (both (tail _ (ht.trans (Nat.le_succ _))) (tail i ht)
            (lift_factor hm.1 hm.2.1 hu) (lift_factor hm.1 hm.2.1 hv))⟩⟩

/-- One representative from each disjoint pair. The choice may depend on L. -/
private theorem representatives {D L N : ℕ} (inj : Function.Injective b)
    (bound : ∀ i, b i ≤ D * (i+1)) (free : ∀ i ≥ N, (b i).Coprime L ∨ (b (i+1)).Coprime L) :
    ∃ c : ℕ → ℕ, Function.Injective c ∧ (∀ i, c i ≤ D * 2 * (i+1)) ∧
      ∀ i ≥ N, (c i).Coprime L :=
  let k := fun i => if (b (2*i)).Coprime L then 2*i else 2*i+1
  let hk : ∀ i, 2*i ≤ k i ∧ k i ≤ 2*i+1 := fun i =>
    (if h : (b (2*i)).Coprime L then
      And.intro (if_pos h).ge ((if_pos h).le.trans (Nat.le_succ _))
    else
      And.intro ((Nat.le_succ _).trans (if_neg h).ge) (if_neg h).le)
  let hmono : StrictMono k := fun i j hij =>
    (hk i).2.trans_lt ((Nat.succ_le_iff.mp
      ((Nat.mul_succ 2 i).ge.trans (Nat.mul_le_mul_left 2 hij))).trans_le (hk j).1)
  ⟨fun i => b (k i), inj.comp hmono.injective, fun i =>
    (bound _).trans ((Nat.mul_le_mul_left D
      ((Nat.succ_le_succ (hk i).2).trans (Nat.mul_succ 2 i).ge)).trans (mul_assoc D 2 _).ge),
    fun i hi =>
      if h : (b (2*i)).Coprime L then
        Eq.mpr (congrArg (fun x => (b x).Coprime L) (if_pos h : k i = 2*i)) h
      else
        Eq.mpr (congrArg (fun x => (b x).Coprime L) (if_neg h : k i = 2*i+1)) <|
          (free _ (hi.trans (Nat.le_mul_of_pos_left i (Nat.succ_pos 1)))).resolve_left h⟩

/-- Each multiple remembers the multiplier in its gcd with L. Using all
multipliers d i, the number of marked integers is exactly the sum of M / d i. -/
private theorem count {c d : ℕ → ℕ} {D L N M r : ℕ}
    (inj : Function.Injective c) (bound : ∀ i, c i ≤ D * (i+1))
    (cop : ∀ i ≥ N, (c i).Coprime L) (dinj : Function.Injective d)
    (dpos : ∀ i, 0 < d i) (dv : ∀ i < r, d i ∣ L)
    (room : ∀ i < r, N + 1 ≤ M / d i) :
    ∑ i ∈ range r, M / d i ≤ D * 2 * M + 1 :=
  let domain := (range r).sigma (fun i => range (M / d i))
  let code := fun z : Σ _ : ℕ, ℕ => c (N+z.2) * d z.1
  let upper : ∀ z ∈ domain, code z ≤ D * 2 * M := fun z hz =>
    let hi := mem_range.mp (mem_sigma.mp hz).1
    let hj := mem_range.mp (mem_sigma.mp hz).2
    let hh : N+z.2+1 ≤ 2 * (M / d z.1) :=
      (Nat.add_assoc N z.2 1).le.trans ((Nat.add_le_add
        (Nat.le_of_succ_le (room _ hi)) hj).trans (two_mul _).ge)
    calc
      _ ≤ D * (N+z.2+1) * d z.1 := Nat.mul_le_mul_right _ (bound _)
      _ ≤ D * (2 * (M / d z.1)) * d z.1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D hh)
      _ = D * 2 * (M / d z.1 * d z.1) :=
        (congrArg (· * d z.1) (mul_assoc D 2 _).symm).trans (mul_assoc _ _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  let recover : ∀ z ∈ domain, Nat.gcd (code z) L = d z.1 := fun _ hz =>
    Nat.gcd_mul_of_coprime_of_dvd (cop _ (Nat.le_add_right _ _))
      (dv _ (mem_range.mp (mem_sigma.mp hz).1))
  let uniq : Set.InjOn code (domain : Set (Σ _ : ℕ, ℕ)) := fun z hz w hw eq =>
    let hi := dinj ((recover z hz).symm.trans
      ((congrArg (fun x => Nat.gcd x L) eq).trans (recover w hw)))
    let hj : z.2 = w.2 := Nat.add_left_cancel (inj (Nat.eq_of_mul_eq_mul_right (dpos w.1)
      ((congrArg (c (N+z.2) * ·) (congrArg d hi.symm)).trans eq)))
    Sigma.ext hi (heq_of_eq hj)
  let hc : domain.card ≤ (range (D*2*M+1)).card := card_le_card_of_injOn code
    (fun z hz => mem_range.mpr (Nat.lt_succ_of_le (upper z hz))) uniq
  let heq : domain.card = ∑ i ∈ range r, M / d i :=
    (card_sigma _ _).trans (sum_congr rfl fun _ _ => card_range _)
  heq.ge.trans (hc.trans (card_range _).le)

/-- Clear denominators using a common multiple M. -/
private theorem harmonic_bound {F r M A : ℕ} (hf : 0 < F) (hm : 0 < M)
    (hd : ∀ i < r, i * F + 1 ∣ M)
    (hc : ∑ i ∈ range r, M / (i*F+1) ≤ A*M) :
    ∑ i ∈ range r, (1 / ((i : ℝ)+1)) ≤ (A : ℝ)*F :=
  let q := fun i => M / (i * F + 1)
  let aux : ∀ i < r, M ≤ q i * F * (i + 1) := fun i hi =>
    let hle : i*F+1 ≤ F*(i+1) :=
      (Nat.add_le_add_left hf _).trans ((Nat.mul_succ F i).trans
        (congrArg (· + F) (mul_comm F i))).ge
    (Nat.div_mul_cancel (hd i hi)).ge.trans
      ((Nat.mul_le_mul_left (q i) hle).trans (mul_assoc _ _ _).ge)
  let single : ∀ i ∈ range r, (M : ℝ) * (1 / ((i : ℝ)+1)) ≤ (q i : ℝ) * F := fun i hi =>
    let h := Nat.cast_le (α := ℝ) |>.mpr (aux i (mem_range.mp hi))
    let e : (↑(q i * F * (i+1)) : ℝ) = ↑(q i) * ↑F * (↑i+1) :=
      (Nat.cast_mul _ _).trans (congrArg₂ (· * ·) (Nat.cast_mul _ _) (Nat.cast_succ _))
    (mul_one_div (M : ℝ) _).le.trans
      ((div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one)).mpr
        (h.trans e.le))
  let sumcast : (∑ i ∈ range r, (q i : ℝ)) ≤ (A : ℝ) * M :=
    (Nat.cast_sum _ _).ge.trans ((Nat.cast_le.mpr hc).trans (Nat.cast_mul _ _).le)
  le_of_mul_le_mul_left
    (calc
      (M : ℝ) * (∑ i ∈ range r, (1 / ((i : ℝ)+1))) =
          ∑ i ∈ range r, (M : ℝ) * (1 / ((i : ℝ)+1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ range r, (q i : ℝ) * ↑F := Finset.sum_le_sum single
      _ = (∑ i ∈ range r, (q i : ℝ)) * ↑F := (Finset.sum_mul _ _ _).symm
      _ ≤ ((A : ℝ) * M) * ↑F := mul_le_mul_of_nonneg_right sumcast (Nat.cast_nonneg F)
      _ = (M : ℝ) * (A * (F : ℝ)) :=
        (congrArg (· * (F : ℝ)) (mul_comm (A : ℝ) (M : ℝ))).trans (mul_assoc _ _ _))
    (Nat.cast_pos.mpr hm)

/-- No positive density of representatives can avoid all fixed moduli coprime to F.
The modulus and the representatives may both change with the length r of the sum. -/
theorem packing {F D : ℕ} (inj : Function.Injective b) (hf : 0 < F)
    (bound : ∀ i, b i ≤ D * (i + 1)) (avoidance : ∀ L, 1 < L → F.Coprime L →
      ∃ N, ∀ i ≥ N, (b i).Coprime L ∨ (b (i + 1)).Coprime L) : False :=
  let d := fun i => i * F + 1
  let A := D * 2 * 2 + 1
  let hsum := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop ((A : ℝ) * F))
  hsum.exists.elim fun r hr =>
    let P := (range r).prod d
    let L := (F+1) * P
    let dp : ∀ i, 0 < d i := fun _ => Nat.succ_pos _
    let lp : 1 < L := (Nat.succ_lt_succ hf).trans_le
      (Nat.le_mul_of_pos_right (F+1) (Finset.prod_pos fun i _ => dp i))
    let cop : F.Coprime L :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right F)).mul_right
        (Nat.Coprime.prod_right fun i _ =>
          (Nat.coprime_mul_right_add_right F 1 i).mpr (Nat.coprime_one_right _))
    let dv : ∀ i < r, d i ∣ L := fun _ hi =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (mem_range.mpr hi)) _
    (avoidance L lp cop).elim fun N hN =>
    (representatives inj bound hN).elim fun _ hc =>
      let M := (N+1) * L
      let hm : 0 < M := Nat.mul_pos (Nat.succ_pos _) (Nat.zero_lt_of_lt lp)
      let room := fun i (hi : i < r) => (Nat.le_div_iff_mul_le (dp i)).mpr
        (Nat.mul_le_mul_left (N+1) (Nat.le_of_dvd (Nat.zero_lt_of_lt lp) (dv i hi)))
      let di : Function.Injective d := fun _ _ e =>
        Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel e)
      let hcount := count hc.1 hc.2.1 hc.2.2 di dp dv room
      hr.not_ge (harmonic_bound (r := r) (A := A) hf hm
        (fun i hi => dvd_mul_of_dvd_right (dv i hi) _)
        (hcount.trans ((Nat.add_le_add_left hm _).trans (Nat.succ_mul _ M).ge)))

/-- Arbitrarily late prime terms, proved without requiring prime transitions to be greedy. -/
theorem late_primes (h : Path b C K) : ∀ N, ∃ i ≥ N, (b (i+1)).Prime :=
  fun N => Classical.byContradiction fun bad =>
    let tail : ∀ n ≥ N+1, ¬ (b n).Prime :=
      fun n => match n with
        | 0 => fun hn => (Nat.not_succ_le_zero _ hn).elim
        | i+1 => fun hi hq => bad ⟨i, Nat.le_of_succ_le_succ hi, hq⟩
    (linear h tail).elim fun _ hD =>
    (avoid h tail).elim fun _ hF =>
    packing h.inj hF.1 hD hF.2

theorem path_range (h : Path b C K) : Set.BijOn b Set.univ (Set.Ici 1) :=
  ⟨fun i _ => h.pos i, h.inj.injOn, fun m hm =>
    (covers_of_primes h (late_primes h) m hm).elim fun i e => ⟨i, Set.mem_univ _, e⟩⟩

/-- Any fixed multiplicative slack, on any tail of an infinite injective sequence.
The natural number C is unrestricted. C = 0 makes the assumptions inconsistent. -/
theorem bounded_slack (pos : ∀ i, 0 < b i) (inj : Function.Injective b)
    (rule : ∀ n ≥ K, Ok (b (n+2)) (b (n+1)) (b n) ∧ Compared b C n) :
    Set.BijOn b Set.univ (Set.Ici 1) :=
  path_range (of_comparison pos inj rule)

/-! ## Recovering the exact list recursion -/

private def Candidates (l : List ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ x ∉ l ∧ Ok x (l.headD 0) ((l.drop 1).headD 0)}

private theorem feasible (l : List ℕ) (hu : 1 < l.headD 0) (hv : 1 < (l.drop 1).headD 0) :
    (Candidates l).Nonempty :=
  let u := l.headD 0
  let v := (l.drop 1).headD 0
  let d := u*v
  let M := (l.sum + 1) * d
  let hd : 0 < d := Nat.mul_pos (Nat.zero_lt_of_lt hu) (Nat.zero_lt_of_lt hv)
  let hb : l.sum < M := Nat.le_mul_of_pos_right (l.sum + 1) hd
  let du : u ∣ M := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  let dv : v ∣ M := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  if h : u.Prime ∨ v.Prime then
    ⟨M+1, Nat.succ_pos _, fun hx => (hb.trans (Nat.lt_succ_self _)).not_ge (List.le_sum_of_mem hx),
      fun _ => (Nat.add_coprime_iff_right du).mpr (Nat.coprime_one_left _),
      fun _ => (Nat.add_coprime_iff_right dv).mpr (Nat.coprime_one_left _),
      fun nu nv => (h.elim nu nv).elim⟩
  else
    let hm := Nat.zero_lt_of_lt hb
    ⟨M, hm, fun hx => hb.not_ge (List.le_sum_of_mem hx),
      both (fun h' => h (.inl h')) (fun h' => h (.inr h'))
        (share hm hu du dvd_rfl) (share hm hv dv dvd_rfl)⟩

private theorem one_mem : ∀ k, 1 ∈ terms k
  | 0 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | k+1 => List.mem_cons_of_mem _ (one_mem k)

private theorem heads : ∀ k, 1 < (terms k).headD 0 ∧ 1 < ((terms k).drop 1).headD 0
  | 0 => ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self 1), Nat.lt_succ_self 1⟩
  | k+1 =>
    let hh := heads k
    let hx : next (terms k) ∈ Candidates (terms k) := Nat.sInf_mem (feasible _ hh.1 hh.2)
    ⟨lt_of_le_of_ne hx.1 (fun he => hx.2.1 (Eq.mp (congrArg (fun x => x ∈ terms k) he) (one_mem k))), hh.1⟩

private theorem chosen (k : ℕ) : IsLeast (Candidates (terms k)) (next (terms k)) :=
  ⟨Nat.sInf_mem (feasible _ (heads k).1 (heads k).2), fun _ h => Nat.sInf_le h⟩

noncomputable def seq (i : ℕ) := a (i+1)

private theorem step (k : ℕ) : seq (k+3) = next (terms k) := rfl

private theorem last_entry : ∀ k, (terms k).headD 0 = seq (k+2)
  | 0 => rfl
  | k+1 => (step k).symm

private theorem penultimate : ∀ k, ((terms k).drop 1).headD 0 = seq (k+1)
  | 0 => rfl
  | k+1 => last_entry k

private theorem history (k x : ℕ) : x ∈ terms k ↔ ∃ i < k+3, seq i = x := by
  induction k
  case zero => simp only [terms, List.mem_cons, List.not_mem_nil, Nat.exists_lt_succ_right, Nat.not_lt_zero, false_and, exists_false, or_false, false_or]
               exact ⟨fun h => h.elim (fun e => .inr e.symm) (fun q => .inl (q.symm.imp Eq.symm Eq.symm)),
                 fun h => h.elim (fun q => .inr (q.symm.imp Eq.symm Eq.symm)) (fun e => .inl e.symm)⟩
  case succ k ih =>
    rw [terms, List.mem_cons, show k+1+3 = k+3+1 from rfl, Nat.exists_lt_succ_right,
      ih, step k, eq_comm, or_comm]

private theorem seq_pos : ∀ i, 0 < seq i
  | 0 => Nat.succ_pos _
  | 1 => Nat.succ_pos _
  | 2 => Nat.succ_pos _
  | k+3 => (chosen k).1.1

private theorem different (i j : ℕ) (lt : i < j) : seq i ≠ seq j := by
  match j with
  | k+3 => exact fun e => (chosen k).1.2.1 ((history k _).mpr ⟨i, lt, e⟩)
  | 0 | 1 | 2 => interval_cases i <;> decide

private theorem seq_inj : Function.Injective seq :=
  fun i j e => (lt_trichotomy i j).elim (fun h => (different _ _ h e).elim)
    (fun h => h.elim id (fun h' => (different _ _ h' e.symm).elim))

private theorem shifted_ok (k x : ℕ) :
    Ok x ((terms k).headD 0) (((terms k).drop 1).headD 0) ↔ Ok x (seq (k+2)) (seq (k+1)) :=
  (congrArg₂ (Ok x) (last_entry k) (penultimate k)).to_iff

private theorem seq_rule : ∀ n ≥ 1, Ok (seq (n+2)) (seq (n+1)) (seq n) ∧ Compared seq 1 n
  | 0, h => (Nat.not_succ_le_zero _ h).elim
  | k+1, _ =>
    ⟨(shifted_ok k _).mp (chosen k).1.2.2, fun x hx =>
      ((chosen k).2 (show x ∈ Candidates (terms k) from
        ⟨hx.1, fun hmem => (history k x |>.mp hmem).elim fun j hj => hx.2.1 j hj.1 hj.2,
          (shifted_ok k x).mpr hx.2.2⟩)).trans (one_mul x).ge⟩

theorem seq_path : Path seq 1 1 := of_comparison seq_pos seq_inj seq_rule

/-- The exact statement of the infinite-prime step R1.H2, in the imported parent reduction. -/
theorem infinitely_many_primes : {n : ℕ | 1 ≤ n ∧ (a n).Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N =>
    (late_primes seq_path N).elim fun i hi =>
      ⟨i+2, ⟨Nat.succ_pos _, hi.2⟩, hi.1.trans_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))⟩

end Robust377157

theorem OMA.solution : OMA.R_oeis_a377157_R1.H2 :=
  Robust377157.infinitely_many_primes
