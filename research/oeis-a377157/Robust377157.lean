import Mathlib

/-!
# OEIS A377157: a prime/composite coprimality permutation

Source: https://oeis.org/A377157
Credit: Sudharsan Rajendiran

A377157 (offset 1): `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is the smallest unused positive
number that is coprime to `a(n-1)` if `a(n-1)` is prime and coprime to `a(n-2)` if `a(n-2)` is
prime, while if both `a(n-1)` and `a(n-2)` are composite, `a(n)` shares a factor with `a(n-1)` and
with `a(n-2)`. Data: 1, 2, 3, 5, 4, 6, 8, 10, 12, 14, 16, 18, 20, 15, 24, 9, ...
The entry (Scott R. Shannon, 2024) conjectures that the sequence is a permutation of the positive
integers.

Formalization conventions: `terms k` is the list `[a(k+3), ..., a(2), a(1)]` (newest first), built
from `[3, 2, 1]` by prepending `next l`, the least positive `x` not in `l` satisfying `Ok x u v`,
where `u = a(n-1)` and `v = a(n-2)`. In `Ok`, a non-prime value counts as composite: the value `1`
occurs only as `a(1)`, which is never `a(n-1)` or `a(n-2)` for `n > 3`, so this is faithful. When
exactly one of `u`, `v` is prime, the only condition is coprimality to that prime (this
reproduces the data). The candidate set is always nonempty, so `sInf` is the least element.
`a 0 = 0` is a junk value; the conjecture says that `a` is a bijection of `{1, 2, 3, ...}`.
-/

namespace OMA.S_oeis_a377157

/-- The admissibility condition for a new term `x` after `u = a(n-1)` and `v = a(n-2)`. -/
def Ok (x u v : ℕ) : Prop :=
  (u.Prime → Nat.Coprime x u) ∧ (v.Prime → Nat.Coprime x v) ∧
    (¬ u.Prime → ¬ v.Prime → 1 < Nat.gcd x u ∧ 1 < Nat.gcd x v)

/-- The next term: the least unused positive `x` admissible after the two newest terms. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ Ok x (l.headD 0) ((l.drop 1).headD 0)}

/-- `terms k = [a(k+3), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A377157(n) for `n ≥ 1` (with junk value `a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ := if n ≤ 3 then n else (terms (n - 3)).headD 0

end OMA.S_oeis_a377157

/-!
# Robustness of the A377157 permutation

Scott R. Shannon's sequence and Sudharsan Rajendiran's formal definitions.
The exact-greedy case is also addressed in open-math-agents PR #198341
(bufoproover). See also the prime-term reduction by perturbedmuffin,
and the disjoint dilates in reductions/oeis-a352968.R2.lean. Here we allow
multiplicative error, use cofactors at records, and count by a harmonic sum.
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

/-- The exact statement of the infinite-prime step R1.H2, without importing R1. -/
theorem infinitely_many_primes : {n : ℕ | 1 ≤ n ∧ (a n).Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N =>
    (late_primes seq_path N).elim fun i hi =>
      ⟨i+2, ⟨Nat.succ_pos _, hi.2⟩, hi.1.trans_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))⟩

theorem original : Set.BijOn a (Set.Ici 1) (Set.Ici 1) :=
  let h := bounded_slack seq_pos seq_inj seq_rule
  let shift : ∀ i : ℕ, 1 ≤ i → ∃ j, i = j+1 := fun _ hi => Nat.exists_eq_add_of_le' hi
  ⟨fun i hi => (shift i hi).elim fun j e =>
      Eq.mpr (congrArg (fun n => a n ∈ Set.Ici 1) e) (h.1 (Set.mem_univ j)),
    fun i hi j hj e =>
      (shift i hi).elim fun u hu =>
      (shift j hj).elim fun v hv =>
        hu.trans ((congrArg Nat.succ
          (h.2.1 (Set.mem_univ u) (Set.mem_univ v)
            ((congrArg a hu.symm).trans (e.trans (congrArg a hv))))).trans hv.symm),
    fun _ hm => (h.2.2 hm).elim fun i hi => ⟨i+1, Nat.succ_pos i, hi.2⟩⟩

end Robust377157

/-! ## Arbitrarily small real slack

Choose a pair of new primes whose ratio is close to one. The first use of
either prime gives a second legal choice by exchanging the two factors.
This ensures that a binary input stream is read in full, however small
the allowed relative error is.
-/

namespace Robust377157
open OMA.S_oeis_a377157

namespace Binary

/-- A positive injective sequence with the original seeds and a real bound
on the ratio to the least fresh eligible value. Indices start at zero. -/
structure Valid (r : ℝ) (f : ℕ → ℕ) : Prop where
  seeds : f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 3
  pos : ∀ i, 0 < f i
  inj : Function.Injective f
  rule : ∀ n ≥ 1, Ok (f (n+2)) (f (n+1)) (f n) ∧
    ∀ x, Available f n x → (f (n+2) : ℝ) ≤ r * x

variable {r : ℝ}

theorem all_permutations {f : ℕ → ℕ} (h : Valid r f) :
    Set.BijOn f Set.univ (Set.Ici 1) :=
  (exists_nat_gt r).elim fun C hc =>
    bounded_slack (K := 1) (C := C) h.pos h.inj fun n hn =>
      ⟨(h.rule n hn).1, fun x hx => (Nat.cast_le (α := ℝ)).mp
        (((h.rule n hn).2 x hx).trans ((mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg x)).trans
          (Nat.cast_mul C x).ge))⟩

private noncomputable def primeEnum : ℕ ≃ Nat.Primes where
  toFun n := ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n⟩
  invFun p := Nat.count Nat.Prime p.val
  left_inv n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  right_inv p := Subtype.ext (Nat.nth_count p.property)

/-- A uniform lower bound greater than one for ratios of consecutive primes
on a tail would make their reciprocals summable by the ratio test. -/
theorem close_primes (hr : 1 < r) (B : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧ (q : ℝ) ≤ r * p :=
  Classical.byContradiction fun bad =>
    let p := Nat.nth Nat.Prime
    let rp := zero_lt_one.trans hr
    let pos : ∀ i, 0 < (p i : ℝ) := fun i => Nat.cast_pos.mpr (Nat.prime_nth_prime i).pos
    let growth : ∀ i ≥ B, r * (p i : ℝ) ≤ (p (i+1) : ℝ) := fun i hi =>
      le_of_not_gt fun h =>
        bad ⟨p i, p (i+1), Nat.prime_nth_prime i, Nat.prime_nth_prime _,
          hi.trans_lt ((Nat.lt_succ_of_lt (Nat.lt_succ_self i)).trans_le
            (Nat.add_two_le_nth_prime i)),
          Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _), h.le⟩
    let norm : ∀ i, ‖(1 : ℝ) / p i‖ = 1 / (p i : ℝ) :=
      fun i => Real.norm_of_nonneg (one_div_pos.mpr (pos i)).le
    let series : Summable (fun i => (1 : ℝ) / p i) :=
      summable_of_ratio_norm_eventually_le (r := 1/r)
        ((div_lt_iff₀ rp).mpr (hr.trans_eq (one_mul r).symm))
        (Filter.eventually_atTop.mpr ⟨B, fun i hi =>
          (norm _).le.trans ((one_div_le_one_div_of_le (mul_pos rp (pos i)) (growth i hi)).trans
            (((one_div_mul_one_div r _).symm.trans
              (congrArg (1/r * ·) (norm i).symm)).le))⟩)
    Nat.Primes.not_summable_one_div (primeEnum.summable_iff.mp series)

private def Extras (r : ℝ) (l : List ℕ) : Set ℕ :=
  {y | y ∈ Candidates l ∧ y ≠ next l ∧ (y : ℝ) ≤ r * next l}

private def NewPrime (p : ℕ) (l : List ℕ) : Prop :=
  ∀ x ∈ l, ¬p ∣ x

private theorem replace_factor {l : List ℕ} {p q : ℕ}
    (last : l.headD 0 ∈ l) (older : (l.drop 1).headD 0 ∈ l)
    (hx : next l ∈ Candidates l)
    (hp : p.Prime) (hq : q.Prime) (np : NewPrime p l) (nq : NewPrime q l)
    (diff : p ≠ q) (close : (q : ℝ) ≤ r * p) (dv : p ∣ next l) :
    (Extras r l).Nonempty :=
  dv.elim fun k eq =>
    let hk : 0 < k := Nat.pos_of_ne_zero fun e =>
      hx.1.ne' (eq.trans ((congrArg (p * ·) e).trans (mul_zero _)))
    let same : ∀ u ∈ l, Nat.gcd (q*k) u = Nat.gcd (next l) u := fun u hu =>
      ((hq.coprime_iff_not_dvd.mpr (nq _ hu)).gcd_mul_left_cancel k).trans
        (((hp.coprime_iff_not_dvd.mpr (np _ hu)).gcd_mul_left_cancel k).symm.trans
          (congrArg (fun x => Nat.gcd x u) eq.symm))
    let a₁ := same _ last
    let a₂ := same _ older
    let ok := hx.2.2
    let ratio : (↑(q*k) : ℝ) ≤ r * ↑(next l) :=
      (Nat.cast_mul q k).le.trans ((mul_le_mul_of_nonneg_right close (Nat.cast_nonneg k)).trans
        ((mul_assoc r (p : ℝ) (k : ℝ)).trans
          (congrArg (r * ·) ((Nat.cast_mul p k).symm.trans (congrArg Nat.cast eq.symm)))).le)
    ⟨q*k, ⟨Nat.mul_pos hq.pos hk, fun used => nq _ used (dvd_mul_right q k),
      fun prime => a₁.trans (ok.1 prime).gcd_eq_one,
      fun prime => a₂.trans (ok.2.1 prime).gcd_eq_one,
      fun nu nv => ⟨(ok.2.2 nu nv).1.trans_eq a₁.symm, (ok.2.2 nu nv).2.trans_eq a₂.symm⟩⟩,
      fun he => diff (Nat.eq_of_mul_eq_mul_right hk (eq.symm.trans he.symm)), ratio⟩

abbrev Tape := ℕ → Bool
abbrev State := ℕ × List ℕ

open Classical in
noncomputable def tick (r : ℝ) (z : State) : ℕ :=
  if (Extras r z.2).Nonempty then z.1 + 1 else z.1

open Classical in
noncomputable def pick (r : ℝ) (s : Tape) (z : State) : ℕ :=
  if (Extras r z.2).Nonempty then
    if s z.1 then sInf (Extras r z.2) else next z.2
  else next z.2

noncomputable def run (r : ℝ) (s : Tape) : ℕ → State
  | 0 => (0, [3, 2, 1])
  | k+1 => let z := run r s k; (tick r z, pick r s z :: z.2)

noncomputable def stream (r : ℝ) (s : Tape) : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => pick r s (run r s k)

private def Ready (l : List ℕ) : Prop :=
  1 < l.headD 0 ∧ 1 < (l.drop 1).headD 0 ∧ 1 ∈ l

private theorem least_mem {l : List ℕ} (h : Ready l) : next l ∈ Candidates l :=
  Nat.sInf_mem (feasible _ h.1 h.2.1)

open Classical in
private theorem picked (hr : 1 < r) (s : Tape) (z : State) (h : Ready z.2) :
    pick r s z ∈ Candidates z.2 ∧ (pick r s z : ℝ) ≤ r * next z.2 :=
  let hx := least_mem h
  let good : next z.2 ∈ Candidates z.2 ∧ (next z.2 : ℝ) ≤ r * next z.2 :=
    ⟨hx, le_mul_of_one_le_left (Nat.cast_nonneg _) hr.le⟩
  let move := fun {y : ℕ} (e : pick r s z = y)
      (g : y ∈ Candidates z.2 ∧ (y : ℝ) ≤ r * next z.2) =>
    Eq.mpr (congrArg (fun x => x ∈ Candidates z.2 ∧ (x : ℝ) ≤ r * next z.2) e) g
  if free : (Extras r z.2).Nonempty then
    if bit : s z.1 = true then
      let hy := Nat.sInf_mem free
      move ((if_pos free).trans (if_pos bit)) ⟨hy.1, hy.2.2⟩
    else
      move ((if_pos free).trans (if_neg bit)) good
  else
    move (if_neg free) good

private theorem ready (hr : 1 < r) (s : Tape) : ∀ k, Ready (run r s k).2
  | 0 => ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self _), Nat.lt_succ_self _,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | k+1 =>
    let h := ready hr s k
    let hx := (picked hr s _ h).1
    let hlo : 1 < pick r s (run r s k) := lt_of_le_of_ne hx.1 (fun he => hx.2.1 (he ▸ h.2.2))
    ⟨hlo, h.1, List.mem_cons_of_mem _ h.2.2⟩

private theorem past (r : ℝ) (s : Tape) (k x : ℕ) :
    x ∈ (run r s k).2 ↔ ∃ i < k+3, stream r s i = x := by
  induction k
  case zero =>
    simp only [run, List.mem_cons, List.not_mem_nil, Nat.exists_lt_succ_right,
      Nat.not_lt_zero, false_and, exists_false, or_false, false_or, stream]
    grind
  case succ k ih =>
    rw [run, List.mem_cons, show k+1+3 = k+3+1 from rfl, Nat.exists_lt_succ_right,
      ih, stream, eq_comm, or_comm]

private theorem positive (hr : 1 < r) (s : Tape) : ∀ i, 0 < stream r s i
  | 0 => Nat.succ_pos _
  | 1 => Nat.succ_pos _
  | 2 => Nat.succ_pos _
  | k+3 => (picked hr s _ (ready hr s k)).1.1

private theorem fresh (hr : 1 < r) (s : Tape) (i j : ℕ) (lt : i < j) :
    stream r s i ≠ stream r s j := by
  match j with
  | k+3 => exact fun e => (picked hr s _ (ready hr s k)).1.2.1 ((past r s k _).mpr ⟨i, lt, e⟩)
  | 0 | 1 | 2 => interval_cases i <;> simp [stream]

private theorem newest (s : Tape) : ∀ k, (run r s k).2.headD 0 = stream r s (k+2)
  | 0 => rfl
  | _+1 => rfl

private theorem older (s : Tape) : ∀ k, ((run r s k).2.drop 1).headD 0 = stream r s (k+1)
  | 0 => rfl
  | k+1 => newest s k

private theorem eligible (s : Tape) (k x : ℕ) :
    Ok x ((run r s k).2.headD 0) (((run r s k).2.drop 1).headD 0) ↔
      Ok x (stream r s (k+2)) (stream r s (k+1)) :=
  (congrArg₂ (Ok x) (newest s k) (older s k)).to_iff

theorem valid (hr : 1 < r) (s : Tape) : Valid r (stream r s) where
  seeds := ⟨rfl, rfl, rfl⟩
  pos := positive hr s
  inj := fun i j e => (lt_trichotomy i j).elim (fun h => (fresh hr s _ _ h e).elim)
    (fun h => h.elim id (fun h' => (fresh hr s _ _ h' e.symm).elim))
  rule
    | 0, h => (Nat.not_succ_le_zero _ h).elim
    | k+1, _ =>
      let h := picked hr s _ (ready hr s k)
      ⟨(eligible s k _).mp h.1.2.2, fun x hx =>
        h.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
          (Nat.sInf_le (show x ∈ Candidates (run r s k).2 from
            ⟨hx.1, fun mem => ((past r s k x).mp mem).elim fun j hj => hx.2.1 j hj.1 hj.2,
              (eligible s k x).mpr hx.2.2⟩))) (zero_le_one.trans hr.le))⟩

theorem bijective (hr : 1 < r) (s : Tape) : Set.BijOn (stream r s) Set.univ (Set.Ici 1) :=
  all_permutations (valid hr s)

private theorem unused {p : ℕ} (hr : 1 < r) (s : Tape) (k : ℕ)
    (large : (run r s k).2.sum < p) : NewPrime p (run r s k).2 :=
  fun x mem dv =>
    let pos := ((past r s k x).mp mem).elim fun i hi =>
      (positive hr s i).trans_eq hi.2
    large.not_ge ((Nat.le_of_dvd pos dv).trans (List.le_sum_of_mem mem))

open Classical in
private theorem persist {p q : ℕ} (hr : 1 < r) (s : Tape) (k : ℕ)
    (hp : p.Prime) (hq : q.Prime) (diff : p ≠ q) (close : (q : ℝ) ≤ r * p)
    (np : NewPrime p (run r s k).2) (nq : NewPrime q (run r s k).2)
    (no : ¬ (Extras r (run r s k).2).Nonempty) : NewPrime p (run r s (k+1)).2 :=
  let last := (past r s k _).mpr ⟨k+2, Nat.lt_succ_self _, (newest s k).symm⟩
  let pen := (past r s k _).mpr ⟨k+1, Nat.lt_succ_of_lt (Nat.lt_succ_self _), (older s k).symm⟩
  let e : pick r s (run r s k) = next (run r s k).2 := if_neg no
  fun _ mem dv => (List.mem_cons.mp mem).elim
    (fun eq => no (replace_factor last pen (least_mem (ready hr s k))
      hp hq np nq diff close (dv.trans (eq.trans e).dvd)))
    (fun old => np _ old dv)

open Classical in
/-- At any point the remaining input cannot be blocked. Otherwise take two
large new primes. As long as there is no choice, neither can ever enter. -/
private theorem reach (hr : 1 < r) (s : Tape) {m k : ℕ} (start : (run r s k).1 = m) :
    ∃ i, (run r s i).1 = m ∧ (Extras r (run r s i).2).Nonempty :=
  Classical.byContradiction fun blocked =>
    (close_primes hr (run r s k).2.sum).elim fun p ep => ep.elim fun q pair =>
    let hp := pair.1
    let hq := pair.2.1
    let hbig := pair.2.2.1
    let lt := pair.2.2.2.1
    let ratio := pair.2.2.2.2
    let rev : (p : ℝ) ≤ r * q :=
      (Nat.cast_le.mpr lt.le).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hr.le)
    let P := fun i => (run r s (k+i)).1 = m ∧ NewPrime p (run r s (k+i)).2 ∧
      NewPrime q (run r s (k+i)).2
    let keep : ∀ i, P i := Nat.rec (motive := P)
      ⟨start, unused hr s k hbig, unused hr s k (hbig.trans lt)⟩
      (fun i ih =>
        let no : ¬ (Extras r (run r s (k+i)).2).Nonempty :=
          fun room => blocked ⟨k+i, ih.1, room⟩
        ⟨(show tick r (run r s (k+i)) = (run r s (k+i)).1 from if_neg no).trans ih.1,
          persist hr s _ hp hq lt.ne ratio ih.2.1 ih.2.2 no,
          persist hr s _ hq hp lt.ne' rev ih.2.2 ih.2.1 no⟩)
    ((bijective hr s).2.2 (show p ∈ Set.Ici 1 from hp.pos)).elim fun j hj =>
      (keep j).2.1 p ((past r s (k+j) p).mpr
        ⟨j, (Nat.le_add_left j k).trans_lt (Nat.lt_add_of_pos_right (Nat.succ_pos 2)), hj.2⟩) dvd_rfl

open Classical in
private theorem reads (hr : 1 < r) (s : Tape) :
    ∀ m, ∃ i, (run r s i).1 = m ∧ (Extras r (run r s i).2).Nonempty
  | 0 => reach hr s (k := 0) rfl
  | m+1 =>
    (reads hr s m).elim fun i hi =>
      reach hr s (k := i+1) ((show tick r (run r s i) = (run r s i).1+1 from if_pos hi.2).trans
        (congrArg Nat.succ hi.1))

private theorem same_states {s t : Tape} (eq : stream r s = stream r t) :
    ∀ i, run r s i = run r t i
  | 0 => rfl
  | k+1 =>
    let ih := same_states eq k
    congrArg₂ Prod.mk (congrArg (tick r) ih)
      (congrArg₂ List.cons (congrFun eq (k+3)) (congrArg Prod.snd ih))

open Classical in
private theorem decode (s : Tape) (z : State) (room : (Extras r z.2).Nonempty) :
    s z.1 = true ↔ pick r s z ≠ next z.2 :=
  ⟨fun e => fun same => (Nat.sInf_mem room).2.1
    ((show pick r s z = sInf (Extras r z.2) from (if_pos room).trans (if_pos e)).symm.trans same),
    fun e => Classical.byContradiction fun no => e ((if_pos room).trans (if_neg no))⟩

theorem injective (hr : 1 < r) : Function.Injective (stream r) :=
  fun s t eq => funext fun m =>
    (reads hr s m).elim fun i hi =>
      let state := same_states eq i
      let values : pick r s (run r s i) = pick r t (run r s i) :=
        (show pick r s (run r s i) = pick r t (run r t i) from congrFun eq (i+3)).trans
          (congrArg (pick r t) state.symm)
      let agree : s (run r s i).1 = t (run r s i).1 :=
        Bool.eq_iff_iff.mpr ((decode s _ hi.2).trans
          ((iff_of_eq (congrArg (· ≠ next (run r s i).2) values)).trans (decode t _ hi.2).symm))
      (congrArg s hi.1.symm).trans (agree.trans (congrArg t hi.1))

/-- A different permutation from every infinite binary input. -/
theorem continuum (hr : 1 < r) :
    ∃ f : (ℕ → Bool) → ℕ → ℕ, Function.Injective f ∧ ∀ s,
      Valid r (f s) ∧ Set.BijOn (f s) Set.univ (Set.Ici 1) :=
  ⟨stream r, injective hr, fun s => ⟨valid hr s, bijective hr s⟩⟩

private theorem compare_at {f g : ℕ → ℕ} (hf : Valid 1 f) (hg : Valid 1 g)
    {n : ℕ} (hn : 1 ≤ n) (prev : ∀ j < n+2, f j = g j) : f (n+2) ≤ g (n+2) :=
  let ok := Eq.mpr (congrArg₂ (Ok (g (n+2))) (prev _ (Nat.lt_succ_self _))
    (prev _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))) (hg.rule n hn).1
  Nat.cast_le (α := ℝ) |>.mp (((hf.rule n hn).2 _ ⟨hg.pos _, fun j hj e =>
    hj.ne (hg.inj ((prev j hj).symm.trans e)), ok⟩).trans (one_mul _).le)
private theorem same {f g : ℕ → ℕ} (hf : Valid 1 f) (hg : Valid 1 g) :
    ∀ i, (∀ j < i, f j = g j) → f i = g i
  | 0, _ => hf.seeds.1.trans hg.seeds.1.symm
  | 1, _ => hf.seeds.2.1.trans hg.seeds.2.1.symm
  | 2, _ => hf.seeds.2.2.trans hg.seeds.2.2.symm
  | k+3, ih => le_antisymm (compare_at hf hg (Nat.succ_pos k) ih)
      (compare_at hg hf (Nat.succ_pos k) fun j hj => (ih j hj).symm)

theorem exact_unique : ∃! f, Valid 1 f :=
  let h : Valid 1 seq := ⟨⟨rfl, rfl, rfl⟩, seq_pos, seq_inj, fun n hn =>
    ⟨(seq_rule n hn).1, fun x hx => (Nat.cast_le.mpr
      (((seq_rule n hn).2 x hx).trans (one_mul x).le)).trans (one_mul _).ge⟩⟩
  ⟨seq, h, fun _ hf => funext fun i => Nat.strong_induction_on i (same hf h)⟩

private def graph (f : ℕ → ℕ) : Tape :=
  fun k => decide (f (Nat.unpair k).1 = (Nat.unpair k).2)

private theorem graph_pair (f : ℕ → ℕ) (i x : ℕ) :
    graph f (Nat.pair i x) = true ↔ f i = x := by
  simp [graph]

private theorem graph_inj : Function.Injective graph := fun f g eq => funext fun i =>
  ((graph_pair f i (g i)).mp ((congrFun eq _).trans ((graph_pair g i (g i)).mpr rfl)))

/-- Exact cardinality for every real ratio strictly greater than one. -/
theorem cardinality (hr : 1 < r) :
    Nonempty ((ℕ → Bool) ≃ {f : ℕ → ℕ // Valid r f}) :=
  Function.Embedding.antisymm
    ⟨fun s => ⟨stream r s, valid hr s⟩, fun _ _ e => injective hr (congrArg Subtype.val e)⟩
    ⟨fun b => graph b.val, fun _ _ e => Subtype.ext (graph_inj e)⟩

/-- The first required comparison already rules out factors below one. -/
theorem lower_bound {f : ℕ → ℕ} (h : Valid r f) : 1 ≤ r :=
  let step := h.rule 1 (Nat.le_refl _)
  let le := step.2 (f 3) ⟨h.pos _, fun _ hi e => hi.ne (h.inj e), step.1⟩
  le_of_mul_le_mul_right ((one_mul (f 3 : ℝ)).le.trans le) (Nat.cast_pos.mpr (h.pos _))

end Binary
end Robust377157
