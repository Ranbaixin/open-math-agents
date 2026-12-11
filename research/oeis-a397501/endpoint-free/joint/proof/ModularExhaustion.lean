import PrimeInteraction

/-! A kernel-checked residual search for two disjoint folded blocks. -/

open Finset Nat

namespace A397501Interior

structure ModularEntry where
  index : ℕ
  coefficient : ℕ
  divisor : ℕ

private def placements : List (ℕ × ℕ) :=
  [(0,0), (1,0), (0,1), (1,1), (2,0), (0,2)]

private theorem in_placements {a b : ℕ} (h : a+b ≤ 2) : (a,b) ∈ placements := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> simp_all [placements]

private def residual (M target used : ℕ) : ℕ := (target+M-used%M)%M

private theorem used_add_residual {M : ℕ} (hM : 0<M) (target used : ℕ) :
    used + residual M target used ≡ target [MOD M] := by
  have hlt := Nat.mod_lt used hM
  have hsum : used%M + (target+M-used%M) = target + M := by omega
  calc
    used + residual M target used ≡ used%M + (target+M-used%M) [MOD M] :=
      (Nat.mod_modEq used M).symm.add (Nat.mod_modEq _ M)
    _ = target+M := hsum
    _ ≡ target [MOD M] := by simp [Nat.ModEq]

def tally (es : List ModularEntry) (f : ℕ → ℕ) : ℕ :=
  (es.map (fun e => e.coefficient * f e.index)).sum

private theorem dvd_tally {d : ℕ} {es : List ModularEntry}
    (h : ∀ e ∈ es, d ∣ e.coefficient) (f : ℕ → ℕ) : d ∣ tally es f := by
  induction es with
  | nil => exact dvd_zero _
  | cons e es ih =>
    exact Nat.dvd_add (dvd_mul_of_dvd_left (h e List.mem_cons_self) _)
      (ih (fun z hz => h z (List.mem_cons_of_mem e hz)))

def validDivisors (M : ℕ) : List ModularEntry → Prop
  | [] => True
  | e :: es => e.divisor ∣ M ∧ (∀ z ∈ es, e.divisor ∣ z.coefficient) ∧ validDivisors M es

instance (M : ℕ) (es : List ModularEntry) : Decidable (validDivisors M es) := by
  induction es with
  | nil => simp [validDivisors]; infer_instance
  | cons e es ih =>
    let _ := ih
    unfold validDivisors
    infer_instance

def modularSearch (M : ℕ) : List ModularEntry → ℕ → ℕ → Bool
  | [], x, y => decide (x%M = 0 ∧ y%M = 0)
  | e::es, x, y => placements.any fun (a,b) =>
    let u := residual M x (e.coefficient*a)
    let v := residual M y (e.coefficient*b)
    decide (u%e.divisor = 0 ∧ v%e.divisor = 0) && modularSearch M es u v

theorem modular_search_of_tallies {M : ℕ} (hM : 0 < M) {es : List ModularEntry}
    (hvalid : validDivisors M es) {f g : ℕ → ℕ} (hcap : ∀ i, f i + g i ≤ 2)
    {x y : ℕ} (hx : tally es f ≡ x [MOD M]) (hy : tally es g ≡ y [MOD M]) :
    modularSearch M es x y = true := by
  induction es generalizing x y with
  | nil =>
    simpa only [modularSearch, decide_eq_true_eq, tally, List.map_nil, List.sum_nil,
      ← Nat.modEq_zero_iff_dvd, Nat.ModEq, zero_mod] using And.intro hx.symm hy.symm
  | cons e es ih =>
    obtain ⟨hd,hrest,hv⟩ := hvalid
    let u := residual M x (e.coefficient*f e.index)
    let v := residual M y (e.coefficient*g e.index)
    have hx' : tally es f ≡ u [MOD M] :=
      Nat.ModEq.add_left_cancel' _ (hx.trans (used_add_residual hM x _).symm)
    have hy' : tally es g ≡ v [MOD M] :=
      Nat.ModEq.add_left_cancel' _ (hy.trans (used_add_residual hM y _).symm)
    have hu : u % e.divisor = 0 :=
      Nat.mod_eq_zero_of_dvd ((hx'.dvd_iff hd).mp (dvd_tally hrest f))
    have hv' : v % e.divisor = 0 :=
      Nat.mod_eq_zero_of_dvd ((hy'.dvd_iff hd).mp (dvd_tally hrest g))
    unfold modularSearch
    apply List.any_eq_true.mpr
    refine ⟨(f e.index, g e.index), in_placements (hcap _), ?_⟩
    change (decide (u % e.divisor = 0 ∧ v % e.divisor = 0) &&
      modularSearch M es u v) = true
    rw [ih hv hx' hy', Bool.and_true, decide_eq_true_eq]
    exact ⟨hu, hv'⟩

def nonzeroInteriorSupport (m M : ℕ) : Finset ℕ :=
  (range (m+1)).filter (fun i => i ≠ 0 ∧ fast_choose (2*m+1) i % M ≠ 0)

private theorem tally_eq_sum_on_support {m M : ℕ} {es : List ModularEntry}
    (hnd : (es.map ModularEntry.index).Nodup)
    (hs : (es.map ModularEntry.index).toFinset = nonzeroInteriorSupport m M)
    (hcoef : ∀ e∈es, e.coefficient = fast_choose (2*m+1) e.index % M) (f : ℕ → ℕ) :
    tally es f = ∑ i ∈ nonzeroInteriorSupport m M, (fast_choose (2*m+1) i % M) * f i := by
  rw [← hs, List.sum_toFinset _ hnd]
  unfold tally
  rw [List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun e he => by simp [hcoef e he])

private theorem weight_modEq_tally {m M : ℕ} {es : List ModularEntry} {A : Finset ℕ}
    (hnd : (es.map ModularEntry.index).Nodup)
    (hs : (es.map ModularEntry.index).toFinset = nonzeroInteriorSupport m M)
    (hcoef : ∀ e∈es, e.coefficient = fast_choose (2*m+1) e.index % M)
    (hA : A ⊆ Ioo 0 (2*m+1)) :
    weight (2*m+1) A ≡ tally es (foldedCount (2*m+1) A) [MOD M] := by
  let n := 2*m+1
  let f := foldedCount n A
  let w := fun i => fast_choose n i % M
  have hs' : nonzeroInteriorSupport m M ⊆ range (m+1) := filter_subset _ _
  have hsum : (∑ i ∈ nonzeroInteriorSupport m M, w i * f i) = ∑ i ∈ range (m+1), w i * f i := by
    apply sum_subset hs'
    intro i hi hi'
    by_cases h0 : i = 0
    · subst i
      have hz : f 0 = 0 := folded_count_zero hA
      rw [hz, mul_zero]
    · have hw : w i = 0 := by
        by_contra h
        exact hi' (mem_filter.mpr ⟨hi, h0, h⟩)
      rw [hw, zero_mul]
  rw [tally_eq_sum_on_support hnd hs hcoef, hsum]
  have hA' : A ⊆ range (2*m+2) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt (mem_Ioo.mp (hA hi)).2))
  rw [weight_eq_folded hA']
  apply Nat.ModEq.sum
  intro i _
  change f i * n.choose i ≡ w i * f i [MOD M]
  rw [mul_comm (w i), show w i = n.choose i % M from by rw [Nat.choose_eq_fast_choose]]
  exact (Nat.mod_modEq _ _).symm.mul_left _

theorem no_interior_pair_of_modular_certificate {m M : ℕ} (hM : 0 < M) {es : List ModularEntry}
    (hnd : (es.map ModularEntry.index).Nodup)
    (hs : (es.map ModularEntry.index).toFinset = nonzeroInteriorSupport m M)
    (hcoef : ∀ e∈es, e.coefficient = fast_choose (2*m+1) e.index % M)
    (hvalid : validDivisors M es)
    (hno : modularSearch M es (2^(2*m+1-2)%M) (2^(2*m+1-2)%M) = false) :
    ¬ InteriorPair (2*m+1) := by
  rintro ⟨A,B,hA,hB,hAB,hWA,hWB⟩
  have ha := (weight_modEq_tally hnd hs hcoef hA).symm
  have hb := (weight_modEq_tally hnd hs hcoef hB).symm
  rw [hWA] at ha
  rw [hWB] at hb
  have h := modular_search_of_tallies hM hvalid (folded_count_add_le_two hAB)
    (ha.trans (Nat.mod_modEq _ _).symm) (hb.trans (Nat.mod_modEq _ _).symm)
  rw [hno] at h
  contradiction

private def certificate747 : List ModularEntry :=
  [⟨373, 39039923777, 1⟩,
   ⟨1, 747, 373⟩,
   ⟨4, 12869965890, 373⟩,
   ⟨3, 69193365, 373⟩,
   ⟨2, 278631, 277139⟩,
   ⟨8, 7650976373, 277139⟩,
   ⟨7, 140467625011, 277139⟩,
   ⟨6, 66562413603, 277139⟩,
   ⟨5, 111005809338, 204805721⟩,
   ⟨14, 31949692476, 204805721⟩,
   ⟨13, 147050507678, 204805721⟩,
   ⟨12, 55092738949, 204805721⟩,
   ⟨11, 70248362303, 204805721⟩,
   ⟨10, 5529754467, 204805721⟩,
   ⟨9, 11059508934, 150122593493⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
theorem no_interior_pair_747 : ¬ InteriorPair 747 :=
  no_interior_pair_of_modular_certificate (m := 373) (M := 150122593493) (es := certificate747)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end A397501Interior
