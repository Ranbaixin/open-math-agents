import Interior

/-! Finite modular certificates for unbounded families of row indices. -/

open Finset Nat

namespace A397501Interior

private def candidateBlocks (p b : ℕ) : Finset (Finset ℕ) :=
  (Ioo 0 b).powerset.filter (fun S => weight b S % p = 2 ^ (b - 2) % p)

def interiorModularPairs (p b : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  let blocks := candidateBlocks p b
  (blocks ×ˢ blocks).filter (fun pair => pair.1 ∩ pair.2 = ∅)

theorem cofactor_pairs_nonempty {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 ≤ b) (e : ℕ) (hpair : InteriorPair (p ^ e * b)) :
    (interiorModularPairs p b).Nonempty := by
  obtain ⟨U, V, hU, hV, hdis, hmU, hmV⟩ := cofactor_congruences hp hp2 hb e hpair
  have hu : U ∈ candidateBlocks p b := mem_filter.mpr ⟨mem_powerset.mpr hU, hmU⟩
  have hv : V ∈ candidateBlocks p b := mem_filter.mpr ⟨mem_powerset.mpr hV, hmV⟩
  have hmem : (U, V) ∈ interiorModularPairs p b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, disjoint_iff_inter_eq_empty.mp hdis⟩
  exact ⟨(U, V), hmem⟩

theorem no_interior_pair_of_cofactor_certificate {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 ≤ b) (e : ℕ) (hcertificate : interiorModularPairs p b = ∅) :
    ¬ InteriorPair (p ^ e * b) :=
  fun hpair => nonempty_iff_ne_empty.mp (cofactor_pairs_nonempty hp hp2 hb e hpair) hcertificate

/-- The tuples list each cofactor followed by the prime whose power multiplies it. -/
def certifiedParameters : List (ℕ × ℕ) :=
  [(7, 19), (9, 29), (9, 37), (9, 47), (9, 73), (9, 79), (9, 101), (9, 163), (9, 211),
   (11, 37), (11, 59), (11, 103), (13, 97), (13, 107), (13, 139), (13, 151), (13, 157),
   (13, 227), (13, 233)]

set_option maxRecDepth 64_000 in
set_option maxHeartbeats 4_000_000 in
private theorem certificates_checked :
    certifiedParameters.all
      (fun (b, p) => decide (p.Prime ∧ 2 < p ∧ 2 ≤ b ∧ interiorModularPairs p b = ∅)) = true := by
  decide

/-- Every entry excludes all exponents of the indicated prime. -/
theorem no_interior_pair_certified_family (e : ℕ) {b p : ℕ} (h : (b, p) ∈ certifiedParameters) :
    ¬ InteriorPair (p ^ e * b) := by
  obtain ⟨hp, hp2, hb, hempty⟩ := of_decide_eq_true (List.all_eq_true.mp certificates_checked _ h)
  exact no_interior_pair_of_cofactor_certificate hp hp2 hb e hempty

end A397501Interior
