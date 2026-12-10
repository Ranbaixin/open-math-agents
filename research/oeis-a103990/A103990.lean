import Mathlib

/-!
# A103990 and A103991

Standalone companion to the local Left to Solve proof for oeis-a103990.
Statement definitions by @darad124, open-math-agents PR #102323, blob
10d38e7899595297c70d87d6cc4d164986b1da03. The theorem below is stated directly.
An earlier proof of the same three-row formulas appears in @caa1982's
closed PR #102841. The remaining sections connect the discrete reduction
to the original algorithm, its real limit, and the reduced ratio.
-/


/-!
# A103990. Trott's hypercube line-picking integrand at zero

Source: https://oeis.org/A103990 and the cubeDistanceIntegrand notebook at
https://mathworld.wolfram.com/HypercubeLinePicking.html. Conjecture by Gerald
McGarvey. Credit: @darad124.

The following exact rational reduction computes the scaled endpoint.
Write E = exp(-x²), H = sqrt(pi) erf(x), u = (E-1)/x² and v = H/x.
Trott starts with (1-(u+v)^n)/x² after scaling by sqrt(pi).
For a monomial E^a H^b / x^k with k >= 2 his rule differentiates the
numerator and divides by (k-1)x^(k-1), splitting explicit powers of x
before repeating. Terms with pole orders 0 and 1 are evaluated directly.

Let C_s act linearly on polynomials in u,v by taking the reduced constant
term after multiplication by x^(-s). On u^a v^b the explicit pole order
is k = 2a+b+s. Negative even levels contribute zero: every term before
stopping has positive order at zero, using E-1 = O(x²), H = O(x).
The derivative rules E'=-2xE and H'=2E give, for s=0,2,
  C_s((D+s-1)P) = C_(s-2)(LP) + boundary_s(P),
where D=(2u+2)∂u+(v-2)∂v and L=2u(∂v-∂u).
At level zero the two terminal monomials 1,v give the correction
-P(0,0)-2∂vP(0,0). At level two there is no correction.

Use y=v/2 and z=u+v-y². Then D=2z∂z+(y-1)∂y,
Ly=u=z+y²-2y and Lz=-2yu. The routines below apply the two reduction
rules to z^i y^j. Finally u+v=z+y² and C₂(1)=0.
-/

namespace OMA.S_oeis_a103990

/-- Terminal correction on the monomial z^i y^j. -/
def boundary : Nat → Nat → ℚ
  | 0, 0 => -1
  | 0, 1 => -1
  | 1, 0 => -2
  | _, _ => 0

/-- C₀(z^i y^j). The exceptional degree-one monomial y tends to 1. -/
def regular (i : Nat) : Nat → ℚ
  | 0 => boundary i 0 / (2*(i : ℚ)-1)
  | j+1 =>
    if i = 0 ∧ j = 0 then 1
    else ((j+1 : Nat) * regular i j + boundary i (j+1)) / (2*(i : ℚ)+j)

/-- C₀(L(z^i y^j)), by the product rule. A term with an absent
derivative carries the corresponding zero prefactor. -/
def lower (i j : Nat) : ℚ :=
  -2*(i : ℚ)*(regular i (j+1) + regular (i-1) (j+3) - 2*regular (i-1) (j+2)) +
  (j : ℚ)*(regular (i+1) (j-1) + regular i (j+1) - 2*regular i j)

/-- C₂(z^i y^j). -/
def pole (i : Nat) : Nat → ℚ
  | 0 => lower i 0 / (2*(i : ℚ)+1)
  | j+1 => ((j+1 : Nat) * pole i j + lower i (j+1)) / (2*(i : ℚ)+j+2)

def endpoint (n : Nat) : ℚ :=
  -∑ i ∈ Finset.range (n+1), (n.choose i : ℚ) * pole i (2*(n-i))

end OMA.S_oeis_a103990

/-!
# Trott's endpoint in every positive dimension

For the formulation by @darad124 (statement PR #102323), the boundary
has support in just two rows. The regular recursion preserves this
support, and the lowering operator enlarges it by at most one row.
Consequently only three columns of the binomial expansion survive.
-/

open OMA.S_oeis_a103990

namespace HypercubeEndpoint

private theorem regular_zero (j : ℕ) : regular 0 (j + 1) = (j : ℚ) + 1 := by
  induction j with
  | zero => norm_num [regular]
  | succ j ih =>
    rw [regular, if_neg (by simp), ih]
    simp only [boundary, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private theorem regular_one (j : ℕ) : regular 1 j = -2 / ((j : ℚ) + 1) := by
  induction j with
  | zero => norm_num [regular, boundary]
  | succ j ih =>
    rw [regular, if_neg (by simp), ih]
    simp only [boundary, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private theorem regular_large (i j : ℕ) : regular (i + 2) j = 0 := by
  induction j with
  | zero => simp [regular, boundary]
  | succ j ih => simp [regular, ih, boundary]

private theorem lower_zero (j : ℕ) :
    lower 0 (j + 1) = -(j : ℚ)^2 - j - 2 := by
  simp only [lower, Nat.cast_zero, zero_add, Nat.add_sub_cancel,
    regular_zero, regular_one, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem lower_one (j : ℕ) :
    lower 1 j = 2*(j : ℚ) + 4 + 8 / (j + 2 : ℚ) - 4 / (j + 1 : ℚ) := by
  simp only [lower, Nat.cast_one, Nat.sub_self, regular_one, regular_large, regular_zero,
    Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

private theorem lower_two (j : ℕ) :
    lower 2 j = 8 / (j + 4 : ℚ) - 16 / (j + 3 : ℚ) := by
  simp only [lower, show 2 - 1 = (1 : ℕ) from rfl, regular_one, regular_large,
    Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

private theorem lower_large (i j : ℕ) : lower (i + 3) j = 0 := by
  simp [lower, regular_large]

private theorem pole_large (i j : ℕ) : pole (i + 3) j = 0 := by
  induction j with
  | zero => simp [pole, lower_large]
  | succ j ih => simp [pole, ih, lower_large]

private theorem pole_zero (j : ℕ) :
    pole 0 j = -((j : ℚ)^3 + 5*j) / (3*(j + 1 : ℚ)) := by
  induction j with
  | zero => norm_num [pole, lower, regular, boundary]
  | succ j ih =>
    rw [pole, lower_zero, ih]
    push_cast
    field_simp
    ring

private theorem pole_one (j : ℕ) :
    pole 1 j = (3*(j : ℚ)^3 + 23*j^2 + 70*j + 48) / (6*(j + 2 : ℚ)*(j + 3)) := by
  induction j with
  | zero => norm_num [pole, lower_one]
  | succ j ih =>
    rw [pole, lower_one, ih]
    push_cast
    field_simp
    ring

private theorem pole_two (j : ℕ) :
    pole 2 j = -2*(3*(j : ℚ) + 20) / (3*(j + 4 : ℚ)*(j + 5)) := by
  induction j with
  | zero => norm_num [pole, lower_two]
  | succ j ih =>
    rw [pole, lower_two, ih]
    push_cast
    field_simp
    ring

private theorem truncate (n : ℕ) (hn : 2 ≤ n) :
    endpoint n = -∑ i ∈ Finset.range 3, (n.choose i : ℚ) * pole i (2*(n-i)) := by
  unfold endpoint
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  rw [Finset.mem_range] at hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
  rw [pole_large, mul_zero]

end HypercubeEndpoint

open HypercubeEndpoint

theorem OMA.solution : ∀ n : Nat, 1 ≤ n → endpoint n = 2*((n : ℚ)^3-n^2+2*n+1)/(3*(2*(n : ℚ)+1)) := by
  intro n hn
  rcases n with _ | _ | n
  · omega
  · norm_num [endpoint, Finset.sum_range_succ, pole_zero, pole_one]
  · rw [truncate _ (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_choose_two,
      Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel, pole_zero,
      pole_one, pole_two]
    push_cast
    field_simp
    ring

/-!
# From the original pole reduction to the transformed endpoint

Write U = exp(-x²) - 1 and Y = sqrt(π) erf(x) / 2. The scaled input to
Trott's cubeDistanceIntegrand is x⁻² (1 - (U/x² + 2Y/x)^n). Here we start
from the monomial reduction for U^i Y^j / x^p. The two terminal orders use
U = O(x²) and Y = x + O(x³). The derivative rules are U' = -2x(U+1) and
Y' = U+1. We compare the discrete algorithm with statement PR #102323.
-/

namespace Trott

open OMA.S_oeis_a103990

/-- Constant term after reducing U^i Y^j / x^p. -/
def mono : ℕ → ℕ → ℕ → ℚ
  | 0, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | 1, i, j => if i = 0 ∧ j = 1 then 1 else 0
  | p+2, i, j =>
    (-2*(i : ℚ)*(mono p i j + mono p (i-1) j) +
      j*(mono (p+1) (i+1) (j-1) + mono (p+1) i (j-1))) / (p+1 : ℚ)

private theorem reduce (p i j : ℕ) :
    ((p : ℚ)+1)*mono (p+2) i j =
      -2*(i : ℚ)*(mono p i j + mono p (i-1) j) +
        j*(mono (p+1) (i+1) (j-1) + mono (p+1) i (j-1)) := by
  rw [mono]
  field_simp

/-- Reduction preserves a strictly positive order of vanishing. -/
private theorem vanishes (p i j : ℕ) (h : p < 2*i+j) : mono p i j = 0 := by
  induction p using Nat.strong_induction_on generalizing i j with
  | h p ih =>
    rcases p with _ | _ | p
    · rw [mono, if_neg (by omega)]
    · rw [mono, if_neg (by omega)]
    · rw [mono, ih p (by omega) i j (by omega), ih p (by omega) (i-1) j (by omega),
        ih (p+1) (by omega) (i+1) (j-1) (by omega), ih (p+1) (by omega) i (j-1) (by omega)]
      ring

abbrev Table := ℕ → ℕ → ℚ

private def R : Table := fun i j => mono (2*i+j) i j
private def P : Table := fun i j => mono (2*i+j+2) i j
private def B : Table := fun i j => if i = 0 ∧ j ≤ 1 then -1 else 0

-- The operators act on tables of values on u^i y^j, with u = U/x² and y = Y/x.
private def D (f : Table) : Table := fun i j =>
  (2*(i : ℚ)+j)*f i j + 2*i*f (i-1) j - j*f i (j-1)
private def L (f : Table) : Table := fun i j =>
  -2*(i : ℚ)*f i j + j*f (i+1) (j-1)
private def S (f : Table) : Table := fun i j => f (i+1) (j+1)

private theorem regular_rule : D R - R = B := by
  funext i j
  simp only [Pi.sub_apply, D]
  by_cases low : 2*i+j < 2
  · have hi : i = 0 := by omega
    subst i
    have hj : j ≤ 1 := by omega
    interval_cases j <;> norm_num [R, mono, B]
  obtain ⟨p, hp⟩ : ∃ p, 2*i+j = p+2 := ⟨2*i+j-2, by omega⟩
  have h := reduce p i j
  rw [vanishes p i j (by omega), vanishes (p+1) (i+1) (j-1) (by omega)] at h
  have hi : (i : ℚ)*mono p (i-1) j = i*R (i-1) j := by
    by_cases e : i = 0
    · simp [e]
    · rw [show R (i-1) j = mono p (i-1) j by unfold R; congr 1; omega]
  have hj : (j : ℚ)*mono (p+1) i (j-1) = j*R i (j-1) := by
    by_cases e : j = 0
    · simp [e]
    · rw [show R i (j-1) = mono (p+1) i (j-1) by unfold R; congr 1; omega]
  have hx : 2*(i : ℚ)+j = p+2 := by exact_mod_cast hp
  rw [show B i j = 0 by unfold B; rw [if_neg (by omega)], hx,
    show R i j = mono (p+2) i j by rw [R, hp]]
  linear_combination h - 2*hi + hj

private theorem pole_rule : D P + P = L R := by
  funext i j
  simp only [Pi.add_apply, D, L]
  have h := reduce (2*i+j) i j
  have hi : (i : ℚ)*mono (2*i+j) (i-1) j = i*P (i-1) j := by
    by_cases e : i = 0
    · simp [e]
    · rw [show P (i-1) j = mono (2*i+j) (i-1) j by unfold P; congr 1; omega]
  have hj : (j : ℚ)*mono (2*i+j+1) i (j-1) = j*P i (j-1) := by
    by_cases e : j = 0
    · simp [e]
    · rw [show P i (j-1) = mono (2*i+j+1) i (j-1) by unfold P; congr 1; omega]
  have hk : (j : ℚ)*mono (2*i+j+1) (i+1) (j-1) = j*R (i+1) (j-1) := by
    by_cases e : j = 0
    · simp [e]
    · rw [show R (i+1) (j-1) = mono (2*i+j+1) (i+1) (j-1) by unfold R; congr 1; omega]
  push_cast at h
  change (2*(i : ℚ)+j)*mono (2*i+j+2) i j + 2*i*P (i-1) j - j*P i (j-1) +
    mono (2*i+j+2) i j = -2*(i : ℚ)*mono (2*i+j) i j + j*R (i+1) (j-1)
  linear_combination h - 2*hi + hj + hk

/-- Precompose with multiplication by z = u + 2y - y². -/
private def Z : Module.End ℚ Table where
  toFun f i j := f (i+1) j + 2*f i (j+1) - f i (j+2)
  map_add' f g := by funext i j; simp; ring
  map_smul' a f := by funext i j; simp; ring

private theorem z_apply (f : Table) (i j : ℕ) :
    Z f i j = f (i+1) j + 2*f i (j+1) - f i (j+2) := rfl

private theorem zd (f : Table) : Z (D f) = D (Z f) + (2 : ℚ) • Z f := by
  funext i j
  cases i <;> cases j <;> simp [z_apply, D] <;> ring

private theorem zl (f : Table) : Z (L f) = L (Z f) - (2 : ℚ) • S f := by
  funext i j
  cases j <;> simp [z_apply, L, S] <;> ring

private theorem zs (f : Table) : Z (S f) = S (Z f) := by
  funext i j
  simp [z_apply, S]

private theorem zd_pow (f : Table) (n : ℕ) :
    (Z^n) (D f) = D ((Z^n) f) + (2*(n : ℚ)) • (Z^n) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, zd, Nat.cast_succ]
    module

private theorem zl_pow (f : Table) (n : ℕ) :
    (Z^n) (L f) = L ((Z^n) f) - (2*(n : ℚ)) • S ((Z^(n-1)) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sub, map_smul, zl, zs, Module.End.mul_apply,
      Nat.add_sub_cancel, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, pow_succ', Module.End.mul_apply]
      module

private theorem correction (i j : ℕ) : (Z^i) B 0 j = boundary i j := by
  have kill : (Z^2) B = 0 := by
    funext a b
    simp [sq, Module.End.mul_apply, z_apply, B]
  rcases i with _ | _ | i
  · rcases j with _ | _ | j <;> simp [B, boundary]
  · cases j <;> norm_num [z_apply, B, boundary]
  · rw [pow_add Z i 2, Module.End.mul_apply, kill, map_zero]
    rfl


private theorem r_identity (i j : ℕ) :
    (2*(i : ℚ) + j - 1) * (Z^i) R 0 j =
      (j : ℚ) * (Z^i) R 0 (j-1) + boundary i j := by
  have h := congrArg (fun f : Table => (Z^i) f) regular_rule
  simp only [map_sub, zd_pow] at h
  have e := congrFun (congrFun h 0) j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D,
    Nat.cast_zero, mul_zero, zero_mul, correction] at e
  linear_combination e

private theorem reg_eq (i j : ℕ) : (Z^i) R 0 j = regular i j := by
  induction j with
  | zero =>
    have h := r_identity i 0
    simp only [Nat.cast_zero, zero_mul, zero_add, add_zero] at h
    rw [regular, eq_div_iff (by cases i <;> push_cast <;> linarith)]
    exact (mul_comm _ _).trans h
  | succ j ih =>
    rw [regular]
    split
    · rename_i h
      rcases h with ⟨rfl, rfl⟩
      norm_num [R, mono]
    · rename_i h
      have e := r_identity i (j+1)
      rw [Nat.add_sub_cancel, ih, Nat.cast_succ] at e
      rw [eq_div_iff, Nat.cast_succ]
      · linear_combination e
      · by_cases hi : i = 0
        · subst i
          have hj : 0 < j := by omega
          positivity
        · have : 0 < i := Nat.pos_of_ne_zero hi
          positivity

private theorem reg_u (i j : ℕ) :
    (Z^i) R 1 j = regular (i+1) j + regular i (j+2) - 2*regular i (j+1) := by
  rw [← reg_eq, ← reg_eq, ← reg_eq, pow_succ', Module.End.mul_apply, z_apply]
  ring

private theorem p_identity (i j : ℕ) :
    (2*(i : ℚ) + j + 1) * (Z^i) P 0 j =
      (j : ℚ) * (Z^i) P 0 (j-1) + lower i j := by
  have h := congrArg (fun f : Table => (Z^i) f) pole_rule
  simp only [map_add, zd_pow, zl_pow] at h
  have e := congrFun (congrFun h 0) j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, L, S,
    Nat.cast_zero, mul_zero, zero_mul, zero_add, reg_u] at e
  unfold lower
  cases i <;> cases j <;>
    simp only [Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_zero, zero_mul, mul_zero,
      Nat.zero_sub] at e ⊢ <;>
    linear_combination e

private theorem pole_eq (i j : ℕ) : (Z^i) P 0 j = pole i j := by
  induction j with
  | zero =>
    have e := p_identity i 0
    simp only [Nat.cast_zero, zero_mul, zero_add, add_zero] at e
    rw [pole, eq_div_iff (by positivity)]
    exact (mul_comm _ _).trans e
  | succ j ih =>
    have e := p_identity i (j+1)
    rw [Nat.add_sub_cancel, ih, Nat.cast_succ] at e
    rw [pole, eq_div_iff (by positivity), Nat.cast_succ]
    linear_combination e

private def Y₂ : Module.End ℚ Table where
  toFun f i j := f i (j+2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem commute : Commute Z Y₂ := by
  ext f i j
  rfl

private theorem shift_pow (f : Table) (s i j : ℕ) :
    (Y₂^s) f i j = f i (j + 2*s) := by
  induction s generalizing j with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (Y₂^s) f i (j+2) = _
    rw [ih, show j+2+2*s = j+2*(s+1) by omega]

/-- Multiply the original numerator by U + 2xY, with the two powers of x
in the denominator already accounted for in the indices of the table. -/
def expand : ℕ → Table
  | 0 => fun i j => mono (2*i+j+2) i j
  | n+1 => fun i j => expand n (i+1) j + 2 * expand n i (j+1)

/-- Reduced constant of the scaled Trott expression. -/
def raw (n : ℕ) : ℚ := mono 2 0 0 - expand n 0 0

private theorem expand_eq (n : ℕ) : expand n = ((Z+Y₂)^n) P := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    funext i j
    change expand n (i+1) j + 2 * expand n i (j+1) =
      Z (expand n) i j + expand n i (j+2)
    rw [z_apply, sub_add_cancel]

/-- For every dimension the formal monomial reduction agrees with the PR's recurrence. -/
theorem endpoint_eq (n : ℕ) : raw n = endpoint n := by
  have c : mono 2 0 0 = 0 := by norm_num [mono]
  rw [raw, c, zero_sub, expand_eq, commute.add_pow, endpoint]
  congr 1
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [(commute.pow_pow i (n-i)).eq]
  simp only [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Pi.smul_apply,
    shift_pow, zero_add, pole_eq]
  rw [nsmul_eq_mul]

/-- The original rational reduction in every positive dimension. -/
theorem all_dimensions (n : ℕ) (hn : 1 ≤ n) :
    raw n = 2*((n : ℚ)^3-n^2+2*n+1)/(3*(2*(n : ℚ)+1)) :=
  (endpoint_eq n).trans (OMA.solution n hn)

end Trott

/-!
# The scaled limit at the removable singularity

This file uses the original, real-valued terminal monomials in Trott's
reduction. Even parity forces a factor of Y at each terminal simple pole.
-/

namespace Trott

open Filter Topology

noncomputable section

def U (x : ℝ) := Real.exp (-(x^2)) - 1
def Y (x : ℝ) := ∫ t in (0 : ℝ)..x, Real.exp (-(t^2))

theorem derivY (x : ℝ) : HasDerivAt Y (U x + 1) x := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(t^2))) := by fun_prop
  rw [U, sub_add_cancel]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem derivU (x : ℝ) : HasDerivAt U (-2*x*(U x+1)) x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg).exp).sub_const 1
  have e : -2*x*(U x+1) =
      Real.exp (-(x^2)) * -(((2 : ℕ) : ℝ) * x^((2 : ℕ)-1) * 1) := by
    norm_num [U]
    ring
  rw [e]
  exact h

private theorem y_limit : Tendsto (fun x => Y x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (derivY 0).tendsto_slope_zero
  have h0 : Y 0 = 0 := by simp [Y]
  have hu : U 0 = 0 := by simp [U]
  simpa only [zero_add, h0, hu, sub_zero, smul_eq_mul, div_eq_inv_mul] using h

/-- One summand before integration by parts. -/
def term (p i j : ℕ) (x : ℝ) := U x ^ i * Y x ^ j / x ^ p

/-- The right-hand side is exactly the expansion of the differentiated
numerator divided by (p+1)x^(p+1), including the cases i=0 and j=0. -/
theorem one_step (p i j : ℕ) (x : ℝ) (hx : x ≠ 0) :
    deriv ((U ^ i) * (Y ^ j)) x / (((p : ℝ)+1)*x^(p+1)) =
      (-2*(i : ℝ)*(term p i j x + term p (i-1) j x) +
        j*(term (p+1) (i+1) (j-1) x + term (p+1) i (j-1) x)) / (p+1 : ℝ) := by
  rw [(((derivU x).pow i).mul ((derivY x).pow j)).deriv]
  unfold term
  cases i <;> simp only [Pi.pow_apply, Nat.cast_zero, Nat.cast_succ, Nat.add_sub_cancel,
    pow_succ, zero_mul, mul_zero, zero_add] <;> field_simp

/-- Scaled reduced monomial, leaving the terminal functions unevaluated. -/
def red : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, i, j, x => U x ^ i * Y x ^ j
  | 1, i, j, x => U x ^ i * Y x ^ j / x
  | p+2, i, j, x =>
    (-2*(i : ℝ)*(red p i j x + red p (i-1) j x) +
      j*(red (p+1) (i+1) (j-1) x + red (p+1) i (j-1) x)) / (p+1 : ℝ)

private theorem terminal (i j : ℕ) :
    Tendsto (fun x => U x ^ i * Y x ^ j) (𝓝[≠] 0)
      (𝓝 (if i = 0 ∧ j = 0 then (1 : ℝ) else 0)) := by
  have u := (derivU 0).continuousAt.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
  have y := (derivY 0).continuousAt.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
  have h := (u.tendsto.pow i).mul (y.tendsto.pow j)
  have h0 : Y 0 = 0 := by simp [Y]
  have hu : U 0 = 0 := by simp [U]
  cases i <;> cases j <;> simp [hu, h0] at h ⊢ <;> exact h

/-- Parity is preserved along every branch with a nonzero coefficient. -/
theorem red_limit (p i j : ℕ) (par : p % 2 = j % 2) :
    Tendsto (red p i j) (𝓝[≠] 0) (𝓝 (mono p i j : ℝ)) := by
  induction p using Nat.strong_induction_on generalizing i j with
  | h p ih =>
    rcases p with _ | _ | p
    · simpa [red, mono, apply_ite (Rat.cast : ℚ → ℝ)] using terminal i j
    · obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      have h := (terminal i k).mul y_limit
      simpa [red, mono, apply_ite (Rat.cast : ℚ → ℝ), pow_succ, ← mul_div_assoc, ← mul_assoc] using h
    · have a := (ih p (by omega) i j (by omega)).add (ih p (by omega) (i-1) j (by omega))
      have b := a.const_mul (-2*(i : ℝ))
      by_cases hj : j = 0
      · subst j
        simpa [red, mono] using b.div_const ((p : ℝ)+1)
      · have c := (ih (p+1) (by omega) (i+1) (j-1) (by omega)).add
          (ih (p+1) (by omega) i (j-1) (by omega))
        simpa [red, mono] using (b.add (c.const_mul (j : ℝ))).div_const ((p : ℝ)+1)

/-- The same linear expansion can be applied to terms before or after reduction. -/
def expandWith (f : ℕ → ℕ → ℕ → ℝ → ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, i, j, x => f (2*i+j+2) i j x
  | n+1, i, j, x => expandWith f n (i+1) j x + 2 * expandWith f n i (j+1) x

private theorem input (n i j : ℕ) (x : ℝ) (hx : x ≠ 0) :
    expandWith term n i j x =
      term (2*i+j+2) i j x * ((U x + 2*x*Y x)/x^2)^n := by
  induction n generalizing i j with
  | zero => simp [expandWith]
  | succ n ih =>
    rw [expandWith, ih, ih, pow_succ _ n]
    generalize ((U x + 2*x*Y x)/x^2)^n = t
    unfold term
    rw [show 2*(i+1)+j+2 = 2*i+j+2+2 by omega,
        show 2*i+(j+1)+2 = 2*i+j+2+1 by omega]
    simp only [pow_add, pow_one]
    field_simp

/-- Trott's scaled input before applying the pole rule. -/
theorem initial_expression (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    term 2 0 0 x - expandWith term n 0 0 x =
      (1 - ((Real.exp (-(x^2)) - 1 + 2*x*Y x)/x^2)^n) / x^2 := by
  rw [input n 0 0 x hx]
  simp only [term, Nat.mul_zero, Nat.add_zero, Nat.zero_add, pow_zero, one_mul, U]
  ring

def expanded := expandWith red

private theorem expand_limit (n i j : ℕ) :
    Tendsto (expanded n i j) (𝓝[≠] 0) (𝓝 (expand n i j : ℝ)) := by
  induction n generalizing i j with
  | zero => exact red_limit _ _ _ (by omega)
  | succ n ih =>
    simpa [expanded, expandWith, expand] using (ih (i+1) j).add ((ih i (j+1)).const_mul 2)

/-- Unscaled one-dimensional integrand after Trott's finite reduction. -/
def integrand (n : ℕ) (x : ℝ) := (red 2 0 0 x - expanded n 0 0 x) / Real.sqrt Real.pi

theorem scaled_limit (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun x => Real.sqrt Real.pi * integrand n x) (𝓝[≠] 0)
      (𝓝 (2*((n : ℝ)^3-n^2+2*n+1)/(3*(2*(n : ℝ)+1)))) := by
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  have h := (red_limit 2 0 0 (by decide)).sub (expand_limit n 0 0)
  have eq := congrArg (fun q : ℚ => (q : ℝ)) (all_dimensions n hn)
  unfold raw at eq
  push_cast at eq
  rw [← eq]
  simpa only [integrand, mul_div_cancel₀ _ hp] using h

end

end Trott

/-!
# Reduced numerator and denominator of the endpoint

The ratio alone does not determine its numerator without controlling
cancellation. We exhibit integer Bézout coefficients in each residue class.
-/

namespace Trott

private theorem reduced (q : ℚ) (a b : ℤ) (h : q = (a : ℚ) / b)
    (hb : 0 < b) (cop : IsCoprime a b) : q.num = a ∧ (q.den : ℤ) = b := by
  have c : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp cop
  rw [h]
  exact ⟨Rat.num_div_eq_of_coprime hb c, Rat.den_div_eq_of_coprime hb c⟩

/-- No factor of three cancels at positive multiples of three. -/
theorem reduced_zero (k : ℕ) (hk : 0 < k) :
    (raw (3*k)).num = 54*(k : ℤ)^3 - 18*k^2 + 12*k + 2 ∧
    ((raw (3*k)).den : ℤ) = 18*(k : ℤ) + 3 := by
  apply reduced
  · rw [all_dimensions _ (by omega)]
    push_cast
    field_simp
    ring
  · positivity
  · have c : IsCoprime (54*(k : ℤ)^3 - 18*k^2 + 12*k + 2) 3 := by
      refine ⟨-1, 18*(k : ℤ)^3 - 6*k^2 + 4*k + 1, ?_⟩
      ring
    rw [show 18*(k : ℤ)+3 = 3*(6*k+1) by ring]
    apply c.mul_right
    let t : ℤ := 18*(k : ℤ)^3 - 6*k^2 + 4*k + 1
    refine ⟨-1-4*t, (36*(k : ℤ)^2-18*k+11)*t, ?_⟩
    dsimp [t]
    ring

/-- The common divisor of the unreduced pair is exactly three. -/
theorem reduced_one (k : ℕ) :
    (raw (3*k+1)).num = 18*(k : ℤ)^3 + 12*k^2 + 6*k + 2 ∧
    ((raw (3*k+1)).den : ℤ) = 6*(k : ℤ) + 3 := by
  apply reduced
  · rw [all_dimensions _ (by omega)]
    push_cast
    field_simp
    ring
  · positivity
  · refine ⟨-4, 12*(k : ℤ)^2 + 2*k + 3, ?_⟩
    ring

theorem reduced_two (k : ℕ) :
    (raw (3*k+2)).num = 18*(k : ℤ)^3 + 30*k^2 + 20*k + 6 ∧
    ((raw (3*k+2)).den : ℤ) = 6*(k : ℤ) + 5 := by
  apply reduced
  · rw [all_dimensions _ (by omega)]
    push_cast
    field_simp
    ring
  · positivity
  · refine ⟨-4, 12*(k : ℤ)^2 + 10*k + 5, ?_⟩
    ring

/-- The denominator sequence A103991 with the published offset of one. -/
theorem denominator (n : ℕ) (hn : 1 ≤ n) :
    (raw n).den = if 3 ∣ n then 3*(2*n+1) else 2*n+1 := by
  obtain ⟨k, h⟩ : ∃ k : ℕ, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := ⟨n/3, by omega⟩
  rcases h with rfl | rfl | rfl
  · have := (reduced_zero k (by omega)).2
    rw [if_pos (by omega)]
    omega
  · have := (reduced_one k).2
    rw [if_neg (by omega)]
    omega
  · have := (reduced_two k).2
    rw [if_neg (by omega)]
    omega

end Trott
