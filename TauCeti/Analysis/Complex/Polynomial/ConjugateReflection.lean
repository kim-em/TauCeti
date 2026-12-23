/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
-- Proof-only: the values, roots and root multiplicities of reflected polynomials.
import TauCeti.Algebra.Polynomial.Reverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugate reflection of a complex polynomial

For a complex polynomial $`P` of degree at most $`N`, the conjugate reflection
$`\operatorname{reflect}(N, \operatorname{map}(\operatorname{conj}, P))` is the polynomial
$`X^N \cdot \operatorname{conj}(P(\operatorname{conj}(X)^{-1}))`. This file computes its values at
nonzero points and the root multiplicities of
$`q \cdot \operatorname{reflect}(N, \operatorname{map}(\operatorname{conj}, q))`. It also records
the symmetry of the coefficients and of the roots of a polynomial that is equal to its conjugate
reflection, and the conjugate reflections of the factored products $`\prod_{i \in s} (X - x(i))` and
$`\prod_{i \in s} (1 - \operatorname{conj}(x(i)) \cdot X)`, evaluated at a nonzero point.

Under the name {forward_lean (ns := TauCeti)}`reversedPoly n p`, the conjugate reflection is the
reversed polynomial $`p^*` of the theory of orthogonal polynomials on the unit circle; this file
gives its algebraic API.

## Main definitions

* {forward_lean}`TauCeti.reversedPoly n p`: the reversed polynomial
  $`\operatorname{reflect}(n, \operatorname{map}(\operatorname{conj}, p))`.

## Main statements

* {forward}`Polynomial.eval_reflect_map_conj`: for $`\operatorname{natDegree}(P) \le N` and
  $`x \ne 0`, the conjugate reflection takes the value
  $`x^N \cdot \operatorname{conj}(P(\operatorname{conj}(x)^{-1}))` at $`x`.
* {forward}`Polynomial.rootMultiplicity_mul_reflect_map_conj`: for
  $`\operatorname{natDegree}(q) \le N` and $`\alpha \ne 0`, the multiplicity of $`\alpha` as a root
  of $`q \cdot \operatorname{reflect}(N, \operatorname{map}(\operatorname{conj}, q))` is the sum of
  the multiplicities of $`\alpha` and $`\operatorname{conj}(\alpha)^{-1}` as roots of $`q`.
* {forward}`Polynomial.C_mul_mul_reflect_map_conj`: replacing $`q` by $`C(c) \cdot q` multiplies
  $`q \cdot \operatorname{reflect}(N, \operatorname{map}(\operatorname{conj}, q))` by
  $`C(c \cdot \operatorname{conj}(c))`.
* {forward}`Polynomial.coeff_sub_eq_conj_coeff_of_reflect_map_conj_eq`: if
  $`\operatorname{reflect}(N, \operatorname{map}(\operatorname{conj}, P)) = P`, then
  $`\operatorname{coeff}(P, N - i) = \operatorname{conj}(\operatorname{coeff}(P, i))` for
  $`i \le N`.
* {forward}`Polynomial.isRoot_inv_conj_of_reflect_map_conj_eq`: if moreover
  $`\operatorname{natDegree}(P) \le N`, then the roots of $`P` come in pairs $`\zeta`,
  $`\operatorname{conj}(\zeta)^{-1}`.
* {forward}`TauCeti.eval_reversedPoly_of_ne_zero`: for $`\operatorname{natDegree}(p) \le n` and
  $`x \ne 0`, {forward_lean (ns := TauCeti)}`reversedPoly n p` takes the value
  $`x^n \cdot \operatorname{conj}(p(\operatorname{conj}(x)^{-1}))` at $`x`.
* {forward}`TauCeti.reversedPoly_reversedPoly`: the reversal of a fixed degree is an involution.
* {forward}`TauCeti.pow_card_mul_conj_prod_inv_conj_sub` and
  {forward}`TauCeti.pow_card_mul_conj_prod_one_sub_conj_mul_inv_conj`: the conjugate reflection
  $`z^{\# s} \cdot \operatorname{conj}(P(\operatorname{conj}(z)^{-1}))` exchanges the products
  $`\prod_{i \in s} (z - x(i))` and $`\prod_{i \in s} (1 - \operatorname{conj}(x(i)) \cdot z)` for
  $`z \ne 0`.
-/

public section

open ComplexConjugate

namespace Polynomial

/-- For a complex polynomial {lean}`P` of degree at most {lean}`N` and $`x \ne 0`, the conjugate
reflection {lean}`reflect N (P.map conj)` takes the value
$`x^N \cdot \operatorname{conj}(P(\operatorname{conj}(x)^{-1}))` at {lean}`x`. -/
theorem eval_reflect_map_conj {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {x : ℂ}
    (hx : x ≠ 0) :
    (reflect N (P.map (starRingEnd ℂ))).eval x = x ^ N * conj (P.eval (conj x)⁻¹) := by
  have h := eval_reflect_comp_X_sub_C (a₀ := 0) (d := N) (P := P.map (starRingEnd ℂ))
    (by rwa [natDegree_map]) hx
  simp only [C_0, sub_zero, comp_X] at h
  rw [h, ← eval_map_apply, map_inv₀, starRingEnd_self_apply]

/-- For {lean}`q` of degree at most {lean}`N` and $`\alpha \ne 0`, the multiplicity of {lean}`α` as
a root of {lean}`q * reflect N (q.map conj)` is the sum of the multiplicities of {lean}`α` and
{lean}`(conj α)⁻¹` as roots of {lean}`q`. -/
theorem rootMultiplicity_mul_reflect_map_conj {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {α : ℂ}
    (hα : α ≠ 0) :
    (q * reflect N (q.map (starRingEnd ℂ))).rootMultiplicity α =
      q.rootMultiplicity α + q.rootMultiplicity (conj α)⁻¹ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hr : reflect N (q.map (starRingEnd ℂ)) ≠ 0 := by
    rw [Ne, reflect_eq_zero_iff]
    exact Polynomial.map_ne_zero hq0
  rw [rootMultiplicity_mul (mul_ne_zero hq0 hr),
    rootMultiplicity_reflect_eq_inv _ (by rwa [natDegree_map]) hα,
    eq_rootMultiplicity_map (starRingEnd ℂ).injective (conj α)⁻¹, map_inv₀, starRingEnd_self_apply]

/-- Replacing {lean}`q` by {lean}`C c * q` multiplies {lean}`q * reflect N (q.map conj)` by
{lean}`C (c * conj c)`. -/
theorem C_mul_mul_reflect_map_conj (N : ℕ) (c : ℂ) (q : ℂ[X]) :
    C c * q * reflect N ((C c * q).map (starRingEnd ℂ)) =
      C (c * conj c) * (q * reflect N (q.map (starRingEnd ℂ))) := by
  rw [Polynomial.map_mul, map_C, reflect_C_mul, C_mul]
  ring

/-- A complex polynomial {lean}`P` with {lean}`reflect N (P.map conj) = P` has
{lean}`P.coeff (N - i) = conj (P.coeff i)` for $`i \le N`. -/
theorem coeff_sub_eq_conj_coeff_of_reflect_map_conj_eq {N : ℕ} {P : ℂ[X]}
    (h : reflect N (P.map (starRingEnd ℂ)) = P) {i : ℕ} (hi : i ≤ N) :
    P.coeff (N - i) = conj (P.coeff i) := by
  conv_lhs => rw [← h]
  rw [coeff_reflect, revAt_le (Nat.sub_le N i), Nat.sub_sub_self hi, coeff_map]

/-- The roots of a complex polynomial {lean}`P` of degree at most {lean}`N` with
{lean}`reflect N (P.map conj) = P` come in pairs {lean}`ζ`, {lean}`(conj ζ)⁻¹`. -/
theorem isRoot_inv_conj_of_reflect_map_conj_eq {N : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ N)
    (h : reflect N (P.map (starRingEnd ℂ)) = P) {ζ : ℂ} (hζ : P.IsRoot ζ) :
    P.IsRoot (conj ζ)⁻¹ := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · simpa using hζ
  rw [← h, isRoot_reflect_inv_iff _ (by rwa [natDegree_map]) ((_root_.map_ne_zero _).2 hζ0),
    isRoot_map_iff (starRingEnd ℂ).injective]
  exact hζ

end Polynomial

namespace TauCeti

open Polynomial

/-- The reversed polynomial of degree {lean}`n`: the coefficients of {lean}`p` are conjugated and
reflected at {lean}`n`, so that
$`\operatorname{reversedPoly}(n, p) = z^n \operatorname{conj}(p(1 / \operatorname{conj}(z)))` when
{lean}`p.natDegree ≤ n`. -/
noncomputable def reversedPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (p.map (starRingEnd ℂ)).reflect n

theorem reversedPoly_def (n : ℕ) (p : ℂ[X]) :
    reversedPoly n p = (p.map (starRingEnd ℂ)).reflect n := (rfl)

@[simp]
theorem coeff_reversedPoly (n : ℕ) (p : ℂ[X]) (i : ℕ) :
    (reversedPoly n p).coeff i = conj (p.coeff (revAt n i)) := by
  rw [reversedPoly_def, coeff_reflect, coeff_map]

/-- The constant coefficient of {lean}`reversedPoly n p` is the conjugate of the coefficient of
$`X^n` in {lean}`p`. -/
theorem coeff_zero_reversedPoly (n : ℕ) (p : ℂ[X]) :
    (reversedPoly n p).coeff 0 = conj (p.coeff n) := by
  rw [coeff_reversedPoly, revAt_zero]

@[simp]
theorem reversedPoly_zero (n : ℕ) : reversedPoly n 0 = 0 := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_add (n : ℕ) (p q : ℂ[X]) :
    reversedPoly n (p + q) = reversedPoly n p + reversedPoly n q := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_sub (n : ℕ) (p q : ℂ[X]) :
    reversedPoly n (p - q) = reversedPoly n p - reversedPoly n q := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_neg (n : ℕ) (p : ℂ[X]) : reversedPoly n (-p) = -reversedPoly n p := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    reversedPoly n (C c * p) = C (conj c) * reversedPoly n p := by
  simp [reversedPoly_def]

/-- The reversal of degree {lean}`n` maps a constant {lean}`c` to
$`\operatorname{conj}(c) \cdot X^n`. -/
@[simp]
theorem reversedPoly_C (n : ℕ) (c : ℂ) : reversedPoly n (C c) = C (conj c) * X ^ n := by
  simp [reversedPoly_def, reflect_C]

/-- The reversal of degree {lean}`n` maps $`1` to $`X^n`. -/
@[simp]
theorem reversedPoly_one (n : ℕ) : reversedPoly n 1 = X ^ n := by
  simp [reversedPoly_def]

/-- The reversal of degree {lean}`n` maps $`X^k` to $`X^{n-k}` for $`k \le n`. -/
@[simp]
theorem reversedPoly_X_pow {n k : ℕ} (hk : k ≤ n) : reversedPoly n (X ^ k) = X ^ (n - k) := by
  simp [reversedPoly_def, revAt_le hk]

/-- The reversal of degree $`n + 1` maps {name}`X` to $`X^n`. -/
@[simp]
theorem reversedPoly_X (n : ℕ) : reversedPoly (n + 1) X = X ^ n := by
  simpa using reversedPoly_X_pow (n := n + 1) (Nat.le_add_left 1 n)

/-- The reversal of a fixed degree is an involution. -/
@[simp]
theorem reversedPoly_reversedPoly (n : ℕ) (p : ℂ[X]) :
    reversedPoly n (reversedPoly n p) = p := by
  ext i
  simp [revAt_invol]

theorem natDegree_reversedPoly_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (reversedPoly n p).natDegree ≤ n :=
  natDegree_reflect_le.trans (max_le le_rfl (by rwa [natDegree_map]))

/-- Raising the degree index by one absorbs a factor {name}`X`. -/
theorem reversedPoly_succ_X_mul {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    reversedPoly (n + 1) (X * p) = reversedPoly n p := by
  rw [reversedPoly_def, reversedPoly_def, Polynomial.map_mul, map_X, add_comm,
    reflect_mul X _ natDegree_X_le (by rwa [natDegree_map]), reflect_one_X, one_mul]

/-- Reversing at degree $`n + 1` a polynomial reversed at degree {lean}`n` gives back $`X \cdot p`.
-/
theorem reversedPoly_succ_reversedPoly {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    reversedPoly (n + 1) (reversedPoly n p) = X * p := by
  rw [← reversedPoly_succ_X_mul hp, reversedPoly_reversedPoly]

/-- For {lean}`p.natDegree ≤ n` and $`x \ne 0`, {lean}`reversedPoly n p` takes the value
$`x^n \cdot \operatorname{conj}(p(\operatorname{conj}(x)^{-1}))` at {lean}`x`. -/
theorem eval_reversedPoly_of_ne_zero {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {x : ℂ}
    (hx : x ≠ 0) : (reversedPoly n p).eval x = x ^ n * conj (p.eval (conj x)⁻¹) := by
  rw [reversedPoly_def, eval_reflect_map_conj hp hx]

variable {ι : Type*}

/-- For $`z \ne 0`, the conjugate reflection of {lean}`∏ i ∈ s, (z - x i)` is
{lean}`∏ i ∈ s, (1 - conj (x i) * z)`: scaling the conjugate of {lean}`∏ i ∈ s, ((conj z)⁻¹ - x i)`
by {lean}`z ^ s.card` gives the latter product. -/
theorem pow_card_mul_conj_prod_inv_conj_sub {z : ℂ} (hz : z ≠ 0) (s : Finset ι) (x : ι → ℂ) :
    z ^ s.card * conj (∏ i ∈ s, ((conj z)⁻¹ - x i)) = ∏ i ∈ s, (1 - conj (x i) * z) := by
  rw [map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_inv₀, Complex.conj_conj]
  field_simp

/-- For $`z \ne 0`, the conjugate reflection of {lean}`∏ i ∈ s, (1 - conj (x i) * z)` is
{lean}`∏ i ∈ s, (z - x i)`: scaling the conjugate of {lean}`∏ i ∈ s, (1 - conj (x i) * (conj z)⁻¹)`
by {lean}`z ^ s.card` gives the latter product. -/
theorem pow_card_mul_conj_prod_one_sub_conj_mul_inv_conj {z : ℂ} (hz : z ≠ 0) (s : Finset ι)
    (x : ι → ℂ) :
    z ^ s.card * conj (∏ i ∈ s, (1 - conj (x i) * (conj z)⁻¹)) = ∏ i ∈ s, (z - x i) := by
  rw [map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_mul, map_inv₀, Complex.conj_conj, Complex.conj_conj, map_one]
  field_simp

end TauCeti
