/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm
import Mathlib.Algebra.Ring.Regular
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Quartic doubling forms for the Weierstrass curve $`y^2 + cxy = x^3 + x`

For an element $`c` of a ring $`R`, {forward}`WeierstrassCurve.orderTwoFormDoubling` applied to $`c`
is the pair of homogeneous quartic forms

  $`F_c(w_0, w_1) = ((w_0^2 - w_1^2)^2, w_0 w_1 (4 w_0^2 + c^2 w_0 w_1 + 4 w_1^2))`

on $`R \times R`. These are the homogenised duplication forms $`(\Phi_2, \Psi\mathrm{Sq}_2)` for the
Weierstrass curve $`y^2 + cxy = x^3 + x` ({name}`WeierstrassCurve.orderTwoForm` with parameter
$`c`), whose discriminant is $`c^4 - 64`.

Over a commutative ring without zero divisors in which $`c^4 - 64 \ne 0`, the two forms have no
nontrivial common zero ({forward}`WeierstrassCurve.eq_zero_of_orderTwoFormDoubling_eq_zero`).

## Main definitions

* {forward}`WeierstrassCurve.orderTwoFormDoubling`: the pair of quartic forms
  $`(w_0, w_1) \mapsto ((w_0^2 - w_1^2)^2, w_0 w_1 (4 w_0^2 + c^2 w_0 w_1 + 4 w_1^2))`.

## Main results

* {forward}`WeierstrassCurve.orderTwoFormDoubling_eq_eval_Φ_ΨSq`: on $`(x, 1)` the forms are the
  values at $`x` of the duplication polynomials $`\Phi 2` and {name}`WeierstrassCurve.ΨSq` $`2` of
  {name}`WeierstrassCurve.orderTwoForm` with parameter $`c`.
* {forward}`WeierstrassCurve.map_orderTwoFormDoubling`,
  {forward}`WeierstrassCurve.map_iterate_orderTwoFormDoubling`: compatibility with ring
  homomorphisms.
* {forward}`WeierstrassCurve.orderTwoFormDoubling_smul`,
  {forward}`WeierstrassCurve.iterate_orderTwoFormDoubling_smul`: homogeneity of degree $`4` and
  $`4^j`.
* {forward}`WeierstrassCurve.eq_zero_of_orderTwoFormDoubling_eq_zero`: over a commutative ring
  without zero divisors with $`c^4 - 64 \ne 0`, the two forms have no nontrivial common zero.

## Provenance

Adapted and generalized from the source's definition of the doubling forms, its homogeneity lemma,
the homogeneity lemma for iterates, the lemma on compatibility with ring homomorphisms, its version
for iterates, and the lemma that the forms have no nontrivial common zero in the grh-lean project
(commit 72fead102f663d5c7a407964a13dc0cf9d977207, file grh/src/Lib/CM/Integrality/Doubling.lean).

## References

* J. Silverman, _The Arithmetic of Dynamical Systems_, GTM 241, Springer, 2007, Chapters 2 and 6.
-/

public section

namespace WeierstrassCurve

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- The pair of quartic doubling forms
$`((w_0^2 - w_1^2)^2, w_0 w_1 (4 w_0^2 + c^2 w_0 w_1 + 4 w_1^2))` for the Weierstrass curve
$`y^2 + cxy = x^3 + x`. -/
def orderTwoFormDoubling (c : R) (w : R × R) : R × R :=
  ((w.1 ^ 2 - w.2 ^ 2) ^ 2, w.1 * w.2 * (4 * w.1 ^ 2 + c ^ 2 * w.1 * w.2 + 4 * w.2 ^ 2))

@[simp]
theorem orderTwoFormDoubling_fst (c : R) (w : R × R) :
    (orderTwoFormDoubling c w).1 = (w.1 ^ 2 - w.2 ^ 2) ^ 2 :=
  (rfl)

@[simp]
theorem orderTwoFormDoubling_snd (c : R) (w : R × R) :
    (orderTwoFormDoubling c w).2 =
      w.1 * w.2 * (4 * w.1 ^ 2 + c ^ 2 * w.1 * w.2 + 4 * w.2 ^ 2) :=
  (rfl)

/-- The quartic doubling forms vanish at $`0`. -/
@[simp]
theorem orderTwoFormDoubling_zero (c : R) : orderTwoFormDoubling c 0 = 0 := by
  ext <;> simp

/-- The quartic doubling forms {name}`orderTwoFormDoubling` commute with ring homomorphisms. -/
@[simp]
theorem map_orderTwoFormDoubling (f : R →+* S) (c : R) (w : R × R) :
    Prod.map f f (orderTwoFormDoubling c w) = orderTwoFormDoubling (f c) (Prod.map f f w) := by
  ext <;> simp only [Prod.map_fst, Prod.map_snd, orderTwoFormDoubling_fst, orderTwoFormDoubling_snd,
    map_pow, map_sub, map_mul, map_add, map_ofNat]

/-- The iterates of {name}`orderTwoFormDoubling` commute with ring homomorphisms. -/
theorem map_iterate_orderTwoFormDoubling (f : R →+* S) (c : R) (w : R × R) (j : ℕ) :
    Prod.map f f ((orderTwoFormDoubling c)^[j] w) =
      (orderTwoFormDoubling (f c))^[j] (Prod.map f f w) :=
  Function.Semiconj.iterate_right (map_orderTwoFormDoubling f c) j w

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- The quartic doubling forms {lean}`orderTwoFormDoubling c` are homogeneous of degree $`4`. -/
theorem orderTwoFormDoubling_smul (c a : R) (w : R × R) :
    orderTwoFormDoubling c (a • w) = a ^ 4 • orderTwoFormDoubling c w := by
  ext <;> simp only [orderTwoFormDoubling_fst, orderTwoFormDoubling_snd, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

/-- On $`(x, 1)`, the quartic doubling forms are the values at {lean}`x` of the duplication
polynomials $`\Phi 2` and {name}`WeierstrassCurve.ΨSq` $`2` of the Weierstrass curve
{lean}`orderTwoForm c`, so {lean}`orderTwoFormDoubling c` is their homogenisation. -/
theorem orderTwoFormDoubling_eq_eval_Φ_ΨSq (c x : R) :
    orderTwoFormDoubling c (x, 1) =
      (((orderTwoForm c).Φ 2).eval x, ((orderTwoForm c).ΨSq 2).eval x) := by
  ext
  · simp only [orderTwoFormDoubling_fst, Φ_two, orderTwoForm_b₄, orderTwoForm_b₆,
      orderTwoForm_b₈]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring
  · simp only [orderTwoFormDoubling_snd, ΨSq_two, Ψ₂Sq, orderTwoForm_b₂, orderTwoForm_b₄,
      orderTwoForm_b₆]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring

/-- The {name}`j`-th iterate of {lean}`orderTwoFormDoubling c` is homogeneous of degree $`4^j`. -/
theorem iterate_orderTwoFormDoubling_smul (c a : R) (w : R × R) (j : ℕ) :
    (orderTwoFormDoubling c)^[j] (a • w) = a ^ (4 ^ j) • (orderTwoFormDoubling c)^[j] w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, orderTwoFormDoubling_smul,
      ← pow_mul, pow_succ]

/-- Over a commutative ring without zero divisors with $`c^4 - 64 \ne 0`, the two quartic doubling
forms have no common zero other than $`0`. -/
theorem eq_zero_of_orderTwoFormDoubling_eq_zero [NoZeroDivisors R] {c : R} (hc : c ^ 4 - 64 ≠ 0)
    {w : R × R} (h : orderTwoFormDoubling c w = 0) : w = 0 := by
  obtain ⟨w₀, w₁⟩ := w
  have h₀ : (w₀ ^ 2 - w₁ ^ 2) ^ 2 = 0 := congrArg Prod.fst h
  have h₁ : w₀ * w₁ * (4 * w₀ ^ 2 + c ^ 2 * w₀ * w₁ + 4 * w₁ ^ 2) = 0 := congrArg Prod.snd h
  have hprod : (8 + c ^ 2) * (8 - c ^ 2) ≠ 0 := fun h0 ↦ hc (by linear_combination -h0)
  obtain rfl | rfl : w₁ = w₀ ∨ w₁ = -w₀ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₀)).symm
  · have hfour : (8 + c ^ 2) * w₁ ^ 4 = 0 := by linear_combination h₁
    simpa [left_ne_zero_of_mul hprod] using hfour
  · have hfour : (8 - c ^ 2) * w₀ ^ 4 = 0 := by linear_combination -h₁
    simpa [right_ne_zero_of_mul hprod] using hfour

end CommRing

end WeierstrassCurve
