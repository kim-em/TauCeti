/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# The endomorphism ring of the curve of a proper ideal

Let $`K` be an imaginary quadratic field, oriented by a non-real embedding $`\sigma`, a ring
homomorphism from $`K` to $`\mathbb{C}`, let $`O` be an order of $`K` and $`I` a proper fractional
ideal of $`O`, with lattice $`\sigma(I)` and complex elliptic curve $`E_I = \mathbb{C} / \sigma(I)`.
Every endomorphism of the Weierstrass curve $`E_I` is induced by $`z \mapsto \alpha z` for a unique
multiplier $`\alpha` of $`\sigma(I)` ({name}`PeriodPair.leftOrderEquivHom`), and the multipliers of
$`\sigma(I)` are $`\sigma(O)` ({name}`TauCeti.GlobalNumberFields.NumberFieldOrder.leftOrderEquiv`).
So the endomorphism ring of $`E_I` is $`O`
({forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.orderEquivHom`): $`E_I` has complex
multiplication by exactly $`O`, and $`x \in O` acts with degree $`|\sigma(x)|^2`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.orderEquivHom`: the ring isomorphism from
  $`O` to the endomorphism ring of $`E_I`, sending $`x` to the endomorphism induced by
  $`z \mapsto \sigma(x) z`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.pointMapHom_orderEquivHom`: on points, it is
  the analytic action {name}`TauCeti.GlobalNumberFields.NumberFieldOrder.orderEndRingHom`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.degree_orderEquivHom`: the endomorphism of
  $`x` has degree $`|\sigma(x)|^2`.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.1.
* D. A. Cox, _Primes of the Form x² + ny²_, 2nd ed., Wiley, 2013, §10.
-/

public noncomputable section

open TauCeti.Isogeny

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
  {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} {σ : K →+* ℂ}
  (hI : O.IsProperFractionalIdeal I) {L : PeriodPair} (hL : (L.lattice : Set ℂ) = σ '' I)

/-- *The endomorphism ring of the curve of a proper ideal is the order.* For a proper fractional
ideal {lean}`I` of {lean}`O` and a period pair with lattice $`\sigma(I)`, the element $`x \in O`
corresponds to the endomorphism of $`E_I` induced by $`z \mapsto \sigma(x) z`. -/
def orderEquivHom :
    O.toSubalgebra ≃+* Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine :=
  (leftOrderEquiv hI hL).toRingEquiv.trans L.leftOrderEquivHom

/-- The endomorphism of $`x \in O` is the endomorphism of the multiplier {lean}`σ x` of
$`\sigma(I)`. -/
theorem orderEquivHom_apply (x : O.toSubalgebra) :
    orderEquivHom hI hL x = L.leftOrderEquivHom (leftOrderEquiv hI hL x) :=
  (rfl)

/-- The endomorphism of $`x \in O` sends $`P(z)` to $`P(\sigma(x) z)`. -/
@[simp]
theorem pointMap_orderEquivHom_weierstrassPoint (x : O.toSubalgebra) (z : ℂ) :
    (orderEquivHom hI hL x).pointMap (L.weierstrassPoint z) = L.weierstrassPoint (σ x * z) := by
  rw [orderEquivHom_apply, PeriodPair.pointMap_leftOrderEquivHom_weierstrassPoint,
    coe_leftOrderEquiv]

/-- On points, the endomorphism of $`x \in O` is the analytic action {name}`orderEndRingHom` of
{lean}`x`. -/
@[simp]
theorem pointMapHom_orderEquivHom (x : O.toSubalgebra) :
    (orderEquivHom hI hL x).pointMapHom = orderEndRingHom hL x :=
  L.pointHom_ext fun z ↦ by
    rw [Hom.pointMapHom_apply, pointMap_orderEquivHom_weierstrassPoint]
    exact (orderEndRingHom_weierstrassPoint hL x z).symm

/-- The endomorphism of $`x \in O` has degree $`|\sigma(x)|^2`. -/
theorem degree_orderEquivHom (x : O.toSubalgebra) :
    ((orderEquivHom hI hL x).degree : ℝ) = Complex.normSq (σ x) := by
  rw [orderEquivHom_apply, PeriodPair.degree_leftOrderEquivHom, coe_leftOrderEquiv]

end TauCeti.GlobalNumberFields.NumberFieldOrder
