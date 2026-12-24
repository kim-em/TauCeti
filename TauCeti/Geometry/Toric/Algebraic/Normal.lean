/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Hom
public import TauCeti.AlgebraicGeometry.MonoidAlgebra.Normal
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
import scripts.DocRoles

set_option doc.verso true

/-!
# Normality of toric coordinate rings, integral models, and affine toric schemes

Every pointed cone $`\sigma` in an integral lattice $`(N, V, i)` has a saturated dual semigroup
$`\operatorname{dualSemigroup}(hi, \sigma) \le \operatorname{Hom}(N, \mathbb{Z})`
({name}`TauCeti.Toric.nsmulSaturated_dualSemigroup`), and the character group
$`\operatorname{Hom}(N, \mathbb{Z})` is torsion-free over $`\mathbb{Z}`
({name}`TauCeti.AddMonoidHom.instModuleIsTorsionFree`). Together with
{module}`TauCeti.Algebra.Group.UniqueProds.TorsionFree` and
{name}`AddSubmonoid.NSMulSaturated.isIntegrallyClosed_addMonoidAlgebra`, this shows that the
dual-semigroup algebra
$`\operatorname{AddMonoidAlgebra}(R, \operatorname{dualSemigroup}(hi, \sigma))` over any integrally
closed domain $`R` is an integrally closed domain, with no rationality, salience, or
finite-generation hypothesis on $`\sigma`.

Specializing to $`R = \mathbb{Z}` and $`R = \mathbb{C}` shows that:

* the integral dual-semigroup model
  $`\operatorname{addMonoidAlgebraIntegralModel}(\operatorname{dualSemigroup}(hi, \sigma))` is a
  normal scheme;
* the complex coordinate ring $`\operatorname{affineCoordinateRing}(hi, \sigma)` is an integrally
  closed domain and its spectrum $`\operatorname{affineToricScheme}(hi, \sigma)` (the complex base
  change of the integral model) is a normal scheme.

For normality of the glued toric scheme of a finite fan, see
{module -checked}`TauCeti.Geometry.Toric.Algebraic.Fan.Normal`.

## Main declarations

* {forward}`TauCeti.Toric.isIntegrallyClosed_addMonoidAlgebra_dualSemigroup`: over an integrally
  closed domain $`R`,
  $`\operatorname{AddMonoidAlgebra}(R, \operatorname{dualSemigroup}(hi, \sigma))` is integrally
  closed.
* {forward}`TauCeti.Toric.isIntegrallyClosed_affineCoordinateRing`:
  $`\operatorname{affineCoordinateRing}(hi, \sigma)` is integrally closed.
* {forward}`TauCeti.Toric.isNormalScheme_addMonoidAlgebraIntegralModel_dualSemigroup`: the integral
  model of any cone's dual semigroup is a normal scheme.
* {forward}`TauCeti.Toric.isNormalScheme_affineToricScheme`: the native affine toric scheme of any
  cone is normal.

## References

* W. Fulton, _Introduction to Toric Varieties_, §2.1, Proposition (p. 29).
* D. Cox, J. Little and H. Schenck, _Toric Varieties_, Theorem 1.3.5.
-/

public section

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Over any integrally closed domain {lean}`R`, the dual-semigroup algebra of a cone is integrally
closed. -/
instance isIntegrallyClosed_addMonoidAlgebra_dualSemigroup (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsIntegrallyClosed (AddMonoidAlgebra R (dualSemigroup hi σ)) :=
  (nsmulSaturated_dualSemigroup hi σ).isIntegrallyClosed_addMonoidAlgebra

/-- The complex coordinate ring of the affine toric chart of any cone is integrally closed. -/
instance isIntegrallyClosed_affineCoordinateRing (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsIntegrallyClosed (affineCoordinateRing hi σ) :=
  IsIntegrallyClosed.of_equiv
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hi σ)).toRingEquiv

/-- The integral dual-semigroup model $`\operatorname{Spec} \mathbb{Z}[S_{\sigma}]` of any cone is a
normal scheme. -/
instance isNormalScheme_addMonoidAlgebraIntegralModel_dualSemigroup
    (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsNormalScheme (addMonoidAlgebraIntegralModel (dualSemigroup hi σ)) :=
  inferInstance

/-- The native affine toric scheme of any cone is normal. -/
instance isNormalScheme_affineToricScheme (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsNormalScheme (affineToricScheme hi σ) :=
  isNormalScheme_Spec (.of (affineCoordinateRing hi σ))

end TauCeti.Toric
