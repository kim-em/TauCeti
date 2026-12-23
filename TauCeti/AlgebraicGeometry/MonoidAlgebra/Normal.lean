/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.MonoidAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import scripts.DocRoles

set_option doc.verso true

/-!
# Normality of affine semigroup schemes and their integral models

For an additive submonoid $`S` of a torsion-free abelian group $`G` and an integral domain $`R`,
$`\operatorname{AddMonoidAlgebra}(R, S)` is a domain, so
$`\operatorname{Spec}(\operatorname{AddMonoidAlgebra}(R, S))` is a normal scheme exactly when
$`\operatorname{AddMonoidAlgebra}(R, S)` is integrally closed
({name}`TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff`). Combining this with
{name (full := TauCeti.AddMonoidAlgebra.isIntegrallyClosed_iff_isIntegrallyClosed_and_nsmulSaturation_inf_closure_eq)}`isIntegrallyClosed_iff_isIntegrallyClosed_and_nsmulSaturation_inf_closure_eq`
in the TauCeti.AddMonoidAlgebra namespace characterizes normality of affine semigroup schemes and of
their integral models
$`\operatorname{addMonoidAlgebraIntegralModel}(S) = \operatorname{Spec}(\operatorname{AddMonoidAlgebra}(\mathbb{Z}, S))`
in terms of saturation inside {name}`AddSubgroup.closure` of $`S`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.isNormalScheme_addMonoidAlgebraIntegralModel`: the integral
  model $`\operatorname{addMonoidAlgebraIntegralModel}(S)` is a normal scheme whenever
  {forward_lean}`AddMonoidAlgebra ℤ S` is an integrally closed domain.
* {forward}`TauCeti.AlgebraicGeometry.isNormalScheme_Spec_addMonoidAlgebra_iff`: over an integral
  domain $`R`, $`\operatorname{Spec}(\operatorname{AddMonoidAlgebra}(R, S))` is normal iff $`R` is
  integrally closed and $`S` is saturated inside {name}`AddSubgroup.closure` of $`S`.
* {forward}`TauCeti.AlgebraicGeometry.isNormalScheme_Spec_addMonoidAlgebra_of_nsmulSaturated`: when
  $`R` is an integrally closed domain and $`S` is saturated in $`G`,
  $`\operatorname{Spec}(\operatorname{AddMonoidAlgebra}(R, S))` is normal.
* {forward}`TauCeti.AlgebraicGeometry.isNormalScheme_addMonoidAlgebraIntegralModel_iff`: the
  integral model $`\operatorname{addMonoidAlgebraIntegralModel}(S)` is normal iff $`S` is saturated
  inside {name}`AddSubgroup.closure` of $`S`.
* {forward}`TauCeti.AlgebraicGeometry.isNormalScheme_addMonoidAlgebraIntegralModel_of_nsmulSaturated`:
  when $`S` is saturated in $`G`, $`\operatorname{addMonoidAlgebraIntegralModel}(S)` is a normal
  scheme.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

/-- The integral affine semigroup model $`\operatorname{Spec} \mathbb{Z}[S]` of a commutative
additive monoid {lean}`S` whose integral monoid algebra $`\mathbb{Z}[S]` is an integrally closed
domain is a normal scheme. -/
instance isNormalScheme_addMonoidAlgebraIntegralModel (S : Type*) [AddCommMonoid S]
    [IsDomain (AddMonoidAlgebra ℤ S)] [IsIntegrallyClosed (AddMonoidAlgebra ℤ S)] :
    IsNormalScheme (addMonoidAlgebraIntegralModel S) := by
  rw [addMonoidAlgebraIntegralModel_def]
  exact isNormalScheme_Spec (.of (AddMonoidAlgebra ℤ S))

variable {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]

/-- Over an integral domain {lean}`R`, the affine semigroup scheme $`\operatorname{Spec} R[S]` of a
submonoid {lean}`S` of a torsion-free abelian group {lean}`G` is normal if and only if {lean}`R` is
integrally closed and {lean}`S` is saturated inside the subgroup {name}`AddSubgroup.closure` of $`S`
it generates. -/
theorem isNormalScheme_Spec_addMonoidAlgebra_iff (R : Type*) [CommRing R] [IsDomain R]
    (S : AddSubmonoid G) :
    IsNormalScheme (Spec (.of (AddMonoidAlgebra R S))) ↔
      IsIntegrallyClosed R ∧
        S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid = S :=
  (isNormalScheme_Spec_iff (.of (AddMonoidAlgebra R S))).trans
    AddMonoidAlgebra.isIntegrallyClosed_iff_isIntegrallyClosed_and_nsmulSaturation_inf_closure_eq

/-- Over an integrally closed domain {lean}`R`, the affine semigroup scheme
$`\operatorname{Spec} R[S]` of a saturated submonoid {lean}`S` of a torsion-free abelian group
{lean}`G` is normal. -/
theorem isNormalScheme_Spec_addMonoidAlgebra_of_nsmulSaturated (R : Type*) [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] {S : AddSubmonoid G} (hS : S.NSMulSaturated) :
    IsNormalScheme (Spec (.of (AddMonoidAlgebra R S))) :=
  have := hS.isIntegrallyClosed_addMonoidAlgebra (R := R)
  inferInstance

/-- The integral affine semigroup model $`\operatorname{Spec} \mathbb{Z}[S]` of a submonoid
{lean}`S` of a torsion-free abelian group {lean}`G` is normal if and only if {lean}`S` is saturated
inside {name}`AddSubgroup.closure` of $`S`. -/
theorem isNormalScheme_addMonoidAlgebraIntegralModel_iff (S : AddSubmonoid G) :
    IsNormalScheme (addMonoidAlgebraIntegralModel S) ↔
      S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid = S := by
  rw [addMonoidAlgebraIntegralModel_def, isNormalScheme_Spec_iff]
  exact
    AddMonoidAlgebra.isIntegrallyClosed_iff_nsmulSaturation_inf_closure_eq_of_isIntegrallyClosed

/-- The integral affine semigroup model $`\operatorname{Spec} \mathbb{Z}[S]` of a saturated
submonoid {lean}`S` of a torsion-free abelian group {lean}`G` is a normal scheme. -/
theorem isNormalScheme_addMonoidAlgebraIntegralModel_of_nsmulSaturated {S : AddSubmonoid G}
    (hS : S.NSMulSaturated) :
    IsNormalScheme (addMonoidAlgebraIntegralModel S) :=
  have := hS.isIntegrallyClosed_addMonoidAlgebra (R := ℤ)
  inferInstance

end TauCeti.AlgebraicGeometry
