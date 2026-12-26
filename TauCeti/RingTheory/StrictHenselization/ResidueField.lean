/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
public import TauCeti.RingTheory.StrictHenselization.Henselian
public import TauCeti.RingTheory.Henselian.Strict
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.RingTheory.StrictHenselization.Etale
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue field of the strict henselization

Let $`\operatorname{algebra}(R, \Omega)` be the colimit of the pointed étale neighbourhoods of
$`(R, \Omega)` and {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget`, the
$`R`-algebra map $`\operatorname{algebra}(R, \Omega) \to \Omega` induced by their pointings. For
a local ring $`R` and a separable algebraic extension $`\Omega` of its residue field,
{forward_lean (ns := TauCeti.StrictHenselization)}`toTarget` is surjective
({name (full := TauCeti.StrictHenselization.toTarget_surjective)}`toTarget_surjective`) and its
kernel is the maximal ideal
({name (full := TauCeti.StrictHenselization.ker_toTarget_eq_maximalIdeal)}`ker_toTarget_eq_maximalIdeal`),
so {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget` identifies the residue field of
$`\operatorname{algebra}(R, \Omega)` with $`\Omega`
({forward (full := TauCeti.StrictHenselization.residueFieldEquiv)}`residueFieldEquiv`). This is
property (3) of Stacks, Tag 04GP: the residue field of the strict henselization of $`R` with respect
to a separable closure $`\Omega` of its residue field is $`\Omega`. In particular the strict
henselization is strictly henselian
({forward (full := TauCeti.StrictHenselization.isSepClosed_residueField)}`isSepClosed_residueField`,
{forward (full := TauCeti.StrictHenselization.isStrictlyHenselianLocalRing_algebra)}`isStrictlyHenselianLocalRing_algebra`):
it is a henselian local ring
({forward_lean (ns := TauCeti.StrictHenselization)}`henselianLocalRing`) with separably closed
residue field.

## Main results

* {forward}`TauCeti.StrictHenselization.residueFieldEquiv`: the residue field of
  $`\operatorname{algebra}(R, \Omega)` is $`\Omega`.
* {forward}`TauCeti.StrictHenselization.isSepClosed_residueField` and
  {forward}`TauCeti.StrictHenselization.isSepClosed_residueField_strictHenselization`: if $`\Omega`
  is moreover separably closed (in particular a separable closure of
  $`\operatorname{ResidueField}(R)`), then so is the residue field of
  $`\operatorname{algebra}(R, \Omega)`.
* {forward}`TauCeti.StrictHenselization.isStrictlyHenselianLocalRing_algebra`: when $`\Omega` is a
  separable closure of $`\operatorname{ResidueField}(R)`, $`\operatorname{algebra}(R, \Omega)` is
  strictly henselian.

## References

* [Stacks Project, Lemma 10.155.2](https://stacks.math.columbia.edu/tag/04GP), property (3).
-/

public section

open _root_.IsLocalRing

universe u

namespace TauCeti.StrictHenselization

section ResidueField

variable (R Ω : Type u) [CommRing R] [_root_.IsLocalRing R] [Field Ω] [Algebra R Ω]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
  [Algebra.IsSeparable (ResidueField R) Ω]

/-- The residue field of the colimit of pointed étale neighbourhoods is {lean}`Ω`, through the map
induced by {name}`toTarget`. For a separable closure {lean}`Ω` of the residue field of {lean}`R`,
this identifies the residue field of the strict henselization of {lean}`R` with {lean}`Ω`. -/
@[stacks 04GP "(3)"]
noncomputable def residueFieldEquiv : ResidueField (algebra R Ω) ≃ₐ[R] Ω :=
  residueFieldAlgEquivOfSurjective (toTarget_surjective R Ω)

/-- {lean}`residueFieldEquiv R Ω` is {name}`residueFieldAlgEquivOfSurjective` applied to
{lean}`toTarget_surjective R Ω`. -/
theorem residueFieldEquiv_def :
    residueFieldEquiv R Ω = residueFieldAlgEquivOfSurjective (toTarget_surjective R Ω) :=
  (rfl)

/-- {name}`residueFieldEquiv` sends the residue of {lean}`x` to {forward_lean}`toTarget x`. -/
@[simp]
theorem residueFieldEquiv_residue (x : algebra R Ω) :
    residueFieldEquiv R Ω (residue (algebra R Ω) x) = toTarget R Ω x :=
  residueFieldAlgEquivOfSurjective_residue (toTarget_surjective R Ω) x

/-- The inverse of {name}`residueFieldEquiv` sends {forward_lean}`toTarget x` to the residue of
{lean}`x`. -/
@[simp]
theorem residueFieldEquiv_symm_toTarget (x : algebra R Ω) :
    (residueFieldEquiv R Ω).symm (toTarget R Ω x) = residue (algebra R Ω) x :=
  residueFieldAlgEquivOfSurjective_symm_apply (toTarget_surjective R Ω) x

/-- If {lean}`Ω` is separably closed, so is the residue field of the colimit of pointed étale
neighbourhoods. Together with {name}`henselianLocalRing`, this says that the strict henselization of
a local ring with respect to a separable closure of its residue field is strictly henselian. -/
@[stacks 04GP "(3)"]
instance isSepClosed_residueField [IsSepClosed Ω] :
    IsSepClosed (ResidueField (algebra R Ω)) :=
  .of_ringEquiv (residueFieldEquiv R Ω).symm.toRingEquiv

end ResidueField

section SepClosure

variable (R Ω : Type u) [CommRing R] [_root_.IsLocalRing R] [Field Ω] [Algebra R Ω]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
  [IsSepClosure (ResidueField R) Ω]

/-- The residue field of the strict henselization of a local ring {lean}`R` with respect to a
separable closure {lean}`Ω` of {lean}`ResidueField R` is separably closed. Because Mathlib's
{name}`IsSepClosure.sep_closed` is not an instance, this supplies
{lean}`IsSepClosed (ResidueField (algebra R Ω))` directly from
{lean}`[IsSepClosure (ResidueField R) Ω]`. -/
@[stacks 04GP "(3)"]
instance isSepClosed_residueField_strictHenselization :
    IsSepClosed (ResidueField (algebra R Ω)) :=
  have : IsSepClosed Ω := IsSepClosure.sep_closed (ResidueField R)
  inferInstance

/-- The strict henselization of a local ring with respect to a separable closure {lean}`Ω` of its
residue field is strictly henselian. -/
@[stacks 04GP "(2)"]
instance isStrictlyHenselianLocalRing_algebra :
    IsStrictlyHenselianLocalRing (algebra R Ω) :=
  inferInstance

end SepClosure

end TauCeti.StrictHenselization
