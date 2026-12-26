/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselization.IndEtale
public import TauCeti.RingTheory.Henselization.Local
public import TauCeti.RingTheory.Henselization.Residue
public import TauCeti.RingTheory.IsHenselization
import scripts.DocRoles

set_option doc.verso true

/-!
# The ordinary henselization as a recognised henselization

For a maximal ideal $`I` of a commutative ring $`R`, any surjective $`R`-algebra map from $`R / I`
onto a field $`L` composed with $`\operatorname{toQuotient}(I)`, an $`R`-algebra map from
$`\operatorname{algebra}(I)` to $`R / I` exhibits
{name (full := TauCeti.Henselization.algebra)}`Henselization.algebra` $`I` as a henselization of
$`R` at $`L`
({forward (full := TauCeti.Henselization.isHenselization_comp_toQuotient)}`isHenselization_comp_toQuotient`),
and any lift produced by {name (full := TauCeti.IsHenselization.lift)}`IsHenselization.lift` out of
$`\operatorname{algebra}(I)` agrees with
{name (full := TauCeti.Henselization.lift)}`Henselization.lift`
({forward (full := TauCeti.Henselization.isHenselizationLift_eq_lift)}`isHenselizationLift_eq_lift`).

Specialising to a local ring $`R` and $`I = \operatorname{maximalIdeal}(R)`, the canonical residue
map
{name (full := TauCeti.Henselization.toResidueField)}`toResidueField` $`R`, an $`R`-algebra map
$`\operatorname{algebra}(\operatorname{maximalIdeal}(R)) \to_{a[R]} \operatorname{ResidueField}(R)`,
is an instance of
{name}`TauCeti.IsHenselization`
({forward (full := TauCeti.Henselization.isHenselization_toResidueField)}`isHenselization_toResidueField`)
whose induced residue-field equivalence agrees with
{name (full := TauCeti.Henselization.residueFieldEquiv)}`residueFieldEquiv` $`R`, inverted (symm)
({forward (full := TauCeti.Henselization.isHenselizationResidueFieldEquiv_toResidueField)}`isHenselizationResidueFieldEquiv_toResidueField`).
When $`R` is already Henselian local, the recognition isomorphism
{name (full := TauCeti.IsHenselization.algEquiv)}`IsHenselization.algEquiv` agrees with
{name (full := TauCeti.Henselization.algEquivOfHenselianRing)}`Henselization.algEquivOfHenselianRing`
({forward (full := TauCeti.Henselization.algEquiv_toResidueField_eq)}`algEquiv_toResidueField_eq`).

## Main declarations

* {forward}`TauCeti.Henselization.isHenselization_comp_toQuotient`: for a maximal ideal $`I`,
  composing $`\operatorname{toQuotient}(I)` with a surjective $`R`-algebra map onto a field gives an
  {name (full := TauCeti.IsHenselization)}`IsHenselization`.
* {forward}`TauCeti.Henselization.isHenselizationLift_eq_lift`: lifts out of
  $`\operatorname{algebra}(I)` produced by
  {name (full := TauCeti.IsHenselization.lift)}`IsHenselization.lift` agree with
  {name (full := TauCeti.Henselization.lift)}`Henselization.lift`.
* {forward}`TauCeti.Henselization.isHenselization_toResidueField`:
  $`\operatorname{toResidueField}(R)` satisfies
  {name (full := TauCeti.IsHenselization)}`IsHenselization`.
* {forward}`TauCeti.Henselization.isHenselizationResidueFieldEquiv_toResidueField`: reconciles
  {name (full := TauCeti.IsHenselization.residueFieldEquiv)}`IsHenselization.residueFieldEquiv` of
  {name (full := TauCeti.Henselization.toResidueField)}`toResidueField` $`R` with
  {name (full := TauCeti.Henselization.residueFieldEquiv)}`residueFieldEquiv` $`R`, inverted (symm).
* {forward}`TauCeti.Henselization.algEquiv_toResidueField_eq`: for a Henselian local ring $`R`, the
  recognition isomorphism
  {name (full := TauCeti.IsHenselization.algEquiv)}`IsHenselization.algEquiv` agrees with
  {name (full := TauCeti.Henselization.algEquivOfHenselianRing)}`algEquivOfHenselianRing`.

## References

* [Stacks Project, Definition 10.155.3 (04GQ)](https://stacks.math.columbia.edu/tag/04GQ)
* [Stacks Project, Lemma 15.12.3 (0A03)](https://stacks.math.columbia.edu/tag/0A03)
-/

public section

open IsLocalRing

universe u v w

namespace TauCeti.Henselization

section Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- When {lean}`I` is a maximal ideal of {lean}`R` and {lean}`φ : R ⧸ I →ₐ[R] L` is a surjective
{lean}`R`-algebra map onto a field {lean}`L`, the composite {lean}`φ ∘ toQuotient I` exhibits
{lean}`algebra I` as a henselization of {lean}`R` at {lean}`L`. -/
theorem isHenselization_comp_toQuotient [I.IsMaximal] {L : Type w} [Field L] [Algebra R L]
    (φ : (R ⧸ I) →ₐ[R] L) (hφ : Function.Surjective φ) :
    IsHenselization (φ.comp (toQuotient I)) where
  henselianLocalRing := inferInstance
  indEtale := inferInstance
  surjective := hφ.comp (toQuotient_surjective I)

variable {I} in
/-- Whenever a Henselian local {lean}`R`-algebra {lean}`S` carries {lean}`I.map (algebraMap R S)`
into {lean}`maximalIdeal S`, the map {lean}`IsHenselization.lift ψ hχ` out of {lean}`algebra I`
agrees with {name}`Henselization.lift`. -/
theorem isHenselizationLift_eq_lift {S : Type v} {L : Type w} [CommRing S] [Algebra R S]
    [HenselianLocalRing S] [Field L] [Algebra R L]
    (hIS : I.map (algebraMap R S) ≤ maximalIdeal S)
    (ψ : algebra I →ₐ[R] L) {χ : S →ₐ[R] L} (hχ : Function.Surjective χ) :
    IsHenselization.lift ψ hχ = lift hIS :=
  eq_lift hIS _

end Ideal

section IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- For any local ring {lean}`R`, the henselization {lean}`algebra (maximalIdeal R)` equipped with
{lean}`toResidueField R` is a henselization of {lean}`R` at {lean}`ResidueField R` in the sense of
{name}`TauCeti.IsHenselization`. -/
@[stacks 04GQ "ordinary henselization of a local ring"]
instance isHenselization_toResidueField : IsHenselization (toResidueField R) where
  henselianLocalRing := inferInstance
  indEtale := inferInstance
  surjective := toResidueField_surjective R

/-- The residue-field equivalence {lean}`IsHenselization.residueFieldEquiv (toResidueField R)`
agrees with {lean}`(residueFieldEquiv R).symm`. -/
@[simp]
theorem isHenselizationResidueFieldEquiv_toResidueField :
    IsHenselization.residueFieldEquiv (toResidueField R) = (residueFieldEquiv R).symm :=
  AlgEquiv.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective x
    simp

end IsLocalRing

/-- If {lean}`R` is already a Henselian local ring, the recognition isomorphism
{name}`IsHenselization.algEquiv` comparing {lean}`toResidueField R` with
{lean}`Algebra.ofId R (ResidueField R)` agrees with
{lean}`algEquivOfHenselianRing (maximalIdeal R)`. -/
theorem algEquiv_toResidueField_eq (R : Type u) [CommRing R] [HenselianLocalRing R] :
    IsHenselization.algEquiv (toResidueField R) (Algebra.ofId R (ResidueField R)) =
      algEquivOfHenselianRing (maximalIdeal R) :=
  (IsHenselization.eq_algEquiv (eq_toResidueField R _)).symm

end TauCeti.Henselization
