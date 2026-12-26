/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselization.IsHenselization
public import TauCeti.RingTheory.StrictHenselization.Equiv
public import TauCeti.RingTheory.StrictHenselization.Field
public import TauCeti.RingTheory.StrictHenselization.FromHenselization
public import TauCeti.RingTheory.StrictHenselization.Henselian
public import TauCeti.RingTheory.StrictHenselization.IndEtale
public import TauCeti.RingTheory.StrictHenselization.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognising the strict henselization

For any commutative ring $`R` and field $`\Omega` with an $`R`-algebra structure, the colimit
{name (full := TauCeti.StrictHenselization.algebra)}`StrictHenselization.algebra` of
$`\Omega`-pointed étale neighbourhoods is already a Henselian
local ring
({name (full := TauCeti.StrictHenselization.henselianLocalRing)}`StrictHenselization.henselianLocalRing`)
and ind-étale over $`R`
({name (full := TauCeti.StrictHenselization.indEtale)}`StrictHenselization.indEtale`). Consequently,
$`\operatorname{toTarget}(R, \Omega)`, an $`R`-algebra map from $`\operatorname{algebra}(R, \Omega)`
to $`\Omega`, satisfies {name}`TauCeti.IsHenselization` if and only if
$`\operatorname{toTarget}(R, \Omega)` is surjective
({forward (full := TauCeti.StrictHenselization.isHenselization_iff_surjective)}`isHenselization_iff_surjective`).

In particular:

* For a local ring $`R` and a separable algebraic extension $`\Omega` of
  $`\operatorname{ResidueField}(R)` (such as a separable closure),
  $`\operatorname{toTarget}(R, \Omega)` is a henselization of $`R` at $`\Omega`
  ({forward (full := TauCeti.StrictHenselization.isHenselization)}`isHenselization`, registered as a
  typeclass instance).
* For a field $`K` and a separable algebraic extension $`\Omega` of $`K`,
  $`\operatorname{toTarget}(K, \Omega)` is a henselization of $`K` at $`\Omega`
  ({forward (full := TauCeti.StrictHenselization.isHenselization_of_field)}`isHenselization_of_field`,
  registered as a typeclass instance).
* Whenever $`\operatorname{algebraMap}(R, \Omega)` is surjective — in particular for a local ring
  $`R` and an $`R`-algebra isomorphism $`e` from $`\Omega` to $`\operatorname{ResidueField}(R)` —
  $`\operatorname{toTarget}(R, \Omega)` is a henselization of $`R` at $`\Omega`
  ({forward (full := TauCeti.StrictHenselization.isHenselization_of_algebraMap_surjective)}`isHenselization_of_algebraMap_surjective`,
  {forward (full := TauCeti.StrictHenselization.isHenselization_of_residueFieldEquiv)}`isHenselization_of_residueFieldEquiv`).

This file also reconciles the abstract maps produced by {name}`TauCeti.IsHenselization` with the
explicit pointed-colimit maps:

* {forward (full := TauCeti.StrictHenselization.isHenselizationLift_toTarget_eq)}`isHenselizationLift_toTarget_eq`
  and
  {forward (full := TauCeti.StrictHenselization.isHenselizationLift_toTarget_eq_lift)}`isHenselizationLift_toTarget_eq_lift`:
  lifting $`\operatorname{toTarget}(R, \Omega)` into a Henselian local ring $`B` along a surjective
  map $`\chi` from $`B` to $`\Omega` of $`R`-algebras agrees with
  {name (full := TauCeti.StrictHenselization.lift)}`StrictHenselization.lift` for any
  compatible $`R`-algebra map $`\operatorname{pointMap}` from $`\Omega` to
  $`\operatorname{ResidueField}(B)`, and in particular along the inverse of
  {name (full := TauCeti.residueFieldAlgEquivOfSurjective)}`residueFieldAlgEquivOfSurjective`
  applied to $`h\chi`.
* {forward (full := TauCeti.StrictHenselization.isHenselizationLift_eq_fromHenselization)}`isHenselizationLift_eq_fromHenselization`:
  any lift produced by {name (full := TauCeti.IsHenselization.lift)}`IsHenselization.lift` out of
  the ordinary henselization
  {name (full := TauCeti.Henselization.algebra)}`Henselization.algebra` of $`R` at its maximal ideal
  into $`\operatorname{algebra}(R, \Omega)` agrees with
  $`\operatorname{fromHenselization}(R, \Omega)`.
* {forward (full := TauCeti.StrictHenselization.bijective_fromHenselization_of_algebraMap_surjective)}`bijective_fromHenselization_of_algebraMap_surjective`,
  {forward (full := TauCeti.StrictHenselization.bijective_fromHenselization_of_residueFieldEquiv)}`bijective_fromHenselization_of_residueFieldEquiv`,
  and
  {forward (full := TauCeti.StrictHenselization.fromHenselizationAlgEquiv)}`fromHenselizationAlgEquiv`:
  when $`\operatorname{algebraMap}(R, \Omega)` is surjective (in particular when $`\Omega` is
  $`R`-isomorphic to {name}`IsLocalRing.ResidueField` of $`R`, and for
  $`\Omega = \operatorname{ResidueField}(R)` itself), both the ordinary henselization and the
  $`\Omega`-pointed étale colimit are henselizations at the same point, so
  $`\operatorname{fromHenselization}(R, \Omega)` is bijective and identifies the unpointed and
  pointed colimits.

## References

* [Stacks Project, Lemma 10.155.2 (04GP)](https://stacks.math.columbia.edu/tag/04GP)
* [Stacks Project, Definition 10.155.3 (04GQ)](https://stacks.math.columbia.edu/tag/04GQ)
* [Stacks Project, Lemma 10.155.11 (04GW)](https://stacks.math.columbia.edu/tag/04GW)
* [Stacks Project, Lemma 10.154.7 (08HT)](https://stacks.math.columbia.edu/tag/08HT)
-/

public section

open IsLocalRing

universe u v

namespace TauCeti.StrictHenselization

section Surjective

variable (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω]

/-- Because {lean}`algebra R Ω` is always Henselian local and ind-étale over {lean}`R` when
{lean}`Ω` is a field, {lean}`toTarget R Ω` satisfies {name}`IsHenselization` if and only if
{lean}`toTarget R Ω` is surjective. -/
theorem isHenselization_iff_surjective :
    IsHenselization (toTarget R Ω) ↔ Function.Surjective (toTarget R Ω) :=
  ⟨fun h ↦ h.surjective, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- Constructor for {lean}`IsHenselization (toTarget R Ω)` from surjectivity of
{lean}`toTarget R Ω`, with no local-ring assumption on {lean}`R`. -/
theorem isHenselization_of_surjective {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
    (h : Function.Surjective (toTarget R Ω)) : IsHenselization (toTarget R Ω) :=
  (isHenselization_iff_surjective R Ω).mpr h

/-- Whenever {lean}`algebraMap R Ω` is surjective onto the field {lean}`Ω` (with no local-ring
assumption on {lean}`R`), {lean}`toTarget R Ω` is surjective and hence a henselization of {lean}`R`
at {lean}`Ω`. -/
theorem isHenselization_of_algebraMap_surjective {R Ω : Type u} [CommRing R] [Field Ω]
    [Algebra R Ω] (h : Function.Surjective (algebraMap R Ω)) :
    IsHenselization (toTarget R Ω) :=
  isHenselization_of_surjective fun y ↦
    let ⟨r, hr⟩ := h y
    ⟨algebraMap R (algebra R Ω) r, ((toTarget R Ω).commutes r).trans hr⟩

/-- Lifting {lean}`toTarget R Ω` into a Henselian local {lean}`R`-algebra {lean}`B` along a
surjective {lean}`R`-algebra map {lean}`χ : B →ₐ[R] Ω` agrees with
{lean}`StrictHenselization.lift R Ω pointMap` for any {lean}`pointMap : Ω →ₐ[R] ResidueField B`
sending $`\chi b` to $`\operatorname{residue}(B, b)`. -/
theorem isHenselizationLift_toTarget_eq {B : Type v} [CommRing B] [Algebra R B]
    [HenselianLocalRing B] {χ : B →ₐ[R] Ω} (hχ : Function.Surjective χ)
    (pointMap : Ω →ₐ[R] ResidueField B) (hpoint : ∀ b : B, pointMap (χ b) = residue B b) :
    IsHenselization.lift (toTarget R Ω) hχ = lift R Ω pointMap := by
  symm
  refine IsHenselization.eq_lift hχ (AlgHom.ext fun x ↦ ?_)
  exact RingHom.injective pointMap.toRingHom ((hpoint _).trans (residue_lift R Ω pointMap x))

/-- Lifting {lean}`toTarget R Ω` into a Henselian local {lean}`R`-algebra {lean}`B` along a
surjective {lean}`R`-algebra map {lean}`χ : B →ₐ[R] Ω` via {name}`IsHenselization.lift` agrees with
{lean}`lift R Ω (residueFieldAlgEquivOfSurjective hχ).symm.toAlgHom`. -/
theorem isHenselizationLift_toTarget_eq_lift {B : Type v} [CommRing B] [Algebra R B]
    [HenselianLocalRing B] {χ : B →ₐ[R] Ω} (hχ : Function.Surjective χ) :
    IsHenselization.lift (toTarget R Ω) hχ =
      lift R Ω (residueFieldAlgEquivOfSurjective hχ).symm.toAlgHom :=
  isHenselizationLift_toTarget_eq R Ω hχ _
    (residueFieldAlgEquivOfSurjective_symm_apply hχ)

end Surjective

section LocalBase

/-- For a local ring {lean}`R` and a separable algebraic extension {lean}`Ω` of its residue field,
in particular a separable closure, the colimit of pointed étale neighbourhoods with its map
{name}`toTarget` is a henselization of {lean}`R` at $`R \to \Omega`, Stacks, Lemma 10.155.2 (04GP)
with Lemma 10.155.11 (04GW). -/
@[stacks 04GP "(2), (5) and ind-étale, recognition form"]
theorem isHenselization {R Ω : Type u} [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [Algebra (ResidueField R) Ω]
    [IsScalarTower R (ResidueField R) Ω]
    [Algebra.IsSeparable (ResidueField R) Ω] :
    IsHenselization (toTarget R Ω) :=
  isHenselization_of_surjective (toTarget_surjective R Ω)

attribute [instance] isHenselization

/-- The residue-field equivalence {lean}`IsHenselization.residueFieldEquiv (toTarget R Ω)` agrees
with {lean}`StrictHenselization.residueFieldEquiv R Ω`. -/
@[simp]
theorem isHenselizationResidueFieldEquiv_toTarget (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [Algebra (ResidueField R) Ω]
    [IsScalarTower R (ResidueField R) Ω]
    [Algebra.IsSeparable (ResidueField R) Ω] :
    IsHenselization.residueFieldEquiv (toTarget R Ω) = residueFieldEquiv R Ω := by
  rw [IsHenselization.residueFieldEquiv_def, residueFieldEquiv_def]

/-- For a local ring {lean}`R` and a field {lean}`Ω` receiving a local map from {lean}`R`, any lift
out of the ordinary henselization {lean}`Henselization.algebra (maximalIdeal R)` into
{lean}`algebra R Ω` produced by {name}`IsHenselization.lift` equals {lean}`fromHenselization R Ω`.
-/
theorem isHenselizationLift_eq_fromHenselization (R Ω : Type u) {L : Type*} [CommRing R]
    [IsLocalRing R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] [Field L]
    [Algebra R L] (ψ : Henselization.algebra (maximalIdeal R) →ₐ[R] L)
    {χ : algebra R Ω →ₐ[R] L} (hχ : Function.Surjective χ) :
    IsHenselization.lift ψ hχ = fromHenselization R Ω :=
  eq_fromHenselization R Ω _

/-- Over a local ring {lean}`R`, an {lean}`R`-algebra isomorphism {lean}`e : Ω ≃ₐ[R] ResidueField R`
makes {lean}`toTarget R Ω` a henselization of {lean}`R` at {lean}`Ω`. -/
theorem isHenselization_of_residueFieldEquiv (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] (e : Ω ≃ₐ[R] ResidueField R) :
    IsHenselization (toTarget R Ω) :=
  isHenselization_of_algebraMap_surjective <| by
    simpa [Function.comp_def, ← ResidueField.algebraMap_eq] using
      e.symm.surjective.comp residue_surjective

/-- For a local ring {lean}`R` and a field {lean}`Ω` receiving a surjective local map from
{lean}`R`, the comparison {lean}`fromHenselization R Ω` from the ordinary henselization to the
{lean}`Ω`-pointed étale colimit is bijective: both are henselizations of {lean}`R` at {lean}`Ω`. -/
theorem bijective_fromHenselization_of_algebraMap_surjective {R Ω : Type u} [CommRing R]
    [IsLocalRing R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)]
    (h : Function.Surjective (algebraMap R Ω)) :
    Function.Bijective (fromHenselization R Ω) := by
  let e : ResidueField R ≃ₐ[R] Ω :=
    residueFieldAlgEquivOfSurjective (ψ := Algebra.ofId R Ω) h
  have : IsHenselization (toTarget R Ω) := isHenselization_of_algebraMap_surjective h
  have : IsHenselization (e.toAlgHom.comp (Henselization.toResidueField R)) :=
    (IsHenselization.algEquiv_comp_iff e (Henselization.toResidueField R)).mpr inferInstance
  refine IsHenselization.bijective_of_comp_eq
    (e.toAlgHom.comp (Henselization.toResidueField R)) (toTarget R Ω)
    (fromHenselization R Ω) ?_
  rw [toTarget_comp_fromHenselization]
  exact (Henselization.eq_lift (map_maximalIdeal_le (algebraMap R Ω)) _).symm

/-- For a local ring {lean}`R` and a field {lean}`Ω` receiving a local map from {lean}`R` together
with an {lean}`R`-algebra isomorphism {lean}`e : ResidueField R ≃ₐ[R] Ω`, the comparison
{lean}`fromHenselization R Ω` from the ordinary henselization to the {lean}`Ω`-pointed étale colimit
is bijective. -/
theorem bijective_fromHenselization_of_residueFieldEquiv (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] (e : ResidueField R ≃ₐ[R] Ω) :
    Function.Bijective (fromHenselization R Ω) :=
  bijective_fromHenselization_of_algebraMap_surjective <| by
    simpa [Function.comp_def, ← ResidueField.algebraMap_eq] using
      e.surjective.comp residue_surjective

/-- For any local ring {lean}`R`, the ordinary henselization
{lean}`Henselization.algebra (maximalIdeal R)` is canonically {lean}`R`-isomorphic to the
{lean}`ResidueField R`-pointed étale colimit {lean}`algebra R (ResidueField R)` via
{name}`IsHenselization.algEquiv`. -/
noncomputable def fromHenselizationAlgEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    Henselization.algebra (maximalIdeal R) ≃ₐ[R] algebra R (ResidueField R) :=
  IsHenselization.algEquiv (Henselization.toResidueField R) (toTarget R (ResidueField R))

/-- {lean}`fromHenselizationAlgEquiv R` unfolds to {name}`IsHenselization.algEquiv` between
{lean}`Henselization.toResidueField R` and {lean}`toTarget R (ResidueField R)`. -/
theorem fromHenselizationAlgEquiv_def (R : Type u) [CommRing R] [IsLocalRing R] :
    fromHenselizationAlgEquiv R =
      IsHenselization.algEquiv (Henselization.toResidueField R) (toTarget R (ResidueField R)) :=
  (rfl)

/-- The forward map of {lean}`fromHenselizationAlgEquiv R` is
{lean}`fromHenselization R (ResidueField R)`. -/
theorem toAlgHom_fromHenselizationAlgEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    (fromHenselizationAlgEquiv R).toAlgHom = fromHenselization R (ResidueField R) :=
  eq_fromHenselization R (ResidueField R) _

/-- The inverse map of {lean}`fromHenselizationAlgEquiv R` is {name}`StrictHenselization.lift` along
{lean}`Henselization.residueFieldEquiv R`. -/
theorem toAlgHom_fromHenselizationAlgEquiv_symm (R : Type u) [CommRing R] [IsLocalRing R] :
    (fromHenselizationAlgEquiv R).symm.toAlgHom =
      lift R (ResidueField R) (Henselization.residueFieldEquiv R).toAlgHom := by
  rw [fromHenselizationAlgEquiv_def, IsHenselization.algEquiv_symm,
    IsHenselization.toAlgHom_algEquiv, isHenselizationLift_toTarget_eq_lift,
    ← IsHenselization.residueFieldEquiv_def,
    Henselization.isHenselizationResidueFieldEquiv_toResidueField, AlgEquiv.symm_symm]

/-- Evaluating {lean}`toTarget R (ResidueField R)` on {lean}`fromHenselizationAlgEquiv R` recovers
{lean}`Henselization.toResidueField R`. -/
@[simp]
theorem toTarget_fromHenselizationAlgEquiv (R : Type u) [CommRing R] [IsLocalRing R]
    (x : Henselization.algebra (maximalIdeal R)) :
    toTarget R (ResidueField R) (fromHenselizationAlgEquiv R x) =
      Henselization.toResidueField R x :=
  IsHenselization.apply_algEquiv (Henselization.toResidueField R) (toTarget R (ResidueField R)) x

/-- Evaluating {lean}`Henselization.toResidueField R` on {lean}`(fromHenselizationAlgEquiv R).symm`
recovers {lean}`toTarget R (ResidueField R)`. -/
@[simp]
theorem toResidueField_fromHenselizationAlgEquiv_symm (R : Type u) [CommRing R] [IsLocalRing R]
    (x : algebra R (ResidueField R)) :
    Henselization.toResidueField R ((fromHenselizationAlgEquiv R).symm x) =
      toTarget R (ResidueField R) x := by
  rw [fromHenselizationAlgEquiv_def, IsHenselization.algEquiv_symm,
    IsHenselization.apply_algEquiv]

end LocalBase

section FieldAndHenselian

/-- Over a field {lean}`K`, for any separable algebraic extension $`\Omega / K`,
{lean}`toTarget K Ω` is a henselization of {lean}`K` at {lean}`Ω`. -/
instance isHenselization_of_field {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsSeparable K Ω] : IsHenselization (toTarget K Ω) :=
  isHenselization_of_surjective fun x ↦
    ⟨(algEquivOfField K Ω).symm x, toTarget_algEquivOfField_symm K Ω x⟩

/-- Over a field {lean}`K` and a separable algebraic extension $`\Omega / K`, lifting
{lean}`toTarget K Ω` along the identity of {lean}`Ω` via {name}`IsHenselization.lift` recovers
{lean}`algEquivOfField K Ω`. -/
theorem isHenselizationLift_toTarget_eq_algEquivOfField (K Ω : Type u) [Field K] [Field Ω]
    [Algebra K Ω] [Algebra.IsSeparable K Ω] :
    IsHenselization.lift (χ := AlgHom.id K Ω) (toTarget K Ω) Function.surjective_id =
      (algEquivOfField K Ω).toAlgHom := by
  symm
  exact IsHenselization.eq_lift _ (AlgHom.ext fun x ↦ by simp)

/-- Over a Henselian local ring {lean}`R` with {lean}`e : Ω ≃ₐ[R] ResidueField R`, lifting
{lean}`toTarget R Ω` into {lean}`R` along {lean}`e.symm ∘ residue R` via
{name}`IsHenselization.lift` recovers {lean}`algEquivOfResidueFieldEquiv R Ω e`. -/
theorem isHenselizationLift_toTarget_eq_algEquivOfResidueFieldEquiv (R Ω : Type u) [CommRing R]
    [HenselianLocalRing R] [Field Ω] [Algebra R Ω] (e : Ω ≃ₐ[R] ResidueField R) :
    IsHenselization.lift (χ := e.symm.toAlgHom.comp (Algebra.ofId R (ResidueField R)))
      (toTarget R Ω) (e.symm.surjective.comp residue_surjective) =
      (algEquivOfResidueFieldEquiv R Ω e).toAlgHom := by
  symm
  refine IsHenselization.eq_lift _ (AlgHom.ext fun x ↦ e.injective ?_)
  simp [ResidueField.algebraMap_eq]

end FieldAndHenselian

-- Typeclass synthesis checks for local bases and field bases.
example (R : Type u) [CommRing R] [IsLocalRing R] :
    IsHenselization (toTarget R (ResidueField R)) :=
  inferInstance

example (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω] :
    IsHenselization (toTarget K Ω) :=
  inferInstance

end TauCeti.StrictHenselization
