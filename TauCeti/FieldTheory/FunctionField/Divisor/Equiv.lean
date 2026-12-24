/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Congr
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisor class groups under semilinear field isomorphisms

Let $`\tau : F \simeq_{+*} F'` be an isomorphism of function fields carrying the constants $`k` onto
$`k'` along $`\sigma : k \simeq_{+*} k'`. It transports places
({name (full := TauCeti.Place.equivOfRingEquiv)}`Place.equivOfRingEquiv`) and hence divisors, by
reindexing. This file shows that this transport preserves degrees and carries the divisor of a
function $`z` to the divisor of $`\tau z`. Consequently it carries principal divisors onto principal
divisors, and induces isomorphisms of the divisor class groups and of the degree-zero divisor class
groups $`\operatorname{Cl}^0(F) \simeq_{+} \operatorname{Cl}^0(F')`.

Isomorphic function fields therefore have isomorphic degree-zero divisor class groups, which is
how a class group computed for one model of a curve is transported to another model of it.

## Main declarations

* {forward (full := TauCeti.Divisor.degree_domCongr_equivOfRingEquiv)}`Divisor.degree_domCongr_equivOfRingEquiv`:
  $`\tau` preserves divisor degrees;
* {forward (full := TauCeti.Divisor.domCongr_equivOfRingEquiv_principal)}`Divisor.domCongr_equivOfRingEquiv_principal`:
  $`\tau` carries $`\operatorname{div}(z)` to $`\operatorname{div}(\tau(z))`;
* {forward (full := TauCeti.Divisor.classGroupEquivOfRingEquiv)}`Divisor.classGroupEquivOfRingEquiv`:
  the induced isomorphism $`\operatorname{Cl}(F) \simeq_{+} \operatorname{Cl}(F')`;
* {forward (full := TauCeti.Divisor.degreeZeroClassGroupEquivOfRingEquiv)}`Divisor.degreeZeroClassGroupEquivOfRingEquiv`:
  its restriction $`\operatorname{Cl}^0(F) \simeq_{+} \operatorname{Cl}^0(F')`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section I.4.
-/

public section

namespace TauCeti

namespace Divisor

open AlgebraicGeometry

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k F] [Algebra k' F']
variable (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
  (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')

-- Transport rules run before `Finsupp.domCongr_apply` expands the divisor reindexing.
/-- Transporting a divisor along a semilinear field isomorphism preserves its weighted degree. -/
@[simp↓]
theorem degree_domCongr_equivOfRingEquiv (D : Divisor k F) :
    degree (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) = degree D := by
  rw [degree_apply, degree_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  simp only [Place.degree_equivOfRingEquiv]

-- Transport rules run before `Finsupp.domCongr_apply` expands the divisor reindexing.
/-- *A semilinear field isomorphism transports principal divisors*: reindexing
$`\operatorname{div}(z)` along the induced bijection of places gives $`\operatorname{div}(\tau(z))`.
-/
@[simp↓]
theorem domCongr_equivOfRingEquiv_principal (z : Fˣ) :
    Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (principal hF z) =
      principal hF' (Units.map (τ : F →* F') z) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := (Place.equivOfRingEquiv σ τ h).surjective Q
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  rw [← WeilDivisor.coeff, ← WeilDivisor.coeff, coeff_principal, coeff_principal,
    Place.ord_equivOfRingEquiv, Units.coe_map, MonoidHom.coe_ofClass, RingEquiv.symm_apply_apply]

/-- The principal divisors of the order systems of places, transported along a semilinear field
isomorphism. -/
private theorem domCongr_equivOfRingEquiv_principalDivisor (z : Additive Fˣ) :
    Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) ((Place.orderSystem hF).principalDivisor z) =
      (Place.orderSystem hF').principalDivisor
        ((Units.mapEquiv (τ : F ≃* F')).toAdditive z) := by
  rw [principalDivisor_eq, principalDivisor_eq, domCongr_equivOfRingEquiv_principal σ τ h hF hF']
  -- The two mapped units agree on their underlying elements of `F'`.
  exact congrArg _ (Units.ext (by simp))

/-- *The divisor class groups of isomorphic function fields are isomorphic*: a semilinear field
isomorphism {lean}`τ` sends the class of $`D` to the class of its transport along the induced
bijection of places. -/
noncomputable def classGroupEquivOfRingEquiv :
    (Place.orderSystem hF).ClassGroup ≃+ (Place.orderSystem hF').ClassGroup :=
  WeilDivisor.OrderSystem.classGroupCongr (Place.equivOfRingEquiv σ τ h)
    (Units.mapEquiv (τ : F ≃* F')).toAdditive
    (domCongr_equivOfRingEquiv_principalDivisor σ τ h hF hF')

/-- {name}`classGroupEquivOfRingEquiv` sends the class of {lean}`D` to the class of its transport.
-/
@[simp]
theorem classGroupEquivOfRingEquiv_divisorClass (D : Divisor k F) :
    classGroupEquivOfRingEquiv σ τ h hF hF' ((Place.orderSystem hF).divisorClass D) =
      (Place.orderSystem hF').divisorClass (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) :=
  WeilDivisor.OrderSystem.classGroupCongr_divisorClass _ _ _ D

/-- The inverse of {name}`classGroupEquivOfRingEquiv` sends the class of {lean}`D` to the class of
its transport back along the induced bijection of places. -/
@[simp]
theorem classGroupEquivOfRingEquiv_symm_divisorClass (D : Divisor k' F') :
    (classGroupEquivOfRingEquiv σ τ h hF hF').symm ((Place.orderSystem hF').divisorClass D) =
      (Place.orderSystem hF).divisorClass
        (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h).symm D) :=
  WeilDivisor.OrderSystem.classGroupCongr_symm_divisorClass _ _ _ D

/-- {name}`classGroupEquivOfRingEquiv` preserves the degree of a divisor class. -/
@[simp]
theorem degreeClass_classGroupEquivOfRingEquiv (c : (Place.orderSystem hF).ClassGroup) :
    degreeClass hF' (classGroupEquivOfRingEquiv σ τ h hF hF' c) = degreeClass hF c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classGroupEquivOfRingEquiv_divisorClass, degreeClass_divisorClass, degreeClass_divisorClass,
    degree_domCongr_equivOfRingEquiv]

/-- *The degree-zero divisor class groups of isomorphic function fields are isomorphic*:
$`\operatorname{Cl}^0(F) \simeq_{+} \operatorname{Cl}^0(F')`, the restriction of
{name}`classGroupEquivOfRingEquiv`. -/
noncomputable def degreeZeroClassGroupEquivOfRingEquiv :
    (degreeClass hF).ker ≃+ (degreeClass hF').ker :=
  (AddEquiv.addSubgroupCongr (ker_degreeClass_eq_picZero hF)).trans <|
    (WeilDivisor.OrderSystem.picZeroCongr (Place.equivOfRingEquiv σ τ h)
      (Units.mapEquiv (τ : F ≃* F')).toAdditive
      (domCongr_equivOfRingEquiv_principalDivisor σ τ h hF hF') _ _
      (fun P ↦ by rw [Place.degree_equivOfRingEquiv])).trans
    (AddEquiv.addSubgroupCongr (ker_degreeClass_eq_picZero hF').symm)

/-- {name}`degreeZeroClassGroupEquivOfRingEquiv` is the restriction of
{name}`classGroupEquivOfRingEquiv`. -/
@[simp]
theorem coe_degreeZeroClassGroupEquivOfRingEquiv_apply (c : (degreeClass hF).ker) :
    (degreeZeroClassGroupEquivOfRingEquiv σ τ h hF hF' c : (Place.orderSystem hF').ClassGroup) =
      classGroupEquivOfRingEquiv σ τ h hF hF' c :=
  WeilDivisor.OrderSystem.coe_picZeroCongr_apply _ _ _ _ _ _ _

/-- The inverse of {name}`degreeZeroClassGroupEquivOfRingEquiv` is the restriction of the inverse of
{name}`classGroupEquivOfRingEquiv`. -/
@[simp]
theorem coe_degreeZeroClassGroupEquivOfRingEquiv_symm_apply (c : (degreeClass hF').ker) :
    ((degreeZeroClassGroupEquivOfRingEquiv σ τ h hF hF').symm c :
        (Place.orderSystem hF).ClassGroup) =
      (classGroupEquivOfRingEquiv σ τ h hF hF').symm c :=
  WeilDivisor.OrderSystem.coe_picZeroCongr_symm_apply _ _ _ _ _ _ _

end Divisor

end TauCeti
