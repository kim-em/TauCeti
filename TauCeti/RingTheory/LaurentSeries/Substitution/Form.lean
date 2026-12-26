/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.Coordinate
public import TauCeti.RingTheory.PowerSeries.Coordinate.Infinitesimal
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.SquareZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate changes acting on $`n`-forms on the punctured formal disc

Let $`R` be a commutative ring and $`n` an integer. An $`n`-form on the punctured formal disc over
$`R` is an expression $`f \, (dX)^n` with $`f \in R(\!(X)\!)`; the $`n`-forms are a free
$`R(\!(X)\!)`-module of rank one with generator $`(dX)^n`, and we identify $`f \, (dX)^n` with $`f`.
For $`n = 0` these are functions, for $`n = 1` differentials and for $`n = -1` vector fields. A
formal coordinate $`\varphi` (a series $`u X + \cdots` with $`u` a unit) pulls an $`n`-form back to

$`f \, (dX)^n \mapsto f(\varphi) \, (d\varphi)^n = f(\varphi) \, (\varphi')^n \, (dX)^n`.

The derivative $`\varphi'` is a unit of $`R[\![X]\!]`, since its constant coefficient is $`u`, so
this makes sense for every integer $`n` ({forward}`TauCeti.LaurentSeries.substFormEquiv` applied to
$`n` and $`\varphi`). By the chain rule
$`(\varphi \circ \psi)' = \varphi' (\psi) \psi'` the pullbacks compose contravariantly, like the
substitution automorphisms themselves: the pullback along $`\varphi \circ \psi` is the pullback
along $`\varphi` followed by the pullback along $`\psi`, a right action of the coordinate group. The
pullback is semilinear over the substitution $`f \mapsto f (\varphi)`, and the product of an
$`m`-form and an $`n`-form, an $`(m + n)`-form, is compatible with pullback. For $`n = 1` the
residue of the pullback is that of the form,
{name}`TauCeti.LaurentSeries.coeff_neg_one_substAlgEquiv_mul_derivative`.

Infinitesimally, a vector field $`a \, \partial_X` acts on $`n`-forms, and more generally on
$`c`-forms for any weight $`c \in R`, by the Lie derivative

$`L_a(f \, (dX)^c) = (a f' + c a' f) \, (dX)^c`

({forward}`TauCeti.LaurentSeries.lieDerivForm` applied to $`c` and $`a`). These operators represent
the Lie algebra of vector fields: $`[L_a, L_b] = L_{a b' - b a'}`, the bracket
$`[a \, \partial_X, b \, \partial_X] = (a b' - b a') \, \partial_X` of
{name}`LaurentSeries.lie_smul_laurentSeriesDerivation`. The Lie derivative is the first-order part
of the pullback along an infinitesimal coordinate change: if $`e^2 = 0` and $`X + e a` is a formal
coordinate, its pullback on $`n`-forms is $`f \mapsto f + e L_a f`
({forward}`TauCeti.LaurentSeries.substFormEquiv_infinitesimal_apply`).

## Main definitions

* {forward}`TauCeti.FormalCoordinate.derivativeUnit` applied to $`\varphi`: the derivative
  $`\varphi'`, as a unit of $`R(\!(X)\!)`.
* {forward}`TauCeti.LaurentSeries.substFormEquiv` applied to $`n` and $`\varphi`: the pullback
  $`f \mapsto f (\varphi) (\varphi')^n` of $`n`-forms.
* {forward}`TauCeti.LaurentSeries.substFormEquivHom` applied to $`n`:
  $`\varphi \mapsto \operatorname{substFormEquiv}(n, \varphi)` as a homomorphism to the opposite of
  the group of $`R`-linear automorphisms of $`R(\!(X)\!)`.
* {forward}`TauCeti.LaurentSeries.lieDerivForm` applied to $`c` and $`a`: the Lie derivative
  $`f \mapsto a f' + c a' f` of $`c`-forms along the vector field $`a \, \partial_X`.

## Main results

* {forward}`TauCeti.FormalCoordinate.derivativeUnit_mul`: the chain rule
  $`(\varphi \circ \psi)' = \varphi' (\psi) \psi'`.
* {forward}`TauCeti.LaurentSeries.substFormEquiv_mul`: the pullback along $`\varphi \circ \psi` is
  the pullback along $`\varphi` followed by the pullback along $`\psi`.
* {forward}`TauCeti.LaurentSeries.substFormEquiv_add_apply_mul`: compatibility with products of
  forms, and its case {forward}`TauCeti.LaurentSeries.substFormEquiv_apply_mul`, semilinearity over
  $`f \mapsto f (\varphi)`.
* {forward}`TauCeti.LaurentSeries.mapRingHom_substFormEquiv`: naturality in the coefficient ring.
* {forward}`TauCeti.LaurentSeries.lieDerivForm_commutator`: $`[L_a, L_b] = L_{a b' - b a'}`.
* {forward}`TauCeti.LaurentSeries.substAlgEquiv_infinitesimal_apply`: the substitution
  $`X \mapsto X + e a` acts on Laurent series by $`f \mapsto f + e a f'`.
* {forward}`TauCeti.LaurentSeries.substFormEquiv_infinitesimal_apply`: the pullback of $`n`-forms
  along $`X + e a` is $`f \mapsto f + e \, (a f' + n a' f)`.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §3.5.7, for the action of formal
  coordinate changes and of vector fields on $`\lambda`-forms on the formal disc.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries

namespace TauCeti

namespace FormalCoordinate

variable {R : Type*} [CommRing R]

/-- The derivative of a formal coordinate is a unit of the ring of Laurent series: it is the
image of a power series whose constant coefficient is the unit linear coefficient. -/
theorem isUnit_derivative_coe_toPowerSeries (φ : FormalCoordinate R) :
    IsUnit (_root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)) := by
  rw [← PowerSeries.coe_derivative]
  refine IsUnit.map (HahnSeries.ofPowerSeries ℤ R) ?_
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_derivative]
  simpa using φ.isUnit_coeff_one

/-- The derivative $`\varphi'` of a formal coordinate {lean}`φ`, as a unit of {lean}`R⸨X⸩`. The
pullback of $`(dX)^n` along {lean}`φ` is $`(\varphi')^n \, (dX)^n`. -/
noncomputable def derivativeUnit (φ : FormalCoordinate R) : R⸨X⸩ˣ :=
  φ.isUnit_derivative_coe_toPowerSeries.unit

@[simp]
theorem val_derivativeUnit (φ : FormalCoordinate R) :
    (φ.derivativeUnit : R⸨X⸩) = _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) :=
  φ.isUnit_derivative_coe_toPowerSeries.unit_spec

/-- The derivative of the identity coordinate {name}`X` is $`1`. -/
@[simp]
theorem derivativeUnit_one : (1 : FormalCoordinate R).derivativeUnit = 1 :=
  Units.ext <| by
    rw [val_derivativeUnit, toPowerSeries_one, ← PowerSeries.coe_derivative, derivative_X,
      PowerSeries.coe_one, Units.val_one]

/-- *The chain rule for formal coordinates.* The derivative of
$`\varphi \circ \psi = \varphi \cdot \psi` is $`\varphi' (\psi) \psi'`. -/
theorem derivativeUnit_mul (φ ψ : FormalCoordinate R) :
    (φ * ψ).derivativeUnit =
      Units.map (LaurentSeries.substAlgEquiv ψ : R⸨X⸩ →* R⸨X⸩) φ.derivativeUnit *
        ψ.derivativeUnit :=
  Units.ext <| by
    rw [val_derivativeUnit, toPowerSeries_mul, ← substAlgEquiv_apply,
      ← LaurentSeries.substAlgEquiv_coe, LaurentSeries.derivative_substAlgEquiv]
    simp

/-- Derivatives of formal coordinates are natural in the coefficient ring. -/
theorem map_derivativeUnit {S : Type*} [CommRing S] (σ : R →+* S) (φ : FormalCoordinate R) :
    Units.map (HahnSeries.mapRingHom (Γ := ℤ) σ).toMonoidHom φ.derivativeUnit =
      (map σ φ).derivativeUnit :=
  Units.ext <| by
    rw [Units.coe_map, RingHom.coe_toMonoidHom, val_derivativeUnit, val_derivativeUnit,
      ← _root_.LaurentSeries.derivative_mapRingHom, toPowerSeries_map, mapRingHom_apply,
      map_ofPowerSeries]

end FormalCoordinate

namespace LaurentSeries

variable {R : Type*} [CommRing R]

/-! ### The pullback of $`n`-forms -/

/-- The pullback $`f \, (dX)^n \mapsto f(\varphi) \, (\varphi')^n \, (dX)^n` of {lean}`n`-forms, as
a function. -/
private noncomputable def substForm (n : ℤ) (φ : FormalCoordinate R) (f : R⸨X⸩) : R⸨X⸩ :=
  substAlgEquiv φ f * ((φ.derivativeUnit ^ n : R⸨X⸩ˣ) : R⸨X⸩)

private theorem substForm_mul (n : ℤ) (φ ψ : FormalCoordinate R) (f : R⸨X⸩) :
    substForm n (φ * ψ) f = substForm n ψ (substForm n φ f) := by
  simp only [substForm, FormalCoordinate.derivativeUnit_mul, substAlgEquiv_mul, AlgEquiv.mul_apply,
    mul_zpow, ← map_zpow, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul, mul_assoc]

private theorem substForm_one (n : ℤ) (f : R⸨X⸩) : substForm n 1 f = f := by
  simp [substForm]

/-- The pullback
$`f \, (dX)^n \mapsto f(\varphi) \, (d\varphi)^n = f(\varphi) \, (\varphi')^n \, (dX)^n` of
{lean}`n`-forms along a formal coordinate {lean}`φ`, where an {lean}`n`-form $`f \, (dX)^n` is
identified with $`f \in R(\!(X)\!)`. For $`n = 0` it is the substitution automorphism
$`f \mapsto f (\varphi)`, and for $`n = 1` the pullback $`f \, dX \mapsto f(\varphi) \, d\varphi` of
differentials. -/
noncomputable def substFormEquiv (n : ℤ) (φ : FormalCoordinate R) : R⸨X⸩ ≃ₗ[R] R⸨X⸩ where
  toFun := substForm n φ
  invFun := substForm n φ⁻¹
  map_add' f g := by simp only [substForm, map_add, add_mul]
  map_smul' r f := by simp only [substForm, map_smul, smul_mul_assoc, RingHom.id_apply]
  left_inv f := by rw [← substForm_mul, mul_inv_cancel, substForm_one]
  right_inv f := by rw [← substForm_mul, inv_mul_cancel, substForm_one]

/-- The pullback of $`f \, (dX)^n` along {lean}`φ` is $`f(\varphi) \, (\varphi')^n \, (dX)^n`. -/
theorem substFormEquiv_apply (n : ℤ) (φ : FormalCoordinate R) (f : R⸨X⸩) :
    substFormEquiv n φ f = substAlgEquiv φ f * ((φ.derivativeUnit ^ n : R⸨X⸩ˣ) : R⸨X⸩) :=
  (rfl)

/-- On functions, the $`0`-forms, the pullback is the substitution $`f \mapsto f (\varphi)`. -/
@[simp]
theorem substFormEquiv_zero_apply (φ : FormalCoordinate R) (f : R⸨X⸩) :
    substFormEquiv 0 φ f = substAlgEquiv φ f := by
  simp [substFormEquiv_apply]

/-- On differentials, the $`1`-forms, the pullback is
$`f \, dX \mapsto f(\varphi) \, d\varphi = f(\varphi) \, \varphi' \, dX`. -/
@[simp]
theorem substFormEquiv_one_apply (φ : FormalCoordinate R) (f : R⸨X⸩) :
    substFormEquiv 1 φ f =
      substAlgEquiv φ f * _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) := by
  simp [substFormEquiv_apply]

/-- Pulling back along the identity coordinate {name}`X` is the identity. -/
@[simp]
theorem substFormEquiv_one (n : ℤ) : substFormEquiv n (1 : FormalCoordinate R) = .refl R R⸨X⸩ :=
  LinearEquiv.ext <| substForm_one n

/-- *Pullbacks of {lean}`n`-forms compose contravariantly.* The pullback along
$`\varphi \circ \psi = \varphi \cdot \psi` is the pullback along {lean}`φ` followed by the pullback
along {lean}`ψ`: coordinate pullback of {lean}`n`-forms is a right action of the coordinate group.
-/
@[simp]
theorem substFormEquiv_mul (n : ℤ) (φ ψ : FormalCoordinate R) :
    substFormEquiv n (φ * ψ) = (substFormEquiv n φ).trans (substFormEquiv n ψ) :=
  LinearEquiv.ext <| substForm_mul n φ ψ

/-- The inverse of the pullback along {lean}`φ` is the pullback along the compositional inverse
$`\varphi^{-1}`. -/
@[simp]
theorem substFormEquiv_symm (n : ℤ) (φ : FormalCoordinate R) :
    (substFormEquiv n φ).symm = substFormEquiv n φ⁻¹ :=
  LinearEquiv.ext fun _ ↦ (rfl)

/-- The map $`\varphi \mapsto \operatorname{substFormEquiv}(n, \varphi)` from formal coordinates to
the opposite of the group of {lean}`R`-linear automorphisms of {lean}`R⸨X⸩`. It is a homomorphism
because pullbacks compose contravariantly. -/
noncomputable def substFormEquivHom (n : ℤ) : FormalCoordinate R →* (R⸨X⸩ ≃ₗ[R] R⸨X⸩)ᵐᵒᵖ where
  toFun φ := .op (substFormEquiv n φ)
  map_one' := by rw [substFormEquiv_one, ← LinearEquiv.one_eq_refl, MulOpposite.op_one]
  map_mul' φ ψ := by
    rw [substFormEquiv_mul, ← MulOpposite.op_mul, LinearEquiv.mul_eq_trans]

@[simp]
theorem substFormEquivHom_apply (n : ℤ) (φ : FormalCoordinate R) :
    substFormEquivHom n φ = .op (substFormEquiv n φ) :=
  (rfl)

/-- The pullback is compatible with products of forms: the product of an {lean}`m`-form {lean}`f`
and an {lean}`n`-form {lean}`g` is an $`(m + n)`-form, whose pullback is the product of the
pullbacks. -/
theorem substFormEquiv_add_apply_mul (m n : ℤ) (φ : FormalCoordinate R) (f g : R⸨X⸩) :
    substFormEquiv (m + n) φ (f * g) = substFormEquiv m φ f * substFormEquiv n φ g := by
  simp only [substFormEquiv_apply, map_mul, zpow_add, Units.val_mul]
  ring

/-- The pullback of {lean}`n`-forms is semilinear over the substitution $`f \mapsto f (\varphi)`:
the pullback of the product of a function {lean}`g` and an {lean}`n`-form {lean}`f` is
$`g (\varphi)` times the pullback of {lean}`f`. -/
theorem substFormEquiv_apply_mul (n : ℤ) (φ : FormalCoordinate R) (g f : R⸨X⸩) :
    substFormEquiv n φ (g * f) = substAlgEquiv φ g * substFormEquiv n φ f := by
  simpa using substFormEquiv_add_apply_mul 0 n φ g f

/-- Pullbacks of {lean}`n`-forms are natural in the coefficient ring: applying a ring homomorphism
{lean}`σ : R →+* S` to the coefficients intertwines the pullbacks along {lean}`φ` and along its base
change. -/
theorem mapRingHom_substFormEquiv {S : Type*} [CommRing S] (σ : R →+* S) (n : ℤ)
    (φ : FormalCoordinate R) (f : R⸨X⸩) :
    mapRingHom σ (substFormEquiv n φ f) =
      substFormEquiv n (FormalCoordinate.map σ φ) (mapRingHom σ f) := by
  rw [substFormEquiv_apply, substFormEquiv_apply, map_mul, mapRingHom_substAlgEquiv,
    ← FormalCoordinate.map_derivativeUnit, ← map_zpow, Units.coe_map, RingHom.coe_toMonoidHom]

/-! ### The Lie derivative of $`c`-forms -/

/-- The Lie derivative $`L_a(f \, (dX)^c) = (a f' + c a' f) \, (dX)^c` of {lean}`c`-forms along the
vector field $`a \, \partial_X`, for a weight $`c \in R`. For an integer weight $`n` and a power
series {lean}`a` with $`e \cdot a(0) = 0`, where $`e^2 = 0`, it is the first-order part of the
pullback of $`n`-forms along the infinitesimal coordinate change $`X \mapsto X + e a`
({forward}`TauCeti.LaurentSeries.substFormEquiv_infinitesimal_apply`). -/
noncomputable def lieDerivForm (c : R) (a : R⸨X⸩) : R⸨X⸩ →ₗ[R] R⸨X⸩ where
  toFun f := a * _root_.LaurentSeries.derivative R f +
    HahnSeries.C c * (_root_.LaurentSeries.derivative R a * f)
  map_add' f g := by simp only [map_add]; ring
  map_smul' r f := by
    simp only [map_smul, mul_smul_comm, RingHom.id_apply, smul_add]

@[simp]
theorem lieDerivForm_apply (c : R) (a f : R⸨X⸩) :
    lieDerivForm c a f = a * _root_.LaurentSeries.derivative R f +
      HahnSeries.C c * (_root_.LaurentSeries.derivative R a * f) :=
  (rfl)

/-- *The Lie derivatives of {lean}`c`-forms represent the vector fields.* For every weight
{lean}`c`, $`[L_a, L_b] = L_{a b' - b a'}`, where
$`[a \, \partial_X, b \, \partial_X] = (a b' - b a') \, \partial_X` is the bracket of vector fields
({name}`LaurentSeries.lie_smul_laurentSeriesDerivation`). -/
theorem lieDerivForm_commutator (c : R) (a b f : R⸨X⸩) :
    lieDerivForm c a (lieDerivForm c b f) - lieDerivForm c b (lieDerivForm c a f) =
      lieDerivForm c (a * _root_.LaurentSeries.derivative R b -
        b * _root_.LaurentSeries.derivative R a) f := by
  simp only [lieDerivForm_apply, ← laurentSeriesDerivation_apply, map_add, map_sub,
    Derivation.leibniz, smul_eq_mul]
  -- the derivative of a constant vanishes
  have hC : laurentSeriesDerivation R (HahnSeries.C c) = 0 := by
    simp
  rw [hC]
  ring

/-! ### Infinitesimal coordinate changes -/

section Infinitesimal

variable {e : R}

/-- If $`e^2 = 0`, then $`g \mapsto g + e a g'` is a ring endomorphism of {lean}`R⸨X⸩`: the cross
term $`e^2 a^2 g' h'` of the Leibniz rule vanishes. -/
private noncomputable def infinitesimalRingHom (he : e ^ 2 = 0) (a : R⸨X⸩) : R⸨X⸩ →+* R⸨X⸩ where
  toFun g := g + HahnSeries.C e * (a * _root_.LaurentSeries.derivative R g)
  map_one' := by
    rw [← laurentSeriesDerivation_apply, Derivation.map_one_eq_zero, mul_zero, mul_zero, add_zero]
  map_mul' g h := by
    have hE : (HahnSeries.C e : R⸨X⸩) ^ 2 = 0 := by rw [← map_pow, he, map_zero]
    simp only [← laurentSeriesDerivation_apply, Derivation.leibniz, smul_eq_mul]
    linear_combination (-a ^ 2 * laurentSeriesDerivation R g * laurentSeriesDerivation R h) * hE
  map_zero' := by simp
  map_add' g h := by simp only [map_add]; ring

private theorem infinitesimalRingHom_apply (he : e ^ 2 = 0) (a g : R⸨X⸩) :
    infinitesimalRingHom he a g =
      g + HahnSeries.C e * (a * _root_.LaurentSeries.derivative R g) :=
  (rfl)

/-- *The infinitesimal substitution on Laurent series.* If $`e^2 = 0` and $`X + e a` is a formal
coordinate, its substitution automorphism of {lean}`R⸨X⸩` is $`f \mapsto f + e a f'`, as on power
series ({name}`TauCeti.infinitesimalSubstAlgEquiv_apply`). -/
@[simp]
theorem substAlgEquiv_infinitesimal_apply (he : e ^ 2 = 0) {a : R⟦X⟧} (ha : e * constantCoeff a = 0)
    (f : R⸨X⸩) :
    substAlgEquiv (FormalCoordinate.infinitesimal e he a ha) f =
      f + HahnSeries.C e * ((a : R⸨X⸩) * _root_.LaurentSeries.derivative R f) := by
  -- both sides are ring endomorphisms that agree on power series, hence everywhere
  have h := ringHom_ext (f := (substAlgEquiv (FormalCoordinate.infinitesimal e he a ha) :
    R⸨X⸩ →+* R⸨X⸩)) (g := infinitesimalRingHom he (a : R⸨X⸩)) fun p ↦ by
      simp [infinitesimalRingHom_apply, FormalCoordinate.substAlgEquiv_infinitesimal,
        smul_eq_C_mul]
  exact congr($h f).trans (infinitesimalRingHom_apply he _ f)

/-- The derivative of the infinitesimal coordinate $`X + e a` is $`1 + e a'`. -/
theorem val_derivativeUnit_infinitesimal (he : e ^ 2 = 0) {a : R⟦X⟧}
    (ha : e * constantCoeff a = 0) :
    ((FormalCoordinate.infinitesimal e he a ha).derivativeUnit : R⸨X⸩) =
      1 + HahnSeries.C e * _root_.LaurentSeries.derivative R (a : R⸨X⸩) := by
  rw [FormalCoordinate.val_derivativeUnit, FormalCoordinate.toPowerSeries_infinitesimal,
    ← PowerSeries.coe_derivative]
  simp [smul_eq_C_mul]

/-- *The infinitesimal action of vector fields on {lean}`n`-forms.* If $`e^2 = 0` and $`X + e a` is
a formal coordinate, the pullback of {lean}`n`-forms along it is
$`f \mapsto f + e \, (a f' + n a' f)`: the first order part of the pullback along
$`X \mapsto X + e a` is the Lie derivative along $`a \, \partial_X`. -/
@[simp]
theorem substFormEquiv_infinitesimal_apply (he : e ^ 2 = 0) {a : R⟦X⟧}
    (ha : e * constantCoeff a = 0) (n : ℤ) (f : R⸨X⸩) :
    substFormEquiv n (FormalCoordinate.infinitesimal e he a ha) f =
      f + HahnSeries.C e * lieDerivForm (n : R) (a : R⸨X⸩) f := by
  have hE : (HahnSeries.C e : R⸨X⸩) ^ 2 = 0 := by rw [← map_pow, he, map_zero]
  have hx : (HahnSeries.C e * _root_.LaurentSeries.derivative R (a : R⸨X⸩)) ^ 2 = 0 := by
    rw [mul_pow, hE, zero_mul]
  rw [substFormEquiv_apply, substAlgEquiv_infinitesimal_apply,
    val_zpow_of_val_eq_one_add_of_sq_eq_zero (val_derivativeUnit_infinitesimal he ha) hx,
    lieDerivForm_apply, zsmul_eq_mul, ← map_intCast (HahnSeries.C : R →+* R⸨X⸩)]
  linear_combination ((a : R⸨X⸩) * _root_.LaurentSeries.derivative R f *
    (HahnSeries.C (n : R) * _root_.LaurentSeries.derivative R (a : R⸨X⸩))) * hE

end Infinitesimal

end LaurentSeries

end TauCeti
