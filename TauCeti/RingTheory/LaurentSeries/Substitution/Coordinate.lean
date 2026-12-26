/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Derivative
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.Substitution.OfIsUnit
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Substituting formal coordinates into Laurent series over a commutative ring

Let $`R` be a commutative ring and $`\varphi = u X + \cdots` a formal coordinate over $`R`, so that
$`u` is a unit ({name}`TauCeti.FormalCoordinate` over $`R`). Then $`\varphi = X v` for a unit power
series $`v`, so $`\varphi` is a unit of $`R(\!(X)\!)`. Since $`R(\!(X)\!)` is the localization of
$`R[\![X]\!]` at the powers of $`X`, the substitution automorphism $`f \mapsto f (\varphi)` of
$`R[\![X]\!]` extends uniquely to an $`R`-algebra automorphism
{forward}`TauCeti.LaurentSeries.substAlgEquiv` $`\varphi` of $`R(\!(X)\!)`, the ring endomorphism
{name}`TauCeti.LaurentSeries.substOfIsUnitRingHom` substituting the unit $`\varphi`. No hypothesis
on $`R` is needed: it may have zero divisors, nilpotents or positive characteristic.

Substitution is contravariant,
$`\sigma_{\varphi \circ \psi} = \sigma_{\psi} \circ \sigma_{\varphi}`, where
$`\varphi \cdot \psi = \varphi \circ \psi` in {name}`TauCeti.FormalCoordinate` $`R`; so pulling back
Laurent series is a right action of the coordinate group, and $`\varphi \mapsto \sigma_{\varphi}` is
an injective homomorphism to the opposite of the automorphism group. It is natural in the
coefficients: a ring homomorphism from $`R` to $`S` applied to every coefficient intertwines
$`\sigma_{\varphi}` with the substitution of the base-changed coordinate. The homothety
$`X \mapsto a X` by a unit $`a` gives the rescaling {name}`TauCeti.LaurentSeries.rescale` $`a`.

Each $`\sigma_{\varphi}` preserves the power series and, by
{module -checked}`TauCeti.RingTheory.LaurentSeries.Substitution.Lattice`, every lattice
$`X^a R[\![X]\!]`, so it is a homeomorphism for the $`X`-adic topology. Formal differentiation obeys
the chain rule $`D(f(\varphi)) = (Df)(\varphi)\, D\varphi`, so that
$`f\,dX \mapsto f(\varphi)\,d\varphi` is the pullback of differential forms. Residues are invariant:
$`\operatorname{Res}(f(\varphi)\,d\varphi) = \operatorname{Res}(f\,dX)`. Over a field of
characteristic zero this follows from $`\operatorname{Res}(dg) = 0`, since $`\varphi^{-n}\,d\varphi`
is exact for $`n \ne 1`. Over an arbitrary ring, writing $`\varphi = X v`, it rests on the identity
$`\operatorname{coeff}(n, (v^{-1})^n) + \operatorname{coeff}(n - 1, (v^{-1})^{n+1} v') = 0` for
$`n \ge 1`, which holds over every commutative ring
({module}`TauCeti.RingTheory.PowerSeries.Derivative`).

Over a field these automorphisms agree with the substitution
{name (scope := "TauCeti.RingTheory.LaurentSeries.Substitution.Basic")}`TauCeti.LaurentSeries.substAlgHom`
of nonzero series of positive order
({name (scope := "TauCeti.RingTheory.LaurentSeries.Substitution.Basic")}`TauCeti.LaurentSeries.coe_substAlgEquiv`).

The final examples check the composition order for $`\varphi = 2 X` and $`\psi = X + X^2` over
$`\mathbb{Q}`: $`\sigma_{\varphi}(\sigma_{\psi}(X)) = 2 X + 4 X^2` while
$`\sigma_{\psi}(\sigma_{\varphi}(X)) = 2 X + 2 X^2`.

## Main definitions

* {forward}`TauCeti.LaurentSeries.substAlgEquiv` $`\varphi`: the substitution automorphism
  $`f \mapsto f (\varphi)` of $`R(\!(X)\!)`.
* {forward}`TauCeti.LaurentSeries.substAlgEquivHom`: $`\varphi \mapsto \sigma_{\varphi}` as a
  homomorphism to the opposite of the automorphism group.
* {forward}`TauCeti.LaurentSeries.substAlgEquivRestrictScalars` $`k` $`\varphi`:
  $`\sigma_{\varphi}` as an automorphism of $`k`-algebras for a $`k`-algebra $`R`, with the
  coefficientwise $`k`-algebra structure of $`R(\!(X)\!)`.

## Main results

* {forward}`TauCeti.LaurentSeries.isUnit_coe_of_isUnit_coeff_one`: a power series without constant
  coefficient whose linear coefficient is a unit is a unit of $`R(\!(X)\!)`.
* {forward}`PowerSeries.isUnit_coe_substInvOfIsUnit`: the compositional inverse of a formal
  coordinate is a Laurent unit.
* {forward}`TauCeti.LaurentSeries.substAlgEquiv_coe`: on power series it is
  {name}`TauCeti.FormalCoordinate.substAlgEquiv`.
* {forward}`TauCeti.LaurentSeries.algHom_eq_substAlgEquiv`: it is the only $`R`-algebra endomorphism
  of $`R(\!(X)\!)` extending substitution of power series.
* {forward}`TauCeti.LaurentSeries.substOfIsUnit_eq_substAlgEquiv`: $`\sigma_{\varphi}` is the
  substitution {name}`TauCeti.LaurentSeries.substOfIsUnit` of the unit $`\varphi` of $`R(\!(X)\!)`.
* {forward}`PowerSeries.substAlgEquiv_substOfIsUnit_substInvOfIsUnit` shows that $`\sigma_{\varphi}`
  undoes substitution of the compositional inverse of $`\varphi`.
* {forward}`TauCeti.LaurentSeries.substAlgEquiv_single`: $`\sigma_{\varphi}(a X^n) = a \varphi^n`
  for every integer $`n`.
* {forward}`TauCeti.LaurentSeries.substAlgEquiv_mul`:
  $`\sigma_{\varphi \circ \psi} = \sigma_{\psi} \circ \sigma_{\varphi}`.
* {forward}`TauCeti.LaurentSeries.mapRingHom_substAlgEquiv`: naturality in the coefficient ring.
* {forward}`TauCeti.LaurentSeries.substAlgEquiv_homothety`: the homothety by $`a` gives rescaling by
  $`a`.
* {forward}`TauCeti.LaurentSeries.derivative_substAlgEquiv`: the chain rule.
* {forward}`TauCeti.LaurentSeries.coeff_neg_one_substAlgEquiv_mul_derivative`: invariance of the
  residue.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §3.5, for the group of coordinate
  changes of the formal disc and its action on Laurent series and differential forms.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- A formal coordinate is a unit of the ring of Laurent series. -/
theorem isUnit_coe_toPowerSeries (φ : FormalCoordinate R) : IsUnit (φ.toPowerSeries : R⸨X⸩) := by
  obtain ⟨v, hv⟩ := φ.exists_unit_toPowerSeries_eq_X_mul
  rw [hv, PowerSeries.coe_mul]
  refine IsUnit.mul ?_ (v.isUnit.map _)
  simpa using IsLocalization.map_units R⸨X⸩ (⟨X, Submonoid.mem_powers X⟩ :
    Submonoid.powers (X : R⟦X⟧))

/-- A power series without constant coefficient whose linear coefficient is a unit is a unit of
{lean}`R⸨X⸩`: it is {name}`X` times a unit power series. -/
theorem isUnit_coe_of_isUnit_coeff_one {f : R⟦X⟧} (h₀ : constantCoeff f = 0)
    (h₁ : IsUnit (coeff 1 f)) : IsUnit (f : R⸨X⸩) :=
  isUnit_coe_toPowerSeries ⟨f, h₀, h₁⟩

/-- For any series with unit linear coefficient, {name}`substInvOfIsUnit` produces a Laurent unit.
Only the interpretation as a compositional inverse requires the constant term to vanish. -/
@[simp]
theorem _root_.PowerSeries.isUnit_coe_substInvOfIsUnit (g : R⟦X⟧)
    (hg₁ : IsUnit (coeff 1 g)) :
    IsUnit ((substInvOfIsUnit g hg₁ : R⟦X⟧) : R⸨X⸩) :=
  isUnit_coe_of_isUnit_coeff_one (constantCoeff_substInvOfIsUnit g hg₁) (by simp)

/-- Substituting a formal coordinate into $`X^n` gives a unit of {lean}`R⸨X⸩`. -/
private theorem isUnit_coe_substAlgEquiv_X_pow (φ : FormalCoordinate R) (n : ℕ) :
    IsUnit ((φ.substAlgEquiv (X ^ n) : R⟦X⟧) : R⸨X⸩) := by
  rw [map_pow, FormalCoordinate.substAlgEquiv_X, PowerSeries.coe_pow]
  exact (isUnit_coe_toPowerSeries φ).pow n

private theorem substOfIsUnitRingHom_coe_toPowerSeries (φ : FormalCoordinate R) (f : R⟦X⟧) :
    substOfIsUnitRingHom (isUnit_coe_toPowerSeries φ) φ.hasSubst (f : R⸨X⸩) =
      ((φ.substAlgEquiv f : R⟦X⟧) : R⸨X⸩) := by
  rw [substOfIsUnitRingHom_apply, substOfIsUnit_coe _ φ.hasSubst,
    FormalCoordinate.substAlgEquiv_apply]

private theorem substOfIsUnitRingHom_comp (φ ψ : FormalCoordinate R) :
    (substOfIsUnitRingHom (isUnit_coe_toPowerSeries ψ) ψ.hasSubst).comp
        (substOfIsUnitRingHom (isUnit_coe_toPowerSeries φ) φ.hasSubst) =
      substOfIsUnitRingHom (isUnit_coe_toPowerSeries (φ * ψ)) (φ * ψ).hasSubst :=
  ringHom_ext fun p ↦ by
    simp only [RingHom.comp_apply, substOfIsUnitRingHom_coe_toPowerSeries,
      FormalCoordinate.substAlgEquiv_mul, AlgEquiv.mul_apply]

private theorem substOfIsUnitRingHom_one :
    substOfIsUnitRingHom (isUnit_coe_toPowerSeries (1 : FormalCoordinate R))
      (1 : FormalCoordinate R).hasSubst = RingHom.id R⸨X⸩ :=
  ringHom_ext fun p ↦ by
    rw [substOfIsUnitRingHom_coe_toPowerSeries, FormalCoordinate.substAlgEquiv_one,
      AlgEquiv.one_apply, RingHom.id_apply]

/-- The substitution automorphism $`\sigma_{\varphi} : f \mapsto f (\varphi)` of {lean}`R⸨X⸩`
attached to a formal coordinate {lean}`φ` over a commutative ring, with inverse the substitution of
the compositional inverse $`\varphi^{-1}`. It extends the substitution automorphism
{name}`TauCeti.FormalCoordinate.substAlgEquiv` of {lean}`R⟦X⟧`, and is the substitution
{name}`TauCeti.LaurentSeries.substOfIsUnitRingHom` of the unit {lean}`φ` of {lean}`R⸨X⸩`. -/
noncomputable def substAlgEquiv (φ : FormalCoordinate R) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
  __ := RingEquiv.ofRingHom (substOfIsUnitRingHom (isUnit_coe_toPowerSeries φ) φ.hasSubst)
    (substOfIsUnitRingHom (isUnit_coe_toPowerSeries φ⁻¹) φ⁻¹.hasSubst)
    (by rw [substOfIsUnitRingHom_comp, inv_mul_cancel, substOfIsUnitRingHom_one])
    (by rw [substOfIsUnitRingHom_comp, mul_inv_cancel, substOfIsUnitRingHom_one])
  map_smul' r x := by
    -- The forward map of `RingEquiv.ofRingHom` is by definition the ring homomorphism
    -- `substOfIsUnitRingHom`, which carries no `R`-linearity of its own, so the goal is restated
    -- for it and linearity is checked by writing `r • x` as `C r * x`.
    change substOfIsUnitRingHom _ φ.hasSubst (r • x) = r • substOfIsUnitRingHom _ φ.hasSubst x
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    rw [← ofPowerSeries_C, substOfIsUnitRingHom_coe_toPowerSeries, ← PowerSeries.algebraMap_eq,
      AlgEquiv.commutes]

/-- For a formal coordinate $`\varphi = u X + \cdots`, $`u` a unit, the substitution
{name}`TauCeti.LaurentSeries.substOfIsUnit` of the unit {lean}`φ` of {lean}`R⸨X⸩` is the
substitution automorphism {lean}`TauCeti.LaurentSeries.substAlgEquiv φ`. -/
theorem substOfIsUnit_eq_substAlgEquiv (φ : FormalCoordinate R)
    (hf : IsUnit (φ.toPowerSeries : R⸨X⸩)) (H : R⸨X⸩) :
    substOfIsUnit hf H = substAlgEquiv φ H :=
  (substOfIsUnitRingHom_apply hf φ.hasSubst H).symm

/-- On power series, the substitution automorphism of {lean}`R⸨X⸩` is that of {lean}`R⟦X⟧`. -/
@[simp]
theorem substAlgEquiv_coe (φ : FormalCoordinate R) (f : R⟦X⟧) :
    substAlgEquiv φ (f : R⸨X⸩) = ((φ.substAlgEquiv f : R⟦X⟧) : R⸨X⸩) :=
  substOfIsUnitRingHom_coe_toPowerSeries φ f

/-- Substitution sends the variable $`X` = {lean}`(single 1 1 : R⸨X⸩)` to {lean}`φ`. -/
@[simp]
theorem substAlgEquiv_single_one (φ : FormalCoordinate R) :
    substAlgEquiv φ (single 1 1) = (φ.toPowerSeries : R⸨X⸩) := by
  rw [← PowerSeries.coe_X, substAlgEquiv_coe, FormalCoordinate.substAlgEquiv_X]

/-- *Uniqueness of the extension.* An {lean}`R`-algebra endomorphism of {lean}`R⸨X⸩` that
substitutes {lean}`φ` into power series is the substitution automorphism $`\sigma_{\varphi}`. -/
theorem algHom_eq_substAlgEquiv (φ : FormalCoordinate R) (σ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (h : ∀ f : R⟦X⟧, σ f = ((φ.substAlgEquiv f : R⟦X⟧) : R⸨X⸩)) :
    ⇑σ = substAlgEquiv φ :=
  congr(⇑$(ringHom_eq_substOfIsUnitRingHom (isUnit_coe_toPowerSeries φ) φ.hasSubst σ fun f ↦ by
    rw [RingHom.coe_coe, h, FormalCoordinate.substAlgEquiv_apply]))

/-- Substitution fixes the constants, in the simp-normal form {lean}`single 0 a` of {lean}`C a`. -/
@[simp]
theorem substAlgEquiv_single_zero (φ : FormalCoordinate R) (a : R) :
    substAlgEquiv φ (single 0 a) = single 0 a := by
  rw [← HahnSeries.C_apply, ← ofPowerSeries_C, substAlgEquiv_coe, ← PowerSeries.algebraMap_eq,
    AlgEquiv.commutes]

/-- Write $`\varphi = X v` with {lean}`v` a unit power series. Substitution sends the monomial
$`a X^n`, for every integer {lean}`n`, to $`a \varphi^n = a X^n v^n`. -/
theorem substAlgEquiv_single_of_eq_X_mul (φ : FormalCoordinate R) {v : R⟦X⟧ˣ}
    (hv : φ.toPowerSeries = X * (v : R⟦X⟧)) (n : ℤ) (a : R) :
    substAlgEquiv φ (single n a) = single n a * ((↑(v ^ n) : R⟦X⟧) : R⸨X⸩) := by
  let w := Units.map (ofPowerSeries ℤ R).toMonoidHom v
  have hx : substAlgEquiv φ (single 1 1) = single 1 1 * (w : R⸨X⸩) := by
    simp [w, substAlgEquiv_single_one, hv]
  have hone : substAlgEquiv φ (single n 1) = single n 1 * ((↑(v ^ n) : R⟦X⟧) : R⸨X⸩) := by
    simpa [w, ← map_zpow] using
      map_single_of_subst_X_pow_mul (substAlgEquiv φ : R⸨X⸩ →* R⸨X⸩) 1 w hx n
  have hC : (single n a : R⸨X⸩) = single 0 a * single n 1 := by
    rw [single_mul_single, zero_add, mul_one]
  rw [hC, map_mul, substAlgEquiv_single_zero, hone, mul_assoc]

/-- Substitution sends the monomial $`a X^n`, for every integer {lean}`n`, to $`a \varphi^n`, a
power of the unit {lean}`φ` of {lean}`R⸨X⸩`. -/
theorem substAlgEquiv_single (φ : FormalCoordinate R) (n : ℤ) (a : R) :
    substAlgEquiv φ (single n a) =
      (HahnSeries.C a : R⸨X⸩) * (((isUnit_coe_toPowerSeries φ).unit ^ n : R⸨X⸩ˣ) : R⸨X⸩) := by
  rw [← substOfIsUnit_eq_substAlgEquiv φ (isUnit_coe_toPowerSeries φ),
    substOfIsUnit_single _ φ.hasSubst, C_mul_eq_smul]

/-- Substitution automorphisms reverse composition:
$`\sigma_{\varphi \circ \psi} = \sigma_{\psi} \circ \sigma_{\varphi}`. -/
@[simp]
theorem substAlgEquiv_mul (φ ψ : FormalCoordinate R) :
    substAlgEquiv (φ * ψ) = substAlgEquiv ψ * substAlgEquiv φ :=
  AlgEquiv.ext fun f ↦ by
    rw [AlgEquiv.mul_apply]
    exact (congr($(substOfIsUnitRingHom_comp φ ψ) f)).symm

/-- Substituting the identity coordinate {name}`X` is the identity. -/
@[simp]
theorem substAlgEquiv_one : substAlgEquiv (1 : FormalCoordinate R) = 1 :=
  AlgEquiv.ext fun f ↦ congr($(substOfIsUnitRingHom_one) f)

/-- The inverse of $`\sigma_{\varphi}` is the substitution of the compositional inverse
$`\varphi^{-1}`. -/
@[simp]
theorem substAlgEquiv_symm (φ : FormalCoordinate R) :
    (substAlgEquiv φ).symm = substAlgEquiv φ⁻¹ :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Substituting the compositional inverse of {lean}`g` and then {lean}`g` into a Laurent series
recovers the original series. -/
@[simp]
theorem _root_.PowerSeries.substAlgEquiv_substOfIsUnit_substInvOfIsUnit (g : R⟦X⟧)
    (hg : constantCoeff g = 0) (hg₁ : IsUnit (coeff 1 g)) (H : R⸨X⸩) :
    substAlgEquiv ⟨g, hg, hg₁⟩ (substOfIsUnit (isUnit_coe_substInvOfIsUnit g hg₁) H) = H := by
  let φ : FormalCoordinate R := ⟨g, hg, hg₁⟩
  have h := substOfIsUnit_eq_substAlgEquiv φ⁻¹ (isUnit_coe_toPowerSeries φ⁻¹) H
  rw [← substAlgEquiv_symm] at h
  simp only [FormalCoordinate.toPowerSeries_inv] at h
  rw [h, AlgEquiv.apply_symm_apply]

/-- The map $`\varphi \mapsto \sigma_{\varphi}` from formal coordinates to the opposite of the
automorphism group of {lean}`R⸨X⸩`. It is a homomorphism because
$`\sigma_{\varphi \circ \psi} = \sigma_{\psi} \circ \sigma_{\varphi}`. -/
noncomputable def substAlgEquivHom : FormalCoordinate R →* (R⸨X⸩ ≃ₐ[R] R⸨X⸩)ᵐᵒᵖ where
  toFun φ := .op (substAlgEquiv φ)
  map_one' := by simp
  map_mul' φ ψ := by simp

@[simp]
theorem substAlgEquivHom_apply (φ : FormalCoordinate R) :
    substAlgEquivHom φ = .op (substAlgEquiv φ) := (rfl)

/-- A formal coordinate is determined by its substitution automorphism of {lean}`R⸨X⸩`. -/
theorem substAlgEquiv_injective :
    Function.Injective (substAlgEquiv : FormalCoordinate R → R⸨X⸩ ≃ₐ[R] R⸨X⸩) := fun φ ψ h ↦
  FormalCoordinate.ext <| HahnSeries.ofPowerSeries_injective <| by
    rw [← substAlgEquiv_single_one, h, substAlgEquiv_single_one]

/-- The homomorphism $`\varphi \mapsto \sigma_{\varphi}` is injective. -/
theorem substAlgEquivHom_injective :
    Function.Injective (substAlgEquivHom : FormalCoordinate R →* (R⸨X⸩ ≃ₐ[R] R⸨X⸩)ᵐᵒᵖ) :=
  MulOpposite.op_injective.comp substAlgEquiv_injective

/-- The ring homomorphisms underlying $`\sigma_{\varphi}` and its inverse are inverse to each other,
so that $`\sigma_{\varphi}`-semilinear equivalences can be formed. -/
instance (φ : FormalCoordinate R) :
    RingHomInvPair ((substAlgEquiv φ).toRingEquiv : R⸨X⸩ →+* R⸨X⸩)
      ((substAlgEquiv φ).toRingEquiv.symm : R⸨X⸩ →+* R⸨X⸩) :=
  .of_ringEquiv _

/-- The ring homomorphisms underlying the inverse of $`\sigma_{\varphi}` and $`\sigma_{\varphi}` are
inverse to each other. -/
instance (φ : FormalCoordinate R) :
    RingHomInvPair ((substAlgEquiv φ).toRingEquiv.symm : R⸨X⸩ →+* R⸨X⸩)
      ((substAlgEquiv φ).toRingEquiv : R⸨X⸩ →+* R⸨X⸩) :=
  .of_ringEquiv_symm _

/-- Substitution automorphisms are natural in the coefficient ring: applying a ring homomorphism
{lean}`σ : R →+* S` to the coefficients intertwines $`\sigma_{\varphi}` with the substitution
automorphism of the base-changed coordinate. -/
theorem mapRingHom_substAlgEquiv {S : Type*} [CommRing S] (σ : R →+* S) (φ : FormalCoordinate R)
    (f : R⸨X⸩) :
    mapRingHom σ (substAlgEquiv φ f) =
      substAlgEquiv (FormalCoordinate.map σ φ) (mapRingHom σ f) := by
  rw [← substOfIsUnit_eq_substAlgEquiv φ (isUnit_coe_toPowerSeries φ),
    ← substOfIsUnit_eq_substAlgEquiv _ (isUnit_coe_toPowerSeries _), mapRingHom_apply,
    mapRingHom_apply]
  simp only [FormalCoordinate.toPowerSeries_map]
  exact map_substOfIsUnit σ _ φ.hasSubst _ f

/-- The substitution automorphism of the homothety $`X \mapsto a X` by a unit {lean}`a` is the
rescaling by {lean}`a`. -/
@[simp]
theorem substAlgEquiv_homothety (a : Rˣ) :
    substAlgEquiv (FormalCoordinate.homothety a) = rescale a :=
  AlgEquiv.ext fun f ↦ congr($(ringHom_ext
    (f := (substAlgEquiv (FormalCoordinate.homothety a) : R⸨X⸩ →+* R⸨X⸩))
    (g := (rescale a : R⸨X⸩ →+* R⸨X⸩)) fun p ↦ by
      simp only [RingHom.coe_coe]
      rw [rescale_coe, substAlgEquiv_coe,
        FormalCoordinate.substAlgEquiv_apply, FormalCoordinate.toPowerSeries_homothety,
        rescale_eq_subst]) f)

/-! ### Substitution over a base ring of the coefficients -/

section RestrictScalars

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (k : Type*) [CommSemiring k] [Algebra k R]

/-- The substitution automorphism $`\sigma_{\varphi}` of {lean}`R⸨X⸩` as an automorphism of
{lean}`k`-algebras, for a {lean}`k`-algebra {lean}`R` and the coefficientwise {lean}`k`-algebra
structure {name}`HahnSeries.instAlgebra` of {lean}`R⸨X⸩`, the one carried by the loop groups
$`G(R(\!(X)\!))`. Since {lean}`substAlgEquiv φ` is {lean}`R`-linear for the structure inherited from
{lean}`R⟦X⟧`, which agrees with the coefficientwise one only propositionally,
{name}`AlgEquiv.restrictScalars` does not apply directly. Statements using it select the
coefficientwise structure with {lit}`attribute [local instance 1100] HahnSeries.instAlgebra`. -/
noncomputable def substAlgEquivRestrictScalars (φ : FormalCoordinate R) : R⸨X⸩ ≃ₐ[k] R⸨X⸩ :=
  -- `substAlgEquiv φ` is stated for the `R`-algebra structure inherited from `R⟦X⟧`, which the
  -- local instance would otherwise replace by the coefficientwise one.
  .ofCommutes (e := @AlgEquiv.toRingEquiv _ _ _ _ _ _ _ _ _ (substAlgEquiv φ)) fun c ↦ by
    rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    exact substAlgEquiv_single_zero φ _

/-- The {lean}`k`-algebra form of $`\sigma_{\varphi}` has the same values as $`\sigma_{\varphi}`. -/
@[simp]
theorem substAlgEquivRestrictScalars_apply (φ : FormalCoordinate R) (f : R⸨X⸩) :
    substAlgEquivRestrictScalars k φ f = substAlgEquiv φ f :=
  (rfl)

end RestrictScalars

/-! ### Differentiation and residues -/

/-- *Chain rule for substitution of a formal coordinate.* The derivative of $`f (\varphi)` is
$`(Df)(\varphi) \cdot D\varphi`, over every commutative ring. -/
theorem derivative_substAlgEquiv (φ : FormalCoordinate R) (f : R⸨X⸩) :
    _root_.LaurentSeries.derivative R (substAlgEquiv φ f) =
      substAlgEquiv φ (_root_.LaurentSeries.derivative R f) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) := by
  simp only [← laurentSeriesDerivation_apply]
  set D := laurentSeriesDerivation R
  set σ := substAlgEquiv φ
  -- the chain rule for power series
  have hcoe (p : R⟦X⟧) : D (σ p) = σ (D p) * D φ.toPowerSeries := by
    simp only [D, σ, laurentSeriesDerivation_apply, substAlgEquiv_coe,
      ← PowerSeries.coe_derivative, FormalCoordinate.substAlgEquiv_apply,
      derivative_subst φ.hasSubst, PowerSeries.coe_mul]
  -- write `f * x = p` with `x = X ^ n` and `p` a power series, and cancel the unit `σ x`
  obtain ⟨⟨p, _, n, rfl⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (X : R⟦X⟧)) f
  simp only [_root_.LaurentSeries.coe_algebraMap] at hp
  set x : R⸨X⸩ := ((X ^ n : R⟦X⟧) : R⸨X⸩)
  have hx : IsUnit (σ x) := by
    rw [substAlgEquiv_coe]
    exact isUnit_coe_substAlgEquiv_X_pow φ n
  have h₁ : D (σ (f * x)) = D (σ p) := by rw [hp]
  have h₂ : σ (D (f * x)) = σ (D p) := by rw [hp]
  rw [map_mul, D.leibniz, hcoe, hcoe, smul_eq_mul, smul_eq_mul] at h₁
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at h₂
  refine hx.mul_left_cancel ?_
  linear_combination h₁ - D φ.toPowerSeries * h₂

/-- The residue of $`\varphi^{-(k+1)}\,d\varphi` is $`1` for $`k = 0` and $`0` otherwise, over every
commutative ring. -/
private theorem coeff_neg_one_substAlgEquiv_single_mul_derivative (φ : FormalCoordinate R)
    (k : ℕ) (c : R) :
    (substAlgEquiv φ (single (-((k + 1 : ℕ) : ℤ)) c) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) =
      if k = 0 then c else 0 := by
  obtain ⟨v, hv⟩ := φ.exists_unit_toPowerSeries_eq_X_mul
  have hpow : (↑(v ^ (-((k + 1 : ℕ) : ℤ))) : R⟦X⟧) = (↑v⁻¹ : R⟦X⟧) ^ (k + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  -- `φ ^ (-(k + 1)) φ' = X ^ (-(k + 1)) (v ^ (-k) + X v ^ (-(k + 1)) v')`
  have hφ' : (↑v⁻¹ : R⟦X⟧) ^ (k + 1) * d⁄dX (X * (v : R⟦X⟧)) =
      (↑v⁻¹ : R⟦X⟧) ^ k + X * ((↑v⁻¹ : R⟦X⟧) ^ (k + 1) * d⁄dX (v : R⟦X⟧)) := by
    have hv₁ : (↑v⁻¹ : R⟦X⟧) * v = 1 := Units.inv_mul v
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, pow_succ]
    linear_combination (↑v⁻¹ : R⟦X⟧) ^ k * hv₁
  have hprod : substAlgEquiv φ (single (-((k + 1 : ℕ) : ℤ)) c) *
      _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) =
      single (-((k + 1 : ℕ) : ℤ)) c * (((↑v⁻¹ : R⟦X⟧) ^ k +
        X * ((↑v⁻¹ : R⟦X⟧) ^ (k + 1) * d⁄dX (v : R⟦X⟧)) : R⟦X⟧) : R⸨X⸩) := by
    rw [substAlgEquiv_single_of_eq_X_mul φ hv, hv, ← hφ', ← hpow]
    simp only [mul_assoc, PowerSeries.coe_mul, PowerSeries.coe_derivative]
  rw [hprod, show (-1 : ℤ) = (k : ℤ) + -((k + 1 : ℕ) : ℤ) by push_cast; ring,
    coeff_single_mul_add, _root_.LaurentSeries.coeff_coe_powerSeries, map_add]
  rcases k with _ | n
  · simp
  · -- the universal coefficient identity for negative powers of a unit power series
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have h :=
      nsmul_coeff_val_inv_pow_succ_add_coeff_X_mul_val_inv_pow_add_two_mul_derivative_eq_zero v 1 n
    rw [one_smul, one_mul] at h
    exact (congrArg (c * ·) h).trans (mul_zero c)

/-- *Invariance of the residue under a formal coordinate change.* Over every commutative ring, the
residue of $`f(\varphi)\,d\varphi` is that of $`f\,dX`: the coefficient of $`X^{-1}` in
$`f(\varphi) \cdot D\varphi` is the coefficient of $`X^{-1}` in {lean}`f`. -/
theorem coeff_neg_one_substAlgEquiv_mul_derivative (φ : FormalCoordinate R) (f : R⸨X⸩) :
    (substAlgEquiv φ f * _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) =
      f.coeff (-1) := by
  -- Induction on the pole order `d` of `f`, removing the leading monomial at each step.
  suffices key : ∀ d : ℕ, ∀ f : R⸨X⸩, (∀ n < -(d : ℤ), f.coeff n = 0) →
      (substAlgEquiv φ f * _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff
        (-1) = f.coeff (-1) from
    key (-f.order).toNat f fun n hn ↦ coeff_eq_zero_of_lt_order (by omega)
  intro d
  induction d with
  | zero =>
    -- both sides vanish on power series
    intro f hf
    obtain ⟨p, rfl⟩ := mem_range_ofPowerSeries_iff.mpr fun n hn ↦ hf n (by omega)
    rw [substAlgEquiv_coe, ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul,
      PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    simp
  | succ d ih =>
    intro f hf
    set s : R⸨X⸩ := single (-((d + 1 : ℕ) : ℤ)) (f.coeff (-((d + 1 : ℕ) : ℤ)))
    have hs : ∀ n < -(d : ℤ), (f - s).coeff n = 0 := fun n hn ↦ by
      rw [coeff_sub, coeff_single]
      split_ifs with h
      · rw [h, sub_self]
      · rw [hf n (by omega), sub_zero]
    calc (substAlgEquiv φ f *
          _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1)
        = (substAlgEquiv φ (f - s) *
              _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) +
            (substAlgEquiv φ s *
              _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) := by
          rw [map_sub, sub_mul, coeff_sub, sub_add_cancel]
      _ = (f - s).coeff (-1) + s.coeff (-1) := by
          rw [ih _ hs, coeff_neg_one_substAlgEquiv_single_mul_derivative, coeff_single]
          split_ifs <;> first | rfl | omega
      _ = f.coeff (-1) := by rw [coeff_sub, sub_add_cancel]

/-! ### The composition order for $`\varphi = 2 X` and $`\psi = X + X^2` -/

section Check

/-- $`\psi = X + X^2` over $`\mathbb{Q}` is the Laurent series $`X + X^2`. -/
private theorem coe_toPowerSeries_X_add_X_sq :
    ((FormalCoordinate.ofStrictCoeffs (Pi.single 1 1) : FormalCoordinate ℚ).toPowerSeries :
      ℚ⸨X⸩) = single 1 1 + single 2 1 := by
  rw [FormalCoordinate.toPowerSeries_ofStrictCoeffs_single, map_add, map_mul, map_pow,
    ofPowerSeries_X, ofPowerSeries_C, HahnSeries.C_apply, single_pow, single_mul_single]
  simp

/-- For $`\varphi = 2 X` and $`\psi = X + X^2`:
$`\sigma_{\varphi}(\sigma_{\psi}(X)) = (\psi \circ \varphi)(X) = 2 X + 4 X^2`. -/
private theorem substAlgEquiv_two_X_mul_X_add_X_sq :
    (substAlgEquiv (FormalCoordinate.homothety (Units.mk0 (2 : ℚ) two_ne_zero)) *
      substAlgEquiv (FormalCoordinate.ofStrictCoeffs (Pi.single 1 1)) : ℚ⸨X⸩ ≃ₐ[ℚ] ℚ⸨X⸩)
      (single 1 1) = single 1 2 + single 2 4 := by
  rw [AlgEquiv.mul_apply, substAlgEquiv_single_one, coe_toPowerSeries_X_add_X_sq,
    substAlgEquiv_homothety, map_add, rescale_single, rescale_single]
  norm_num

/-- For $`\varphi = 2 X` and $`\psi = X + X^2`:
$`\sigma_{\psi}(\sigma_{\varphi}(X)) = (\varphi \circ \psi)(X) = 2 X + 2 X^2`. -/
private theorem substAlgEquiv_X_add_X_sq_mul_two_X :
    (substAlgEquiv (FormalCoordinate.ofStrictCoeffs (Pi.single 1 1)) *
      substAlgEquiv (FormalCoordinate.homothety (Units.mk0 (2 : ℚ) two_ne_zero)) :
      ℚ⸨X⸩ ≃ₐ[ℚ] ℚ⸨X⸩) (single 1 1) = single 1 2 + single 2 2 := by
  rw [AlgEquiv.mul_apply, substAlgEquiv_homothety, rescale_single, substAlgEquiv_single,
    zpow_one, zpow_one, IsUnit.unit_spec, coe_toPowerSeries_X_add_X_sq, mul_add,
    HahnSeries.C_apply, single_mul_single, single_mul_single]
  norm_num

/-- `σ_φ ∘ σ_ψ` is the automorphism of `ψ ∘ φ = ψ * φ`: for `φ = 2 X` and `ψ = X + X²`,
`ψ (φ (X)) = 2 X + 4 X²`. -/
example : substAlgEquiv (FormalCoordinate.ofStrictCoeffs (Pi.single 1 1) *
      FormalCoordinate.homothety (Units.mk0 (2 : ℚ) two_ne_zero)) (single 1 1) =
    single 1 2 + single 2 4 := by
  rw [substAlgEquiv_mul, substAlgEquiv_two_X_mul_X_add_X_sq]

/-- The two orders differ, in the coefficient of `X²`: `σ_φ ∘ σ_ψ ≠ σ_ψ ∘ σ_φ` for `φ = 2 X` and
`ψ = X + X²`. -/
example : (substAlgEquiv (FormalCoordinate.homothety (Units.mk0 (2 : ℚ) two_ne_zero)) *
      substAlgEquiv (FormalCoordinate.ofStrictCoeffs (Pi.single 1 1)) : ℚ⸨X⸩ ≃ₐ[ℚ] ℚ⸨X⸩) ≠
    substAlgEquiv (FormalCoordinate.ofStrictCoeffs (Pi.single 1 1)) *
      substAlgEquiv (FormalCoordinate.homothety (Units.mk0 (2 : ℚ) two_ne_zero)) := by
  intro h
  have h₂ := congr(($h (single 1 1)).coeff 2)
  rw [substAlgEquiv_two_X_mul_X_add_X_sq, substAlgEquiv_X_add_X_sq_mul_two_X] at h₂
  norm_num [coeff_single] at h₂

end Check

end TauCeti.LaurentSeries
