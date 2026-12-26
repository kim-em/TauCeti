/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Data.PNat.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal coordinates and automorphisms of power series rings

A formal coordinate over a commutative ring $`R` is a power series $`\varphi = u X + \cdots` with
zero constant coefficient and unit linear coefficient $`u`. Under composition,
$`(\varphi \cdot \psi)(X) = \varphi(\psi(X))`, formal coordinates form a group
{forward}`TauCeti.FormalCoordinate` $`R`: the identity is $`X`, and the inverse of $`\varphi` is
Mathlib's compositional inverse {name}`PowerSeries.substInvOfIsUnit`, whose coefficients are
determined recursively from the linear coefficient ({name}`PowerSeries.substInvFun`) and which is
the unique compositional inverse ({name}`PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X`). The linear
coefficient is a group homomorphism to $`R^x`; its kernel consists of the strict coordinates
$`X + \sum_{i \ge 1} b_i X^{i + 1}`, which correspond to arbitrary families $`(b_i)` of
coefficients. The homotheties $`X \mapsto u X` split the linear coefficient, and conjugating a
strict coordinate by the homothety by $`u` multiplies $`b_i` by $`u^i`. Applying a ring homomorphism
to the coefficients is a group homomorphism of formal coordinates.

Each formal coordinate $`\varphi` gives the substitution automorphism
$`\sigma_{\varphi} : f \mapsto f (\varphi)` of the $`R`-algebra $`R[\![X]\!]`. Since
$`f (\psi) (\varphi) = f (\psi (\varphi))`, the automorphisms compose as
$`\sigma_{\varphi} \circ \sigma_{\psi} = \sigma_{\psi \circ \varphi}`, so
$`\varphi \mapsto \sigma_{\varphi}` reverses products: it is an injective group homomorphism from
formal coordinates to the opposite of the automorphism group
$`\operatorname{Aut}_{R\text{-alg}}(R[\![X]\!])`, whose multiplication is composition. Every
substitution automorphism preserves constant coefficients, so it fixes the ideal $`(X)` and induces
the identity on $`R[\![X]\!] / (X) = R`.

Over a field $`K` the dictionary is complete. Every $`K`-algebra endomorphism $`\sigma` of
$`K[\![X]\!]` sends $`X` to a series of zero constant coefficient, since $`\sigma` maps the units
$`X - c`, $`c \ne 0`, to units; hence $`\sigma` is the substitution of $`\sigma X`, without any
continuity hypothesis ({name}`PowerSeries.algHom_eq_substAlgHom`). For an automorphism, $`\sigma X`
has a compositional inverse, so its linear coefficient is nonzero. Thus
$`\varphi \mapsto \sigma_{\varphi}` is an isomorphism between the formal coordinates over $`K` and
the opposite of $`\operatorname{Aut}_{K\text{-alg}}(K[\![X]\!])`, with inverse
$`\sigma \mapsto \sigma X`.

## Main definitions

* {forward}`TauCeti.FormalCoordinate` $`R`: the group of formal coordinates under composition.
* {forward}`TauCeti.FormalCoordinate.linearCoeff`: the linear coefficient, as a homomorphism to
  $`R^x`.
* {forward}`TauCeti.FormalCoordinate.map` $`f`: base change of formal coordinates along a ring
  homomorphism $`f` from $`R` to $`S`.
* {forward}`TauCeti.FormalCoordinate.ofStrictCoeffs` $`b`: the strict coordinate
  $`X + \sum_i b_i X^{i + 1}`.
* {forward}`TauCeti.FormalCoordinate.strictCoeffsEquiv`: strict coordinates correspond to their
  coefficient families $`\mathbb{N}+ \to R`.
* {forward}`TauCeti.FormalCoordinate.homothety` $`u`: the homothety $`X \mapsto u X` by a unit $`u`.
* {forward}`TauCeti.FormalCoordinate.unitsEquiv`: the equivalence $`\varphi \mapsto \varphi / X`
  between formal coordinates and $`R[\![X]\!]^\times`, with inverse $`u \mapsto X u`.
* {forward}`PowerSeries.toFormalCoordinate`: the formal coordinate
  $`f - C(\operatorname{constantCoeff}(f))` attached to a power series $`f` with unit linear
  coefficient.
* {forward}`TauCeti.FormalCoordinate.substAlgEquiv` $`\varphi`: the substitution automorphism
  $`f \mapsto f (\varphi)`.
* {forward}`TauCeti.FormalCoordinate.substAlgEquivHom`: the antihomomorphism
  $`\varphi \mapsto \sigma_{\varphi}`.
* {forward}`TauCeti.FormalCoordinate.ofAlgEquiv` $`\sigma`: over a field,
  the formal coordinate $`\sigma X`.
* {forward}`TauCeti.FormalCoordinate.substAlgEquivMulEquiv` $`K`: over a field, the isomorphism
  between formal coordinates and the opposite of the automorphism group of $`K[\![X]\!]`.

## Main results

* {forward}`TauCeti.FormalCoordinate.subst_subst_inv`,
  {forward}`TauCeti.FormalCoordinate.subst_inv_subst`:
  $`\varphi (\varphi^{-1} (x)) = x = \varphi^{-1} (\varphi (x))` for every substitutable
  multivariate series $`x`.
* {forward}`TauCeti.FormalCoordinate.substAlgEquiv_mul`:
  $`\sigma_{\varphi \circ \psi} = \sigma_{\psi} \circ \sigma_{\varphi}`.
* {forward}`TauCeti.FormalCoordinate.inv_ofStrictCoeffs_single_of_mul_self_eq_zero`: if $`e^2 = 0`,
  the inverse of $`X + e X^{n + 1}` is $`X - e X^{n + 1}`.
* {forward}`TauCeti.FormalCoordinate.toPowerSeries_inv_ofStrictCoeffs_single_one`: the inverse of
  $`X + a X^2` is $`\sum_{n \ge 0} (-a)^n C_n X^{n + 1}`, with $`C_n` the Catalan numbers.
* {forward}`TauCeti.FormalCoordinate.homothety_inv_mul_ofStrictCoeffs_mul_homothety`: conjugating
  $`X + \sum_i b_i X^{i + 1}` by the homothety by $`u` gives $`X + \sum_i u^i b_i X^{i + 1}`.
* {forward}`TauCeti.FormalCoordinate.map_substAlgEquiv`: substitution commutes with base change of
  the coefficients.
* {forward}`TauCeti.FormalCoordinate.constantCoeff_substAlgEquiv`: substitution automorphisms
  preserve constant coefficients.
* {forward}`TauCeti.FormalCoordinate.map_ker_constantCoeff_substAlgEquiv` and
  {forward}`TauCeti.FormalCoordinate.comap_ker_constantCoeff_substAlgEquiv`: substitution
  automorphisms fix the kernel of {name}`PowerSeries.constantCoeff`, which is $`(X)` by
  {name (scope := "TauCeti.RingTheory.PowerSeries.Ideal")}`PowerSeries.ker_constantCoeff`.
* {forward}`TauCeti.FormalCoordinate.substAlgEquiv_ofAlgEquiv`: over a field, every automorphism of
  $`K[\![X]\!]` is the substitution of its value at $`X`.
-/

public section

open PowerSeries

namespace TauCeti

/-- A formal coordinate over {lean}`R`: a power series $`\varphi = u X + \cdots` with zero constant
coefficient and unit linear coefficient $`u`. These are the changes of formal parameter
$`X \mapsto \varphi`. -/
@[ext]
structure FormalCoordinate (R : Type*) [CommRing R] where
  /-- The power series $`\varphi` of the coordinate change $`X \mapsto \varphi`. -/
  toPowerSeries : R⟦X⟧
  constantCoeff_toPowerSeries : constantCoeff toPowerSeries = 0
  isUnit_coeff_one : IsUnit (coeff 1 toPowerSeries)

namespace FormalCoordinate

variable {R : Type*} [CommRing R]

attribute [simp] constantCoeff_toPowerSeries

/-- A formal coordinate can be substituted into any power series. -/
theorem hasSubst (φ : FormalCoordinate R) : HasSubst φ.toPowerSeries :=
  .of_constantCoeff_zero' φ.constantCoeff_toPowerSeries

@[simp]
theorem X_subst_toPowerSeries (φ : FormalCoordinate R) :
    (X : R⟦X⟧).subst φ.toPowerSeries = φ.toPowerSeries :=
  subst_X φ.hasSubst

/-- A formal coordinate $`\varphi = u X + \cdots` is {name}`X` times the power series $`u + \cdots`,
a unit by {forward}`TauCeti.FormalCoordinate.isUnit_mk_coeff_succ`. -/
theorem toPowerSeries_eq_X_mul (φ : FormalCoordinate R) :
    φ.toPowerSeries = X * PowerSeries.mk fun n ↦ coeff (n + 1) φ.toPowerSeries := by
  simpa using eq_X_mul_shift_add_const φ.toPowerSeries

/-- The quotient $`\varphi / X = u + \cdots` of a formal coordinate by {name}`X` is a unit power
series. -/
theorem isUnit_mk_coeff_succ (φ : FormalCoordinate R) :
    IsUnit (PowerSeries.mk fun n ↦ coeff (n + 1) φ.toPowerSeries) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  exact φ.isUnit_coeff_one

/-- Over a nontrivial ring a formal coordinate has order one. -/
@[simp]
theorem order_toPowerSeries [Nontrivial R] (φ : FormalCoordinate R) : φ.toPowerSeries.order = 1 :=
  order_eq_nat.mpr ⟨φ.isUnit_coeff_one.ne_zero, fun i hi ↦ by
    simp [Nat.lt_one_iff.mp hi]⟩

/-- Over a nontrivial ring a formal coordinate is a nonzero power series. -/
theorem toPowerSeries_ne_zero [Nontrivial R] (φ : FormalCoordinate R) : φ.toPowerSeries ≠ 0 :=
  fun h ↦ by simpa [h] using φ.isUnit_coeff_one

/-- The product $`\varphi \cdot \psi` of formal coordinates is the composite $`\varphi \circ \psi`,
the series $`\varphi (\psi)`. -/
noncomputable instance : Mul (FormalCoordinate R) where
  mul φ ψ :=
    { toPowerSeries := φ.toPowerSeries.subst ψ.toPowerSeries
      constantCoeff_toPowerSeries :=
        constantCoeff_subst_eq_zero ψ.constantCoeff_toPowerSeries _ φ.constantCoeff_toPowerSeries
      isUnit_coeff_one := by
        rw [coeff_one_subst ψ.constantCoeff_toPowerSeries, Algebra.algebraMap_self_apply]
        exact φ.isUnit_coeff_one.mul ψ.isUnit_coeff_one }

/-- The identity coordinate {name}`X`. -/
noncomputable instance : One (FormalCoordinate R) where
  one := ⟨X, constantCoeff_X, by simp⟩

/-- The inverse of a formal coordinate is its compositional inverse. -/
noncomputable instance : Inv (FormalCoordinate R) where
  inv φ :=
    { toPowerSeries := φ.toPowerSeries.substInvOfIsUnit φ.isUnit_coeff_one
      constantCoeff_toPowerSeries := constantCoeff_substInvOfIsUnit _ _
      isUnit_coeff_one := by simp }

@[simp]
theorem toPowerSeries_mul (φ ψ : FormalCoordinate R) :
    (φ * ψ).toPowerSeries = φ.toPowerSeries.subst ψ.toPowerSeries := (rfl)

@[simp]
theorem toPowerSeries_one : (1 : FormalCoordinate R).toPowerSeries = X := (rfl)

@[simp]
theorem toPowerSeries_inv (φ : FormalCoordinate R) :
    φ⁻¹.toPowerSeries = φ.toPowerSeries.substInvOfIsUnit φ.isUnit_coeff_one := (rfl)

/-- Substituting {lean}`φ` and then {lean}`ψ` is substituting the composite
$`\varphi \circ \psi = \varphi \cdot \psi`. -/
theorem subst_subst (φ ψ : FormalCoordinate R) (f : R⟦X⟧) :
    PowerSeries.subst ψ.toPowerSeries (f.subst φ.toPowerSeries) = f.subst (φ * ψ).toPowerSeries :=
  subst_comp_subst_apply φ.hasSubst ψ.hasSubst f

/-- Formal coordinates form a group under composition. -/
noncomputable instance : Group (FormalCoordinate R) where
  mul_assoc φ ψ χ := FormalCoordinate.ext (subst_subst ψ χ _)
  one_mul φ := by
    ext1
    simp
  mul_one φ := by
    ext1
    simp
  inv_mul_cancel φ := by
    ext1
    simp [subst_substInvOfIsUnit_left _ φ.constantCoeff_toPowerSeries]

/-- A formal coordinate composed with its inverse is {name}`X`. -/
theorem toPowerSeries_mul_inv (φ : FormalCoordinate R) : (φ * φ⁻¹).toPowerSeries = X := by
  rw [mul_inv_cancel, toPowerSeries_one]

/-- The inverse of a formal coordinate composed with it is {name}`X`. -/
theorem toPowerSeries_inv_mul (φ : FormalCoordinate R) : (φ⁻¹ * φ).toPowerSeries = X := by
  rw [inv_mul_cancel, toPowerSeries_one]

/-- A formal coordinate $`\varphi = u X + \cdots` is {name}`X` times a unit power series. -/
theorem exists_unit_toPowerSeries_eq_X_mul (φ : FormalCoordinate R) :
    ∃ v : R⟦X⟧ˣ, φ.toPowerSeries = X * (v : R⟦X⟧) :=
  exists_unit_eq_X_mul_of_subst_eq_X φ.constantCoeff_toPowerSeries (toPowerSeries_inv_mul φ)

section Points

variable {σ : Type*} {x : MvPowerSeries σ R}

/-- A formal coordinate evaluated at a substitutable series {lean}`x` is again substitutable. -/
theorem hasSubst_subst (φ : FormalCoordinate R) (hx : HasSubst x) :
    HasSubst (PowerSeries.subst x φ.toPowerSeries) := by
  simpa [coe_substAlgHom] using φ.hasSubst.comp hx

/-- Evaluating the composite $`\varphi \circ \psi` at {lean}`x` is evaluating {lean}`φ` at
$`\psi (x)`. -/
theorem subst_toPowerSeries_mul (φ ψ : FormalCoordinate R) (hx : HasSubst x) :
    PowerSeries.subst x (φ * ψ).toPowerSeries =
      PowerSeries.subst (PowerSeries.subst x ψ.toPowerSeries) φ.toPowerSeries := by
  rw [toPowerSeries_mul, subst_comp_subst_apply ψ.hasSubst hx]

/-- $`\varphi (\varphi^{-1} (x)) = x`. -/
theorem subst_subst_inv (φ : FormalCoordinate R) (hx : HasSubst x) :
    PowerSeries.subst (PowerSeries.subst x φ⁻¹.toPowerSeries) φ.toPowerSeries = x := by
  rw [← subst_toPowerSeries_mul _ _ hx, mul_inv_cancel, toPowerSeries_one, subst_X hx]

/-- $`\varphi^{-1} (\varphi (x)) = x`. -/
theorem subst_inv_subst (φ : FormalCoordinate R) (hx : HasSubst x) :
    PowerSeries.subst (PowerSeries.subst x φ.toPowerSeries) φ⁻¹.toPowerSeries = x := by
  rw [← subst_toPowerSeries_mul _ _ hx, inv_mul_cancel, toPowerSeries_one, subst_X hx]

end Points

/-- The linear coefficient of a formal coordinate, as a homomorphism to the units of {lean}`R`. -/
noncomputable def linearCoeff : FormalCoordinate R →* Rˣ where
  toFun φ := φ.isUnit_coeff_one.unit
  map_one' := by ext; simp
  map_mul' φ ψ := by
    ext
    simp [coeff_one_subst ψ.constantCoeff_toPowerSeries]

@[simp]
theorem val_linearCoeff (φ : FormalCoordinate R) :
    (linearCoeff φ : R) = coeff 1 φ.toPowerSeries := (rfl)

/-- The substitution automorphism $`\sigma_{\varphi} : f \mapsto f (\varphi)` of {lean}`R⟦X⟧`, with
inverse the substitution of the compositional inverse of {lean}`φ`. -/
noncomputable def substAlgEquiv (φ : FormalCoordinate R) : R⟦X⟧ ≃ₐ[R] R⟦X⟧ :=
  .ofAlgHom (substAlgHom φ.hasSubst) (substAlgHom φ⁻¹.hasSubst)
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, coe_substAlgHom, coe_substAlgHom, subst_subst, inv_mul_cancel]
      simp)
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, coe_substAlgHom, coe_substAlgHom, subst_subst, mul_inv_cancel]
      simp)

@[simp]
theorem substAlgEquiv_apply (φ : FormalCoordinate R) (f : R⟦X⟧) :
    φ.substAlgEquiv f = f.subst φ.toPowerSeries := by
  simp [substAlgEquiv, coe_substAlgHom]

theorem substAlgEquiv_X (φ : FormalCoordinate R) : φ.substAlgEquiv X = φ.toPowerSeries := by
  simp

@[simp]
theorem substAlgEquiv_symm (φ : FormalCoordinate R) : φ.substAlgEquiv.symm = φ⁻¹.substAlgEquiv :=
  AlgEquiv.ext fun f ↦ by simp [substAlgEquiv, coe_substAlgHom]

@[simp]
theorem inv_substAlgEquiv (φ : FormalCoordinate R) : (φ.substAlgEquiv)⁻¹ = φ⁻¹.substAlgEquiv := by
  rw [AlgEquiv.aut_inv, substAlgEquiv_symm]

/-- Substitution automorphisms reverse composition:
$`\sigma_{\varphi \circ \psi} = \sigma_{\psi} \circ \sigma_{\varphi}`, since
$`f (\varphi (\psi)) = f (\varphi) (\psi)`. -/
@[simp]
theorem substAlgEquiv_mul (φ ψ : FormalCoordinate R) :
    (φ * ψ).substAlgEquiv = ψ.substAlgEquiv * φ.substAlgEquiv :=
  AlgEquiv.ext fun f ↦ by simp [subst_subst]

open scoped commutatorElement in
/-- Because $`\varphi \mapsto \sigma_{\varphi}` reverses composition, it sends the group commutator
{lean}`⁅φ, ψ⁆` to $`[\sigma_{\psi^{-1}}, \sigma_{\varphi^{-1}}]`. -/
@[simp]
theorem substAlgEquiv_commutatorElement (φ ψ : FormalCoordinate R) :
    (⁅φ, ψ⁆).substAlgEquiv = ⁅ψ⁻¹.substAlgEquiv, φ⁻¹.substAlgEquiv⁆ := by
  simp [commutatorElement_def, mul_assoc]

@[simp]
theorem substAlgEquiv_one : (1 : FormalCoordinate R).substAlgEquiv = 1 :=
  AlgEquiv.ext fun f ↦ by simp

/-- A formal coordinate is determined by its substitution automorphism. -/
theorem substAlgEquiv_injective :
    Function.Injective (substAlgEquiv : FormalCoordinate R → R⟦X⟧ ≃ₐ[R] R⟦X⟧) := fun φ ψ h ↦
  FormalCoordinate.ext <| by rw [← substAlgEquiv_X, h, substAlgEquiv_X]

/-- Substitution by a formal coordinate preserves constant coefficients. -/
@[simp]
theorem constantCoeff_subst_toPowerSeries (φ : FormalCoordinate R) (f : R⟦X⟧) :
    constantCoeff (f.subst φ.toPowerSeries) = constantCoeff f := by
  -- the multivariate constant coefficient of `f (φ)` is its univariate one
  exact (constantCoeff_subst_of_constantCoeff_zero φ.constantCoeff_toPowerSeries f).trans
    (Algebra.algebraMap_self_apply _)

/-- Substitution automorphisms preserve constant coefficients: they fix the ideal $`(X)` and
induce the identity on $`R[\![X]\!] / (X) = R`. -/
theorem constantCoeff_substAlgEquiv (φ : FormalCoordinate R) (f : R⟦X⟧) :
    constantCoeff (φ.substAlgEquiv f) = constantCoeff f := by
  simp

/-- The substitution equivalence {lean}`φ.substAlgEquiv` preserves the kernel of
{name}`PowerSeries.constantCoeff` under preimage. -/
@[simp]
theorem comap_ker_constantCoeff_substAlgEquiv (φ : FormalCoordinate R) :
    (RingHom.ker (constantCoeff (R := R))).comap φ.substAlgEquiv =
      RingHom.ker (constantCoeff (R := R)) := by
  ext f
  simp

/-- The substitution equivalence {lean}`φ.substAlgEquiv` maps the kernel of
{name}`PowerSeries.constantCoeff` onto itself. -/
@[simp]
theorem map_ker_constantCoeff_substAlgEquiv (φ : FormalCoordinate R) :
    (RingHom.ker (constantCoeff (R := R))).map φ.substAlgEquiv =
      RingHom.ker (constantCoeff (R := R)) := by
  simpa only [comap_ker_constantCoeff_substAlgEquiv] using
    Ideal.map_comap_of_surjective (φ.substAlgEquiv : R⟦X⟧ →+* R⟦X⟧) φ.substAlgEquiv.surjective
      (RingHom.ker (constantCoeff (R := R)))

/-- The map $`\varphi \mapsto \sigma_{\varphi}` from formal coordinates to the opposite of the
automorphism group of {lean}`R⟦X⟧`. It is a homomorphism because
$`\sigma_{\varphi \circ \psi} = \sigma_{\psi} \circ \sigma_{\varphi}`. -/
noncomputable def substAlgEquivHom : FormalCoordinate R →* (R⟦X⟧ ≃ₐ[R] R⟦X⟧)ᵐᵒᵖ where
  toFun φ := .op φ.substAlgEquiv
  map_one' := by simp
  map_mul' φ ψ := by simp

@[simp]
theorem substAlgEquivHom_apply (φ : FormalCoordinate R) :
    substAlgEquivHom φ = .op φ.substAlgEquiv := (rfl)

theorem substAlgEquivHom_injective :
    Function.Injective (substAlgEquivHom : FormalCoordinate R →* (R⟦X⟧ ≃ₐ[R] R⟦X⟧)ᵐᵒᵖ) :=
  MulOpposite.op_injective.comp substAlgEquiv_injective

section map

variable {S : Type*} [CommRing S]

/-- Base change of formal coordinates along a ring homomorphism {lean}`f : R →+* S`, applying
{lean}`f` to every coefficient. It is a group homomorphism since base change commutes with
composition. -/
noncomputable def map (f : R →+* S) : FormalCoordinate R →* FormalCoordinate S where
  toFun φ :=
    { toPowerSeries := PowerSeries.map f φ.toPowerSeries
      constantCoeff_toPowerSeries := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          φ.constantCoeff_toPowerSeries, map_zero]
      isUnit_coeff_one := by simpa using φ.isUnit_coeff_one.map f }
  map_one' := FormalCoordinate.ext (map_X f)
  map_mul' φ ψ := FormalCoordinate.ext (map_subst ψ.hasSubst _)

@[simp]
theorem toPowerSeries_map (f : R →+* S) (φ : FormalCoordinate R) :
    (map f φ).toPowerSeries = PowerSeries.map f φ.toPowerSeries := (rfl)

/-- Base change of formal coordinates along the identity changes nothing. -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (FormalCoordinate R) :=
  MonoidHom.ext fun _ ↦ FormalCoordinate.ext rfl

/-- Successive base changes of a formal coordinate agree with base change along the composite. -/
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) (φ : FormalCoordinate R) :
    map (g.comp f) φ = map g (map f φ) :=
  FormalCoordinate.ext rfl

/-- Base change of coefficients commutes with the linear coefficient. -/
@[simp]
theorem linearCoeff_map (f : R →+* S) (φ : FormalCoordinate R) :
    linearCoeff (map f φ) = Units.map f (linearCoeff φ) :=
  Units.ext <| by simp

/-- Base change of coefficients maps strict coordinates to strict coordinates. -/
theorem ker_linearCoeff_le_comap_map (f : R →+* S) :
    (linearCoeff (R := R)).ker ≤ (linearCoeff (R := S)).ker.comap (map f) := by
  intro φ hφ
  rw [Subgroup.mem_comap, MonoidHom.mem_ker, linearCoeff_map, MonoidHom.mem_ker.mp hφ, map_one]

/-- Substitution is natural in the coefficients: base change along {lean}`f` carries $`p (\varphi)`
to the substitution of the base-changed coordinate into the base-changed series. -/
theorem map_substAlgEquiv (f : R →+* S) (φ : FormalCoordinate R) (p : R⟦X⟧) :
    PowerSeries.map f (φ.substAlgEquiv p) = (map f φ).substAlgEquiv (PowerSeries.map f p) := by
  rw [substAlgEquiv_apply, substAlgEquiv_apply, toPowerSeries_map]
  -- `PowerSeries.map` is by definition `MvPowerSeries.map` over `Unit`, the form in which
  -- Mathlib states `PowerSeries.map_subst`
  exact map_subst φ.hasSubst p

end map

section Strict

/-- The strict formal coordinate $`X + \sum_{i \ge 1} b_i X^{i + 1}` with coefficients {lean}`b`. -/
noncomputable def ofStrictCoeffs (b : ℕ+ → R) : FormalCoordinate R where
  toPowerSeries :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else if n = 1 then 1 else b (n - 1).toPNat'
  constantCoeff_toPowerSeries := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  isUnit_coeff_one := by simp

@[simp]
theorem coeff_succ_ofStrictCoeffs (b : ℕ+ → R) (i : ℕ+) :
    coeff (i + 1) (ofStrictCoeffs b).toPowerSeries = b i := by
  simp [ofStrictCoeffs, i.ne_zero]

@[simp]
theorem coeff_one_ofStrictCoeffs (b : ℕ+ → R) : coeff 1 (ofStrictCoeffs b).toPowerSeries = 1 := by
  simp [ofStrictCoeffs]

/-- The strict coordinate with all coefficients $`b_i = 0` is the identity coordinate {name}`X`. -/
@[simp]
theorem ofStrictCoeffs_zero : ofStrictCoeffs (0 : ℕ+ → R) = 1 :=
  FormalCoordinate.ext <| PowerSeries.ext fun n ↦ by
    rcases n with _ | _ | n <;> simp [ofStrictCoeffs, coeff_X]

/-- The strict coordinate whose only nonzero coefficient is $`b_n = e` is $`X + e X^{n + 1}`. -/
theorem toPowerSeries_ofStrictCoeffs_single (n : ℕ+) (e : R) :
    (ofStrictCoeffs (Pi.single n e)).toPowerSeries = X + C e * X ^ ((n : ℕ) + 1) :=
  PowerSeries.ext fun k ↦ by
    rcases k with _ | _ | k
    · simp
    · simp [coeff_X]
    · have h := coeff_succ_ofStrictCoeffs (Pi.single n e) k.succPNat
      rw [Nat.succPNat_coe] at h
      rw [h, map_add, coeff_X, coeff_C_mul_X_pow, Pi.single_apply]
      by_cases hk : k.succPNat = n
      · have hk' : k + 1 = n := by rw [← hk, Nat.succPNat_coe]
        simp [hk, hk']
      · have hk' : k + 1 ≠ n := fun h' ↦
          hk (PNat.coe_injective (by rw [Nat.succPNat_coe]; exact h'))
        simp [hk, hk']

/-- If $`e^2 = 0`, the inverse of $`X + e X^{n + 1}` is $`X - e X^{n + 1}`. -/
theorem inv_ofStrictCoeffs_single_of_mul_self_eq_zero (n : ℕ+) {e : R} (he : e * e = 0) :
    (ofStrictCoeffs (Pi.single n e))⁻¹ = ofStrictCoeffs (Pi.single n (-e)) := by
  refine inv_eq_of_mul_eq_one_right (FormalCoordinate.ext ?_)
  have hC : C e * C (-e) = 0 := by rw [← map_mul, mul_neg, he, neg_zero, map_zero]
  rw [toPowerSeries_mul, toPowerSeries_one, toPowerSeries_ofStrictCoeffs_single n e,
    subst_X_add_C_mul_X_pow (hasSubst _), toPowerSeries_ofStrictCoeffs_single]
  -- Substitution produces the constant `MvPowerSeries.C e` over `Unit`, which is `C e`;
  -- then `e (X - e X^(n + 1))^(n + 1) = e X^(n + 1)`.
  change _ + C e * _ = _
  rw [mul_add_mul_pow_of_mul_eq_zero hC, map_neg]
  ring

/-- The inverse of the coordinate $`X + a X^2` is
$`X C(-a X) = \sum_{n \ge 0} (-a)^n C_n X^{n + 1}`, where $`C = \sum_n C_n X^n` is the generating
series of the Catalan numbers. -/
theorem toPowerSeries_inv_ofStrictCoeffs_single_one (a : R) :
    (ofStrictCoeffs (Pi.single 1 a))⁻¹.toPowerSeries =
      X * rescale (-a) (catalanSeries.map (Nat.castRingHom R)) := by
  have h : (ofStrictCoeffs (Pi.single 1 a)).toPowerSeries = X + C a * X ^ 2 := by
    simpa using toPowerSeries_ofStrictCoeffs_single 1 a
  rw [toPowerSeries_inv, substInvOfIsUnit_congr h _ (by rw [← h]; simp),
    substInvOfIsUnit_X_add_C_mul_X_sq]

-- The inverse of `X + X²` is `X - X² + 2 X³ - 5 X⁴ + 14 X⁵ - ⋯`, with signed Catalan coefficients.
example :
    (List.range 6).map (fun n ↦ coeff n (ofStrictCoeffs (Pi.single 1 (1 : ℤ)))⁻¹.toPowerSeries) =
      [0, 1, -1, 2, -5, 14] := by
  simp only [toPowerSeries_inv_ofStrictCoeffs_single_one]
  simp [List.range_succ, catalanSeries_coeff, catalan_succ', Finset.Nat.sum_antidiagonal_succ]

/-- The coordinates $`X + \sum_i b_i X^{i + 1}` are strict: their linear coefficient is $`1`. -/
theorem ofStrictCoeffs_mem_ker_linearCoeff (b : ℕ+ → R) :
    ofStrictCoeffs b ∈ (linearCoeff (R := R)).ker :=
  MonoidHom.mem_ker.mpr <| Units.ext <| coeff_one_ofStrictCoeffs b

/-- A strict formal coordinate, one with linear coefficient $`1`, is determined by the coefficients
$`b_i` of $`X^{i + 1}`, $`i \ge 1`, and every family of them occurs: strict coordinates are the
series $`X + \sum_i b_i X^{i + 1}`. -/
noncomputable def strictCoeffsEquiv : (ℕ+ → R) ≃ (linearCoeff (R := R)).ker where
  toFun b := ⟨ofStrictCoeffs b, ofStrictCoeffs_mem_ker_linearCoeff b⟩
  invFun φ i := coeff (i + 1) φ.val.toPowerSeries
  left_inv b := funext (coeff_succ_ofStrictCoeffs b)
  right_inv φ := by
    have h1 : coeff 1 φ.val.toPowerSeries = 1 := congrArg Units.val
        (MonoidHom.mem_ker.mp φ.property)
    refine Subtype.ext <| FormalCoordinate.ext <| PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | n
    · simp [ofStrictCoeffs, coeff_zero_eq_constantCoeff_apply]
    · simp [ofStrictCoeffs, h1]
    · simp [ofStrictCoeffs, Nat.toPNat']

@[simp]
theorem coe_strictCoeffsEquiv_apply (b : ℕ+ → R) :
    (strictCoeffsEquiv b : FormalCoordinate R) = ofStrictCoeffs b := (rfl)

@[simp]
theorem strictCoeffsEquiv_symm_apply (φ : (linearCoeff (R := R)).ker) (i : ℕ+) :
    strictCoeffsEquiv.symm φ i = coeff (i + 1) φ.val.toPowerSeries := (rfl)

/-- Base change of $`X + \sum_i b_i X^{i + 1}` along {lean}`f` is $`X + \sum_i f(b_i) X^{i + 1}`. -/
@[simp]
theorem map_ofStrictCoeffs {S : Type*} [CommRing S] (f : R →+* S) (b : ℕ+ → R) :
    map f (ofStrictCoeffs b) = ofStrictCoeffs (f ∘ b) :=
  FormalCoordinate.ext <| PowerSeries.ext fun n ↦ by
    simp only [toPowerSeries_map, coeff_map, ofStrictCoeffs, coeff_mk, Function.comp_apply]
    split_ifs <;> simp

end Strict

section Homothety

/-- The *homothety* $`X \mapsto u X` by a unit $`u`, as a formal coordinate. The homotheties split
the linear coefficient ({forward}`TauCeti.FormalCoordinate.linearCoeff_homothety`). -/
noncomputable def homothety : Rˣ →* FormalCoordinate R where
  toFun u :=
    { toPowerSeries := (u : R) • X
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by simp }
  map_one' := FormalCoordinate.ext (one_smul R X)
  map_mul' u v := FormalCoordinate.ext <| by
    rw [toPowerSeries_mul]
    dsimp only
    rw [subst_smul (HasSubst.smul_X' _), subst_X (HasSubst.smul_X' _), Units.val_mul, mul_smul]

/-- The homothety by {lean}`u` is the series $`u X`. -/
@[simp]
theorem toPowerSeries_homothety (u : Rˣ) : (homothety u).toPowerSeries = (u : R) • X :=
  (rfl)

/-- The linear coefficient of the homothety by {lean}`u` is {lean}`u`. -/
@[simp]
theorem linearCoeff_homothety (u : Rˣ) : linearCoeff (homothety u) = u :=
  Units.ext <| by simp [linearCoeff]

/-- Base change of the homothety by {lean}`u` along {lean}`f` is the homothety by the image of
{lean}`u`. -/
@[simp]
theorem map_homothety {S : Type*} [CommRing S] (f : R →+* S) (u : Rˣ) :
    map f (homothety u) = homothety (Units.map f u) :=
  FormalCoordinate.ext <| by simp [smul_eq_C_mul]

/-- Left-multiplying a formal coordinate by {lean}`homothety u` scales its power series by
{lean}`u`. -/
theorem toPowerSeries_homothety_mul (u : Rˣ) (φ : FormalCoordinate R) :
    (homothety u * φ).toPowerSeries = (u : R) • φ.toPowerSeries := by
  rw [toPowerSeries_mul, toPowerSeries_homothety, subst_smul φ.hasSubst, subst_X φ.hasSubst]

/-- Right-multiplying a formal coordinate by {lean}`homothety u` rescales its variable by {lean}`u`.
-/
theorem toPowerSeries_mul_homothety (φ : FormalCoordinate R) (u : Rˣ) :
    (φ * homothety u).toPowerSeries = rescale (u : R) φ.toPowerSeries := by
  rw [toPowerSeries_mul, toPowerSeries_homothety, ← rescale_eq_subst]

/-- Conjugating a formal coordinate {lean}`φ` by the homothety by {lean}`u` gives the coordinate
$`u^{-1} \varphi(u X)`, whose coefficient of $`X^n` is $`u^{n-1}` times that of {lean}`φ`. -/
theorem coeff_homothety_inv_mul_mul_homothety (u : Rˣ) (φ : FormalCoordinate R) (n : ℕ) :
    coeff n (homothety u⁻¹ * φ * homothety u).toPowerSeries =
      ↑u⁻¹ * (u : R) ^ n * coeff n φ.toPowerSeries := by
  rw [mul_assoc, toPowerSeries_homothety_mul, toPowerSeries_mul_homothety, coeff_smul,
    coeff_rescale, smul_eq_mul, mul_assoc]

/-- Conjugating the strict coordinate $`X + \sum_i b_i X^{i + 1}` by the homothety by {lean}`u`
gives $`u^{-1} \varphi(u X) = X + \sum_i u^i b_i X^{i + 1}`. -/
theorem homothety_inv_mul_ofStrictCoeffs_mul_homothety (u : Rˣ) (b : ℕ+ → R) :
    homothety u⁻¹ * ofStrictCoeffs b * homothety u =
      ofStrictCoeffs fun i ↦ (u : R) ^ (i : ℕ) * b i :=
  FormalCoordinate.ext <| PowerSeries.ext fun n ↦ by
    rw [coeff_homothety_inv_mul_mul_homothety]
    rcases n with _ | _ | n
    · simp [coeff_zero_eq_constantCoeff_apply]
    · simp
    · have h := coeff_succ_ofStrictCoeffs b ⟨n + 1, n.succ_pos⟩
      have h' := coeff_succ_ofStrictCoeffs (fun i ↦ (u : R) ^ (i : ℕ) * b i) ⟨n + 1, n.succ_pos⟩
      simp only [PNat.mk_coe] at h h'
      simp [h, h', pow_succ', mul_assoc]

end Homothety

section UnitsEquiv

/-- Factoring out {name}`X` identifies formal coordinates $`\varphi = u X + \cdots` with the units
of {lean}`R⟦X⟧` as types ({lean}`FormalCoordinate R` has multiplication by substitution, whereas
{lean}`R⟦X⟧ˣ` has Cauchy multiplication): $`\varphi` corresponds to its coefficient shift
$`\varphi / X`, whose constant coefficient is the unit linear coefficient of $`\varphi`, and a unit
$`u \in R[\![X]\!]^\times` corresponds to $`X \cdot u`. -/
noncomputable def unitsEquiv : FormalCoordinate R ≃ R⟦X⟧ˣ where
  toFun φ :=
    let s : R⟦X⟧ := PowerSeries.mk fun n ↦ coeff (n + 1) φ.toPowerSeries
    have hs : constantCoeff s = φ.linearCoeff := by simp [s]
    Units.mk s (invOfUnit s φ.linearCoeff) (mul_invOfUnit s _ hs) (invOfUnit_mul s _ hs)
  invFun u :=
    { toPowerSeries := X * (u : R⟦X⟧)
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by simpa using isUnit_iff_constantCoeff.mp u.isUnit }
  left_inv φ := FormalCoordinate.ext <| by
    simpa [φ.constantCoeff_toPowerSeries] using (eq_X_mul_shift_add_const φ.toPowerSeries).symm
  right_inv u := Units.ext <| PowerSeries.ext fun n ↦ by simp

/-- The underlying power series of {lean}`φ.unitsEquiv` is the coefficient shift $`\varphi / X`. -/
theorem val_unitsEquiv (φ : FormalCoordinate R) :
    (φ.unitsEquiv : R⟦X⟧) = PowerSeries.mk fun n ↦ coeff (n + 1) φ.toPowerSeries := (rfl)

@[simp]
theorem coeff_val_unitsEquiv (φ : FormalCoordinate R) (n : ℕ) :
    coeff n (φ.unitsEquiv : R⟦X⟧) = coeff (n + 1) φ.toPowerSeries := by
  rw [val_unitsEquiv, coeff_mk]

@[simp]
theorem constantCoeff_val_unitsEquiv (φ : FormalCoordinate R) :
    constantCoeff (φ.unitsEquiv : R⟦X⟧) = coeff 1 φ.toPowerSeries := by
  rw [val_unitsEquiv, constantCoeff_mk]

@[simp]
theorem units_map_constantCoeff_unitsEquiv (φ : FormalCoordinate R) :
    Units.map ↑(constantCoeff (R := R)) φ.unitsEquiv = φ.linearCoeff :=
  Units.ext (constantCoeff_val_unitsEquiv φ)

@[simp]
theorem toPowerSeries_unitsEquiv_symm (u : R⟦X⟧ˣ) :
    (unitsEquiv.symm u).toPowerSeries = X * (u : R⟦X⟧) := (rfl)

@[simp]
theorem X_mul_val_unitsEquiv (φ : FormalCoordinate R) :
    X * (φ.unitsEquiv : R⟦X⟧) = φ.toPowerSeries :=
  (toPowerSeries_unitsEquiv_symm φ.unitsEquiv).symm.trans
    (congrArg toPowerSeries (unitsEquiv.symm_apply_apply φ))

@[simp]
theorem val_unitsEquiv_mul_X (φ : FormalCoordinate R) :
    (φ.unitsEquiv : R⟦X⟧) * X = φ.toPowerSeries := by
  rw [mul_comm, X_mul_val_unitsEquiv]

@[simp]
theorem linearCoeff_unitsEquiv_symm (u : R⟦X⟧ˣ) :
    (unitsEquiv.symm u).linearCoeff = Units.map ↑(constantCoeff (R := R)) u :=
  Units.ext <| by simp

@[simp]
theorem unitsEquiv_one : (1 : FormalCoordinate R).unitsEquiv = 1 :=
  Units.ext <| X_mul_injective <| by simp

@[simp]
theorem unitsEquiv_symm_one : unitsEquiv.symm (1 : R⟦X⟧ˣ) = 1 :=
  FormalCoordinate.ext <| by simp

@[simp]
theorem unitsEquiv_homothety (u : Rˣ) :
    (homothety u).unitsEquiv = Units.map ↑(C (R := R)) u :=
  Units.ext <| X_mul_injective <| by simp [mul_comm X, Algebra.smul_def]

@[simp]
theorem unitsEquiv_homothety_mul (u : Rˣ) (φ : FormalCoordinate R) :
    (homothety u * φ).unitsEquiv = Units.map ↑(C (R := R)) u * φ.unitsEquiv := by
  apply Units.ext
  apply X_mul_injective
  dsimp only
  rw [X_mul_val_unitsEquiv, toPowerSeries_homothety_mul]
  simp [Algebra.smul_def, mul_left_comm X]

/-- Right-multiplying a formal coordinate by {lean}`homothety u` rescales {lean}`φ.unitsEquiv` by
{lean}`u` and multiplies by {lean}`C (u : R)`. -/
theorem unitsEquiv_mul_homothety (φ : FormalCoordinate R) (u : Rˣ) :
    (φ * homothety u).unitsEquiv =
      Units.map ↑(C (R := R)) u * Units.map ↑(rescale (u : R)) φ.unitsEquiv := by
  apply Units.ext
  apply X_mul_injective
  dsimp only
  rw [X_mul_val_unitsEquiv, toPowerSeries_mul_homothety, ← X_mul_val_unitsEquiv φ, map_mul,
    rescale_X]
  simp [mul_left_comm X, mul_assoc]

@[simp]
theorem map_unitsEquiv {S : Type*} [CommRing S] (f : R →+* S) (φ : FormalCoordinate R) :
    Units.map ↑(PowerSeries.map f) φ.unitsEquiv = (map f φ).unitsEquiv :=
  Units.ext <| PowerSeries.ext fun n ↦ by simp

@[simp]
theorem map_unitsEquiv_symm {S : Type*} [CommRing S] (f : R →+* S) (u : R⟦X⟧ˣ) :
    map f (unitsEquiv.symm u) = unitsEquiv.symm (Units.map ↑(PowerSeries.map f) u) :=
  FormalCoordinate.ext <| by simp

end UnitsEquiv

section Field

variable {K : Type*} [Field K]

/-- Over a field, the formal coordinate {lean}`σ X` defined by an automorphism {lean}`σ` of
{lean}`K⟦X⟧`. -/
noncomputable def ofAlgEquiv (σ : K⟦X⟧ ≃ₐ[K] K⟦X⟧) : FormalCoordinate K where
  toPowerSeries := σ X
  constantCoeff_toPowerSeries := σ.toAlgHom.constantCoeff_apply_X
  -- The inverse image `σ⁻¹ X` is a compositional inverse of `σ X`.
  isUnit_coeff_one := isUnit_coeff_one_of_subst_eq_X (P := σ.symm X)
    (.of_constantCoeff_zero' σ.toAlgHom.constantCoeff_apply_X)
    (by simpa using (σ.toAlgHom.apply_eq_subst (σ.symm X)).symm)

@[simp]
theorem toPowerSeries_ofAlgEquiv (σ : K⟦X⟧ ≃ₐ[K] K⟦X⟧) : (ofAlgEquiv σ).toPowerSeries = σ X :=
  (rfl)

/-- Over a field, every automorphism of {lean}`K⟦X⟧` is the substitution of its value at {name}`X`.
-/
@[simp]
theorem substAlgEquiv_ofAlgEquiv (σ : K⟦X⟧ ≃ₐ[K] K⟦X⟧) : (ofAlgEquiv σ).substAlgEquiv = σ :=
  AlgEquiv.ext fun f ↦ by simpa using (σ.toAlgHom.apply_eq_subst f).symm

@[simp]
theorem ofAlgEquiv_substAlgEquiv (φ : FormalCoordinate K) : ofAlgEquiv φ.substAlgEquiv = φ :=
  FormalCoordinate.ext φ.substAlgEquiv_X

variable (K) in
/-- Over a field, $`\varphi \mapsto \sigma_{\varphi}` is an isomorphism between the group of formal
coordinates and the opposite of the automorphism group of {lean}`K⟦X⟧`, with inverse
$`\sigma \mapsto \sigma X`. -/
noncomputable def substAlgEquivMulEquiv : FormalCoordinate K ≃* (K⟦X⟧ ≃ₐ[K] K⟦X⟧)ᵐᵒᵖ where
  __ := substAlgEquivHom
  invFun σ := ofAlgEquiv σ.unop
  left_inv := ofAlgEquiv_substAlgEquiv
  right_inv σ := MulOpposite.unop_injective (substAlgEquiv_ofAlgEquiv σ.unop)

@[simp]
theorem substAlgEquivMulEquiv_apply (φ : FormalCoordinate K) :
    substAlgEquivMulEquiv K φ = .op φ.substAlgEquiv := (rfl)

@[simp]
theorem substAlgEquivMulEquiv_symm_apply (σ : (K⟦X⟧ ≃ₐ[K] K⟦X⟧)ᵐᵒᵖ) :
    (substAlgEquivMulEquiv K).symm σ = ofAlgEquiv σ.unop := (rfl)

end Field

end FormalCoordinate

end TauCeti

namespace PowerSeries

open TauCeti

variable {R : Type*} [CommRing R]

/-- Subtracts the constant term of a power series {lean}`f` with unit linear coefficient to form the
formal coordinate {lean}`f - C (constantCoeff f)`. -/
noncomputable def toFormalCoordinate (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    FormalCoordinate R where
  toPowerSeries := f - C (constantCoeff f)
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by simpa [coeff_C] using hf

@[simp]
theorem toPowerSeries_toFormalCoordinate (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    (f.toFormalCoordinate hf).toPowerSeries = f - C (constantCoeff f) := (rfl)

@[simp]
theorem linearCoeff_toFormalCoordinate (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    (f.toFormalCoordinate hf).linearCoeff = hf.unit :=
  Units.ext <| by simp

@[simp]
theorem toFormalCoordinate_toPowerSeries (φ : FormalCoordinate R) :
    φ.toPowerSeries.toFormalCoordinate φ.isUnit_coeff_one = φ :=
  FormalCoordinate.ext <| by simp

@[simp]
theorem toFormalCoordinate_X : (X : R⟦X⟧).toFormalCoordinate (by simp) = 1 :=
  FormalCoordinate.ext <| by simp

@[simp]
theorem toFormalCoordinate_one_add_X : (1 + X : R⟦X⟧).toFormalCoordinate (by simp) = 1 :=
  FormalCoordinate.ext <| by simp

/-- {name}`toFormalCoordinate` depends only on the positive-degree coefficients of {lean}`f`. -/
theorem toFormalCoordinate_congr {f g : R⟦X⟧} (hf : IsUnit (coeff 1 f)) (hg : IsUnit (coeff 1 g))
    (h : ∀ k, k ≠ 0 → coeff k f = coeff k g) :
    f.toFormalCoordinate hf = g.toFormalCoordinate hg :=
  FormalCoordinate.ext <| PowerSeries.ext fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [coeff_zero_eq_constantCoeff_apply]
    · simp [coeff_C, hn, h n hn]

/-- Adding a constant series on the left leaves {name}`toFormalCoordinate` unchanged. -/
@[simp]
theorem toFormalCoordinate_C_add (c : R) (f : R⟦X⟧) (hf : IsUnit (coeff 1 (C c + f))) :
    (C c + f).toFormalCoordinate hf = f.toFormalCoordinate (by simpa [coeff_C] using hf) :=
  toFormalCoordinate_congr _ _ fun k hk ↦ by simp [coeff_C, hk]

/-- Adding a constant series on the right leaves {name}`toFormalCoordinate` unchanged. -/
@[simp]
theorem toFormalCoordinate_add_C (f : R⟦X⟧) (c : R) (hf : IsUnit (coeff 1 (f + C c))) :
    (f + C c).toFormalCoordinate hf = f.toFormalCoordinate (by simpa [coeff_C] using hf) :=
  toFormalCoordinate_congr _ _ fun k hk ↦ by simp [coeff_C, hk]

/-- Subtracting a constant series leaves {name}`toFormalCoordinate` unchanged. -/
@[simp]
theorem toFormalCoordinate_sub_C (f : R⟦X⟧) (c : R) (hf : IsUnit (coeff 1 (f - C c))) :
    (f - C c).toFormalCoordinate hf = f.toFormalCoordinate (by simpa [coeff_C] using hf) :=
  toFormalCoordinate_congr _ _ fun k hk ↦ by simp [coeff_C, hk]

/-- Base change of {name}`toFormalCoordinate` along a ring homomorphism {lean}`α : R →+* S`. -/
@[simp]
theorem map_toFormalCoordinate {S : Type*} [CommRing S] (α : R →+* S) (f : R⟦X⟧)
    (hf : IsUnit (coeff 1 f)) :
    FormalCoordinate.map α (f.toFormalCoordinate hf) =
      (map α f).toFormalCoordinate (by simpa using hf.map α) :=
  FormalCoordinate.ext <| by simp

/-- Rescaling {lean}`f` by a unit {lean}`c` right-multiplies {lean}`f.toFormalCoordinate` by
{name (full := TauCeti.FormalCoordinate.homothety)}`homothety` $`c`. -/
theorem toFormalCoordinate_rescale {c : R} (hc : IsUnit c) (f : R⟦X⟧) (hf : IsUnit (coeff 1 f)) :
    (rescale c f).toFormalCoordinate (by simpa [coeff_rescale] using hc.mul hf) =
      f.toFormalCoordinate hf * FormalCoordinate.homothety hc.unit :=
  FormalCoordinate.ext <| PowerSeries.ext fun n ↦ by
    rw [FormalCoordinate.toPowerSeries_mul_homothety]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [← coeff_zero_eq_constantCoeff_apply (rescale _ _), coeff_rescale]
    · simp [coeff_rescale, coeff_C, hn]

end PowerSeries
