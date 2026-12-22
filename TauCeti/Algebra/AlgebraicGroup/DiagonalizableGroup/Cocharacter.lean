/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Cocharacters through a diagonalizable subgroup

Let $`\pi`, a bialgebra homomorphism from $`H` to $`R[X]`, present a group morphism
$`D(X) \to G = \operatorname{Spec} H` from the diagonalizable group of a commutative group $`X`, for
instance a chosen split maximal torus. A cocharacter $`\psi`, a monoid homomorphism from $`X` to
{lean}`Multiplicative ℤ`, of $`D(X)` gives the cocharacter
$`\lambda = \operatorname{cocharacter}_\pi(\psi)` of $`G`, the composite
$`\mathbb{G}_m \to D(X) \to G`. On points it sends a unit $`u` to the image in $`G` of the point of
$`D(X)` whose character is $`\chi \mapsto u^{\langle \chi, \psi \rangle}`.

## Main declarations

* {forward}`BialgHom.cocharacter`: the cocharacter $`\mathbb{G}_m \to D(X) \to G` of a cocharacter
  of $`D(X)`, with point formula {forward}`BialgHom.pointsHom_cocharacter`.
* {forward}`BialgHom.cocharacter_id_single`: evaluation of a cocharacter on a group-algebra
  monomial.
* {forward}`BialgHom.cocharacter_id_comp`: composition with a diagonalizable-group cocharacter.
* {forward}`BialgHom.ker_le_ker_cocharacter`: the cocharacter kills the functions vanishing on
  $`D(X)`.
* {forward}`BialgHom.pointsHom_cocharacter_mul` and {forward}`BialgHom.cocharacter_pow`: products
  and powers of cocharacters of $`D(X)`.
* {forward}`BialgHom.weightSpace_cocharacter`: the weight spaces of a representation for the
  cocharacter of $`\psi` are the sums of its $`D(X)`-weight spaces over the characters with a given
  pairing with $`\psi`. In particular a vector of weight $`\chi` for $`D(X)` has weight
  $`\langle\chi, \psi\rangle` for the cocharacter
  ({forward}`BialgHom.weightSpace_le_weightSpace_cocharacter`).
* {forward}`BialgHom.basePointsRepresentation_pointsHom_of_mem_weightSpace`: a point $`l(s)` of a
  cocharacter $`l` acts on an $`m`-weight vector of $`l` by multiplication by $`s^m`.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
-/

public section

open WithConv

namespace BialgHom

open TauCeti

universe u v w x

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The cocharacter $`\mathbb{G}_m \to D(X) \to G` given by a cocharacter {lean}`ψ` of the
diagonalizable group $`D(X)`, where {lean}`π` presents the group morphism $`D(X) \to G`. -/
noncomputable def cocharacter (ψ : X →* Multiplicative ℤ) : H →ₐc[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom.comp
    ((MonoidAlgebra.mapDomainBialgHom R ψ).comp π)

/-- In the group-algebra presentation of $`\mathbb{G}_m`, the cocharacter of {lean}`ψ` is {lean}`π`
followed by the map of group algebras induced by {lean}`ψ`. -/
@[simp]
theorem toMultiplicativeBialgEquiv_comp_cocharacter (ψ : X →* Multiplicative ℤ) :
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ) =
      (MonoidAlgebra.mapDomainBialgHom R ψ).comp π := by
  ext h
  simp [cocharacter]

/-- A diagonalizable-group cocharacter sends a group-algebra monomial to the Laurent monomial
with the same coefficient and the exponent specified by the cocharacter. -/
@[simp]
theorem cocharacter_id_single (ψ : X →* Multiplicative ℤ) (χ : X) (r : R) :
    (BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ (MonoidAlgebra.single χ r) =
      AddMonoidAlgebra.single (ψ χ).toAdd r := by
  simp only [cocharacter, BialgHom.comp_apply, BialgHom.id_apply,
    MonoidAlgebra.mapDomainBialgHom_single, BialgEquiv.toBialgHom_eq_ofClass,
    BialgHom.coe_ofClass, AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single]

/-- Composing a diagonalizable-group cocharacter with {lean}`π` gives the cocharacter through
{lean}`π`. -/
@[simp]
theorem cocharacter_id_comp (ψ : X →* Multiplicative ℤ) :
    ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ).comp π = π.cocharacter ψ := by
  ext h : 1
  simp only [cocharacter, BialgHom.comp_apply, BialgHom.id_apply]

/-- The cocharacter of {lean}`ψ` factors through $`D(X)`, so it kills every function vanishing on
$`D(X)`. -/
theorem ker_le_ker_cocharacter (ψ : X →* Multiplicative ℤ) :
    RingHom.ker π.toAlgHom.toRingHom ≤ RingHom.ker (π.cocharacter ψ).toAlgHom.toRingHom := by
  intro h hh
  rw [RingHom.mem_ker] at hh ⊢
  simp_all [cocharacter]

/-! ### Points -/

section Points

variable {A : Type x} [CommRing A] [Algebra R A]

/-- The cocharacter of {lean}`ψ` sends a unit {lean}`u` to the image in $`G` of the point
{name}`DiagonalizableGroup.cocharPoints` applied to {lean}`ψ` of $`D(X)` at {lean}`u`, whose
character is $`\chi \mapsto u^{\langle \chi, \psi \rangle}`.
-/
theorem pointsHom_cocharacter (ψ : X →* Multiplicative ℤ) (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter ψ) u =
      BialgHom.mapDomain π
        (DiagonalizableGroup.cocharPoints ψ
          ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u))) := by
  -- The Laurent point `T ↦ u` of `𝔾ₘ` is the group-algebra point with character `zpowersHom u`.
  have hG : BialgHom.mapDomain (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom
      (toConv (laurentEval (R := R) u)) =
        (DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u) := by
    apply (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).injective
    refine MonoidHom.ext_mint (Units.ext ?_)
    simp [BialgHom.mapDomain_apply]
  -- The cocharacter `ψ` of `D(X)` acts on points by precomposition with `R[ψ]`.
  have hP : DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u)) =
        BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom R ψ)
          ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Aˣ u)) := by
    apply (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).injective
    refine MonoidHom.ext fun χ ↦ ?_
    rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints, ← DiagonalizableGroup.pointsMap,
      DiagonalizableGroup.pointsMulEquiv_pointsMap]
    simp
  rw [Cocharacter.pointsHom_apply, cocharacter, BialgHom.mapDomain_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, MonoidHom.comp_apply, hG, hP]

/-- The product of two cocharacters of $`D(X)` acts on points as the product of their actions. -/
theorem pointsHom_cocharacter_mul (ψ ψ' : X →* Multiplicative ℤ) (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter (ψ * ψ')) u =
      Cocharacter.pointsHom A (π.cocharacter ψ) u *
        Cocharacter.pointsHom A (π.cocharacter ψ') u := by
  rw [pointsHom_cocharacter, pointsHom_cocharacter, pointsHom_cocharacter, ← map_mul]
  congr 1
  apply (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).injective
  refine MonoidHom.ext fun χ ↦ ?_
  simp only [map_mul, MonoidHom.mul_apply, DiagonalizableGroup.pointsMulEquiv_cocharPoints,
    toAdd_mul, zpow_add]

/-- The trivial cocharacter of $`D(X)` sends every unit to the identity point. -/
@[simp]
theorem pointsHom_cocharacter_one (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter (1 : X →* Multiplicative ℤ)) u = 1 := by
  rw [pointsHom_cocharacter, ← map_one (BialgHom.mapDomain π)]
  congr 1
  apply (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).injective
  refine MonoidHom.ext fun χ ↦ ?_
  rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints, map_one DiagonalizableGroup.pointsMulEquiv]
  simp

end Points

/-- The {lean}`n`-th power of a cocharacter of $`D(X)` gives the {lean}`n`-th power
$`t \mapsto \lambda(t^n)` of its cocharacter. -/
theorem cocharacter_pow (ψ : X →* Multiplicative ℤ) (n : ℤ) :
    π.cocharacter (ψ ^ n) = (π.cocharacter ψ).powCocharacter n := by
  ext h : 1
  rw [BialgHom.powCocharacter_apply]
  simp only [cocharacter, BialgHom.comp_apply]
  induction π h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, AddMonoidAlgebra.mapDomain_add]
  | single χ a =>
    simp only [MonoidAlgebra.mapDomainBialgHom_single, BialgEquiv.toBialgHom_eq_ofClass,
      BialgHom.coe_ofClass, AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single,
      MonoidHom.zpow_apply, AddMonoidAlgebra.mapDomain_single,
      toAdd_zpow, smul_eq_mul]
    rw [mul_comm]

/-- The weight-{lean}`n` space of a representation for the cocharacter of {lean}`ψ` is the sum of
the $`D(X)`-weight spaces of the characters $`\chi` with $`\langle\chi, \psi\rangle = n`. -/
theorem weightSpace_cocharacter (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
    (ψ : X →* Multiplicative ℤ) (n : ℤ) :
    DiagonalizableGroup.weightSpace V
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (π.cocharacter ψ)).toCoalgHom (Multiplicative.ofAdd n) =
      ⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = n),
        DiagonalizableGroup.weightSpace V π.toCoalgHom χ := by
  rw [toMultiplicativeBialgEquiv_comp_cocharacter, BialgHom.comp_toCoalgHom,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp]
  refine iSup_congr fun χ ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  rw [Set.mem_preimage, Set.mem_singleton_iff, DiagonalizableGroup.pairing_def]
  exact ⟨fun h ↦ by rw [h, toAdd_ofAdd], fun h ↦ by rw [← h, ofAdd_toAdd]⟩

/-- A vector of weight {lean}`χ` for $`D(X)` has weight $`\langle\chi, \psi\rangle` for the
cocharacter of {lean}`ψ`. -/
theorem weightSpace_le_weightSpace_cocharacter (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (ψ : X →* Multiplicative ℤ) (χ : X) :
    DiagonalizableGroup.weightSpace V π.toCoalgHom χ ≤
      DiagonalizableGroup.weightSpace V
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (π.cocharacter ψ)).toCoalgHom
        (Multiplicative.ofAdd (DiagonalizableGroup.pairing χ ψ)) := by
  rw [weightSpace_cocharacter]
  exact le_iSup₂ (f := fun χ' (_ : DiagonalizableGroup.pairing χ' ψ =
    DiagonalizableGroup.pairing χ ψ) ↦ DiagonalizableGroup.weightSpace V π.toCoalgHom χ') χ rfl

/-- A point $`l(s)` of a cocharacter $`l`, a bialgebra homomorphism from $`H` to $`R[T;T^{-1}]`,
acts on the {lean}`m`-weight space of {lean}`l` by multiplication by $`s^m`. -/
theorem basePointsRepresentation_pointsHom_of_mem_weightSpace
    {R H V : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [AddCommMonoid V] [Module R V] [Comodule R H V]
    (l : H →ₐc[R] LaurentPolynomial R) (s : Rˣ) {m : ℤ} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V
      (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom)
      (Multiplicative.ofAdd m)) :
    Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom R l s) v =
      ((s ^ m : Rˣ) : R) • v := by
  let eMult := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  let f : MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] R :=
    (laurentEval (R := R) s).comp eMult.symm.toAlgEquiv.toAlgHom
  have hmap : (Cocharacter.pointsHom R l s).ofConv = f.comp (eMult.toBialgHom.comp l).toAlgHom := by
    ext a; simp [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply, f, eMult]
  have ht : eMult.symm (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : R)) =
      LaurentPolynomial.T m := eMult.symm_apply_eq.mpr
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv_single (R := R) (A := R) (M := ℤ) m 1).symm
  rw [Comodule.basePointsRepresentation_apply, hmap,
    DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace V _ f 1 hv]
  simp [f, ht]

end BialgHom
