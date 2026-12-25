/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.PowerClasses
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.TensorInvariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The first cohomology of a finite Galois layer through equivariant Kummer theory

Let $`L/K` be a finite Galois extension of nonarchimedean local fields, embedded in $`K^s` by
$`\sigma`, let $`G = \operatorname{Gal}(L/K)`, and let $`\mathcal{l}` be a prime invertible in $`K`
such that $`\sigma(L)` contains the $`\mathcal{l}`th roots of unity $`\mu_{\mathcal{l}}`.
Equivariant Kummer theory identifies the conjugation representation of $`G` on
$`H^1(\operatorname{Gal}(K^s/\sigma(L)), \mathbb{F}_{\mathcal{l}})` with
$`\mu_{\ell}^\vee \otimes L^\times / (L^\times)^{\ell}`. This file computes, for every
finite-dimensional representation $`A` of $`G` over $`\mathbb{F}_{\mathcal{l}}` with
$`\ell \nmid \#G`,

$`\dim (H^1 \otimes A)^G = \dim (\mu_{\ell}^\vee \otimes A)^G + \dim A^G + [\ell = p]\,[K : \mathbb{Q}_p] \dim A`.

The ingredients are:

* $`\sigma` identifies the $`\mathcal{l}`-torsion $`\mu_{\mathcal{l}}(L)` of $`L^x` with
  $`\mu_{\mathcal{l}}(K^s)` as representations of $`G`
  ({name}`TauCeti.torsionByUnitsEquivKummerCoeff`);
* the class of $`L^x / (L^x)^{\mathcal{l}}` in $`G_0(\mathbb{F}_{\mathcal{l}}[G])` is
  $`1 + [\mu_{\mathcal{l}}] + [\mathcal{l} = p] [K : \mathbb{Q}_p] [\mathbb{F}_{\mathcal{l}}[G]]`
  ({name}`TauCeti.exactK0_powerClassRepresentation_of_isUnit`,
  {name}`TauCeti.exactK0_powerClassRepresentation_eq_add_finrank_smul`);
* the tensor-invariant count {name}`TauCeti.finrankTensorInvariantsK0_dual_mul_one_add_add` for the
  line $`\mu_{\mathcal{l}}`.

This is the arithmetic heart of the cyclic prime-to-$`\mathcal{l}` case of Tate's local Euler
characteristic formula: $`\dim H^1(K, A) = \dim (H^1(L, \mathbb{F}_{\ell}) \otimes A)^G`,
$`\dim H^2(K, A) = \dim (\mu_{\ell}^\vee \otimes A)^G` and $`\dim H^0(K, A) = \dim A^G`.

## Main results

* {forward}`TauCeti.finrank_invariants_kummerH1FiniteRepresentation_tprod_of_isUnit`: the count away
  from the residue characteristic.
* {forward}`TauCeti.finrank_invariants_kummerH1FiniteRepresentation_tprod_of_finitePadicExtension`:
  the count at the residue characteristic $`\mathcal{l} = p`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., proof of (7.3.1).
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, proof of Theorem 2.8.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.ContCohomology Module ValuativeRel
open scoped MonoidAlgebra

namespace TauCeti

/-! ### The invariant count -/

section Count

/-- The absolute Galois group acts trivially on the constant coefficient module. -/
local instance {K : Type} [Field K] {ℓ : ℕ} :
    DistribMulAction (AbsoluteGaloisGroup K) (ZMod ℓ) :=
  trivialZModAction ℓ (AbsoluteGaloisGroup K)

local instance {K : Type} [Field K] {ℓ : ℕ} :
    ContinuousSMul (AbsoluteGaloisGroup K) (ZMod ℓ) :=
  ⟨continuous_snd⟩

section ExactK0

variable {K : Type} [Field K] {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [Module.Finite K L] [IsGalois K L]
  (sigma : L →ₐ[K] SeparableClosure K) {ℓ : ℕ} [Fact ℓ.Prime]
  (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
    ∀ xi : KummerCoeff K ℓ, g • xi = xi)
  [NeZero (Nat.card Gal(L/K) : ZMod ℓ)]

/-- *The finite-layer count from the class of the power classes.* If the power-class
representation has class $`1 + [\mu_{\mathcal{l}}(L)] + c [\mathbb{F}_{\mathcal{l}}[G]]`, then
$`\dim (H^1 \otimes A)^G = \dim (\mu_{\ell}^\vee \otimes A)^G + \dim A^G + c \dim A`. -/
private theorem finrank_invariants_kummerH1FiniteRepresentation_tprod_of_exactK0
    (hℓ : IsUnit (ℓ : K)) (c : ℕ)
    (hPC :
      haveI : NeZero (ℓ : L) := ⟨by
        rw [← map_natCast (algebraMap K L)]
        exact (map_ne_zero _).2 hℓ.ne_zero⟩
      haveI : Module.Finite (ZMod ℓ)[Gal(L/K)]
          (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
        Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
      ExactK0.of (FGModuleCat.of (ZMod ℓ)[Gal(L/K)]
          (powerClassRepresentation (K := K) (L := L) ℓ).asModule) =
        1 + reductionK0 (ZMod ℓ)
            ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy ℓ) +
          c • permK0 (ZMod ℓ) (L ≃ₐ[K] L) (L ≃ₐ[K] L))
    (A : FDRep (ZMod ℓ) Gal(L/K)) :
    (finrank (ZMod ℓ) (Representation.invariants
        (V := TensorProduct (ZMod ℓ) (H1 sigma.fieldRange.fixingSubgroup (ZMod ℓ)) A)
        ((kummerH1FiniteRepresentation sigma ℓ).tprod A.ρ)) : ℤ) =
      finrank (ZMod ℓ) (Representation.invariants
          (V := TensorProduct (ZMod ℓ) (Module.Dual (ZMod ℓ) (KummerCoeff K ℓ)) A)
          ((kummerCoeffFiniteRepresentation sigma ℓ hN).dual.tprod A.ρ)) +
        finrank (ZMod ℓ) (Representation.invariants A.ρ) + c * finrank (ZMod ℓ) A := by
  have : NeZero (ℓ : L) := ⟨by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero _).2 hℓ.ne_zero⟩
  have : Module.Finite (ZMod ℓ)[Gal(L/K)]
      (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
  let e := kummerH1FiniteRepresentationEquiv sigma ℓ hℓ hN
  have : Module.Finite (ZMod ℓ) (H1 sigma.fieldRange.fixingSubgroup (ZMod ℓ)) :=
    Module.Finite.equiv e.toLinearEquiv.symm
  let μ : FDRep (ZMod ℓ) Gal(L/K) := FDRep.of (kummerCoeffFiniteRepresentation sigma ℓ hN)
  let P : FDRep (ZMod ℓ) Gal(L/K) := FDRep.of (powerClassRepresentation (K := K) (L := L) ℓ)
  let H : FDRep (ZMod ℓ) Gal(L/K) := FDRep.of (kummerH1FiniteRepresentation sigma ℓ)
  have hμ : finrank (ZMod ℓ) μ = 1 := finrank_kummerCoeff hℓ
  have hP : fdRepK0RingEquiv (ZMod ℓ) Gal(L/K) (ExactK0.of P) =
      1 + fdRepK0RingEquiv (ZMod ℓ) Gal(L/K) (ExactK0.of μ) +
        c • permK0 (ZMod ℓ) (L ≃ₐ[K] L) (L ≃ₐ[K] L) := by
    rw [fdRepK0RingEquiv_of, fdRepK0RingEquiv_of]
    refine hPC.trans ?_
    rw [reductionK0_congr (ZMod ℓ) (torsionByUnitsEquivKummerCoeff sigma ℓ hN),
      reductionK0_restrictScalars]
    -- `μ` is `FDRep.of` of the roots-of-unity representation, whose representation is that one.
    rfl
  have hH : fdRepK0RingEquiv (ZMod ℓ) Gal(L/K) (ExactK0.of H) =
      fdRepK0RingEquiv (ZMod ℓ) Gal(L/K) (ExactK0.of (FDRep.of (Representation.dual μ.ρ))) *
        fdRepK0RingEquiv (ZMod ℓ) Gal(L/K) (ExactK0.of P) := by
    have : Module.Finite (ZMod ℓ)[Gal(L/K)] (Representation.asModule H.ρ) :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    have : Module.Finite (ZMod ℓ)[Gal(L/K)]
        (Representation.asModule (FDRep.of (Representation.dual μ.ρ) ⊗ P).ρ) :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    rw [← map_mul, ExactK0.of_mul_of, fdRepK0RingEquiv_of, fdRepK0RingEquiv_of]
    exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso
  have hcount := finrankTensorInvariantsK0_dual_mul_one_add_add μ A hμ c
  rw [← hP, ← hH, fdRepK0RingEquiv_of, finrankTensorInvariantsK0_of] at hcount
  exact hcount

end ExactK0

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Normal K L]
  (sigma : L →ₐ[K] SeparableClosure K) {ℓ : ℕ} [Fact ℓ.Prime]
  (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
    ∀ xi : KummerCoeff K ℓ, g • xi = xi)
  [NeZero (Nat.card Gal(L/K) : ZMod ℓ)]

/-- *The first cohomology of a finite Galois layer, away from the residue characteristic.* For a
compatible normal extension $`L/K` of nonarchimedean local fields embedded in $`K^s` by $`\sigma`,
if {lean}`ℓ` is a unit of $`\mathcal{O}[L]` and $`\sigma(L)` contains the {lean}`ℓ`th roots of
unity, then for every finite-dimensional representation {lean}`A` of $`G = \operatorname{Gal}(L/K)`
over $`\mathbb{F}_{\mathcal{l}}` with $`\ell \nmid \#G`,
$`\dim (H^1(\operatorname{Gal}(K^s/\sigma(L)), \mathbb{F}_{\ell}) \otimes A)^G = \dim (\mu_{\ell}^\vee \otimes A)^G + \dim A^G`.
-/
theorem finrank_invariants_kummerH1FiniteRepresentation_tprod_of_isUnit
    (hℓ : IsUnit (ℓ : 𝒪[L])) (A : FDRep (ZMod ℓ) Gal(L/K)) :
    finrank (ZMod ℓ) (Representation.invariants
        (V := TensorProduct (ZMod ℓ) (H1 sigma.fieldRange.fixingSubgroup (ZMod ℓ)) A)
        ((kummerH1FiniteRepresentation sigma ℓ).tprod A.ρ)) =
      finrank (ZMod ℓ) (Representation.invariants
          (V := TensorProduct (ZMod ℓ) (Module.Dual (ZMod ℓ) (KummerCoeff K ℓ)) A)
          ((kummerCoeffFiniteRepresentation sigma ℓ hN).dual.tprod A.ρ)) +
        finrank (ZMod ℓ) (Representation.invariants A.ρ) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) sigma
  have : IsGalois K L := {}
  have hℓK : IsUnit (ℓ : K) := by
    refine Ne.isUnit fun h ↦ natCast_ne_zero_of_isUnit hℓ ?_
    rw [← map_natCast (algebraMap K L), h, map_zero]
  have hPC := exactK0_powerClassRepresentation_of_isUnit K L ℓ hℓ
  rw [← add_zero (1 + _), ← zero_smul ℕ (permK0 (ZMod ℓ) (L ≃ₐ[K] L) (L ≃ₐ[K] L))] at hPC
  have h := finrank_invariants_kummerH1FiniteRepresentation_tprod_of_exactK0 sigma hN hℓK 0 hPC A
  omega

/-- *The first cohomology of a finite Galois layer, at the residue characteristic.* If {lean}`K` is
a finite extension of $`\mathbb{Q}_p`, $`L/K` is a compatible normal extension of nonarchimedean
local fields embedded in $`K^s` by $`\sigma`, and $`\sigma(L)` contains the $`p`th roots of unity,
then for every finite-dimensional representation {lean}`A` of $`G = \operatorname{Gal}(L/K)` over
$`\mathbb{F}_p` with $`p \nmid \#G`,
$`\dim (H^1(\operatorname{Gal}(K^s/\sigma(L)), \mathbb{F}_p) \otimes A)^G = \dim (\mu_p^\vee \otimes A)^G + \dim A^G + [K : \mathbb{Q}_p] \dim A`.
-/
theorem finrank_invariants_kummerH1FiniteRepresentation_tprod_of_finitePadicExtension
    [FinitePadicExtension K ℓ] (A : FDRep (ZMod ℓ) Gal(L/K)) :
    finrank (ZMod ℓ) (Representation.invariants
        (V := TensorProduct (ZMod ℓ) (H1 sigma.fieldRange.fixingSubgroup (ZMod ℓ)) A)
        ((kummerH1FiniteRepresentation sigma ℓ).tprod A.ρ)) =
      finrank (ZMod ℓ) (Representation.invariants
          (V := TensorProduct (ZMod ℓ) (Module.Dual (ZMod ℓ) (KummerCoeff K ℓ)) A)
          ((kummerCoeffFiniteRepresentation sigma ℓ hN).dual.tprod A.ρ)) +
        finrank (ZMod ℓ) (Representation.invariants A.ρ) +
          finrank ℚ_[ℓ] K * finrank (ZMod ℓ) A := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) sigma
  have : IsGalois K L := {}
  let _ : Algebra ℚ_[ℓ] L := ((algebraMap K L).comp (algebraMap ℚ_[ℓ] K)).toAlgebra
  have : IsScalarTower ℚ_[ℓ] K L := .of_algebraMap_eq' rfl
  have : Module.Finite ℚ_[ℓ] L := .trans K L
  have : ValuativeExtension ℚ_[ℓ] L := .trans ℚ_[ℓ] K L
  have : CharZero K := FinitePadicExtension.charZero K ℓ
  have hℓK : IsUnit (ℓ : K) := (Nat.cast_ne_zero.2 (NeZero.ne ℓ)).isUnit
  have h := finrank_invariants_kummerH1FiniteRepresentation_tprod_of_exactK0 sigma hN hℓK
    (finrank ℚ_[ℓ] K) (exactK0_powerClassRepresentation_eq_add_finrank_smul K L ℓ) A
  omega

end Count

end TauCeti
