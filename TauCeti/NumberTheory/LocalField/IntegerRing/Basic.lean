/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.Localization.Finiteness
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.AdicCompletion.Pi
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.Subring.Torsion
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Ideal.GoingUp
import scripts.DocRoles

set_option doc.verso true

/-!
# The ring of integers of an extension of local fields is a finite free module

Let $`L/K` be an extension of nonarchimedean local fields whose valuations are compatible, in the
sense of {name}`ValuativeExtension` applied to $`K` and $`L`. This file proves that
$`\mathcal{O}[L]` is a free $`\mathcal{O}[K]`-module of finite rank $`[L : K]`, and in particular
that $`L/K` is finite: no finiteness of $`L/K` is assumed anywhere below. This is the basic
structural fact about integers in local field extensions: it makes $`\mathcal{O}[L]` a lattice in
the $`K`-vector space $`L`, so that ramification index and inertia degree can be read off from
$`\mathcal{O}[L] / \mathcal{m}[K] \mathcal{O}[L]`, whose $`\mathcal{k}[K]`-dimension is $`[L : K]`,
leading to the formula $`e \cdot f = [L : K]`. It also identifies $`L` as the fraction field of
$`\mathcal{O}[L]` obtained by inverting only the nonzero elements of $`\mathcal{O}[K]`.

## Main results

* {forward}`TauCeti.integerRingModuleFinite`: $`\mathcal{O}[L]` is a finite
  $`\mathcal{O}[K]`-module.
* {forward}`TauCeti.integerRingModuleFree`: $`\mathcal{O}[L]` is a free $`\mathcal{O}[K]`-module.
* {forward}`TauCeti.isLocalization_integerRing`: $`L` is the localization of $`\mathcal{O}[L]` at
  the image of the nonzero elements of $`\mathcal{O}[K]`.
* {forward}`TauCeti.finrank_integerRing`: the rank of $`\mathcal{O}[L]` over $`\mathcal{O}[K]` is
  $`[L : K]`.
* {forward}`TauCeti.integerRingIsQuadraticExtension`: $`\mathcal{O}[L]` is a quadratic extension of
  $`\mathcal{O}[K]` when $`L/K` is quadratic.
* {forward}`TauCeti.finite_of_valuativeExtension`: $`L` is a finite extension of $`K`.
* {forward}`TauCeti.ramificationIndex_eq_ramificationIdx_integralClosure`: the intrinsic
  ramification index agrees with the ideal-theoretic index in the integral closure of
  $`\mathcal{O}[K]` in $`L`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter I, §4, Proposition 10, and Chapter II,
  §2.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §6.
-/

public section

open ValuativeRel IsLocalRing
open scoped Pointwise

namespace TauCeti

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- The reduction $`\mathcal{O}[L] / \mathcal{m}[K] \mathcal{O}[L]` is finite:
$`\mathcal{m}[K] \mathcal{O}[L]` is a nonzero ideal of $`\mathcal{O}[L]`, which has finite
quotients. -/
theorem finite_quotient_maximalIdeal_smul_integerRing :
    Finite (𝒪[L] ⧸ (𝓂[K] • ⊤ : Submodule 𝒪[K] 𝒪[L])) := by
  set J := 𝓂[K].map (algebraMap 𝒪[K] 𝒪[L])
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hJ : J ≠ ⊥ := by
    intro h
    have hπJ : algebraMap 𝒪[K] 𝒪[L] π ∈ J := Ideal.mem_map_of_mem _ <|
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ ▸
        Ideal.mem_span_singleton_self π
    rw [h, Ideal.mem_bot] at hπJ
    exact hπ.ne_zero (FaithfulSMul.algebraMap_injective 𝒪[K] 𝒪[L] (by simpa using hπJ))
  have : Finite (𝒪[L] ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  rw [Ideal.smul_top_eq_map]
  exact .of_equiv _ (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] J).toEquiv.symm

/-- The ring of integers of an extension of nonarchimedean local fields is a finite module over
the ring of integers of the base. -/
instance integerRingModuleFinite : Module.Finite 𝒪[K] 𝒪[L] := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  -- `𝒪[L]` is `𝓂[K]`-adically separated since `𝓂[K] 𝒪[L] ≤ 𝓂[L]` (Krull intersection theorem).
  have : IsHausdorff 𝓂[K] 𝒪[L] := .of_map (map_maximalIdeal_le (algebraMap 𝒪[K] 𝒪[L]))
  have := finite_quotient_maximalIdeal_smul_integerRing K L
  exact .of_finite_quotient_smul_top 𝓂[K] 𝒪[L]

/-- The ring of integers of an extension of nonarchimedean local fields is a free module over the
ring of integers of the base: it is finite and torsion-free over the principal ideal domain
$`\mathcal{O}[K]`. -/
instance integerRingModuleFree : Module.Free 𝒪[K] 𝒪[L] :=
  Module.free_of_finite_type_torsion_free'

/-- Every element of {lean}`L` is carried into $`\mathcal{O}[L]` by a nonzero element of
$`\mathcal{O}[K]`: a large enough power of a uniformizer of {lean}`K` will do. -/
theorem exists_algebraMap_mul_mem_integerRing (x : L) :
    ∃ a : 𝒪[K], a ≠ 0 ∧ algebraMap K L a * x ∈ 𝒪[L] := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by simp⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  set πu : Kˣ := Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h)
  set n := (normalizedValuation L (Units.mk0 x hx)).toAdd.natAbs
  refine ⟨π ^ n, pow_ne_zero _ hπ.ne_zero, ?_⟩
  have hunit : ((Units.map (algebraMap K L : K →* L) (πu ^ n) * Units.mk0 x hx : Lˣ) : L) =
      algebraMap K L (π ^ n : 𝒪[K]) * x := by
    simp [πu]
  rw [← hunit, mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, toAdd_mul,
    toAdd_normalizedValuation_algebraMap, map_pow, toAdd_pow,
    normalizedValuation_irreducible hπ, toAdd_ofAdd, nsmul_eq_mul, mul_one]
  have he : (1 : ℤ) ≤ ramificationIndex K L := by exact_mod_cast ramificationIndex_pos
  have hn : (0 : ℤ) ≤ n + (normalizedValuation L (Units.mk0 x hx)).toAdd := by omega
  nlinarith

/-- {lean}`L` is the localization of $`\mathcal{O}[L]` at the image of the nonzero elements of
$`\mathcal{O}[K]`. -/
theorem isLocalization_integerRing :
    IsLocalization (Algebra.algebraMapSubmonoid 𝒪[L] (nonZeroDivisors 𝒪[K])) L where
  map_units := by
    rintro ⟨_, a, ha, rfl⟩
    refine IsUnit.mk0 _ ?_
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply 𝒪[K] K L]
    simpa using nonZeroDivisors.ne_zero ha
  surj x := by
    obtain ⟨a, ha, hax⟩ := exists_algebraMap_mul_mem_integerRing K L x
    refine ⟨⟨⟨_, hax⟩, ⟨_, a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩⟩, ?_⟩
    -- `algebraMap 𝒪[L] L` is the subring coercion; `change` exposes it so that
    -- `Valuation.HasExtension.val_algebraMap` applies.
    change x * ((algebraMap 𝒪[K] 𝒪[L] a : 𝒪[L]) : L) = algebraMap K L a * x
    rw [Valuation.HasExtension.val_algebraMap, mul_comm]
  exists_of_eq {x y} h := ⟨1, by simpa using Subtype.ext h⟩

/-- The rank of $`\mathcal{O}[L]` as a free $`\mathcal{O}[K]`-module is the degree $`[L : K]`. -/
theorem finrank_integerRing : Module.finrank 𝒪[K] 𝒪[L] = Module.finrank K L := by
  have := isLocalization_integerRing K L
  have : IsLocalizedModule (nonZeroDivisors 𝒪[K])
      (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap :=
    (isLocalizedModule_iff_isLocalization ..).2 this
  exact (Module.finrank_of_isLocalizedModule_of_free K (nonZeroDivisors 𝒪[K])
    (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap).symm

/-- The ring of integers of a quadratic extension of nonarchimedean local fields is a quadratic
extension of the ring of integers of the base. -/
instance integerRingIsQuadraticExtension [Algebra.IsQuadraticExtension K L] :
    Algebra.IsQuadraticExtension 𝒪[K] 𝒪[L] where
  finrank_eq_two' :=
    (finrank_integerRing K L).trans (Algebra.IsQuadraticExtension.finrank_eq_two K L)

/-- An extension of nonarchimedean local fields with compatible valuations is finite. -/
theorem finite_of_valuativeExtension : Module.Finite K L :=
  have := isLocalization_integerRing K L
  .of_isLocalization 𝒪[K] 𝒪[L] (nonZeroDivisors 𝒪[K])

/-- The intrinsic ramification index of a compatible extension of nonarchimedean local fields is the
ramification index of the maximal ideal of the integral closure of $`\mathcal{O}[K]` in {lean}`L`.
The local-ring structure on the integral closure may be any supplied instance. -/
theorem ramificationIndex_eq_ramificationIdx_integralClosure
    [IsLocalRing (integralClosure 𝒪[K] L)] :
    ramificationIndex K L =
      (maximalIdeal (integralClosure 𝒪[K] L)).ramificationIdx 𝒪[K] := by
  have := finite_of_valuativeExtension K L
  let e := integerRingEquivIntegralClosure K L
  have : IsDiscreteValuationRing (integralClosure 𝒪[K] L) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  -- Supplied directly: instance search for this `IsLocalHom` times out.
  have : IsLocalHom (algebraMap 𝒪[K] (integralClosure 𝒪[K] L)) := by
    rw [← e.toAlgHom.comp_algebraMap]
    infer_instance
  have hcomap : (maximalIdeal (integralClosure 𝒪[K] L)).comap e = 𝓂[L] :=
    IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective (e : 𝒪[L] →+* integralClosure 𝒪[K] L) e.surjective)
  have hmax : 𝓂[L].map (e : 𝒪[L] →+* integralClosure 𝒪[K] L) =
      maximalIdeal (integralClosure 𝒪[K] L) := by
    rw [← hcomap]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  -- Transport `𝓂[K] 𝒪[L] = 𝓂[L] ^ e` along `e`, which commutes with the structure maps.
  have h := congrArg (Ideal.map (e : 𝒪[L] →+* integralClosure 𝒪[K] L))
    (map_maximalIdeal_eq_maximalIdeal_pow K L)
  rw [Ideal.map_map, Ideal.map_pow, hmax] at h
  refine (TauCeti.IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow ?_).symm
  convert h using 2
  exact (e.toAlgHom.comp_algebraMap).symm

/-- The integral closure of $`\mathcal{O}[K]` in a compatible algebraic local field extension $`L/K`
is a discrete valuation ring. -/
instance isDiscreteValuationRing_integralClosure :
    _root_.IsDiscreteValuationRing (integralClosure 𝒪[K] L) :=
  have : Module.Finite K L := finite_of_valuativeExtension K L
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (integerRingEquivIntegralClosure K L)

/-- The structure map {lean}`𝒪[K] → integralClosure 𝒪[K] L` for a compatible algebraic local field
extension $`L/K` is a local homomorphism. -/
instance isLocalHom_algebraMap_integralClosure :
    IsLocalHom (algebraMap 𝒪[K] (integralClosure 𝒪[K] L)) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  let e := integerRingEquivIntegralClosure K L
  rw [← e.toAlgHom.comp_algebraMap]
  infer_instance

/-- The residue field of {lean}`integralClosure 𝒪[K] L` for a compatible algebraic local field
extension $`L/K` is finite. -/
instance finite_residueField_integralClosure :
    Finite (ResidueField (integralClosure 𝒪[K] L)) :=
  have : Module.Finite K L := finite_of_valuativeExtension K L
  Finite.of_equiv (ResidueField 𝒪[L])
    (ResidueField.mapEquiv (integerRingEquivIntegralClosure K L).toRingEquiv).toEquiv

end TauCeti
