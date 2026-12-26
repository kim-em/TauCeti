/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import TauCeti.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite ideles as a restricted product

Let $`R` be a Dedekind domain with fraction field $`K`. The _finite ideles_ are the units
$`\mathbb{A}^f[R, K]^x` of the finite adele ring, with the units topology induced by
$`x \mapsto (x, x^{-1})`. Placewise, a finite idele is a family of units $`x_v \in K_v^x` that are
units of the local integers $`\mathcal{O}_v` for all but finitely many $`v`, so Mathlib's
{name}`RestrictedProduct.unitsEquiv` identifies the finite ideles, as a group, with the restricted
product of the local unit groups $`K_v^x` with respect to the local integral units
$`\mathcal{O}_v^x`.

This file shows that this identification is also topological: the units topology of the finite
ideles is the restricted-product topology of the groups $`K_v^x`. The local integer rings are open
in the completions, so this is a case of {name}`ContinuousMulEquiv.restrictedProductUnits`. In
particular, a map into the finite ideles is continuous as soon as it is continuous into the
restricted product of the local unit groups, and the finite ideles carry the usual idelic topology.
This topology is finer than the subspace topology from the finite adeles, and strictly finer as soon
as $`R` has infinitely many height-one primes (for instance for the ring of integers of a number
field): uniformizers placed at single places tend to $`1` in the finite adeles, while their inverses
stay outside the open set of integral finite adeles.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.unitsContinuousMulEquiv`: the isomorphism of
  topological groups between the finite ideles and the restricted product of the $`K_v^x` with
  respect to the $`\mathcal{O}_v^x`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.isOpen_units_adicCompletionIntegers`: the local
  integral units $`\mathcal{O}_v^x` are open in $`K_v^x`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.not_isEmbedding_val`: for infinitely many height-one
  primes, the inclusion of the finite ideles into the finite adeles is not an embedding.

## References

* J. W. S. Cassels and A. Fröhlich, eds., _Algebraic Number Theory_, Chapter II, §16.
* A. Weil, _Basic Number Theory_, Chapter IV, §3.
-/

public section

open scoped RestrictedProduct

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- *The finite ideles are the restricted product of the local unit groups*: the units of the finite
adele ring, with the units topology, are isomorphic as topological groups to the restricted product
of the unit groups $`K_v^x` of the completions with respect to the local integral units
$`\mathcal{O}_v^x`. The underlying group isomorphism is Mathlib's
{name}`RestrictedProduct.unitsEquiv`. -/
noncomputable def unitsContinuousMulEquiv :
    𝔸ᶠ[R, K]ˣ ≃ₜ* Πʳ v : HeightOneSpectrum R,
      [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units] :=
  ContinuousMulEquiv.restrictedProductUnits fun _ ↦ Valued.isOpen_valuationSubring _

/-- The local integral units $`\mathcal{O}_v^x` are open in the unit group $`K_v^x` of the
completion. -/
theorem isOpen_units_adicCompletionIntegers (v : HeightOneSpectrum R) :
    IsOpen ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ) :=
  Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)

/-- The local integral units are open at every place, in the form in which the restricted products
of Haar measures
({name (scope := "TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic")}`TauCeti.restrictedHaar`)
take this hypothesis. -/
instance instFactIsOpenUnitsAdicCompletionIntegers :
    Fact (∀ v : HeightOneSpectrum R, IsOpen
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)) :=
  ⟨isOpen_units_adicCompletionIntegers R K⟩

variable {R K}

/-- The underlying group isomorphism of {name}`FiniteAdeleRing.unitsContinuousMulEquiv` is Mathlib's
{name}`RestrictedProduct.unitsEquiv`. -/
theorem unitsContinuousMulEquiv_apply (x : 𝔸ᶠ[R, K]ˣ) :
    unitsContinuousMulEquiv R K x = RestrictedProduct.unitsEquiv _ x :=
  ContinuousMulEquiv.restrictedProductUnits_apply _ x

/-- The local unit at {lean}`v` attached to a finite idele by
{name}`FiniteAdeleRing.unitsContinuousMulEquiv` is its coordinate at {lean}`v`. -/
@[simp]
theorem coe_unitsContinuousMulEquiv_apply (x : 𝔸ᶠ[R, K]ˣ) (v : HeightOneSpectrum R) :
    (unitsContinuousMulEquiv R K x v : v.adicCompletion K) = (x : 𝔸ᶠ[R, K]) v :=
  ContinuousMulEquiv.coe_restrictedProductUnits_apply _ x v

/-- The finite idele attached to a restricted family of local units has these units as its
coordinates. -/
@[simp]
theorem unitsContinuousMulEquiv_symm_apply_apply
    (y : Πʳ v : HeightOneSpectrum R,
      [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units])
    (v : HeightOneSpectrum R) :
    ((unitsContinuousMulEquiv R K).symm y : 𝔸ᶠ[R, K]) v = y v :=
  ContinuousMulEquiv.restrictedProductUnits_symm_apply_apply _ y v

/-! ### The units topology is strictly finer than the subspace topology -/

section Embedding

open Filter Topology

variable (R K) in
/-- *The finite ideles do not carry the subspace topology* when {lean}`R` has infinitely many
height-one primes: the inclusion of the units of the finite adele ring, with the units topology,
is not an embedding. -/
theorem not_isEmbedding_val [Infinite (HeightOneSpectrum R)] :
    ¬IsEmbedding (Units.val : 𝔸ᶠ[R, K]ˣ → 𝔸ᶠ[R, K]) := by
  intro h
  -- uniformizers placed at single places tend to `1`, while their inverses never enter the
  -- open set of integral finite adeles
  choose x hx hxinv using fun v : HeightOneSpectrum R ↦
    v.exists_mem_adicCompletionIntegers_inv_notMem K
  let u : HeightOneSpectrum R → 𝔸ᶠ[R, K]ˣ := fun v ↦ Units.map (ofAdicCompletion K v) (x v)
  have hu : Tendsto u cofinite (𝓝 1) := by
    rw [h.isInducing.tendsto_nhds_iff, Units.val_one]
    exact tendsto_ofAdicCompletion_cofinite hx
  have hmem := ((Units.continuous_coe_inv.tendsto 1).comp hu).eventually
    ((isOpen_integralAdeles R K).mem_nhds (by simp))
  obtain ⟨v, hv⟩ := hmem.exists
  have hinv : (((u v)⁻¹ : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) v = ((x v)⁻¹ : (v.adicCompletion K)ˣ) := by
    rw [Units.coe_map_inv, ofAdicCompletion_apply_self]
  exact hxinv v (hinv ▸ mem_integralAdeles.1 hv v)

end Embedding

end IsDedekindDomain.FiniteAdeleRing
