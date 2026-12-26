/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic

import TauCeti.Topology.Maps.OpenQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological finite type over a discrete ring

Over a discrete nonarchimedean ring $`A`,
$`\hat{A}\langle X_1, \ldots, X_k\rangle_T \simeq_{+*} A[X_1, \ldots, X_k]`, so ring-level
topological finite type collapses to algebraic finite type together with target discreteness:
{lean}`∀ {A B : Type} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [DiscreteTopology A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (φ : A →+* B), TauCeti.Huber.IsTopologicallyFiniteType φ ↔ DiscreteTopology B ∧ φ.FiniteType`,
and finite-type homomorphisms between discrete rings are strictly topologically of finite type.

For the pair-level comparisons
({name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Pair.Basic")}`TauCeti.Huber.Pair.Hom.IsTopologicallyFiniteType`
over a discrete base and
{name (scope := "TauCeti.RingTheory.Huber.Pair")}`TauCeti.Huber.Pair.discrete`), see
{module -checked}`TauCeti.RingTheory.Huber.TopologicallyFiniteType.Pair.Discrete`.

## Main results

* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.discreteTopology`,
  {forward}`TauCeti.Huber.IsTopologicallyFiniteType.finiteType`,
  {forward}`TauCeti.Huber.IsStrictlyTopologicallyFiniteType.of_finiteType`,
  {forward}`TauCeti.Huber.IsTopologicallyFiniteType.of_finiteType`,
  {forward}`TauCeti.Huber.isTopologicallyFiniteType_iff_discreteTopology_and_finiteType`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Remark and Definition 5.48,
  Proposition and Definition 6.29, Example 6.32(1), and Definition 8.42.
* R. Huber, _Étale cohomology of rigid analytic varieties and adic spaces_ (1996), §1.2.
-/

public section

open UniformSpace

namespace TauCeti.Huber

/-- *Discrete topology ascends along homomorphisms topologically of finite type*: over a discrete
ring {lean}`A`, every weighted restricted power-series ring $`A\langle X\rangle_T` and its
completion are discrete, so any open quotient {lean}`B` is discrete as well. -/
theorem IsTopologicallyFiniteType.discreteTopology {A : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] {B : Type*} [CommRing B] [TopologicalSpace B] {φ : A →+* B}
    [DiscreteTopology A] (hφ : IsTopologicallyFiniteType φ) : DiscreteTopology B := by
  obtain ⟨k, T, _, hT, π, hπ, -⟩ := isTopologicallyFiniteType_iff.mp hφ
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  exact hπ.discreteTopology

section Ring

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [DiscreteTopology A]
  {B : Type*} [CommRing B] [TopologicalSpace B] {φ : A →+* B}

/-- Over a discrete nonarchimedean ring {lean}`A`, every ring homomorphism {lean}`φ : A →+* B`
topologically of finite type is algebraically of finite type ({name}`RingHom.FiniteType`), because
{lean}`B` is a quotient of
$`\hat{A}\langle X_1, \ldots, X_k\rangle_T \simeq_{+*} A[X_1, \ldots, X_k]`. -/
theorem IsTopologicallyFiniteType.finiteType (hφ : IsTopologicallyFiniteType φ) :
    φ.FiniteType := by
  obtain ⟨k, T, _, hT, π, hπ, rfl⟩ := isTopologicallyFiniteType_iff.mp hφ
  let e := weightedPolynomialCompletionEquivOfDiscrete T hT
  have hcomp : (π.comp e.toRingHom).comp (algebraMap A (MvPolynomial (Fin k) A)) =
      π.comp (algebraMap A (Completion (weightedRestrictedSubring T hT))) := by
    ext a; simp [e, MvPolynomial.algebraMap_eq]
  rw [← hcomp]
  exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp_surjective
    (hπ.surjective.comp e.surjective)

/-- Between discrete rings ({lean}`A` nonarchimedean), an algebraically finite-type homomorphism
{lean}`φ : A →+* B` is strictly topologically of finite type: any polynomial presentation
$`A[X_1, \ldots, X_k] \twoheadrightarrow B` transports along
$`A[X_1, \ldots, X_k] \simeq_{+*} \hat{A}\langle X_1, \ldots, X_k\rangle` to an open quotient map.
-/
theorem IsStrictlyTopologicallyFiniteType.of_finiteType [DiscreteTopology B] (hφ : φ.FiniteType) :
    IsStrictlyTopologicallyFiniteType φ := by
  let _ : Algebra A B := φ.toAlgebra
  obtain ⟨k, ψ, hψ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (hφ : Algebra.FiniteType A B)
  exact isStrictlyTopologicallyFiniteType_iff.mpr
    ⟨k, weightedCompletionQuotientHom _ isWeightFamily_one_weight ψ,
      isOpenQuotientMap_weightedCompletionQuotientHom _ isWeightFamily_one_weight ψ hψ,
      RingHom.ext (weightedCompletionQuotientHom_algebraMap _ isWeightFamily_one_weight ψ)⟩

/-- Between discrete rings ({lean}`A` nonarchimedean), an algebraically finite-type homomorphism
{lean}`φ : A →+* B` is topologically of finite type. -/
theorem IsTopologicallyFiniteType.of_finiteType [DiscreteTopology B] (hφ : φ.FiniteType) :
    IsTopologicallyFiniteType φ :=
  (IsStrictlyTopologicallyFiniteType.of_finiteType hφ).isTopologicallyFiniteType

/-- *Characterization of topological finite type over a discrete base*: for a discrete
nonarchimedean ring {lean}`A` and an arbitrary topological ring {lean}`B`, a ring homomorphism
{lean}`φ : A →+* B` is topologically of finite type if and only if {lean}`B` is discrete and
{lean}`φ` is algebraically of finite type. -/
theorem isTopologicallyFiniteType_iff_discreteTopology_and_finiteType :
    IsTopologicallyFiniteType φ ↔ DiscreteTopology B ∧ φ.FiniteType :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.finiteType⟩, fun ⟨_, h⟩ ↦ .of_finiteType h⟩

end Ring

end TauCeti.Huber
