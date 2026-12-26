/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic

import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.IsUniformGroup.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebras topologically of finite type are complete, separated and Tate

Let $`\varphi : A \to B` be a ring homomorphism topologically of finite type, so that $`B` is
presented by an open quotient map $`\pi` out of the completion of a weighted restricted power-series
ring over $`A`; over a Tate ring $`A` the presentation can be taken to be
$`\pi : A\langle X_1, \ldots, X_k\rangle \twoheadrightarrow B`
({name}`TauCeti.Huber.IsTopologicallyFiniteType.isStrictlyTopologicallyFiniteType`). Only a topology
is asked of $`B`. This file shows that $`B` then has the structure that Wedhorn's definitions
assume.

* Over a Huber ring, $`B` is complete for every uniformity making it a uniform additive group, as an
  open quotient of a complete first countable group ({name}`IsOpenQuotientMap.completeSpace`).
* Over a Tate ring, $`B` is a Tate ring: the image of a ring of definition of
  $`A\langle X_1, \ldots, X_k\rangle` is an open bounded subring of $`B`, and the image of a
  pseudouniformiser of $`A` is a pseudouniformiser of $`B`.
* Over a strongly noetherian Tate ring, $`A\langle X_1, \ldots, X_k\rangle` is a complete metrisable
  noetherian Tate ring, so every ideal of it is closed
  ({name}`Ideal.isClosed_restrictedMvPowerSeriesCompletion`). Hence every ideal of $`B` is closed,
  $`B` is Hausdorff, and it is noetherian.

Over a complete nonarchimedean field $`k` these are Wedhorn's Propositions 5.58 and 5.59. A
topological $`k`-algebra $`B` is _topologically of finite type_ (Wedhorn, Definition 5.57) when it
admits a continuous open surjection of $`k`-algebras from the Tate algebra
$`T_n = k\langle X_1, \ldots, X_n\rangle`, which is
{name}`TauCeti.Huber.IsTopologicallyFiniteType` of {name}`algebraMap` from $`k` to $`B`;
such a $`B` is complete, Hausdorff and noetherian. Together with its power-bounded subring,
$`(B, B^\circ)` ({name}`TauCeti.Huber.Pair.powerBounded`) is what Wedhorn's Definition 7.56 calls an
affinoid $`k`-algebra topologically of finite type, and
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.StronglyNoetherian")}`TauCeti.ValuationSpectrum.isAdic_presentationLimitPreAdicSpace_of_isTopologicallyFiniteType`
makes its adic spectrum an affinoid adic space.

## Main results

* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.completeSpace`: over a Huber ring, an algebra
  topologically of finite type is complete for any uniformity compatible with its additive group
  structure.
* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.isTateRing`: over a Tate ring, it is a Tate
  ring.
* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.isClosed_ideal`: over a strongly noetherian Tate
  ring, every ideal of an algebra topologically of finite type is closed.
* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.t2Space`: over a strongly noetherian Tate ring,
  an algebra topologically of finite type is Hausdorff.
* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.isNoetherianRing`: over a strongly noetherian
  Tate ring, it is noetherian.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Definition 5.57,
  Propositions 5.58 and 5.59, Proposition 6.34, and Definition 7.56.
* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §6.1.1.
-/

public section

open Topology UniformSpace
open scoped Uniformity

namespace TauCeti.Huber

/-- *An algebra topologically of finite type over a Huber ring is complete* (Wedhorn, Proposition
5.58, over a field), for every uniformity making it a uniform additive group: it is an open quotient
of the completion of a weighted restricted power-series ring over {lean}`A`, a complete first
countable group. -/
theorem IsTopologicallyFiniteType.completeSpace {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] {B : Type*} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] {φ : A →+* B} (hφ : IsTopologicallyFiniteType φ) :
    CompleteSpace B := by
  obtain ⟨k, T, -, hT, π, hπ, -⟩ := isTopologicallyFiniteType_iff.mp hφ
  exact hπ.completeSpace

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {φ : A →+* B}

/-- *An algebra topologically of finite type over a Tate ring is a Tate ring* (the remark after
Wedhorn's Proposition 6.34). For a presentation
$`\pi : A\langle X_1, \ldots, X_k\rangle \twoheadrightarrow B`, the image of a ring of definition of
$`A\langle X_1, \ldots, X_k\rangle` is open and bounded in {lean}`B` because $`\pi` is open, and
{lean}`φ` carries a pseudouniformiser of {lean}`A` to one of {lean}`B`. No completeness of {lean}`B`
is needed. -/
theorem IsTopologicallyFiniteType.isTateRing (hφ : IsTopologicallyFiniteType φ) :
    IsTateRing B := by
  obtain ⟨k, π, hπ, rfl⟩ :=
    isStrictlyTopologicallyFiniteType_iff.mp hφ.isStrictlyTopologicallyFiniteType
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := restrictedMvPowerSeriesCompletion k A)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  refine IsTateRing.of_isOpen_isBounded (P.ringOfDefinition.map π) ?_ ?_
    (hϖ.map (φ := π.comp (algebraMap A _))
      (hπ.continuous.comp (continuous_algebraMap_restrictedMvPowerSeriesCompletion k A)))
  · rw [Subring.coe_map]
    exact hπ.isOpenMap _ P.isOpen_ringOfDefinition
  · rw [Subring.coe_map]
    exact P.isBounded_ringOfDefinition.image_of_isOpenMap hπ.continuous.continuousAt hπ.isOpenMap

variable [IsStronglyNoetherian A]

omit [IsTopologicalRing B] in
/-- *Every ideal of an algebra topologically of finite type over a strongly noetherian Tate ring is
closed*: its preimage in $`A\langle X_1, \ldots, X_k\rangle` under a presentation is an ideal, every
ideal there is closed, and the presentation is a quotient map. -/
theorem IsTopologicallyFiniteType.isClosed_ideal (hφ : IsTopologicallyFiniteType φ)
    (I : Ideal B) : IsClosed (I : Set B) := by
  obtain ⟨k, π, hπ, -⟩ :=
    isStrictlyTopologicallyFiniteType_iff.mp hφ.isStrictlyTopologicallyFiniteType
  exact hπ.isQuotientMap.isClosed_preimage.mp
    (Ideal.isClosed_restrictedMvPowerSeriesCompletion (I.comap π))

omit [IsTopologicalRing B] in
/-- *An algebra topologically of finite type over a strongly noetherian Tate ring is Hausdorff*
(Wedhorn, Proposition 5.58, over a field): $`\{0\}` is closed in it, because it is the zero ideal
({name}`IsTopologicallyFiniteType.isClosed_ideal`). No compatibility of the topology of {lean}`B`
with its ring structure is assumed: its addition is continuous, because {lean}`B` is an open
quotient of a topological ring. -/
theorem IsTopologicallyFiniteType.t2Space (hφ : IsTopologicallyFiniteType φ) : T2Space B := by
  obtain ⟨k, T, -, hT, π, hπ, -⟩ := isTopologicallyFiniteType_iff.mp hφ
  -- `B` is a topological ring, as an open quotient of one; `{0}` closed makes it `T1`, hence `T2`
  have := hπ.isTopologicalRing
  have : T1Space B := IsTopologicalAddGroup.t1Space B (by simpa using hφ.isClosed_ideal ⊥)
  infer_instance

omit [IsTopologicalRing B] in
/-- *An algebra topologically of finite type over a strongly noetherian Tate ring is noetherian*
(Wedhorn, Proposition 5.59, over a field): it is a quotient of the noetherian ring
$`A\langle X_1, \ldots, X_k\rangle`. -/
theorem IsTopologicallyFiniteType.isNoetherianRing (hφ : IsTopologicallyFiniteType φ) :
    IsNoetherianRing B := by
  obtain ⟨k, π, hπ, -⟩ :=
    isStrictlyTopologicallyFiniteType_iff.mp hφ.isStrictlyTopologicallyFiniteType
  exact isNoetherianRing_of_surjective _ _ π hπ.surjective

end TauCeti.Huber
