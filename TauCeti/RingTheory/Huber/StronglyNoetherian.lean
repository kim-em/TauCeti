/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
public import TauCeti.Topology.Algebra.Nonarchimedean.Quotient
public import TauCeti.Topology.UniformSpace.DiscreteUniformity
public import Mathlib.RingTheory.Polynomial.Basic

import TauCeti.RingTheory.Huber.ClosedSubmodule
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Iterate.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Surjective
import TauCeti.Topology.Algebra.Ring.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Strong noetherianness of a nonarchimedean ring

The completed restricted power-series algebras $`A\langle X_1,\ldots,X_k\rangle` of a nonarchimedean
commutative ring $`A`, and the predicate they support: $`A` is _strongly noetherian_ when every one
of them is noetherian. This is the hypothesis of Wedhorn's Theorem 8.28 (_Adic Spaces_,
arXiv:1910.05934v1) — the strongly noetherian form of Tate acyclicity — which Wedhorn states for
Tate rings; the predicate itself needs only the nonarchimedean topology, so it is stated here in
that generality.

$`A` is not assumed complete or Hausdorff: $`A\langle X_1,\ldots,X_k\rangle` — the
{name}`TauCeti.Huber.restrictedMvPowerSeriesCompletion` of
{module}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Completion` — is _defined_ as the
separated completion of the ring of restricted power series at the trivial weight family
$`T_i = \{1\}` (Wedhorn Example 5.54), so for zero variables it is the separated completion of $`A`
itself. Where that ring of restricted power series is already complete and Hausdorff, the
completion does nothing:
{name}`TauCeti.Huber.restrictedMvPowerSeriesCompletionEquiv`, in
{module}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete`, is the identification, and the
discrete case below is proved through it.

## Main definitions

* {forward}`TauCeti.Huber.IsStronglyNoetherian`: every $`A\langle X_1,\ldots,X_k\rangle` is a
  noetherian ring.

## Main results

* {forward}`TauCeti.Huber.IsStronglyNoetherian.of_discreteTopology`: a noetherian ring with the
  discrete topology is strongly noetherian — over a discrete ring the restricted series are the
  polynomials, already complete, and the Hilbert basis theorem applies. In particular $`\mathbb{Z}`,
  every field, and every noetherian ring discretely topologised witness the predicate.
* {forward}`TauCeti.Huber.IsStronglyNoetherian.restrictedMvPowerSeriesCompletion`: over a Huber base
  the predicate passes to $`A\langle X_1,\ldots,X_k\rangle`, so a strongly noetherian ring stays
  strongly noetherian under the construction. This is the iteration isomorphism
  $`A\langle X\rangle\langle Y\rangle \cong A\langle X,Y\rangle` of
  {module}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Iterate.Basic` read as a statement
  about the predicate; {name}`TauCeti.Huber.IsHuberRing` on $`A` is what that isomorphism asks of
  the base, and the predicate itself does not.
* {forward}`TauCeti.Huber.IsStronglyNoetherian.weightedRestrictedSubring_one_weight`: when the
  ordinary restricted-series ring is complete and Hausdorff, it is strongly noetherian too, because
  it is bicontinuously isomorphic to the completed algebra above. A complete Hausdorff base supplies
  these hypotheses.
* {forward}`TauCeti.Huber.isNoetherianRing_completion_of_isStronglyNoetherian`: the zero-variable
  _consequence_ of the predicate — strong noetherianness quantifies over every $`k`, and its
  $`k = 0` component says the separated completion {forward_lean}`Â` is noetherian. The
  identification behind it, {name}`TauCeti.Huber.restrictedMvPowerSeriesCompletionFinZeroEquiv` in
  {module}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Completion`, is topological and not
  merely a ring isomorphism: at $`k = 0` the coefficient index {lean}`Fin 0 →₀ ℕ` is a singleton, so
  a basic neighbourhood is cut out by the single coefficient and the two neighbourhood bases
  correspond.
* {forward}`TauCeti.Huber.isNoetherianRing_of_isStronglyNoetherian`: the other half of the same
  zero-variable statement — $`A` itself is noetherian when it is already complete and Hausdorff,
  since then the separated completion does nothing. Completeness is an explicit hypothesis
  rather than an instance because it must be stated against the group uniformity introduced
  below, not against whichever {forward_lean}`UniformSpace A` a consumer has in scope.
* {forward}`Ideal.isClosed_weightedRestrictedSubring_one_weight`: every ideal in an
  uncompleted restricted-series ring over a complete Hausdorff strongly noetherian Tate ring is
  closed.
* {forward}`Ideal.isClosed_restrictedMvPowerSeriesCompletion`: every ideal of the completed
  $`A\langle X_1, \ldots, X_k\rangle` over a strongly noetherian Tate ring, not necessarily complete
  or Hausdorff, is closed.

* {forward}`TauCeti.Huber.IsStronglyNoetherian.of_surjective`: strong noetherianness passes along a
  continuous surjection carrying neighbourhoods of zero onto neighbourhoods of zero, out of a
  complete Hausdorff strongly noetherian ring whose {lean}`nhds 0` is countably generated.
  {forward}`IsOpenQuotientMap.isStronglyNoetherian` is the form taking the bundled structure.
  Countable generation is not decoration: it is what supplies the shrinking family the lifted
  coefficients are drawn from, and a complete Hausdorff strongly noetherian ring need not have it.

  This is the half of Wedhorn's Proposition & Definition 6.36(ii) that does not depend on which
  presentation is chosen: a ring _strictly_ topologically of finite type over $`A` is an open
  quotient of some $`A\langle X_1,\ldots,X_k\rangle`, so once that ring is known to be strongly
  noetherian the quotient is too. The unqualified
  {name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.IsTopologicallyFiniteType`
  is
  weaker — it allows an arbitrary finite weight family — and is not what this serves.

* {forward}`TauCeti.Huber.IsStronglyNoetherian.quotient`: for the same $`A`, the quotient $`A / J`
  by a closed ideal, with the quotient topology, is strongly noetherian. In particular
  $`A\langle X_1, \ldots, X_k\rangle / (X_i^2)` is strongly noetherian over a complete Hausdorff
  strongly noetherian Tate ring
  ({forward}`TauCeti.Huber.isStronglyNoetherian_quotient_span_weightedX_sq`).

* {forward}`IsDenseInducing.isStronglyNoetherian_iff`: strong noetherianness is invariant under a
  dense inducing ring map $`A \to B`, because $`A` and $`B` then have isomorphic completed
  restricted power-series algebras ({name}`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv`).
* {forward}`TauCeti.Huber.isStronglyNoetherian_completion_iff`: in particular a nonarchimedean ring
  is strongly noetherian exactly when its separated completion {forward_lean}`Â` is, and
  {forward}`TauCeti.Huber.IsStronglyNoetherian.completion` records the forward direction as an
  instance. This is the step that lets results proved for complete Hausdorff strongly noetherian
  rings be applied to an arbitrary strongly noetherian ring through its completion.
* {forward}`TauCeti.Huber.isStronglyNoetherian_congr`: the special case of a bicontinuous ring
  isomorphism. A ring presented in more than one way has to keep the hypothesis
  {forward (full := TauCeti.Huber.IsStronglyNoetherian)}`IsStronglyNoetherian` across the comparison
  isomorphisms, and this is what makes that legitimate. Continuity is needed in _both_ directions: a
  {name}`RingEquiv` is not assumed to be a homeomorphism.

What is not here is the assembly that turns the result above into Wedhorn's statement: that a ring
topologically of finite type over a strongly noetherian $`A` is again strongly noetherian. It lives
in {module -checked}`TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic`:
{name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.IsStrictlyTopologicallyFiniteType.isStronglyNoetherian`
unfolds a strict presentation
to its open quotient $`A\langle X_1,\ldots,X_k\rangle \twoheadrightarrow B` and applies the result
above, and
{name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.IsTopologicallyFiniteType.isStronglyNoetherian`
reduces a presentation by a _weighted_ $`A\langle X\rangle_T` to a strict one when $`A` is a Tate
ring.

## Provenance

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f] formalises an
{forward (full := TauCeti.Huber.IsStronglyNoetherian)}`IsStronglyNoetherian` class in
[projects/AdicSpaces/Adic spaces/RestrictedPowerSeries.lean][AINTLIB-RestrictedPowerSeries] and
[TateAcyclicity.lean][AINTLIB-TateAcyclicity]. It was consulted and not ported: its class
quantifies over the _uncompleted_ restricted-series subring, while the class here is stated over
the separated completion {name}`TauCeti.Huber.restrictedMvPowerSeriesCompletion`, whose own module
records that contrast. Nothing was copied.

That same contrast is why AINTLIB's
{forward (full := TauCeti.Huber.isStronglyNoetherian_congr)}`isStronglyNoetherian_congr`
([projects/AdicSpaces/Adic spaces/StronglyNoetherianTransport.lean][AINTLIB-Transport]) does not
transfer either: it transports along {lit}`restrictedMvPowerSeriesEquiv`, built by hand on the
uncompleted subring. Here the transport runs one level up, on the completions: a dense
inducing map, of which a bicontinuous isomorphism is the simplest case, identifies the completed
restricted power-series algebras because the completion of the uncompleted restricted-series ring
over $`B` is also a completion of the one over $`A`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[AINTLIB-RestrictedPowerSeries]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/AdicSpaces/Adic%20spaces/RestrictedPowerSeries.lean
[AINTLIB-Transport]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/AdicSpaces/Adic%20spaces/StronglyNoetherianTransport.lean
[AINTLIB-TateAcyclicity]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/AdicSpaces/Adic%20spaces/TateAcyclicity.lean
-/

open scoped Uniformity

public section

namespace TauCeti.Huber

variable (k : ℕ) (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- A nonarchimedean commutative ring is *strongly noetherian* when every completed restricted
power-series algebra $`A\langle X_1,\ldots,X_k\rangle` over it is noetherian. For $`k = 0` this asks
that the separated completion of {lean}`A` be noetherian.

This is the hypothesis of Wedhorn's Theorem 8.28, the strongly noetherian form of Tate acyclicity;
Wedhorn states it for Tate rings, and every complete nonarchimedean normed field satisfies it (BGR
5.2.6;
{name (scope := "TauCeti.RingTheory.Huber.Restricted.Noetherian")}`TauCeti.Huber.IsStronglyNoetherian.of_normedField`).
-/
@[mk_iff]
class IsStronglyNoetherian : Prop where
  isNoetherianRing (k : ℕ) : IsNoetherianRing (restrictedMvPowerSeriesCompletion k A)

/-- The defining property, as an instance: with {lean}`[IsStronglyNoetherian A]` in scope, each
$`A\langle X_1,\ldots,X_k\rangle` is a noetherian ring by typeclass resolution. -/
instance (k : ℕ) [IsStronglyNoetherian A] :
    IsNoetherianRing (restrictedMvPowerSeriesCompletion k A) :=
  IsStronglyNoetherian.isNoetherianRing k

/-! # Closed ideals in the uncompleted restricted-series ring -/

section ClosedIdeal

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsTateRing A] [IsStronglyNoetherian A]

/-- *Every ideal of $`A\langle X_1, \ldots, X_k\rangle` is closed*, for a complete Hausdorff
strongly noetherian Tate ring {lean}`A`. No finite generation of the ideal is required, and the
statement holds for every {lean}`k` at once, so a caller with a relation ideal in any number of
variables may close it without further hypotheses. -/
-- Noetherian because the restricted-series ring agrees with its completed version, and metrisable
-- because `A`'s uniformity is countably generated: the two hypotheses of
-- `isClosed_of_isNoetherian`.
theorem _root_.Ideal.isClosed_weightedRestrictedSubring_one_weight {k : ℕ}
    (I : Ideal (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) :
    IsClosed (I : Set (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) := by
  have _ := isNoetherianRing_of_ringEquiv _ (restrictedMvPowerSeriesCompletionEquiv k A)
  have _ : (𝓤 (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact isClosed_of_isNoetherian I

end ClosedIdeal

section ClosedIdealCompletion

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [IsStronglyNoetherian A]

/-- *Every ideal of $`A\langle X_1, \ldots, X_k\rangle` is closed*, for a strongly noetherian Tate
ring {lean}`A`, which need not be complete or Hausdorff: $`A\langle X_1, \ldots, X_k\rangle` is a
complete metrisable noetherian Tate ring. Compare
{name}`Ideal.isClosed_weightedRestrictedSubring_one_weight`, the same statement for the uncompleted
algebra over a complete Hausdorff {lean}`A`. -/
theorem _root_.Ideal.isClosed_restrictedMvPowerSeriesCompletion {k : ℕ}
    (I : Ideal (restrictedMvPowerSeriesCompletion k A)) :
    IsClosed (I : Set (restrictedMvPowerSeriesCompletion k A)) := by
  have : IsTateRing (restrictedMvPowerSeriesCompletion k A) :=
    IsTateRing.of_continuous (continuous_algebraMap_restrictedMvPowerSeriesCompletion k A)
  have : (𝓤 (restrictedMvPowerSeriesCompletion k A)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact isClosed_of_isNoetherian I

end ClosedIdealCompletion

/-! # The discrete case -/

/-- *A noetherian ring with the discrete topology is strongly noetherian.* This is the nondegenerate
family of witnesses for {name}`IsStronglyNoetherian` — $`\mathbb{Z}`, any field, any noetherian
ring, all discretely topologised. -/
instance IsStronglyNoetherian.of_discreteTopology [DiscreteTopology A] [IsNoetherianRing A] :
    IsStronglyNoetherian A where
  isNoetherianRing k := by
    have : DiscreteTopology (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight) := discreteTopology_weightedRestrictedSubring
    have : DiscreteUniformity (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight) := IsRightUniformAddGroup.discreteUniformity
    exact isNoetherianRing_of_ringEquiv _
      ((weightedPolynomialEquivOfDiscrete _ isWeightFamily_one_weight).trans
        (restrictedMvPowerSeriesCompletionEquiv k A).symm)

/-! # The completed polynomial algebra -/

/-- *Strong noetherianity passes to $`A\langle X_1,\ldots,X_k\rangle`.* Over a Huber base, a
completed restricted power-series algebra over a strongly noetherian ring is again strongly
noetherian, so the construction can be iterated without leaving the class.

{lean}`[IsHuberRing A]` is asked here and not by the predicate: it is what the iteration isomorphism
of {module}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Iterate.Basic` requires of the base.
-/
instance IsStronglyNoetherian.restrictedMvPowerSeriesCompletion [IsHuberRing A]
    [IsStronglyNoetherian A] (k : ℕ) :
    IsStronglyNoetherian (restrictedMvPowerSeriesCompletion k A) where
  isNoetherianRing m := isNoetherianRing_of_ringEquiv _
    (iterateRingEquiv isWeightFamily_one_weight isWeightFamily_one_weight
      isWeightFamily_one_weight (fun _ ↦ rfl) fun _ ↦ by simp [UniformSpace.Completion.coe_one])

/-! # Zero variables -/

section ZeroVariables

variable {A}

/-- *The zero-variable consequence of strong noetherianness: the separated completion
{forward_lean}`Â` is noetherian.* This is the $`k = 0` component of
{name}`TauCeti.Huber.IsStronglyNoetherian` — which quantifies over every $`k`, so this is one
consequence of it rather than a characterisation — transported along the identification of
$`A\langle\rangle` with {forward_lean}`Â`. -/
theorem isNoetherianRing_completion_of_isStronglyNoetherian [IsStronglyNoetherian A] :
    letI := IsTopologicalAddGroup.rightUniformSpace A
    letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
    IsNoetherianRing (UniformSpace.Completion A) :=
  let _ := IsTopologicalAddGroup.rightUniformSpace A
  let _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionFinZeroEquiv

/-- *A complete Hausdorff strongly noetherian ring is noetherian.* $`A\langle\rangle` is the
separated completion of {lean}`A`, so when {lean}`A` is already complete and Hausdorff the
completion does nothing and the noetherianness of $`A\langle\rangle` is noetherianness of {lean}`A`.

Completeness is a hypothesis rather than an instance because it has to be *about the right
uniformity*. {lean}`A` carries only a topology here; the uniformity is the right group uniformity
{lean}`IsTopologicalAddGroup.rightUniformSpace A`, which is what
{name}`TauCeti.Huber.isNoetherianRing_completion_of_isStronglyNoetherian` completes against, and an
ambient {name}`CompleteSpace` instance on {lean}`A` would be about whichever {lean}`UniformSpace A`
instance a consumer happened to have in scope. Hausdorffness needs no such care: {name}`T0Space` is
a property of the topology, and for a uniform additive group it is the separation the completion
asks for. -/
theorem isNoetherianRing_of_isStronglyNoetherian [IsStronglyNoetherian A] [T0Space A]
    (hcomplete : letI := IsTopologicalAddGroup.rightUniformSpace A; CompleteSpace A) :
    IsNoetherianRing A :=
  let _ := IsTopologicalAddGroup.rightUniformSpace A
  let _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  let _ : CompleteSpace A := hcomplete
  let _ : IsNoetherianRing (UniformSpace.Completion A) :=
    isNoetherianRing_completion_of_isStronglyNoetherian
  isNoetherianRing_of_ringEquiv _ (UniformSpace.Completion.completeRingEquivSelf A)

end ZeroVariables

/-! # Transport along a bicontinuous ring isomorphism -/

section Transport

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B]

/-- *Strong noetherianness is invariant under a dense inducing ring map*: if $`\varphi : A \to B` is
dense inducing, then {lean}`A` is strongly noetherian exactly when {lean}`B` is. -/
-- The completed restricted power-series algebras over `A` and over `B` are isomorphic, by
-- `IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv`.
theorem _root_.IsDenseInducing.isStronglyNoetherian_iff {φ : A →+* B}
    (hφ : IsDenseInducing φ) : IsStronglyNoetherian A ↔ IsStronglyNoetherian B := by
  constructor <;> intro h <;> refine ⟨fun k ↦ ?_⟩
  · exact isNoetherianRing_of_ringEquiv _ (hφ.restrictedMvPowerSeriesCompletionEquiv k)
  · exact isNoetherianRing_of_ringEquiv _ (hφ.restrictedMvPowerSeriesCompletionEquiv k).symm

/-- *Strong noetherianness is invariant under a bicontinuous ring isomorphism.* Continuity of
{lean}`e` and of {lean}`e.symm` are both hypotheses; neither follows from the other for a bare
{name}`RingEquiv`. -/
theorem isStronglyNoetherian_congr (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    IsStronglyNoetherian A ↔ IsStronglyNoetherian B :=
  IsDenseInducing.isStronglyNoetherian_iff (φ := (e : A →+* B))
    (Homeomorph.mk e.toEquiv he he').isDenseEmbedding.isDenseInducing

end Transport

/-! # The separated completion -/

section Completion

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanRing A]

/-- *Completion preserves and reflects strong noetherianness*: a nonarchimedean ring is strongly
noetherian exactly when its separated completion {forward_lean}`Â` is. -/
-- The completion map `A → Â` is dense inducing.
@[simp]
theorem isStronglyNoetherian_completion_iff :
    IsStronglyNoetherian (UniformSpace.Completion A) ↔ IsStronglyNoetherian A :=
  (UniformSpace.Completion.isDenseInducing_coe.isStronglyNoetherian_iff
    (φ := UniformSpace.Completion.coeRingHom)).symm

/-- *The separated completion of a strongly noetherian ring is strongly noetherian.* -/
instance IsStronglyNoetherian.completion [IsStronglyNoetherian A] :
    IsStronglyNoetherian (UniformSpace.Completion A) :=
  isStronglyNoetherian_completion_iff.mpr inferInstance

end Completion

/-! # The uncompleted restricted-series algebra -/

/-- *Strong noetherianity passes to the ordinary restricted-series ring when that ring is complete
and Hausdorff.* It then agrees bicontinuously with the completed algebra
$`A\langle X_1, \ldots, X_k\rangle`, which is strongly noetherian by iteration. A complete Hausdorff
base supplies the two hypotheses on the restricted-series ring.

Completeness and separation are needed precisely for this comparison with the completion. -/
instance IsStronglyNoetherian.weightedRestrictedSubring_one_weight
    [IsHuberRing A] [IsStronglyNoetherian A] (k : ℕ)
    [CompleteSpace (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)]
    [T0Space (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)] :
    IsStronglyNoetherian
      (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :=
  (isStronglyNoetherian_congr (restrictedMvPowerSeriesCompletionEquiv k A)
    uniformContinuous_restrictedMvPowerSeriesCompletionEquiv.continuous
    uniformContinuous_restrictedMvPowerSeriesCompletionEquiv_symm.continuous).mp inferInstance

/-! # Descent along an open quotient map -/

section Quotient

variable {A B : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T0Space A] [(nhds (0 : A)).IsCountablyGenerated]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
  [CompleteSpace B] [T0Space B]

/-- *Strong noetherianness passes along a continuous surjection* carrying neighbourhoods of zero
onto neighbourhoods of zero. If {lean}`A` is complete, Hausdorff, strongly noetherian and has
countably generated $`\mathcal{N} 0`, and {lean}`B` is complete and Hausdorff, then {lean}`B` is
strongly noetherian.

The hypothesis is stated as the filter inequality the proof consumes. Alongside the surjectivity
assumed here it is the filter-level formulation of {lean}`IsOpenMap π`, not a weakening of it — for
a surjective continuous additive map the two say the same thing, since openness of a group
homomorphism is decided at zero. {forward}`IsOpenQuotientMap.isStronglyNoetherian` is the form for a
caller holding the bundled open-quotient structure.

Openness of {lean}`π` is what carries the hypothesis: it is what makes
$`A\langle Y_1,\ldots,Y_k\rangle \to B\langle Y_1,\ldots,Y_k\rangle` surjective, by
{name}`TauCeti.Huber.weightedMap_surjective`. Completeness and separation of both rings are what let
{name}`TauCeti.Huber.restrictedMvPowerSeriesCompletionEquiv` read that surjection back as one of the
completed algebras. Countable generation of $`\mathcal{N} (0 : A)` is a further hypothesis, carried
by the section: it is what supplies the shrinking family the lifted coefficients are drawn from, and
it is not implied by the other three.

This is the presentation-independent half of Wedhorn's Proposition & Definition 6.36(ii): a ring
_strictly_ topologically of finite type over {lean}`A` is an open quotient of some
$`A\langle X_1,\ldots,X_k\rangle`
({name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.IsStrictlyTopologicallyFiniteType`),
so the statement that such a ring is strongly noetherian reduces to this together with strong
noetherianness of $`A\langle X_1,\ldots,X_k\rangle` itself. The unqualified
{name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.IsTopologicallyFiniteType`
presents {lean}`B` as a quotient of a _weighted_ $`A\langle X\rangle_T` instead; over a Tate ring
such a presentation can be replaced by a strict one
({name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.IsTopologicallyFiniteType.isStrictlyTopologicallyFiniteType`).
-/
theorem IsStronglyNoetherian.of_surjective [IsStronglyNoetherian A] {π : A →+* B}
    (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hnhds : nhds (0 : B) ≤ Filter.map π (nhds (0 : A))) : IsStronglyNoetherian B := by
  refine ⟨fun k ↦ ?_⟩
  refine isNoetherianRing_of_surjective _ _
    (((restrictedMvPowerSeriesCompletionEquiv k B).symm.toRingHom.comp
      (weightedMap hπ isWeightFamily_one_weight isWeightFamily_one_weight
        fun _ ↦ by simp)).comp (restrictedMvPowerSeriesCompletionEquiv k A).toRingHom) ?_
  simp only [RingHom.coe_comp]
  exact ((restrictedMvPowerSeriesCompletionEquiv k B).symm.surjective.comp
    (weightedMap_surjective hπ hsurj hnhds isWeightFamily_one_weight
      isWeightFamily_one_weight (fun _ ↦ by simp))).comp
    (restrictedMvPowerSeriesCompletionEquiv k A).surjective

/-- *The open-quotient form of {name}`TauCeti.Huber.IsStronglyNoetherian.of_surjective`*, for a
caller holding the bundled structure — which is what
{name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.IsStrictlyTopologicallyFiniteType`
hands over. -/
theorem _root_.IsOpenQuotientMap.isStronglyNoetherian [IsStronglyNoetherian A] {π : A →+* B}
    (hπ : IsOpenQuotientMap π) : IsStronglyNoetherian B :=
  IsStronglyNoetherian.of_surjective hπ.continuous hπ.surjective
    (map_zero π ▸ hπ.isOpenMap.nhds_le 0)

/-- *Strong noetherianness passes to the quotient by a closed ideal.* If {lean}`A` is complete,
Hausdorff, strongly noetherian and has countably generated $`\mathcal{N} 0`, then $`A / J` with the
quotient topology is strongly noetherian for every closed ideal {lean}`J`.

The quotient is complete because {lean}`A` is complete and first countable, and Hausdorff because
{lean}`J` is closed; {name}`IsOpenQuotientMap.isStronglyNoetherian` then applies to the quotient
map. -/
theorem IsStronglyNoetherian.quotient [IsStronglyNoetherian A] (J : Ideal A)
    (hJ : IsClosed (J : Set A)) : IsStronglyNoetherian (A ⧸ J) := by
  let _ : UniformSpace (A ⧸ J) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (A ⧸ J) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (A ⧸ J) := QuotientAddGroup.completeSpace_right _ J.toAddSubgroup
  have _ : T1Space (A ⧸ J) := (Ideal.Quotient.t1Space_iff J).mpr hJ
  exact (QuotientRing.isOpenQuotientMap_mk J).isStronglyNoetherian

end Quotient

section QuotientRestricted

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [IsStronglyNoetherian A] [CompleteSpace A] [T0Space A] {k : ℕ}

/-- *$`A\langle X_1, \ldots, X_k\rangle / (X_i^2)` is strongly noetherian* over a complete Hausdorff
strongly noetherian Tate ring {lean}`A`, since every ideal of $`A\langle X_1, \ldots, X_k\rangle` is
closed. -/
theorem isStronglyNoetherian_quotient_span_weightedX_sq (i : Fin k) :
    IsStronglyNoetherian (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight ⧸
        Ideal.span {weightedX (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight i ^ 2}) :=
  IsStronglyNoetherian.quotient _ (Ideal.isClosed_weightedRestrictedSubring_one_weight _)

end QuotientRestricted

end TauCeti.Huber
