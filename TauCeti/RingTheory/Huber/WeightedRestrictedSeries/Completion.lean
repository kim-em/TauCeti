/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import TauCeti.Topology.Algebra.UniformRing

import TauCeti.Topology.UniformSpace.DiscreteUniformity
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed restricted power-series algebra $`A\langle X_1,\ldots,X_k\rangle`

For a nonarchimedean commutative ring $`A`, the separated completion of the ring of restricted
power series in $`k` variables — the weighted ring {name}`TauCeti.Huber.weightedRestrictedSubring`
at the trivial weight family $`T_i = \{1\}` (Wedhorn _Adic Spaces_, arXiv:1910.05934v1, Example
5.54). $`A` is not assumed complete or Hausdorff; for $`k = 0` the construction is the separated
completion of $`A` itself.

Being a completion, $`A\langle X_1,\ldots,X_k\rangle` is a complete Hausdorff topological
$`A`-algebra with all of that structure found by instance search. It is also again *nonarchimedean*,
since the completion of a nonarchimedean group is one, so it is itself a legal coefficient ring for
the construction: the iterated algebra
$`A\langle X_1,\ldots,X_k\rangle\langle Y_1,\ldots,Y_m\rangle` is well-formed, and
$`A\langle X_1,\ldots,X_k\rangle` is a legal target of the universal property in
{module -checked}`TauCeti.RingTheory.Huber.WeightedEval.Completion`, whose targets must be complete,
Hausdorff and nonarchimedean. That instance is Mathlib's, and is available here only because this
module imports it.

This module fixes the notation and records what instance search does not supply: continuity of the
structure map, joint continuity of the $`A`-scalar action — so that
$`A\langle X_1,\ldots,X_k\rangle` is a topological $`A`-algebra and results about topological
$`A`-modules apply to it — and, at $`k = 0`, where the construction degenerates to the separated
completion of $`A`, the identification of $`A\langle\rangle` with {forward_lean}`Â` together with
its topological API.

The predicate that every $`A\langle X_1,\ldots,X_k\rangle` is noetherian is
{name (scope := "TauCeti.RingTheory.Huber.StronglyNoetherian")}`TauCeti.Huber.IsStronglyNoetherian`,
in {module -checked}`TauCeti.RingTheory.Huber.StronglyNoetherian`; the comparison with the plain
restricted-series ring, whenever that ring is itself complete and Hausdorff — over a complete
Hausdorff base, and over a discrete one — is
{name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete")}`TauCeti.Huber.restrictedMvPowerSeriesCompletionEquiv`,
in {module -checked}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete`.

## Main definitions

* {forward}`TauCeti.Huber.restrictedMvPowerSeriesCompletion`: the completed restricted power-series
  algebra $`A\langle X_1,\ldots,X_k\rangle`.
* {forward}`TauCeti.Huber.weightedMapCompletion`: the map
  $`A\langle X\rangle_T \to B\langle X\rangle_S` on completions induced by a continuous ring map
  carrying each weight into the corresponding one — the completion-level companion of
  {name}`TauCeti.Huber.weightedMap`.
* {forward}`TauCeti.Huber.weightedMapCompletionEquiv`: the {name}`RingEquiv`
  $`A\langle X\rangle_T \simeq_{+*} B\langle X\rangle_S` on completions induced by a bicontinuous
  ring isomorphism carrying the weights into one another in both directions.
* {forward}`TauCeti.Huber.restrictedMvPowerSeriesCompletionFinZeroEquiv`: at $`k = 0`, the
  identification of $`A\langle\rangle` with the separated completion {forward_lean}`Â`, carried
  across the completions from the ring-level
  {name}`TauCeti.Huber.weightedRestrictedSubringFinZeroEquiv`.
* {forward}`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv`: the isomorphism
  $`A\langle X_1,\ldots,X_k\rangle \simeq_{+*} B\langle X_1,\ldots,X_k\rangle` induced by a dense
  inducing ring map $`A \to B`. For the completion map {forward_lean}`A → Â` it says that $`A` and
  its separated completion have the same completed restricted power-series algebras.
* {forward}`TauCeti.Huber.weightedPolynomialCompletionEquivOfDiscrete`: over a discrete base $`A`,
  the canonical ring isomorphism
  $`A[X_1, \ldots, X_k] \simeq_{+*} \hat{A}\langle X_1, \ldots, X_k\rangle_T`.
* {forward}`TauCeti.Huber.weightedCompletionQuotientHom`: transport an algebra homomorphism
  $`A`-algebra map from $`A[X_1, \ldots, X_k]` to $`B` over a discrete base $`A` to a ring
  homomorphism $`\hat{A}\langle X_1, \ldots, X_k\rangle_T \to B`.

## Main results

* {forward}`TauCeti.Huber.mem_of_mem_nhds_of_forall_weightedX_mem`: a neighbourhood subring
  containing the constants and variables contains the entire completion.
* {forward}`TauCeti.Huber.continuous_algebraMap_completion_weightedRestrictedSubring`: the structure
  map $`A \to A\langle X\rangle_T` into the completion is continuous, for an arbitrary weight
  family; {forward}`TauCeti.Huber.continuous_algebraMap_restrictedMvPowerSeriesCompletion` is the
  trivial-weight case, the structure map $`A \to A\langle X_1,\ldots,X_k\rangle`.
* {forward}`TauCeti.Huber.continuousSMul_completion_weightedRestrictedSubring`: scalar
  multiplication on the completion is jointly continuous, so it is a topological $`A`-algebra.
* {forward}`TauCeti.Huber.weightedMapCompletion_coe`,
  {forward}`TauCeti.Huber.weightedMapCompletion_comp_algebraMap`, and
  {forward}`TauCeti.Huber.continuous_weightedMapCompletion`: the induced map on the image of
  $`A\langle X\rangle_T`, its structure-map compatibility, and its continuity.
* {forward}`TauCeti.Huber.weightedMapCompletion_id` and
  {forward}`TauCeti.Huber.weightedMapCompletion_comp`: the functor laws.
* {forward}`TauCeti.Huber.weightedMapCompletionEquiv_apply`,
  {forward}`TauCeti.Huber.weightedMapCompletionEquiv_symm_apply`,
  {forward}`TauCeti.Huber.weightedMapCompletionEquiv_coe_weightedC`, and
  {forward}`TauCeti.Huber.weightedMapCompletionEquiv_coe_weightedX`: each direction of
  the equivalence is the corresponding {forward}`TauCeti.Huber.weightedMapCompletion`, acting
  coefficientwise on constants and fixing variables.
* {forward}`TauCeti.Huber.continuous_weightedMapCompletionEquiv` and its symmetric counterpart: the
  equivalence is one of topological rings.
* {forward}`TauCeti.Huber.restrictedMvPowerSeriesCompletionFinZeroEquiv_coe`,
  {forward}`TauCeti.Huber.restrictedMvPowerSeriesCompletionFinZeroEquiv_symm_coe`,
  {forward (full := TauCeti.Huber.continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv)}`continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv`
  and its symmetric counterpart: the zero-variable identification on canonical images, and its
  continuity in both directions.
* {forward}`Topology.IsInducing.weightedMap_one_weight` and
  {forward}`DenseRange.weightedMap_one_weight`: the coefficientwise map
  $`A\langle X_1,\ldots,X_k\rangle \to B\langle X_1,\ldots,X_k\rangle` on the uncompleted rings is
  inducing, or has dense range, when $`\varphi : A \to B` is. These are the two inputs of the
  isomorphism above.
* {forward}`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv_apply`,
  {forward}`IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv` and its symmetric
  counterpart: that isomorphism is {forward}`TauCeti.Huber.weightedMapCompletion`, and it is one of
  topological rings.
* {forward}`TauCeti.Huber.isOpenQuotientMap_weightedCompletionQuotientHom`,
  {forward}`TauCeti.Huber.weightedCompletionQuotientHom_algebraMap`, and
  {forward}`TauCeti.Huber.weightedCompletionQuotientHom_weightedX`: open quotient, scalar
  compatibility, and variable image properties of
  {forward}`TauCeti.Huber.weightedCompletionQuotientHom`.

## Provenance

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f] formalises restricted power series in
[projects/AdicSpaces/Adic
spaces/RestrictedPowerSeries.lean](https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/AdicSpaces/Adic%20spaces/RestrictedPowerSeries.lean).
It was consulted and not ported: everything there is stated for the _uncompleted_ restricted-series
subring, which matches Wedhorn only for complete Hausdorff rings, whereas this file defines
$`A\langle X_1,\ldots,X_k\rangle` through the separated completion, so that the object is the
intended one for an arbitrary Tate ring. The two descriptions are identified, where they agree, by
{name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete")}`TauCeti.Huber.restrictedMvPowerSeriesCompletionEquiv`.
Nothing was copied.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_], Remark and Definition 5.48, and Example 5.54 for
  the case $`T_i = \{1\}`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

namespace TauCeti.Huber

variable (k : ℕ) (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- The completed restricted power-series algebra $`A\langle X_1,\ldots,X_k\rangle` of a
nonarchimedean commutative ring {lean}`A`: the separated completion of the ring of restricted power
series in {lean}`k` variables — the weighted ring {name}`TauCeti.Huber.weightedRestrictedSubring` at
the trivial weight family $`T_i = \{1\}` — with respect to the uniformity of its ring topology. For
$`k = 0` this is the separated completion of {lean}`A` itself. -/
noncomputable abbrev restrictedMvPowerSeriesCompletion : Type _ :=
  UniformSpace.Completion
    (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight)

/-- The structure map $`A \to A\langle X\rangle_T` into the completion of a weighted restricted
power-series ring is continuous. Nothing in the argument uses the shape of the weights, so it is
stated for an arbitrary weight family;
{forward}`continuous_algebraMap_restrictedMvPowerSeriesCompletion` is the trivial one. -/
theorem continuous_algebraMap_completion_weightedRestrictedSubring {T : Fin k → Set A}
    (hT : IsWeightFamily T) :
    Continuous (algebraMap A (UniformSpace.Completion (weightedRestrictedSubring T hT))) := by
  have h : Continuous (algebraMap A (weightedRestrictedSubring T hT)) :=
    (continuous_weightedC hT).congr fun a ↦ Subtype.ext (by simp)
  exact ((UniformSpace.Completion.continuous_coe _).comp h).congr fun a ↦
    (UniformSpace.Completion.algebraMap_def _ _ a).symm

/-- *The structure map into the completion is the constant series*, read in the completion.

This is what lets a statement about the generators — phrased with {name}`weightedC` — meet one about
the {lean}`A`-algebra structure, phrased with {name}`algebraMap`. -/
@[simp]
theorem algebraMap_completion_weightedRestrictedSubring_apply {T : Fin k → Set A}
    (hT : IsWeightFamily T) (a : A) :
    algebraMap A (UniformSpace.Completion (weightedRestrictedSubring T hT)) a
      = ((weightedC T hT a : weightedRestrictedSubring T hT) :
        UniformSpace.Completion (weightedRestrictedSubring T hT)) := by
  rw [UniformSpace.Completion.algebraMap_def]
  exact congrArg _ (Subtype.ext (by simp))

/-- *Scalar multiplication on the completion of a weighted restricted power-series ring is jointly
continuous*: $`A\langle X\rangle_T` is a topological {lean}`A`-algebra. Results about topological
modules over {lean}`A` therefore apply to it. -/
instance continuousSMul_completion_weightedRestrictedSubring {T : Fin k → Set A}
    {hT : IsWeightFamily T} :
    ContinuousSMul A (UniformSpace.Completion (weightedRestrictedSubring T hT)) :=
  continuousSMul_of_algebraMap _ _
    (continuous_algebraMap_completion_weightedRestrictedSubring k A hT)

/-- The structure map $`A \to A\langle X_1,\ldots,X_k\rangle` is continuous. -/
theorem continuous_algebraMap_restrictedMvPowerSeriesCompletion :
    Continuous (algebraMap A (restrictedMvPowerSeriesCompletion k A)) :=
  continuous_algebraMap_completion_weightedRestrictedSubring k A isWeightFamily_one_weight

/-! ### Functoriality in the coefficient ring -/

section Functoriality

variable {k} {A}
variable {B : Type*} [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B]
  {φ : A →+* B} {T : Fin k → Set A} {S : Fin k → Set B}

/-- *The completed weighted series ring is functorial in the coefficient ring.* A continuous ring
map $`\varphi : A \to B` carrying each weight $`T(i)` into $`S(i)` induces
$`A\langle X\rangle_T \to B\langle X\rangle_S` by {name}`TauCeti.Huber.weightedMap`; that map is
continuous, so it extends to the completions.

This is the completion-level companion of {name}`TauCeti.Huber.weightedMap`. The subring-level map
is not enough on its own: {name}`TauCeti.Huber.restrictedMvPowerSeriesCompletion` — the object
{name (scope := "TauCeti.RingTheory.Huber.StronglyNoetherian")}`TauCeti.Huber.IsStronglyNoetherian`
is stated over, written $`A\langle X_1,\ldots,X_k\rangle` — is a completion, so any statement
natural in {lean}`A` has to live here. -/
noncomputable def weightedMapCompletion (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    UniformSpace.Completion (weightedRestrictedSubring T hT) →+*
      UniformSpace.Completion (weightedRestrictedSubring S hS) :=
  UniformSpace.Completion.mapRingHom (weightedMap hφ hT hS hTS)
    (continuous_weightedMap hφ hT hS hTS)

/-- The value of {name}`TauCeti.Huber.weightedMapCompletion` on the canonical image of a weighted
restricted series: it agrees with {name}`TauCeti.Huber.weightedMap`. -/
@[simp]
theorem weightedMapCompletion_coe (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) (f : weightedRestrictedSubring T hT) :
    weightedMapCompletion hφ hT hS hTS f = weightedMap hφ hT hS hTS f :=
  UniformSpace.Completion.mapRingHom_coe _ _

/-- {name}`TauCeti.Huber.weightedMapCompletion` is continuous, so it is a morphism of _topological_
rings. -/
theorem continuous_weightedMapCompletion (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    Continuous (weightedMapCompletion hφ hT hS hTS) :=
  UniformSpace.Completion.continuous_map

/-- {name}`TauCeti.Huber.weightedMapCompletion` commutes with the structure maps from {lean}`A` and
{lean}`B`. -/
@[simp]
theorem weightedMapCompletion_comp_algebraMap (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    (weightedMapCompletion hφ hT hS hTS).comp
        (algebraMap A (UniformSpace.Completion (weightedRestrictedSubring T hT))) =
      (algebraMap B (UniformSpace.Completion (weightedRestrictedSubring S hS))).comp φ := by
  ext a
  simp [algebraMap_completion_weightedRestrictedSubring_apply]

/-- *The identity law*: the map induced by {name}`RingHom.id` is the identity. -/
@[simp]
theorem weightedMapCompletion_id (hT : IsWeightFamily T) :
    weightedMapCompletion (φ := RingHom.id A)
        (by simpa only [RingHom.coe_id] using continuous_id) hT hT
        (fun _ ↦ by simpa only [RingHom.coe_id] using (Set.image_id _).subset)
      = RingHom.id (UniformSpace.Completion (weightedRestrictedSubring T hT)) := by
  simp only [weightedMapCompletion, weightedMap_id]
  exact UniformSpace.Completion.mapRingHom_id

/-- *The composition law*: composing the maps induced by {lean}`φ` and {lean}`ψ` gives the map
induced by $`\psi \circ \varphi`. Stated in the collapsing direction, matching
{name}`UniformSpace.Completion.mapRingHom_comp`, so that a composite normalizes to a single induced
map. With {name}`TauCeti.Huber.weightedMapCompletion_id` this is what makes $`A\langle X\rangle_T`
functorial in the pair $`(A, T)` at the level of completions — the §0.4 weighted restricted-series
functoriality.

This is *not* Remark 8.29's naturality, which varies the _module_ with the coefficient ring
fixed.

A caller holding a weight hypothesis in the form $`\varphi '' T i \subseteq S i` converts it with
{name}`Set.image_subset_iff`. -/
@[simp]
theorem weightedMapCompletion_comp {C : Type*} [CommRing C] [TopologicalSpace C]
    [NonarchimedeanRing C] {ψ : B →+* C} {R : Fin k → Set C} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hT : IsWeightFamily T) (hS : IsWeightFamily S) (hR : IsWeightFamily R)
    (hTS : ∀ i, T i ⊆ φ ⁻¹' S i) (hSR : ∀ i, S i ⊆ ψ ⁻¹' R i) :
    (weightedMapCompletion hψ hS hR fun i ↦ Set.image_subset_iff.mpr (hSR i)).comp
        (weightedMapCompletion hφ hT hS fun i ↦ Set.image_subset_iff.mpr (hTS i))
      = weightedMapCompletion (φ := ψ.comp φ)
          (by simpa only [RingHom.coe_comp] using hψ.comp hφ) hT hR
          (fun i ↦ Set.image_subset_iff.mpr ((hTS i).trans (Set.preimage_mono (hSR i)))) := by
  have hTS' : ∀ i, φ '' T i ⊆ S i := fun i ↦ Set.image_subset_iff.mpr (hTS i)
  have hSR' : ∀ i, ψ '' S i ⊆ R i := fun i ↦ Set.image_subset_iff.mpr (hSR i)
  simp only [weightedMapCompletion, weightedMap_comp hφ hψ hT hS hR hTS' hSR']
  exact UniformSpace.Completion.mapRingHom_comp _ _

/-- *The isomorphism $`A\langle X\rangle_T \simeq_{+*} B\langle X\rangle_S` induced by a
bicontinuous ring isomorphism.* On the canonical image of $`A\langle X\rangle_T` it acts
coefficientwise, by {name}`TauCeti.Huber.weightedMapCompletion_coe`; on a general element of the
completion it is the induced map and nothing more.

Continuity of {lean}`e` and of {lean}`e.symm` are separate hypotheses: a {name}`RingEquiv` is not
assumed to be a homeomorphism, so continuity of {lean}`e.symm` does not follow from continuity of
{lean}`e`. Both are then consumed, because {name}`TauCeti.Huber.weightedMapCompletion` goes through
{name}`UniformSpace.Completion.mapRingHom`, which induces nothing from a discontinuous map.

This is the {name}`RingEquiv` packaging of {name}`TauCeti.Huber.weightedMapCompletion`: the two
induced maps are mutually inverse by {name}`TauCeti.Huber.weightedMapCompletion_comp` and
{name}`TauCeti.Huber.weightedMapCompletion_id`. -/
noncomputable def weightedMapCompletionEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i) :
    UniformSpace.Completion (weightedRestrictedSubring T hT) ≃+*
      UniformSpace.Completion (weightedRestrictedSubring S hS) :=
  RingEquiv.ofRingHom
    (weightedMapCompletion (φ := (e : A →+* B)) he hT hS hTS)
    (weightedMapCompletion (φ := (e.symm : B →+* A)) he' hS hT hST)
    (by
      rw [weightedMapCompletion_comp he' he hS hT hS
        (fun i ↦ Set.image_subset_iff.mp (hST i)) (fun i ↦ Set.image_subset_iff.mp (hTS i))]
      simp)
    (by
      rw [weightedMapCompletion_comp he he' hT hS hT
        (fun i ↦ Set.image_subset_iff.mp (hTS i)) (fun i ↦ Set.image_subset_iff.mp (hST i))]
      simp)

/-- *The forward direction of {name}`TauCeti.Huber.weightedMapCompletionEquiv`* is the induced map
{name}`TauCeti.Huber.weightedMapCompletion`; combined with
{name}`TauCeti.Huber.weightedMapCompletion_coe` this describes its action on canonical images of
$`A\langle X\rangle_T`. -/
@[simp]
theorem weightedMapCompletionEquiv_apply (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (x : UniformSpace.Completion (weightedRestrictedSubring T hT)) :
    weightedMapCompletionEquiv e he he' hT hS hTS hST x
      = weightedMapCompletion (φ := (e : A →+* B)) he hT hS hTS x := by
  simp only [weightedMapCompletionEquiv, RingEquiv.ofRingHom_apply]

/-- *The inverse direction of {name}`TauCeti.Huber.weightedMapCompletionEquiv`* is the map induced
by {lean}`e.symm`. -/
@[simp]
theorem weightedMapCompletionEquiv_symm_apply (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (y : UniformSpace.Completion (weightedRestrictedSubring S hS)) :
    (weightedMapCompletionEquiv e he he' hT hS hTS hST).symm y
      = weightedMapCompletion (φ := (e.symm : B →+* A)) he' hS hT hST y := by
  simp only [weightedMapCompletionEquiv, RingEquiv.ofRingHom_symm_apply]

/-- {name}`TauCeti.Huber.weightedMapCompletionEquiv` is continuous. -/
theorem continuous_weightedMapCompletionEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i) :
    Continuous (weightedMapCompletionEquiv e he he' hT hS hTS hST) :=
  (continuous_weightedMapCompletion ..).congr fun _ ↦ (weightedMapCompletionEquiv_apply ..).symm

/-- The inverse of {name}`TauCeti.Huber.weightedMapCompletionEquiv` is continuous. -/
theorem continuous_weightedMapCompletionEquiv_symm (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i) :
    Continuous (weightedMapCompletionEquiv e he he' hT hS hTS hST).symm :=
  (continuous_weightedMapCompletion ..).congr fun _ ↦
    (weightedMapCompletionEquiv_symm_apply ..).symm

-- Not `@[simp]`: `weightedMapCompletionEquiv_apply` already simplifies the left-hand side, so
-- `simpNF` rejects the tag (`simp` closes the equation via `weightedMapCompletionEquiv_apply`,
-- `weightedMapCompletion_coe`, and `weightedMap_weightedC`). Stated for explicit `rw` use.
/-- {name}`TauCeti.Huber.weightedMapCompletionEquiv` maps the constant series {lean}`a` to the
constant series {lean}`e a`. -/
theorem weightedMapCompletionEquiv_coe_weightedC (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (a : A) :
    weightedMapCompletionEquiv e he he' hT hS hTS hST (weightedC T hT a) =
      weightedC S hS (e a) :=
  (weightedMapCompletionEquiv_apply e he he' hT hS hTS hST _).trans
    ((weightedMapCompletion_coe he hT hS hTS _).trans
      (congrArg ((↑) : weightedRestrictedSubring S hS →
          UniformSpace.Completion (weightedRestrictedSubring S hS))
        (weightedMap_weightedC he hTS a)))

-- Not `@[simp]`: `weightedMapCompletionEquiv_apply` already simplifies the left-hand side, so
-- `simpNF` rejects the tag (`simp` closes the equation via `weightedMapCompletionEquiv_apply`,
-- `weightedMapCompletion_coe`, and `weightedMap_weightedX`). Stated for explicit `rw` use.
/-- {name}`TauCeti.Huber.weightedMapCompletionEquiv` fixes the {lean}`i`-th variable. -/
theorem weightedMapCompletionEquiv_coe_weightedX (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (i : Fin k) :
    weightedMapCompletionEquiv e he he' hT hS hTS hST (weightedX T hT i) =
      weightedX S hS i :=
  (weightedMapCompletionEquiv_apply e he he' hT hS hTS hST _).trans
    ((weightedMapCompletion_coe he hT hS hTS _).trans
      (congrArg ((↑) : weightedRestrictedSubring S hS →
          UniformSpace.Completion (weightedRestrictedSubring S hS))
        (weightedMap_weightedX he hTS i)))

end Functoriality

/-! ### Dense inducing coefficient maps -/

section DenseInducing

open Filter Topology UniformSpace

variable {k} {A}
variable {B : Type*} [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B] {φ : A →+* B}

/-- *An inducing ring map induces an inducing map on restricted power series.* If the topology of
{lean}`A` is pulled back from {lean}`B` along {lean}`φ`, then the topology of the uncompleted ring
of restricted power series over {lean}`A` is pulled back from the one over {lean}`B` along the
coefficientwise map. -/
-- A basic neighbourhood `U⟨X⟩` contains the preimage of `V⟨X⟩` as soon as `φ⁻¹ V ⊆ U`.
theorem _root_.Topology.IsInducing.weightedMap_one_weight (hφ : IsInducing φ) :
    IsInducing (weightedMap (k := k) hφ.continuous isWeightFamily_one_weight
      isWeightFamily_one_weight fun _ ↦ by simp) := by
  set F := weightedMap (k := k) hφ.continuous isWeightFamily_one_weight
    isWeightFamily_one_weight fun _ ↦ by simp
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr <| le_antisymm
    (map_zero F ▸ (continuous_weightedMap ..).tendsto 0).le_comap ?_
  refine (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).ge_iff.mpr
    fun U _ ↦ ?_
  -- `φ` is inducing, so `U` contains `φ⁻¹ V` for an open subgroup `V` of `B`
  have hU : (U : Set A) ∈ comap φ (𝓝 0) := by
    rw [← map_zero φ, ← hφ.nhds_eq_comap]
    exact U.mem_nhds_zero
  obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
  obtain ⟨V, hVW⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  refine mem_comap.mpr ⟨_, (hasBasis_nhds_zero_weightedTopology
    isWeightFamily_one_weight).mem_of_mem (i := V) trivial, fun f hf ↦ ?_⟩
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_weightedNhd, weightMul_one_weight,
    OpenAddSubgroup.mem_toAddSubgroup, F, coe_weightedMap, MvPowerSeries.coeff_map] at hf ⊢
  exact fun ν ↦ hWU (hVW (hf ν))

/-- *A ring map with dense range induces a map with dense range on restricted power series*:
the coefficientwise map between the uncompleted rings of restricted power series over {lean}`A` and
over {lean}`B` has dense range when $`\varphi : A \to B` does. -/
-- A restricted series over `B` has only finitely many coefficients outside a given open subgroup
-- `V`; approximating those by values of `φ` gives a polynomial over `A` whose image agrees with
-- the series up to `V⟨X⟩`.
theorem _root_.DenseRange.weightedMap_one_weight (hφ : DenseRange φ) (hφc : Continuous φ) :
    DenseRange (weightedMap (k := k) hφc isWeightFamily_one_weight
      isWeightFamily_one_weight fun _ ↦ by simp) := by
  classical
  intro g
  rw [mem_closure_iff_nhds_basis (by
    simpa only [← nhds_translation_add_neg g] using
      (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).comap (· + -g))]
  intro V _
  -- approximate every coefficient of `g` by a value of `φ`
  have ha (ν : Fin k →₀ ℕ) :
      ∃ a : A, φ a - MvPowerSeries.coeff ν (g : MvPowerSeries (Fin k) B) ∈ V :=
    hφ.exists_mem_open (V.isOpen.preimage (continuous_sub_right _))
      ⟨MvPowerSeries.coeff ν (g : MvPowerSeries (Fin k) B), by simp⟩
  choose a ha using ha
  -- only the finitely many coefficients of `g` outside `V` need correcting
  have hbad : {ν | MvPowerSeries.coeff ν (g : MvPowerSeries (Fin k) B) ∉ V}.Finite := by
    simpa using (mem_weightedRestrictedSubring.mp g.property).finite_coeff_notMem V
  let p : MvPolynomial (Fin k) A := ∑ ν ∈ hbad.toFinset, MvPolynomial.monomial ν (a ν)
  refine ⟨_, ⟨weightedPolynomialHom _ isWeightFamily_one_weight p, rfl⟩, ?_⟩
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_weightedNhd]
  intro ν
  simp only [weightMul_one_weight, OpenAddSubgroup.mem_toAddSubgroup, ← sub_eq_add_neg,
    AddSubgroupClass.coe_sub, map_sub, coe_weightedMap, MvPowerSeries.coeff_map,
    coe_weightedPolynomialHom, MvPolynomial.coeff_coe, p, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hν
  · exact ha ν
  · rw [map_zero, zero_sub, neg_mem_iff]
    by_contra hc
    exact hν (hbad.mem_toFinset.mpr hc)

section Compare

attribute [local instance] AbstractCompletion.uniformStruct

/-- The completion of the uncompleted restricted-series ring over {lean}`B`, seen through the
coefficientwise map, is an abstract completion of the one over {lean}`A` when {lean}`φ` is dense
inducing. -/
private noncomputable def restrictedCompletionPkg (hφ : IsDenseInducing φ) :
    AbstractCompletion
      (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) where
  space := restrictedMvPowerSeriesCompletion k B
  coe := (↑) ∘ weightedMap hφ.continuous isWeightFamily_one_weight isWeightFamily_one_weight
    fun _ ↦ by simp
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := (Completion.isUniformInducing_coe _).comp
    (AddMonoidHom.isUniformInducing_of_isInducing hφ.isInducing.weightedMap_one_weight)
  dense := Completion.denseRange_coe.comp (hφ.dense.weightedMap_one_weight hφ.continuous)
    (Completion.continuous_coe _)

/-- The comparison of the two completions of the uncompleted restricted-series ring over {lean}`A`
is {name}`weightedMapCompletion`. -/
private theorem coe_compareEquiv_restrictedCompletionPkg (hφ : IsDenseInducing φ) :
    ⇑(Completion.cPkg.compareEquiv (restrictedCompletionPkg (k := k) hφ)) =
      weightedMapCompletion (k := k) hφ.continuous
        isWeightFamily_one_weight isWeightFamily_one_weight
        fun _ ↦ by simp :=
  Completion.ext (Y := restrictedMvPowerSeriesCompletion k B)
    (Completion.cPkg.uniformContinuous_compareEquiv _).continuous
    (continuous_weightedMapCompletion ..) fun f ↦
      (Completion.cPkg.compare_coe _ f).trans (weightedMapCompletion_coe ..).symm

variable (k) in
/-- *A dense inducing ring map $`\varphi : A \to B` induces an isomorphism
$`A\langle X_1, \ldots, X_k\rangle \simeq_{+*} B\langle X_1, \ldots, X_k\rangle`* of completed
restricted power-series algebras, acting coefficientwise
({forward}`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv_apply`).

The main instance is the completion map {forward_lean}`A → Â`: a nonarchimedean ring and its
separated completion have the same completed restricted power-series algebras. -/
-- The coefficientwise map `A⟨X⟩ → B⟨X⟩` is again inducing with dense range, so the completion
-- of `B⟨X⟩` is a completion of `A⟨X⟩`, and two completions of the same uniform space agree.
noncomputable def _root_.IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv
    (hφ : IsDenseInducing φ) :
    restrictedMvPowerSeriesCompletion k A ≃+* restrictedMvPowerSeriesCompletion k B where
  __ := (Completion.cPkg.compareEquiv (restrictedCompletionPkg (k := k) hφ)).toEquiv
  map_mul' x y := by
    simp only [Equiv.toFun_as_coe, UniformEquiv.coe_toEquiv,
      coe_compareEquiv_restrictedCompletionPkg, map_mul]
  map_add' x y := by
    simp only [Equiv.toFun_as_coe, UniformEquiv.coe_toEquiv,
      coe_compareEquiv_restrictedCompletionPkg, map_add]

/-- {name}`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv` is the coefficientwise map
{name}`weightedMapCompletion`. -/
@[simp]
theorem _root_.IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv_apply
    (hφ : IsDenseInducing φ) (x : restrictedMvPowerSeriesCompletion k A) :
    hφ.restrictedMvPowerSeriesCompletionEquiv k x =
      weightedMapCompletion hφ.continuous isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ by simp) x :=
  congrFun (coe_compareEquiv_restrictedCompletionPkg hφ) x

/-- {name}`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv` is continuous. -/
theorem _root_.IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv
    (hφ : IsDenseInducing φ) : Continuous (hφ.restrictedMvPowerSeriesCompletionEquiv k) :=
  (continuous_weightedMapCompletion ..).congr fun x ↦
    (hφ.restrictedMvPowerSeriesCompletionEquiv_apply x).symm

/-- The inverse of {name}`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv` is continuous. -/
theorem _root_.IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv_symm
    (hφ : IsDenseInducing φ) : Continuous (hφ.restrictedMvPowerSeriesCompletionEquiv k).symm :=
  -- the equivalence is built on `compareEquiv`, so its inverse is the inverse comparison
  (Completion.cPkg.uniformContinuous_compareEquiv_symm (restrictedCompletionPkg hφ)).continuous

end Compare

end DenseInducing

/-! ### Zero variables -/

section ZeroVariables

variable {A}

-- The zero-variable comparison lands in the completion of `A` for the uniform structure of its
-- additive group, which Mathlib leaves to the caller to install.
attribute [local instance] IsTopologicalAddGroup.rightUniformSpace isUniformAddGroup_of_addCommGroup

/-- *$`A\langle\rangle` is the separated completion of {lean}`A`*, as topological rings: the ring
isomorphism between the two completions induced by the zero-variable comparison
{name}`weightedRestrictedSubringFinZeroEquiv`, which is a homeomorphism, through
{name}`UniformSpace.Completion.mapRingEquiv`. -/
noncomputable def restrictedMvPowerSeriesCompletionFinZeroEquiv :
    restrictedMvPowerSeriesCompletion 0 A ≃+* UniformSpace.Completion A :=
  UniformSpace.Completion.mapRingEquiv
    (weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set A)))
    (continuous_weightedRestrictedSubringFinZeroEquiv _)
    (continuous_weightedRestrictedSubringFinZeroEquiv_symm _)

/-- On the canonical image of a restricted series, the comparison of completions is the
comparison of the rings underneath. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionFinZeroEquiv_coe
    (f : weightedRestrictedSubring (fun _ : Fin 0 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    restrictedMvPowerSeriesCompletionFinZeroEquiv (f : restrictedMvPowerSeriesCompletion 0 A) =
      ((weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set A)) f : A) :
        UniformSpace.Completion A) := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.map_coe (uniformContinuous_addMonoidHom_of_continuous
    (continuous_weightedRestrictedSubringFinZeroEquiv _)) f

/-- On the canonical image of an element of {lean}`A`, the inverse comparison is the canonical image
of the inverse ring comparison. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionFinZeroEquiv_symm_coe (a : A) :
    (restrictedMvPowerSeriesCompletionFinZeroEquiv (A := A)).symm (a : UniformSpace.Completion A) =
      ((weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set A))).symm a :
        restrictedMvPowerSeriesCompletion 0 A) := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.map_coe (uniformContinuous_addMonoidHom_of_continuous
    (continuous_weightedRestrictedSubringFinZeroEquiv_symm _)) a

/-- The comparison of completions is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv :
    Continuous (restrictedMvPowerSeriesCompletionFinZeroEquiv (A := A)) := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.continuous_mapRingEquiv _ _ _

/-- Its inverse is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv_symm :
    Continuous (restrictedMvPowerSeriesCompletionFinZeroEquiv (A := A)).symm := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.continuous_mapRingEquiv_symm _ _ _

end ZeroVariables

section Subring

open UniformSpace Filter Topology

variable {k A}

/-- A subring of the completion of $`A\langle X\rangle_T` containing the constants and the variables
is dense: it contains the polynomials, whose image is dense. -/
theorem dense_of_forall_weightedX_mem {T : Fin k → Set A} (hT : IsWeightFamily T)
    {R : Subring (Completion (weightedRestrictedSubring T hT))}
    (hC : ∀ a, algebraMap A (Completion (weightedRestrictedSubring T hT)) a ∈ R)
    (hX : ∀ i, ((weightedX T hT i : weightedRestrictedSubring T hT) :
      Completion (weightedRestrictedSubring T hT)) ∈ R) :
    Dense (R : Set (Completion (weightedRestrictedSubring T hT))) := by
  have hpoly (p : MvPolynomial (Fin k) A) : ((weightedPolynomialHom T hT p :
      weightedRestrictedSubring T hT) : Completion (weightedRestrictedSubring T hT)) ∈ R := by
    -- Write the composite inclusion as polynomial evaluation and apply `eval₂_mem`.
    have h := MvPolynomial.eval₂_mem (p := p) (s := R)
      (f := (Completion.coeRingHom.comp (weightedPolynomialHom T hT)).comp MvPolynomial.C)
      (fun ν _ ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, weightedPolynomialHom_C]
        exact algebraMap_completion_weightedRestrictedSubring_apply _ _ hT (p.coeff ν) ▸
          hC (p.coeff ν))
      (v := Completion.coeRingHom.comp (weightedPolynomialHom T hT) ∘ MvPolynomial.X)
      (fun i ↦ by
        rw [Function.comp_apply, RingHom.comp_apply, weightedPolynomialHom_X]
        exact hX i)
    rwa [← MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eta] at h
  exact Completion.denseRange_coe.dense_of_mapsTo (Completion.continuous_coe _)
    (dense_weightedPolynomials hT) (by
      intro f hf
      obtain ⟨p, hp⟩ := (weightedPolynomialsEquiv hT).surjective ⟨f, hf⟩
      have hp' := congrArg
        (fun z : weightedPolynomials T hT ↦ (z : weightedRestrictedSubring T hT)) hp
      rw [coe_weightedPolynomialsEquiv] at hp'
      simpa only [hp', SetLike.mem_coe] using hpoly p)

/-- A subring of the completion of $`A\langle X\rangle_T` that is a neighbourhood of zero and
contains the constants and the variables is everything: it is dense by
{name}`TauCeti.Huber.dense_of_forall_weightedX_mem`, and closed, being an open subgroup. -/
theorem mem_of_mem_nhds_of_forall_weightedX_mem {T : Fin k → Set A}
    (hT : IsWeightFamily T)
    {R : Subring (Completion (weightedRestrictedSubring T hT))}
    (hR : (R : Set (Completion (weightedRestrictedSubring T hT))) ∈ 𝓝 0)
    (hC : ∀ a, algebraMap A (Completion (weightedRestrictedSubring T hT)) a ∈ R)
    (hX : ∀ i, ((weightedX T hT i : weightedRestrictedSubring T hT) :
      Completion (weightedRestrictedSubring T hT)) ∈ R)
    (y : Completion (weightedRestrictedSubring T hT)) : y ∈ R :=
  closure_minimal (fun _ hx ↦ hx)
    (R.toAddSubgroup.isClosed_of_isOpen (R.toAddSubgroup.isOpen_of_mem_nhds hR))
    (dense_of_forall_weightedX_mem hT hC hX y)

end Subring

/-! ### The discrete case

Over a discrete nonarchimedean ring $`A`, $`A\langle X\rangle_T` is discrete (hence complete and
Hausdorff for its right additive uniformity) and coincides with the polynomial ring
$`A[X_1, \ldots, X_k]`, so its completion $`\hat{A}\langle X\rangle_T` is likewise canonically
isomorphic to $`A[X_1, \ldots, X_k]`. -/

section Discrete

open UniformSpace

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [DiscreteTopology A]
  {k : ℕ}

/-- Over a discrete ring {lean}`A`, the completed weighted restricted power-series ring
$`\hat{A}\langle X_1, \ldots, X_k\rangle_T` is canonically isomorphic to the polynomial ring
$`A[X_1, \ldots, X_k]`. -/
noncomputable def weightedPolynomialCompletionEquivOfDiscrete
    (T : Fin k → Set A) (hT : IsWeightFamily T) :
    MvPolynomial (Fin k) A ≃+* Completion (weightedRestrictedSubring T hT) :=
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  (weightedPolynomialEquivOfDiscrete T hT).trans
    (Completion.completeRingEquivSelf (weightedRestrictedSubring T hT)).symm

/-- {name}`weightedPolynomialCompletionEquivOfDiscrete` acts by the polynomial inclusion followed by
the canonical map into the completion. -/
@[simp]
theorem weightedPolynomialCompletionEquivOfDiscrete_apply
    {T : Fin k → Set A} {hT : IsWeightFamily T} (p : MvPolynomial (Fin k) A) :
    weightedPolynomialCompletionEquivOfDiscrete T hT p =
      (weightedPolynomialHom T hT p : Completion (weightedRestrictedSubring T hT)) := by
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  simp [weightedPolynomialCompletionEquivOfDiscrete]

/-- {name}`weightedPolynomialCompletionEquivOfDiscrete` carries a constant polynomial
{lean}`(MvPolynomial.C a : MvPolynomial (Fin k) A)` to
$`\operatorname{algebraMap}(A, \hat{A}\langle X\rangle_T, a)`. -/
theorem weightedPolynomialCompletionEquivOfDiscrete_C
    {T : Fin k → Set A} {hT : IsWeightFamily T} (a : A) :
    weightedPolynomialCompletionEquivOfDiscrete T hT (MvPolynomial.C a) =
      algebraMap A (Completion (weightedRestrictedSubring T hT)) a := by
  rw [weightedPolynomialCompletionEquivOfDiscrete_apply, weightedPolynomialHom_C,
    algebraMap_completion_weightedRestrictedSubring_apply]

/-- {name}`weightedPolynomialCompletionEquivOfDiscrete` carries each variable
{lean}`(MvPolynomial.X i : MvPolynomial (Fin k) A)` to the completed weighted variable
{lean}`weightedX T hT i`. -/
theorem weightedPolynomialCompletionEquivOfDiscrete_X
    {T : Fin k → Set A} {hT : IsWeightFamily T} (i : Fin k) :
    weightedPolynomialCompletionEquivOfDiscrete T hT (MvPolynomial.X i) =
      (weightedX T hT i : Completion (weightedRestrictedSubring T hT)) := by
  rw [weightedPolynomialCompletionEquivOfDiscrete_apply, weightedPolynomialHom_X]

/-- Transport $`\psi`, an $`A`-algebra homomorphism from $`A[X]` to $`B`, along
{lean}`(weightedPolynomialCompletionEquivOfDiscrete T hT).symm`. -/
noncomputable def weightedCompletionQuotientHom {B : Type*} [CommRing B]
    (T : Fin k → Set A) (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) :
    Completion (weightedRestrictedSubring T hT) →+* B :=
  letI : Algebra A B := φ.toAlgebra
  ψ.toRingHom.comp (weightedPolynomialCompletionEquivOfDiscrete T hT).symm.toRingHom

/-- Between discrete rings, a surjective $`A`-algebra map from $`A[X_1, \ldots, X_k]` to $`B` gives
an open quotient map. -/
theorem isOpenQuotientMap_weightedCompletionQuotientHom {B : Type*} [CommRing B]
    [TopologicalSpace B] [DiscreteTopology B] (T : Fin k → Set A) (hT : IsWeightFamily T)
    {φ : A →+* B} (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B)
    (hψ : Function.Surjective ψ) :
    IsOpenQuotientMap (weightedCompletionQuotientHom T hT ψ) := by
  let _ : Algebra A B := φ.toAlgebra
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  exact ⟨hψ.comp (weightedPolynomialCompletionEquivOfDiscrete T hT).symm.surjective,
    continuous_of_discreteTopology, fun _ _ ↦ isOpen_discrete _⟩

/-- {name}`weightedCompletionQuotientHom` restricts to {lean}`φ` on scalars. -/
theorem weightedCompletionQuotientHom_algebraMap {B : Type*} [CommRing B]
    (T : Fin k → Set A) (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) (a : A) :
    weightedCompletionQuotientHom T hT ψ
      (algebraMap A (Completion (weightedRestrictedSubring T hT)) a) = φ a := by
  let _ : Algebra A B := φ.toAlgebra
  simp only [weightedCompletionQuotientHom,
    ← weightedPolynomialCompletionEquivOfDiscrete_C (T := T) (hT := hT),
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    RingHom.algebraMap_toAlgebra]

/-- {name}`weightedCompletionQuotientHom` sends the {lean}`i`-th restricted variable
{lean}`weightedX T hT i` to {lean}`ψ (MvPolynomial.X i)`. -/
theorem weightedCompletionQuotientHom_weightedX {B : Type*} [CommRing B]
    (T : Fin k → Set A) (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) (i : Fin k) :
    weightedCompletionQuotientHom T hT ψ
      (weightedX T hT i : Completion (weightedRestrictedSubring T hT)) =
      ψ (MvPolynomial.X i) := by
  let _ : Algebra A B := φ.toAlgebra
  simp only [weightedCompletionQuotientHom,
    ← weightedPolynomialCompletionEquivOfDiscrete_X (T := T) (hT := hT),
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]

end Discrete

end TauCeti.Huber
