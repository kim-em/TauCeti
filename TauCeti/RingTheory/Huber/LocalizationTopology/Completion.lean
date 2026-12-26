/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.UniversalProperty
public import TauCeti.RingTheory.Huber.Completion.Basic
public import TauCeti.RingTheory.Localization.Completion
public import TauCeti.Topology.Algebra.UniformRing

import Mathlib.Topology.Algebra.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The completion $`A\langle T/s\rangle`

The separated completion of $`A_s` under
{name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology` is Wedhorn's
$`A\langle T/s\rangle`. It is a Huber ring, and the universal property of
{module}`TauCeti.RingTheory.Huber.LocalizationTopology.UniversalProperty` extends across it for
complete Hausdorff targets.

## Main definitions

* {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace)}`locUniformSpace` applied to
  $`P`, $`T`, $`s`, $`S` : the uniformity
  {name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology` determines, packaged so
  that {name}`UniformSpace.Completion` $`S` can be written down.
* {forward (full := TauCeti.Huber.PairOfDefinition.toCompletionLoc)}`toCompletionLoc` applied to
  $`P`, $`T`, $`s`, $`S` : the structure map $`A \to A\langle T/s\rangle`.
* {forward (full := TauCeti.Huber.PairOfDefinition.localizationUniform)}`localizationUniform`
  applied to $`P`, $`T`, $`s`, $`S` : the pair
  {name (full := TauCeti.Huber.PairOfDefinition.localization)}`localization`, transported to the
  topology {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace)}`locUniformSpace`
  induces, so that no statement about $`A\langle T/s\rangle` carries the transport.
* {forward (full := TauCeti.Huber.PairOfDefinition.completionLocalization)}`completionLocalization`
  applied to $`P`, $`T`, $`s`, $`S` : the pair of definition $`A\langle T/s\rangle` carries.

## Main results

* {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace_toTopologicalSpace)}`locUniformSpace_toTopologicalSpace`:
  the topology {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace)}`locUniformSpace`
  induces is {name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology`. This is what
  a proof rewrites against, so no body in this file needs exposing.
* {forward (full := TauCeti.Huber.PairOfDefinition.isOpen_map_algebraMap_locUniformSpace)}`isOpen_map_algebraMap_locUniformSpace`:
  the image of an open ideal is open for the packaged uniformity on the localization.
* {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace_congr)}`locUniformSpace_congr`:
  presentations sharing a ring of definition share the uniformity, so the two completions
  $`A\langle T/s\rangle` are the same object.
* {forward (full := TauCeti.Huber.PairOfDefinition.toCompletionLoc_heq)}`toCompletionLoc_heq`: the
  two structure maps $`A \to A\langle T/s\rangle` into them agree. This is what
  {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace_congr)}`locUniformSpace_congr`
  alone does not give — it identifies only the codomains — and it is what a statement about the maps
  _out of_ $`A\langle T/s\rangle` needs before it can be carried between presentations. The maps out
  of it remain a further question.
* {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace_congr_pairOfDefinition)}`locUniformSpace_congr_pairOfDefinition`
  and
  {forward (full := TauCeti.Huber.PairOfDefinition.toCompletionLoc_heq_pairOfDefinition)}`toCompletionLoc_heq_pairOfDefinition`:
  the same two statements for two pairs of definition of $`A` and one presentation $`(T, s)`.
* {forward (full := TauCeti.Huber.PairOfDefinition.isUniformAddGroup_locUniformSpace)}`isUniformAddGroup_locUniformSpace`
  and
  {forward (full := TauCeti.Huber.PairOfDefinition.isTopologicalRing_locUniformSpace)}`isTopologicalRing_locUniformSpace`:
  the two companions of
  {forward (full := TauCeti.Huber.PairOfDefinition.locUniformSpace)}`locUniformSpace`. Since
  {name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology` is not an instance, a
  statement about $`A\langle T/s\rangle` has to name its structures; these three declarations are
  what it names.
* {forward (full := TauCeti.Huber.PairOfDefinition.localizationUniform_ringOfDefinition)}`localizationUniform_ringOfDefinition`,
  {forward (full := TauCeti.Huber.PairOfDefinition.mem_localizationUniform_idealOfDefinition)}`mem_localizationUniform_idealOfDefinition`
  and
  {forward (full := TauCeti.Huber.PairOfDefinition.localizationUniform_idealImage)}`localizationUniform_idealImage`,
  with
  {forward (full := TauCeti.Huber.PairOfDefinition.completionLocalization_ringOfDefinition)}`completionLocalization_ringOfDefinition`
  and
  {forward (full := TauCeti.Huber.PairOfDefinition.mem_completionLocalization_idealOfDefinition)}`mem_completionLocalization_idealOfDefinition`:
  the completed pair's API, reducing to the concrete $`D`, $`J` and
  {name (full := TauCeti.Huber.PairOfDefinition.locIdealImage)}`locIdealImage`.
* {forward (full := TauCeti.Huber.PairOfDefinition.toCompletionLoc_sub_mem_completionIdealImage)}`toCompletionLoc_sub_mem_completionIdealImage`:
  an approximation of a point of $`A\langle T/s\rangle` from $`A_s` can be corrected by an element
  of {name (full := TauCeti.Huber.PairOfDefinition.locIdealImage)}`locIdealImage` to one from $`A`.
* {forward (full := TauCeti.Huber.PairOfDefinition.map_divBy_mul_toCompletionLoc)}`map_divBy_mul_toCompletionLoc`
  and {forward (full := TauCeti.Huber.PairOfDefinition.map_divBy_eq_iff)}`map_divBy_eq_iff`:
  clearing and characterising the image of a distinguished fraction $`t/s` under a multiplicative or
  monoid homomorphism out of $`A\langle T/s\rangle`.
* {forward (full := TauCeti.Huber.PairOfDefinition.continuous_toCompletionLoc)}`continuous_toCompletionLoc`:
  the structure map $`A \to A\langle T/s\rangle` is continuous.
* {forward (full := TauCeti.Huber.PairOfDefinition.isOpen_map_toCompletionLoc)}`isOpen_map_toCompletionLoc`:
  the structure map carries open ideals to ideals generating open ideals.
* {forward (full := TauCeti.Huber.PairOfDefinition.isHuberRing_completion_locTopology)}`isHuberRing_completion_locTopology`:
  $`A\langle T/s\rangle` is a Huber ring — the completed pair above is a pair of definition for it.
* {forward (full := TauCeti.Huber.PairOfDefinition.isTateRing_completion_locTopology_of_isTopologicallyNilpotent)}`isTateRing_completion_locTopology_of_isTopologicallyNilpotent`:
  a topologically nilpotent denominator becomes a pseudouniformiser, so the completed localization
  is Tate.
* {forward (full := TauCeti.Huber.PairOfDefinition.isTateRing_completion_locTopology_of_isTateRing)}`isTateRing_completion_locTopology_of_isTateRing`:
  over a Tate base the completed localization is Tate for every denominator.
* {forward (full := TauCeti.Huber.PairOfDefinition.subsingleton_completion_locTopology_of_eq_zero)}`subsingleton_completion_locTopology_of_eq_zero`:
  when the denominator is zero, the completed localization is trivial ({name}`Subsingleton`).
* {forward (full := TauCeti.Huber.PairOfDefinition.existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure)}`existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure`:
  the universal property, for complete Hausdorff targets and an arbitrary numerator set.
* {forward (full := TauCeti.Huber.PairOfDefinition.existsUnique_continuous_ringHom_completion_locTopology)}`existsUnique_continuous_ringHom_completion_locTopology`:
  its form for a finite numerator set, with each fraction sent to a power-bounded element.
* {forward (full := TauCeti.Huber.PairOfDefinition.completion_locTopology_ringHom_ext_of_continuous)}`completion_locTopology_ringHom_ext_of_continuous`:
  two continuous ring homomorphisms out of $`A\langle T/s\rangle` agreeing on $`A` are equal, so a
  map out of $`A\langle T/s\rangle` is determined by its restriction to $`A`. Unlike the universal
  property this needs no hypothesis on $`s` or the fractions — those govern which maps exist, not
  when two agree — and its target need only be a semiring carrying a Hausdorff topology.
* {forward (full := TauCeti.Huber.PairOfDefinition.eq_id_of_comp_toCompletionLoc_eq_self)}`eq_id_of_comp_toCompletionLoc_eq_self`
  and
  {forward (full := TauCeti.Huber.PairOfDefinition.eq_comp_of_comp_toCompletionLoc_eq)}`eq_comp_of_comp_toCompletionLoc_eq`:
  two corollaries of the previous item, saying that a continuous map compatible with the structure
  maps is forced to be the identity, respectively the composite. These are *not* the identity and
  composition laws for restriction maps: no restriction map is constructed here, and these are
  conditional uniqueness statements about whatever compatible maps happen to exist. The restriction
  maps and their laws are in
  {module -checked}`TauCeti.RingTheory.Huber.LocalizationTopology.Restriction`.

## Provenance

$`A\langle T/s\rangle` and its universal property are this repository's own, built on the
localisation topology of {module}`TauCeti.RingTheory.Huber.LocalizationTopology.Basic`, which is the
AINTLIB port — see that module's Provenance section for the source file and commit.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_], Proposition and Definition 5.51, §5.6
* {module -checked}`Mathlib.Topology.Algebra.Valued.ValuationTopology`,
  {name (scope := "Mathlib.Topology.Algebra.Valued.ValuationTopology")}`Valued.mk'` — the model for
  the instance setup here. It layers {name}`IsTopologicalAddGroup.rightUniformSpace` and
  {name}`isUniformAddGroup_of_addCommGroup` on a topology built from a {name}`RingSubgroupsBasis`,
  passing that topology positionally because it is not an instance;
  {name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology` is in the same position.
-/

open Pointwise Topology

namespace TauCeti.Huber

open TauCeti.Localization

public section

variable {A : Type*} [CommRing A] [TopologicalSpace A]

namespace PairOfDefinition

/-! ### The completion $`A\langle T/s\rangle` -/

/-- *The canonical uniformity on $`A_s`*, the one its topology determines.

{name}`locTopology` is not an instance, so a consumer of the completion has to name the uniform
structure explicitly. This packages the construction, and it takes *three* declarations to state
anything about $`A\langle T/s\rangle`: {name}`locUniformSpace` makes {name}`UniformSpace.Completion`
$`S` well-formed, {forward}`isUniformAddGroup_locUniformSpace` makes the completion an additive
group, and {forward}`isTopologicalRing_locUniformSpace` is what its ring structure is inferred from.
The first two alone do not suffice.

{forward}`locUniformSpace_toTopologicalSpace` is the characteristic property — the topology it
induces is {name}`locTopology` — so the body is not exposed and a proof rewrites against that lemma
instead.

It is _the_ uniformity, not merely one compatible with the topology:
{name}`IsUniformAddGroup.rightUniformSpace_eq` identifies it with any uniformity making $`A_s` a
uniform additive group, so a consumer arriving with its own such structure rewrites rather than
transports. -/
@[instance_reducible]
noncomputable def locUniformSpace (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    [IsTopologicalRing A] : UniformSpace S :=
  letI tS := locTopology P T s S hden
  letI := isTopologicalRing_locTopology P T s S hden
  @IsTopologicalAddGroup.rightUniformSpace S _ tS _

/-- The topology {name}`locUniformSpace` induces is {name}`locTopology`. This is the characteristic
property of the packaged uniformity: it lets a statement made at one be rewritten to the other. -/
@[simp]
theorem locUniformSpace_toTopologicalSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    (locUniformSpace P T s S hden).toTopologicalSpace = locTopology P T s S hden := (rfl)

/-- The image of an open ideal stays open under localization at the packaged uniformity. -/
theorem isOpen_map_algebraMap_locUniformSpace [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {J : Ideal A} (hJ : IsOpen (J : Set A)) :
    letI := locUniformSpace P T s S hden
    IsOpen (Ideal.map (algebraMap A S) J : Set S) := by
  have h := isOpen_map_algebraMap_locTopology P T s S hden hJ
  rwa [← locUniformSpace_toTopologicalSpace P T s S hden] at h

/-- $`A_s` is a uniform additive group for {name}`locUniformSpace`. The companion of
{name}`locUniformSpace`: the two together are what {name}`UniformSpace.Completion` $`S` needs. -/
theorem isUniformAddGroup_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    @IsUniformAddGroup S (locUniformSpace P T s S hden) _ :=
  letI := isTopologicalRing_locTopology P T s S hden
  @isUniformAddGroup_of_addCommGroup _ _ (locTopology P T s S hden) _

/-- $`A_s` is a topological ring for the topology {name}`locUniformSpace` induces. Stated at that
topology rather than at {name}`locTopology`, so that it applies where the packaged uniformity is in
scope. -/
theorem isTopologicalRing_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    IsTopologicalRing S :=
  isTopologicalRing_locTopology P T s S hden

/-- *A change of presentation with the same ring of definition leaves {name}`locUniformSpace`
alone.*
{name (scope := "TauCeti.RingTheory.Huber.LocalizationTopology.Restriction")}`TauCeti.Huber.PairOfDefinition.restrictionRingHomOfSubset`
is stated under {name}`locUniformSpace`, so this identifies the rings such a map runs between. It
does not by itself identify any map; the structure maps _into_ those rings are identified by
{forward}`toCompletionLoc_heq` below, and the restriction maps out of them are still open. -/
theorem locUniformSpace_congr [IsTopologicalRing A] (P : PairOfDefinition A) (T T' : Set A)
    (s s' : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    [IsLocalization.Away s' S] (hden : HasDenominatorPower P T s S)
    (hden' : HasDenominatorPower P T' s' S) (h : locSubring P T' s' S = locSubring P T s S) :
    locUniformSpace P T' s' S hden' = locUniformSpace P T s S hden := by
  have htop : (locUniformSpace P T' s' S hden').toTopologicalSpace
      = (locUniformSpace P T s S hden).toTopologicalSpace := by
    rw [locUniformSpace_toTopologicalSpace, locUniformSpace_toTopologicalSpace]
    exact locTopology_congr P T T' s s' S hden hden' h
  rw [← @IsUniformAddGroup.rightUniformSpace_eq S (locUniformSpace P T' s' S hden') _
      (isUniformAddGroup_locUniformSpace P T' s' S hden'),
    ← @IsUniformAddGroup.rightUniformSpace_eq S (locUniformSpace P T s S hden) _
      (isUniformAddGroup_locUniformSpace P T s S hden)]
  congr 1
  exact proof_irrel_heq _ _

/-- *{name}`locUniformSpace` does not depend on the pair of definition.* Two pairs of definition for
which $`(T, s)` satisfies the standing hypothesis {name}`HasDenominatorPower` give $`A_s` the same
uniformity. When {lean}`T` spans an open ideal, {name}`hasDenominatorPower_of_isOpen_span` supplies
that hypothesis for both pairs. This is the uniform counterpart of
{name}`locTopology_congr_pairOfDefinition`.

Compare {name}`locUniformSpace_congr`, which instead fixes the pair of definition and changes the
presentation $`(T, s)` to one with the same ring of definition. -/
theorem locUniformSpace_congr_pairOfDefinition [IsTopologicalRing A] (P P' : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    locUniformSpace P T s S hden = locUniformSpace P' T s S hden' :=
  -- both are uniform additive group structures, so they agree once their topologies do; the
  -- topologies sit in the instance argument of `𝓝 0`, hence `+instances`
  (isUniformAddGroup_locUniformSpace P T s S hden).ext
    (isUniformAddGroup_locUniformSpace P' T s S hden') <| by
      simp +instances [locTopology_congr_pairOfDefinition P P' T s S hden hden']

/-- $`A_s` is a Huber ring for the topology {name}`locUniformSpace` induces. The third companion of
{name}`locUniformSpace`, alongside the two above. A consumer working at the uniformity can reach the
{name}`locTopology`-stated form by transporting along {name}`locUniformSpace_toTopologicalSpace`;
this restates it so that it does not have to, which is what makes
$`\operatorname{powerBoundedSubring}(S)` convenient to name there. -/
theorem isHuberRing_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsHuberRing S :=
  isHuberRing_locTopology P T s S hden

/-- The image of a power-bounded element of {lean}`A` is power-bounded in $`A_s`, at the
uniformity's topology. {name}`isPowerBounded_algebraMap_of_isPowerBounded` states this at
{name}`locTopology`; this is the same fact restated so that a consumer holding the uniformity need
not transport along {name}`locUniformSpace_toTopologicalSpace` itself. -/
theorem isPowerBounded_algebraMap_of_isPowerBounded_locUniformSpace [IsTopologicalRing A]
    (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {a : A} (ha : IsPowerBounded a) :
    letI := locUniformSpace P T s S hden
    IsPowerBounded (algebraMap A S a) :=
  isPowerBounded_algebraMap_of_isPowerBounded P T s S hden ha

/-- Each distinguished fraction $`t/s` is power-bounded in $`A_s`, at the uniformity's topology.
The {name}`locUniformSpace` companion of {name}`isPowerBounded_divBy`. -/
theorem isPowerBounded_divBy_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {t : A} (ht : t ∈ T) :
    letI := locUniformSpace P T s S hden
    IsPowerBounded (divBy t s : S) :=
  isPowerBounded_divBy P T s S hden ht

/-- *The structure map $`A \to A\langle T/s\rangle`*, the localisation map followed by the
completion map. This is the canonical ring homomorphism the universal property extends. -/
noncomputable def toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    A →+* UniformSpace.Completion S :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  (UniformSpace.Completion.coeRingHom).comp (algebraMap A S)

/-- The structure map is the localisation map followed by the completion map. The body of
{name}`toCompletionLoc` is not exported, so this is how a consumer computes with it. -/
@[simp]
theorem toCompletionLoc_apply [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    toCompletionLoc P T s S hden a = (algebraMap A S a : UniformSpace.Completion S) := (rfl)

/-- Any multiplicative homomorphism out of $`A\langle T/s\rangle` sends the cleared fraction
$`(t/s) \cdot s` to the image of {lean}`t`. -/
theorem map_divBy_mul_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (t : A) {B F : Type*} [Mul B] :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ [FunLike F (UniformSpace.Completion S) B] [MulHomClass F (UniformSpace.Completion S) B]
      (φ : F),
      φ ((divBy t s : S) : UniformSpace.Completion S) * φ (toCompletionLoc P T s S hden s) =
        φ (toCompletionLoc P T s S hden t) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro _ _ φ
  rw [← map_mul, toCompletionLoc_apply, toCompletionLoc_apply, ← UniformSpace.Completion.coe_mul,
    divBy_mul_algebraMap]

/-- Characterisation of the image of the distinguished fraction $`t/s` under a monoid homomorphism
out of $`A\langle T/s\rangle`: since {lean}`s` maps to a unit, $`\varphi(t/s) = y` iff
$`y \cdot \varphi(s) = \varphi(t)`. -/
theorem map_divBy_eq_iff [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (t : A) {B F : Type*} [Monoid B] :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ [FunLike F (UniformSpace.Completion S) B] [MonoidHomClass F (UniformSpace.Completion S) B]
      (φ : F) (y : B),
      φ ((divBy t s : S) : UniformSpace.Completion S) = y ↔
        y * φ (toCompletionLoc P T s S hden s) = φ (toCompletionLoc P T s S hden t) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro _ _ φ y
  have hu : IsUnit (φ (toCompletionLoc P T s S hden s)) := by
    rw [toCompletionLoc_apply]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := S) s).map
      UniformSpace.Completion.coeRingHom).map φ
  rw [← hu.mul_left_inj, map_divBy_mul_toCompletionLoc P T s S hden t φ, eq_comm]

/-- *The structure map $`A \to A\langle T/s\rangle` carries open ideals to ideals generating open
ideals.* Under the induced map of adic spectra, preimages of rational subsets of
$`\operatorname{Spa}(A, A^+)` are therefore rational subsets again. -/
theorem isOpen_map_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {J : Ideal A} (hJ : IsOpen (J : Set A)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsOpen (J.map (toCompletionLoc P T s S hden) : Set (UniformSpace.Completion S)) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  -- The body of `toCompletionLoc` is not exported, so unfold it through `toCompletionLoc_apply`
  -- into the localisation map followed by the completion map, and push `J` through each in turn.
  have hρ : toCompletionLoc P T s S hden =
      UniformSpace.Completion.coeRingHom.comp (algebraMap A S) :=
    RingHom.ext (toCompletionLoc_apply P T s S hden)
  rw [hρ, ← Ideal.map_map]
  exact isOpen_map_coeRingHom (isOpen_map_algebraMap_locUniformSpace P T s S hden hJ)

/-- *A change of presentation with the same ring of definition leaves the structure map alone.*
{name}`locUniformSpace_congr` identifies the two completions; this identifies the two structure maps
$`A \to A\langle T/s\rangle` into them, which is what a statement about maps out of
$`A\langle T/s\rangle` needs before it can be carried between presentations.

The conclusion is {name}`HEq` rather than {name}`Eq` because the type
{name}`UniformSpace.Completion` $`S` mentions the uniformity on {lean}`S`: the two structure maps do
not share a codomain until {name}`locUniformSpace_congr` is applied. -/
theorem toCompletionLoc_heq [IsTopologicalRing A] (P : PairOfDefinition A) (T T' : Set A)
    (s s' : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    [IsLocalization.Away s' S] (hden : HasDenominatorPower P T s S)
    (hden' : HasDenominatorPower P T' s' S) (h : locSubring P T' s' S = locSubring P T s S) :
    HEq (toCompletionLoc P T' s' S hden') (toCompletionLoc P T s S hden) :=
  (algebraMap A S).completionCoe_comp_heq
    (locUniformSpace_congr P T T' s s' S hden hden' h) _ _ _ _

/-- *A change of pair of definition leaves the structure map alone.*
{name}`locUniformSpace_congr_pairOfDefinition` identifies the two completions; this identifies the
two structure maps $`A \to A\langle T/s\rangle` into them, which is what a statement about
$`A\langle T/s\rangle` as an object under {lean}`A` needs before it can be carried between pairs of
definition.

As for {name}`toCompletionLoc_heq`, the conclusion is {name}`HEq` rather than {name}`Eq` because the
type {name}`UniformSpace.Completion` $`S` mentions the uniformity on {lean}`S`. -/
theorem toCompletionLoc_heq_pairOfDefinition [IsTopologicalRing A] (P P' : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    HEq (toCompletionLoc P T s S hden) (toCompletionLoc P' T s S hden') :=
  (algebraMap A S).completionCoe_comp_heq
    (locUniformSpace_congr_pairOfDefinition P P' T s S hden hden') _ _ _ _


/-- The localisation pair {name}`localization`, transported along
{name}`locUniformSpace_toTopologicalSpace` to the topology the packaged uniformity induces.

{name}`localization` is stated at {name}`locTopology` and the completion is taken at
{name}`locUniformSpace`. The two topologies are equal, but not syntactically, so the transport has
to be named: naming it here keeps the cast out of every statement about $`A\langle T/s\rangle`
below. -/
noncomputable def localizationUniform [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    PairOfDefinition S :=
  (locUniformSpace_toTopologicalSpace P T s S hden).symm ▸ localization P T s S hden

/-- The ring of definition of {name}`localizationUniform` is $`D`, as for {name}`localization`: the
transport is along an equality of topologies and {name}`ringOfDefinition` is a {lean}`Subring S`,
which does not depend on one. This is what makes the completed pair's API reduce to the concrete
data. -/
@[simp]
theorem localizationUniform_ringOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    (localizationUniform P T s S hden).ringOfDefinition = locSubring P T s S :=
  localization_ringOfDefinition P T s S hden

/-- Membership in the ideal of definition of {name}`localizationUniform` is membership in $`J`, as
for {name}`localization`. With {name}`localizationUniform_ringOfDefinition` this reduces the
completed pair's characteristic lemmas to the concrete $`D` and $`J`. -/
@[simp]
theorem mem_localizationUniform_idealOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    {x : letI := locUniformSpace P T s S hden;
      (localizationUniform P T s S hden).ringOfDefinition} :
    letI := locUniformSpace P T s S hden
    x ∈ (localizationUniform P T s S hden).idealOfDefinition ↔
      (⟨x, by rw [← localizationUniform_ringOfDefinition P T s S hden]; exact x.property⟩ :
        locSubring P T s S) ∈ locIdeal P T s S :=
  mem_localization_idealOfDefinition P T s S hden

/-- The images in $`A_s` of the powers of the ideal of definition of {name}`localizationUniform` are
the basic neighbourhoods {name}`locIdealImage` of zero. Unlike the ideal of definition, whose type
depends on the ring of definition, $`\operatorname{idealImage}(n)` is an {lean}`AddSubgroup S`, so
this is an equation rather than a membership statement. With
{name}`coe_mem_completionIdealImage_iff` or {name}`coe_completionIdealImage` it computes the
completed pair's neighbourhoods $`\operatorname{completionIdealImage}(n)` from
$`\operatorname{locIdealImage}(n)`. -/
@[simp]
theorem localizationUniform_idealImage [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (n : ℕ) :
    letI := locUniformSpace P T s S hden
    (localizationUniform P T s S hden).idealImage n = locIdealImage P T s S n := by
  let _ := locUniformSpace P T s S hden
  -- transport along `D = locSubring P T s S`, under which the ideal of definition is `J`
  let e := RingEquiv.subringCongr (localizationUniform_ringOfDefinition P T s S hden)
  have hJ : (localizationUniform P T s S hden).idealOfDefinition = (locIdeal P T s S).comap e :=
    Ideal.ext fun _ ↦ mem_localizationUniform_idealOfDefinition P T s S hden
  ext x
  simp only [mem_idealImage, hJ, ← Ideal.comap_pow_of_ringEquiv, Ideal.mem_comap,
    mem_locIdealImage_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, hy, RingEquiv.coe_subringCongr_apply _ _⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · simpa only [RingHom.coe_coe, e.apply_symm_apply] using hy
    · exact RingEquiv.coe_subringCongr_apply
        (localizationUniform_ringOfDefinition P T s S hden).symm y

/-- *Correcting an approximation from $`A_s` by an element of {lean}`A`.* If $`y \in A_s` lies
within $`\operatorname{completionIdealImage}(m)` of $`x \in A\langle T/s\rangle`, and the image of
$`a \in A` differs from {lean}`y` by an element of the basic neighbourhood
{lean}`locIdealImage P T s S m`, then the image of {lean}`a` in $`A\langle T/s\rangle` also lies
within $`\operatorname{completionIdealImage}(m)` of {lean}`x`. -/
theorem toCompletionLoc_sub_mem_completionIdealImage [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {m : ℕ} :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ {x : UniformSpace.Completion S} {y : S} {a : A},
      (y : UniformSpace.Completion S) - x ∈
        (localizationUniform P T s S hden).completionIdealImage m →
      algebraMap A S a - y ∈ locIdealImage P T s S m →
      toCompletionLoc P T s S hden a - x ∈
        (localizationUniform P T s S hden).completionIdealImage m := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro x y a hy ha
  rw [← localizationUniform_idealImage P T s S hden, ← coe_mem_completionIdealImage_iff] at ha
  -- `a - x = (a - y) + (y - x)`
  simpa [UniformSpace.Completion.coe_sub] using add_mem ha hy

/-- *The pair of definition on $`A\langle T/s\rangle`*, the completion of the pair
{name}`localization` carries on $`A_s`. This is the completed counterpart of {name}`localization`,
and it is what makes $`A\langle T/s\rangle` Huber.

Its ring of definition and ideal of definition are characterised by
{forward}`completionLocalization_ringOfDefinition` and
{forward}`mem_completionLocalization_idealOfDefinition`, which are how a consumer computes with it —
the body is not exposed. -/
noncomputable def completionLocalization [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    PairOfDefinition (UniformSpace.Completion S) :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  (localizationUniform P T s S hden).completion

/-- The ring of definition of {name}`completionLocalization` is the one
{name}`PairOfDefinition.completion` supplies for the localisation pair: the closure of the image of
$`D`. -/
@[simp]
theorem completionLocalization_ringOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (completionLocalization P T s S hden).ringOfDefinition =
      (localizationUniform P T s S hden).completionRingOfDefinition := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  exact PairOfDefinition.completion_ringOfDefinition _

/-- Membership in the ideal of definition of $`A\langle T/s\rangle` is membership in
$`J \cdot \hat{D}`.

Stated as a membership characterisation rather than an equation because the type of
{name}`idealOfDefinition` depends on {name}`ringOfDefinition`, which the opaque body of
{name}`completionLocalization` does not expose — the same shape as
{name}`PairOfDefinition.mem_completion_idealOfDefinition`, which this delegates to. -/
@[simp]
theorem mem_completionLocalization_idealOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ {x : (completionLocalization P T s S hden).ringOfDefinition},
      x ∈ (completionLocalization P T s S hden).idealOfDefinition ↔
        (⟨x, by
            rw [← completionLocalization_ringOfDefinition P T s S hden]; exact x.property⟩ :
          (localizationUniform P T s S hden).completionRingOfDefinition)
            ∈ (localizationUniform P T s S hden).completionIdeal := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro x
  exact PairOfDefinition.mem_completion_idealOfDefinition (localizationUniform P T s S hden)

/-- *The structure map $`A \to A\langle T/s\rangle` is continuous*: it is the continuous
localisation map followed by the completion map. -/
theorem continuous_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (toCompletionLoc P T s S hden) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have h : Continuous fun a : A ↦ ((algebraMap A S a : S) : UniformSpace.Completion S) :=
    (UniformSpace.Completion.continuous_coe (α := S)).comp
      (continuous_algebraMap_locTopology P T s S hden)
  exact h.congr fun a ↦ (toCompletionLoc_apply P T s S hden a).symm

/-- *$`A\langle T/s\rangle` is a Huber ring*: the separated completion of $`A_s` under
{name}`locTopology` — Wedhorn's $`A\langle T/s\rangle` — carries a pair of definition.

The statement introduces {name}`locUniformSpace`, {name}`isUniformAddGroup_locUniformSpace` and
{name}`isTopologicalRing_locUniformSpace`, because {name}`locTopology` is not an instance and
{name}`UniformSpace.Completion` $`S` is not well-formed without them. -/
theorem isHuberRing_completion_locTopology [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsHuberRing (UniformSpace.Completion S) :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  ⟨⟨completionLocalization P T s S hden⟩⟩

/-- The action of {lean}`A` on a localization piece $`A_s` is continuous for the packaged uniformity
{name}`locUniformSpace`. -/
theorem continuousSMul_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ContinuousSMul A S := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  exact continuousSMul_of_algebraMap A S (by
    rw [locUniformSpace_toTopologicalSpace]
    exact continuous_algebraMap_locTopology P T s S hden)

/-- The action of {lean}`A` on the completion of a localization piece $`A_s`, for the packaged
uniformity {name}`locUniformSpace`, is continuous. -/
theorem continuousSMul_completion_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := continuousSMul_locUniformSpace P T s S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    ContinuousSMul A (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := continuousSMul_locUniformSpace P T s S hden
  let _ := uniformContinuousConstSMul_of_continuousConstSMul A S
  exact continuousSMul_of_algebraMap A (UniformSpace.Completion S) <|
    (continuous_toCompletionLoc P T s S hden).congr fun a ↦
      (toCompletionLoc_apply P T s S hden a).trans
        (UniformSpace.Completion.algebraMap_def S A a).symm

/-- A topologically nilpotent denominator becomes a pseudouniformiser in the completed
localization: it is inverted by localization and remains topologically nilpotent under the
continuous structure map. -/
theorem isPseudoUniformizer_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (hs : IsTopologicallyNilpotent s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsPseudoUniformizer (toCompletionLoc P T s S hden s) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [isPseudoUniformizer_iff]
  refine ⟨?_, hs.map (continuous_toCompletionLoc P T s S hden)⟩
  rw [toCompletionLoc_apply]
  exact (IsLocalization.Away.algebraMap_isUnit s).map UniformSpace.Completion.coeRingHom

/-- The completed localization at a topologically nilpotent denominator is a Tate ring. -/
theorem isTateRing_completion_locTopology_of_isTopologicallyNilpotent [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hs : IsTopologicallyNilpotent s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsTateRing (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := isHuberRing_completion_locTopology P T s S hden
  exact ⟨⟨toCompletionLoc P T s S hden s,
    isPseudoUniformizer_toCompletionLoc P T s S hden hs⟩⟩

/-- *A rational localization of a Tate ring is Tate.* $`A\langle T/s\rangle` is a Tate ring whenever
{lean}`A` is, for every denominator {lean}`s`.

{name}`isTateRing_completion_locTopology_of_isTopologicallyNilpotent` is the companion for a
topologically nilpotent denominator; it asks no Tate hypothesis of the base. -/
theorem isTateRing_completion_locTopology_of_isTateRing [IsTopologicalRing A] [IsTateRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsTateRing (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  -- the structure map is continuous, so `IsTateRing.of_continuous` carries the pseudouniformiser
  exact IsTateRing.of_continuous (A := A) (continuous_toCompletionLoc P T s S hden)

/-- If the denominator {lean}`s` is zero, the completed rational localisation $`A\langle T/s\rangle`
is trivial ({name}`Subsingleton`). -/
theorem subsingleton_completion_locTopology_of_eq_zero [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (hs : s = 0) :
    letI := locUniformSpace P T s S hden
    Subsingleton (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ : Subsingleton S :=
    IsLocalization.subsingleton (M := Submonoid.powers s) ⟨1, by simp [hs]⟩
  exact subsingleton_of_zero_eq_one <| by
    simpa only [UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_one] using
      congrArg (fun x : S ↦ (x : UniformSpace.Completion S)) (Subsingleton.elim 0 1)

/-- *Maps out of $`A\langle T/s\rangle` are determined on {lean}`A`.* Two continuous ring
homomorphisms into a semiring carrying a Hausdorff topology that agree after composing with the
structure map from {lean}`A` are equal.

This is {name}`TauCeti.completion_localization_ringHom_ext_of_continuous` at
{lean}`Submonoid.powers s`. The bridge it crosses is the unexported body of {name}`toCompletionLoc`,
namely the composite ({name}`RingHom.comp`) of {name}`UniformSpace.Completion.coeRingHom` with
{lean}`algebraMap A S`: reassociating that composition turns $`g` composed ({name}`RingHom.comp`)
with {name}`toCompletionLoc` … into $`g` composed ({name}`RingHom.comp`) with
{name}`UniformSpace.Completion.coeRingHom`, composed in turn with {lean}`algebraMap A S`, which is
the hypothesis that lemma takes. Nothing is unfolded at the level of coercions — the argument stays
with bundled {name}`RingHom`s throughout. Crossing the unexported body once here keeps it out of
every consumer. -/
theorem completion_locTopology_ringHom_ext_of_continuous [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    {B : Type*} [Semiring B] [TopologicalSpace B] [T2Space B] :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g h : UniformSpace.Completion S →+* B), Continuous g → Continuous h →
      g.comp (toCompletionLoc P T s S hden) = h.comp (toCompletionLoc P T s S hden) → g = h := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro g h hg hh hcomp
  refine TauCeti.completion_localization_ringHom_ext_of_continuous (Submonoid.powers s) hg hh
    (RingHom.ext fun a ↦ ?_)
  exact congrArg (fun k : A →+* B ↦ k a) hcomp

/-- *The universal property of $`A\langle T/s\rangle`*, for complete Hausdorff targets and an
arbitrary numerator set {lean}`T`: a ring homomorphism {lean}`φ : A →+* B` continuous at zero, with
{lean}`φ s` a unit and the fractions $`\varphi t / \varphi s`, $`t \in T`, generating a bounded
submonoid, extends to the completion in exactly one continuous way.

The hypotheses are those of
{name}`existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure` together with
{lean}`B` complete and separated, which is what an extension across the completion requires. As
there, the condition on the fractions is sufficient and is not claimed to be necessary. -/
theorem existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
    {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B] [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {φ : A →+* B} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : IsBounded (Submonoid.closure ((fun t ↦ φ t * ↑hs.unit⁻¹) '' T) : Set B)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      Continuous g ∧ g.comp (toCompletionLoc P T s S hden) = φ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  obtain ⟨f, ⟨hfc, hfe⟩, _⟩ :=
    existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure P T s S hden hφ hs
      hpow
  have hext : (UniformSpace.Completion.extensionHom f hfc).comp
      (toCompletionLoc P T s S hden) = φ := by
    ext a
    simpa [UniformSpace.Completion.extensionHom_coe, UniformSpace.Completion.coeRingHom] using
      congrArg (fun h => h a) hfe
  refine ⟨UniformSpace.Completion.extensionHom f hfc,
    ⟨UniformSpace.Completion.continuous_extension, hext⟩, fun g ⟨hgc, hge⟩ ↦ ?_⟩
  -- uniqueness is extensionality: both maps are continuous and agree after `toCompletionLoc`
  exact completion_locTopology_ringHom_ext_of_continuous P T s S hden g _ hgc
    UniformSpace.Completion.continuous_extension (hge.trans hext.symm)

/-- *The universal property of $`A\langle T/s\rangle`*, for complete Hausdorff targets and a finite
numerator set {lean}`T`: a ring homomorphism {lean}`φ : A →+* B` continuous at zero, with
{lean}`φ s` a unit and each fraction $`\varphi t / \varphi s` power-bounded, extends to the
completion in exactly one continuous way.

The hypotheses are those of {name}`existsUnique_continuous_ringHom_locTopology` together with
{lean}`B` complete and separated, which is what an extension across the completion requires. As
there, the condition on the fractions is sufficient and is not claimed to be necessary. -/
theorem existsUnique_continuous_ringHom_completion_locTopology {B : Type*} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
    [IsTopologicalRing A] (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) {φ : A →+* B}
    (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : ∀ t ∈ T, IsPowerBounded (φ t * ↑hs.unit⁻¹)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      Continuous g ∧ g.comp (toCompletionLoc P T s S hden) = φ :=
  existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure P T s S
    hden hφ hs
    (isBounded_submonoidClosure (T.finite_toSet.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hpow t ht)


/-- *The identity law.* A continuous ring endomorphism of $`A\langle T/s\rangle` fixing the
structure map from {lean}`A` is the identity, since the identity fixes it too.

As with the composition law below, this constructs no restriction map: it says that at most one
continuous endomorphism is compatible with the structure map, and names it. -/
theorem eq_id_of_comp_toCompletionLoc_eq_self [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S), Continuous g →
      g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T s S hden →
      g = RingHom.id (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro g hg hcomp
  refine completion_locTopology_ringHom_ext_of_continuous P T s S hden g (RingHom.id _) hg
    continuous_id ?_
  rw [RingHom.id_comp]
  exact hcomp

/-- *The composition law.* If {lean}`g` carries the structure map of $`A\langle T/s\rangle` to a map
$`\varphi'`, and {lean}`h` carries $`\varphi'` on to $`\varphi''`, then any continuous {lean}`k`
carrying the structure map to $`\varphi''` is {lean}`h.comp g`.

Only the _source_ is a completed localisation — that is where extensionality is applied — so the
middle and target objects are arbitrary topological semirings, with $`\varphi'` and $`\varphi''` the
ring homomorphisms out of {lean}`A` they are equipped with. In the intended instance these are the
completed localisations of two further presentations and their structure maps, but nothing here
requires that, and no restriction map is constructed: this is a uniqueness statement about maps
compatible with the structure maps, not the composition law for restriction maps. -/
theorem eq_comp_of_comp_toCompletionLoc_eq [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    {B C : Type*} [Semiring B] [TopologicalSpace B] [Semiring C] [TopologicalSpace C] [T2Space C]
    (phi' : A →+* B) (phi'' : A →+* C) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : UniformSpace.Completion S →+* B), Continuous g →
      g.comp (toCompletionLoc P T s S hden) = phi' →
      ∀ (h : B →+* C), Continuous h → h.comp phi' = phi'' →
      ∀ (k : UniformSpace.Completion S →+* C), Continuous k →
      k.comp (toCompletionLoc P T s S hden) = phi'' →
      k = h.comp g := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro g hg hgc h hh hhc k hk hkc
  refine completion_locTopology_ringHom_ext_of_continuous P T s S hden k (h.comp g) hk
    (hh.comp hg) ?_
  rw [RingHom.comp_assoc, hgc, hhc]
  exact hkc

end PairOfDefinition

end

end TauCeti.Huber
