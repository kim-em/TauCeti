/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Localization
public import TauCeti.RingTheory.Huber.StableUniform

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.RationalSubset
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# Stable uniformity and the structure presheaf

Buzzard and Verberkmoes call a Tate pair $`(A, A^+)` stably uniform when $`\mathcal{O}_X(U)` is
uniform for every rational subset $`U` of $`X = \operatorname{Spa}(A, A^+)`. This file identifies
that condition, for the presentation-indexed limit
{name}`TauCeti.ValuationSpectrum.presentationLimit`, with {name}`TauCeti.Huber.IsStablyUniform`, the
uniformity of every rational localization $`A\langle T/s\rangle`. It deduces that stable uniformity
passes to rational localizations and that it is invariant under completion.

## Main results

* {forward}`TauCeti.Huber.isStablyUniform_iff_forall_isUniform_presentationLimit`: for a subring
  $`A^+` of power-bounded elements, $`A` is stably uniform exactly when
  $`\operatorname{presentationLimit}(A^+, V)` is uniform for every rational open $`V` of
  $`\operatorname{Spa}(A, A^+)`.
* {forward}`TauCeti.Huber.PairOfDefinition.isStablyUniform_completion_locTopology`: a rational
  localization $`A\langle T/s\rangle` of a stably uniform Tate ring is stably uniform.
* {forward}`TauCeti.Huber.isStablyUniform_completion_iff`: the completion {forward_lean}`Â` of a
  Tate ring $`A` is stably uniform exactly when $`A` is;
  {forward}`TauCeti.Huber.IsStablyUniform.completion` is the forward direction as an instance.

## References

* K. Buzzard, A. Verberkmoes, _Stably uniform affinoids are sheafy_, J. reine angew. Math. 740
  (2018), 25–39, §3 and the proof of Theorem 7.
* D. Hansen, K. S. Kedlaya, _Sheafiness criteria for Huber rings_, Definition 3.13.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 7.48,
  Proposition 8.2 (2) and Remark 8.4.
-/

public section

namespace TauCeti.Huber

open CategoryTheory _root_.TopologicalSpace TauCeti.ValuationSpectrum PairOfDefinition

universe v

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- *Stable uniformity of a pair.* Let {lean}`P` be a pair of definition of {lean}`A` and $`A^+` a
subring of power-bounded elements. Then {lean}`A` is stably uniform exactly when
$`\operatorname{presentationLimit}(A^+, V)` is uniform for every rational open $`V` of
$`\operatorname{Spa}(A, A^+)`; on $`V = R(T/s)` this limit is $`A\langle T/s\rangle` by
{name}`presentationLimitRationalIso`. The left side involves neither {lean}`P` nor $`A^+`, so the
right side holds for one such choice exactly when it holds for all of them. Unlike
{name}`isStablyUniform_iff_forall_isUniform_completionLocObj`, which ranges over presentations
$`(T, s)`, this ranges over the rational opens themselves. -/
theorem isStablyUniform_iff_forall_isUniform_presentationLimit (P : PairOfDefinition A)
    {Aplus : Subring A} (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) : IsStablyUniform A ↔
      ∀ V ∈ spaRationalOpens Aplus, IsUniform (presentationLimit (P := P) Aplus V) := by
  -- on a rational open `R(T/s)`, `presentationLimit` is `A⟨T/s⟩`, so uniformity transfers
  have hrat (T : Finset A) (s : A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :=
    Iso.isUniform_iff <| TopCommRingCat.isCompleteSeparated.ι.mapIso <|
      presentationLimitRationalIso Aplus hAplus
        ⟨T, s, hasDenominatorPower_of_isOpen_span P T s _ hT⟩ hT
  rw [isStablyUniform_iff_forall_isUniform_completionLocObj P]
  refine ⟨fun h V hV ↦ ?_, fun h T s hT ↦
    (hrat T s hT).mp (h _ (spaBasicOpen_mem_spaRationalOpens hT))⟩
  -- present the rational open `V` as `R(T/s)` with `T` spanning an open ideal
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hV
  exact (hrat T s hT).mpr (h T s hT)

/-- *A rational localization of a stably uniform Tate ring is stably uniform* (Buzzard and
Verberkmoes, proof of Theorem 7): if {lean}`T` spans an open ideal of {lean}`A`, then
$`A\langle T/s\rangle` is stably uniform when {lean}`A` is. Here $`A\langle T/s\rangle` is
the completion of $`S` for the uniformity {lean}`locUniformSpace P T s S hden`, a Tate ring by
{name}`isTateRing_completion_locTopology_of_isTateRing`. For {lean}`hden` one may take
{lean}`hasDenominatorPower_of_isOpen_span P T s S hT`. -/
theorem PairOfDefinition.isStablyUniform_completion_locTopology [IsStablyUniform A]
    (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type v) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isTateRing_completion_locTopology_of_isTateRing P T s S hden
    IsStablyUniform (UniformSpace.Completion S) := by
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isTateRing_completion_locTopology_of_isTateRing P T s S hden
  have hAplus ⦃a : A⦄ : a ∈ powerBoundedSubring A → IsPowerBounded a := mem_powerBoundedSubring.mp
  -- it suffices to test each rational open `W` of `Spa(A⟨T/s⟩, A_U⁺)`, where `A_U⁺ ⊆ A⟨T/s⟩°`
  refine (isStablyUniform_iff_forall_isUniform_presentationLimit
    (completionLocalization P T s S hden)
    (isPowerBounded_of_mem_completedPlusSubring P _ hAplus T s S hden)).mpr fun W hW ↦ ?_
  -- `W` is the pullback of a rational `V ⊆ R(T/s)` of `Spa(A, A°)` (Wedhorn, Proposition 8.2 (2))
  obtain ⟨V, hV, hVT, rfl⟩ := exists_mem_spaRationalOpens_locOpensComap_eq P _ T s S hden hT W hW
  -- by Wedhorn's Remark 8.4 the presheaf of `A⟨T/s⟩` on `W` is that of `A` on `V`, which is uniform
  exact (Iso.isUniform_iff <| TopCommRingCat.isCompleteSeparated.ι.mapIso <|
    presentationLimitLocIso P _ T s S hden hAplus hT V hV hVT).mp <|
    (isStablyUniform_iff_forall_isUniform_presentationLimit P hAplus).mp ‹_› V hV

/-- *Stable uniformity is invariant under completion*: the completion {forward_lean}`Â` of a Tate
ring {lean}`A` is stably uniform exactly when {lean}`A` is. The homeomorphism
$`\operatorname{Spa}(\hat{A}, \hat{A}^+) \simeq_t \operatorname{Spa}(A, A^+)` of Wedhorn's
Proposition 7.48 matches the rational opens on the two sides
({name}`spaCompletionHomeomorph_preimage_mem_spaRationalFamily_iff`), and over matching rational
opens the presentation limits are isomorphic ({name}`presentationLimitPresheafCompletionIso`). -/
@[simp]
theorem isStablyUniform_completion_iff {A : Type v} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] :
    IsStablyUniform (UniformSpace.Completion A) ↔ IsStablyUniform A := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨P'⟩ := IsHuberRing.nonempty_pairOfDefinition (A := UniformSpace.Completion A)
  -- compare the rational opens of `Spa(A, A°)` with those of `Spa(Â, Â⁺)`, `Â⁺` the closure of `A°`
  have hAplus ⦃a : A⦄ : a ∈ powerBoundedSubring A → IsPowerBounded a := mem_powerBoundedSubring.mp
  have hAplus' ⦃a⦄ (ha : a ∈ completionPlus (powerBoundedSubring A)) : IsPowerBounded a :=
    mem_powerBoundedSubring.mp (topologicalClosure_map_coeRingHom_le_powerBoundedSubring le_rfl
      (completionPlus_def (powerBoundedSubring A) ▸ ha))
  rw [isStablyUniform_iff_forall_isUniform_presentationLimit P' hAplus',
    isStablyUniform_iff_forall_isUniform_presentationLimit P hAplus]
  -- the open `V` of `Spa(A, A°)` and its preimage have isomorphic presentation limits
  have hiso (V : Opens ↥(spa (powerBoundedSubring A))) :
      IsUniform (presentationLimit (P := P) (powerBoundedSubring A) V) ↔
        IsUniform (presentationLimit (P := P') (completionPlus (powerBoundedSubring A))
          ((Opens.map (spaCompletionTopHom (powerBoundedSubring A))).obj V)) := by
    have h := Iso.isUniform_iff <| TopCommRingCat.isCompleteSeparated.ι.mapIso <|
      (presentationLimitPresheafCompletionIso P P' hAplus).app (Opposite.op V)
    rwa [TopCat.Presheaf.pushforward_obj_obj, presentationLimitPresheaf_obj,
      presentationLimitPresheaf_obj] at h
  have hrat (V : Opens ↥(spa (powerBoundedSubring A))) :
      (Opens.map (spaCompletionTopHom (powerBoundedSubring A))).obj V ∈
        spaRationalOpens (completionPlus (powerBoundedSubring A)) ↔
      V ∈ spaRationalOpens (powerBoundedSubring A) := by
    rw [mem_spaRationalOpens, mem_spaRationalOpens]
    exact spaCompletionHomeomorph_preimage_mem_spaRationalFamily_iff _
  refine ⟨fun h V hV ↦ (hiso V).mpr (h _ ((hrat V).mpr hV)), fun h W hW ↦ ?_⟩
  -- every open `W` of `Spa(Â, Â⁺)` is the preimage of its image `V`
  let V : Opens ↥(spa (powerBoundedSubring A)) :=
    ⟨spaCompletionHomeomorph _ '' W, (spaCompletionHomeomorph _).isOpenMap _ W.isOpen⟩
  have hVW : (Opens.map (spaCompletionTopHom (powerBoundedSubring A))).obj V = W :=
    Opens.ext <| (spaCompletionHomeomorph _).preimage_image _
  rw [← hVW] at hW ⊢
  exact (hiso V).mp (h V ((hrat V).mp hW))

/-- The completion of a stably uniform Tate ring is stably uniform. -/
instance IsStablyUniform.completion {A : Type v} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [IsStablyUniform A] :
    IsStablyUniform (UniformSpace.Completion A) :=
  isStablyUniform_completion_iff.mpr ‹_›

end TauCeti.Huber
