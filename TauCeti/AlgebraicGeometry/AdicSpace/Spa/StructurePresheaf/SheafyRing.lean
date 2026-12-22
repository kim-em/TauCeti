/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SubsetLimit
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sheafy and stably sheafy Huber rings

Wedhorn calls a Huber ring $`A` _sheafy_ when, for every ring of integral elements $`\hat{A}^+` of
its completion {forward_lean}`Â`, the structure presheaf of
$`\operatorname{Spa}(\hat{A}, \hat{A}^+)` is a sheaf of topological rings, and _stably sheafy_ when
every {forward_lean}`Â`-algebra topologically of finite type is sheafy. Here the sheaf condition on
a pair is {name}`TauCeti.Huber.IsSheafyForEveryPresentation`, which asks it of the
presentation-indexed limit presheaf for every compatible pair of definition.

That presheaf is isomorphic, as a presheaf, to Wedhorn's limit over rational subsets
$`V \mapsto \lim_{U \subseteq V} \hat{A}\langle U\rangle`
({name}`TauCeti.ValuationSpectrum.rationalSubsetLimitPresheaf`), whose coordinate rings are built
from a pair of definition $`P`. Since the sheaf condition does not depend on $`P`, sheafiness is the
sheaf condition on that presheaf for every pair of definition of {forward_lean}`Â`.

The stable condition quantifies over complete Hausdorff Huber rings $`B`, the targets for which
Wedhorn states Proposition and Definition 6.29; {name}`TauCeti.Huber.IsTopologicallyFiniteType`
itself does not require completeness.

## Main definitions

* {forward}`TauCeti.Huber.IsSheafyRing`: sheafy Huber rings.
* {forward}`TauCeti.Huber.IsStablySheafyRing`: stably sheafy Huber rings.

## Main results

* {forward}`TauCeti.Huber.isSheafyRing_iff_isSheaf_rationalSubsetLimitPresheaf`: for any pair of
  definition $`P` of {forward_lean}`Â`, $`A` is sheafy exactly when the presheaf
  $`V \mapsto \lim_{U \subseteq V} \hat{A}\langle U\rangle` of limits over rational subsets built
  from $`P` is a sheaf for every ring of integral elements of {forward_lean}`Â`.
* {forward}`TauCeti.Huber.IsSheafyRing.isSheafyForEveryPresentation` and
  {forward}`TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_of_isSheafyRing`: if $`A` is
  sheafy, every ring of integral elements $`A^+` of $`A` satisfies
  {name}`TauCeti.Huber.IsSheafyForEveryPresentation`, so the presentation-limit structure presheaf
  of $`\operatorname{Spa}(A, A^+)` is a sheaf; the intermediate step
  {forward}`TauCeti.Huber.IsSheafyRing.isSheafyForEveryPresentation_completionPlus` gives the same
  for $`\hat{A}^+`, the closure of the image of $`A^+`.
* {forward}`TauCeti.Huber.isSheafyRing_iff_forall_isSheafyForEveryPresentation`: a complete
  Hausdorff Huber ring $`B` is sheafy exactly when every ring of integral elements of $`B` satisfies
  {name}`TauCeti.Huber.IsSheafyForEveryPresentation`.
* {forward}`TauCeti.Huber.isSheafyRing_completion_iff`: {forward_lean}`Â` is sheafy exactly when
  $`A` is.
* {forward}`TauCeti.Huber.isSheafyRing_iff_of_completion_ringEquiv`: sheafiness depends only on the
  completion, up to isomorphism of topological rings.
* {forward}`TauCeti.Huber.isSheafyRing_iff_of_ringEquiv`: sheafiness is invariant under isomorphisms
  of topological rings.
* {forward}`TauCeti.Huber.isStablySheafyRing_iff_forall_isSheafyForEveryPresentation`: $`A` is
  stably sheafy exactly when, for every $`B` in the definition, every ring of integral elements of
  $`B` satisfies {name}`TauCeti.Huber.IsSheafyForEveryPresentation`.
* {forward}`TauCeti.Huber.IsStablySheafyRing.isSheafyRing`: a stably sheafy Huber ring is sheafy.
* {forward}`TauCeti.Huber.isStablySheafyRing_completion_iff`: {forward_lean}`Â` is stably sheafy
  exactly when $`A` is.
* {forward}`TauCeti.Huber.isStablySheafyRing_iff_of_completion_ringEquiv`: stable sheafiness depends
  only on the completion, up to isomorphism of topological rings.
* {forward}`TauCeti.Huber.isStablySheafyRing_iff_of_ringEquiv`: stable sheafiness is invariant under
  isomorphisms of topological rings.
* {forward}`TauCeti.Huber.isStablySheafyRing_congr_topology`: stable sheafiness depends only on the
  topology induced by the uniform additive group structure.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §8.1, Definition 8.26, and
  Proposition and Definition 6.29.
-/

public section

open CategoryTheory UniformSpace TauCeti.ValuationSpectrum _root_.TopologicalSpace

namespace TauCeti.Huber

universe u v w

variable (A : Type u) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A]

/-- *Wedhorn Definition 8.26*: a Huber ring {lean}`A` is _sheafy_ when every ring of integral
elements $`\hat{A}^+` of its completion {forward_lean}`Â` satisfies
{name}`TauCeti.Huber.IsSheafyForEveryPresentation`, the sheaf condition on the presentation-indexed
limit presheaves of $`\operatorname{Spa}(\hat{A}, \hat{A}^+)`. -/
def IsSheafyRing : Prop :=
  ∀ Aplus : Subring (Completion A), IsRingOfIntegralElements Aplus →
    IsSheafyForEveryPresentation Aplus

variable {A}

/-- Unfolding lemma for the sealed definition {name}`TauCeti.Huber.IsSheafyRing`. -/
theorem isSheafyRing_iff : IsSheafyRing A ↔ ∀ Aplus : Subring (Completion A),
    IsRingOfIntegralElements Aplus → IsSheafyForEveryPresentation Aplus :=
  (Iff.rfl)

/-- *Sheafiness through Wedhorn's limit over rational subsets*: for any pair of definition {lean}`P`
of {forward_lean}`Â`, {lean}`A` is sheafy exactly when, for every ring of integral elements
$`\hat{A}^+` of {forward_lean}`Â`, the presheaf
$`V \mapsto \lim_{U \subseteq V} \hat{A}\langle U\rangle` of limits over the rational subsets of
$`\operatorname{Spa}(\hat{A}, \hat{A}^+)`, with coordinate rings built from {lean}`P`, is a sheaf.
{lean}`P` need not be contained in $`\hat{A}^+`. -/
theorem isSheafyRing_iff_isSheaf_rationalSubsetLimitPresheaf
    (P : PairOfDefinition (Completion A)) : IsSheafyRing A ↔
      ∀ (Aplus : Subring (Completion A)) (hAplus : IsRingOfIntegralElements Aplus),
        Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
          (rationalSubsetLimitPresheaf P Aplus fun _ ha ↦
            mem_powerBoundedSubring.mp (hAplus.le_powerBoundedSubring ha)) := by
  simp only [← isSheaf_presentationLimitPresheaf_iff_isSheaf_rationalSubsetLimitPresheaf]
  exact isSheafyRing_iff.trans <| forall₂_congr fun _ hAplus ↦
    (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).trans
      (and_iff_right hAplus)

/-- If {lean}`A` is sheafy and $`A^+` is a ring of integral elements of {lean}`A`, then
$`\hat{A}^+`, the closure of the image of $`A^+` in {forward_lean}`Â`, satisfies
{name}`TauCeti.Huber.IsSheafyForEveryPresentation`. For this $`\hat{A}^+`,
{name}`TauCeti.ValuationSpectrum.spaCompletionHomeomorph` identifies
$`\operatorname{Spa}(\hat{A}, \hat{A}^+)` with $`\operatorname{Spa}(A, A^+)`.
-/
theorem IsSheafyRing.isSheafyForEveryPresentation_completionPlus (h : IsSheafyRing A)
    {Aplus : Subring A} (hAplus : IsRingOfIntegralElements Aplus) :
    IsSheafyForEveryPresentation (completionPlus Aplus) :=
  completionPlus_def Aplus ▸ isSheafyRing_iff.mp h _ hAplus.completion

/-- If {lean}`A` is sheafy, every ring of integral elements $`A^+` of {lean}`A` satisfies
{name}`TauCeti.Huber.IsSheafyForEveryPresentation`: the sheaf condition on
$`\operatorname{Spa}(\hat{A}, \hat{A}^+)` descends to $`\operatorname{Spa}(A, A^+)` by completion
invariance, {name}`TauCeti.Huber.isSheafyForEveryPresentation_completionPlus_iff`. -/
theorem IsSheafyRing.isSheafyForEveryPresentation (h : IsSheafyRing A) {Aplus : Subring A}
    (hAplus : IsRingOfIntegralElements Aplus) : IsSheafyForEveryPresentation Aplus :=
  (isSheafyForEveryPresentation_completionPlus_iff hAplus).mp
    (h.isSheafyForEveryPresentation_completionPlus hAplus)

/-- *The structure presheaf of $`\operatorname{Spa}(A, A^+)` is a sheaf when {lean}`A` is a sheafy
Huber ring* and $`A^+` is a ring of integral elements containing {lean}`P.ringOfDefinition`. Neither
completeness nor a Tate hypothesis on {lean}`A` is required. -/
theorem _root_.TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_of_isSheafyRing
    (P : PairOfDefinition A) {Aplus : Subring A} (hAplus : IsRingOfIntegralElements Aplus)
    (hP : P.ringOfDefinition ≤ Aplus) (hA : IsSheafyRing A) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus) :=
  (hA.isSheafyForEveryPresentation hAplus).isSheaf P hP

/-- *Sheafiness of a complete Hausdorff Huber ring*: a complete Hausdorff Huber ring {lean}`B` is
sheafy exactly when every ring of integral elements $`B^+` of {lean}`B` itself satisfies
{name}`TauCeti.Huber.IsSheafyForEveryPresentation`. For an arbitrary Huber ring,
{name}`TauCeti.Huber.IsSheafyRing.isSheafyForEveryPresentation` gives the forward direction. -/
theorem isSheafyRing_iff_forall_isSheafyForEveryPresentation {B : Type u} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] [CompleteSpace B]
    [T0Space B] : IsSheafyRing B ↔ ∀ Bplus : Subring B, IsRingOfIntegralElements Bplus →
      IsSheafyForEveryPresentation Bplus := by
  refine ⟨fun h _ ↦ h.isSheafyForEveryPresentation, fun h ↦ isSheafyRing_iff.mpr ?_⟩
  -- carry the plus rings of `B̂` to `B` along the topological ring isomorphism `B̂ ≃ B`
  exact (forall_isSheafyForEveryPresentation_iff_of_ringEquiv _
    (Completion.uniformContinuous_completeRingEquivSelf B).continuous
    (Completion.uniformContinuous_completeRingEquivSelf_symm B).continuous).mpr h

/-- *Sheafiness is invariant under completion*: the completion {forward_lean}`Â` of a Huber ring
{lean}`A` is sheafy exactly when {lean}`A` is. -/
@[simp]
theorem isSheafyRing_completion_iff : IsSheafyRing (Completion A) ↔ IsSheafyRing A :=
  isSheafyRing_iff_forall_isSheafyForEveryPresentation.trans isSheafyRing_iff.symm

section RingEquiv

variable {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsHuberRing B]

/-- *Sheafiness depends only on the completion*: if the completions {forward_lean}`Â` and $`\hat{B}`
of Huber rings {lean}`A` and {lean}`B` are isomorphic as topological rings, then {lean}`A` is sheafy
exactly when {lean}`B` is. -/
theorem isSheafyRing_iff_of_completion_ringEquiv (e : Completion A ≃+* Completion B)
    (he : Continuous e) (he' : Continuous e.symm) : IsSheafyRing A ↔ IsSheafyRing B :=
  isSheafyRing_iff.trans <|
    (forall_isSheafyForEveryPresentation_iff_of_ringEquiv e he he').trans isSheafyRing_iff.symm

/-- *Sheafiness is invariant under isomorphism*: if {lean}`e : A ≃+* B` is an isomorphism of
topological rings between Huber rings, then {lean}`A` is sheafy exactly when {lean}`B` is. The
corresponding statement for a plus ring $`A^+` and its image under {lean}`e` is
{name}`TauCeti.Huber.isSheafyForEveryPresentation_iff_of_ringEquiv`. -/
theorem isSheafyRing_iff_of_ringEquiv (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    IsSheafyRing A ↔ IsSheafyRing B :=
  isSheafyRing_iff_of_completion_ringEquiv (Completion.mapRingEquiv e he he')
    (Completion.continuous_mapRingEquiv e he he') (Completion.continuous_mapRingEquiv_symm e he he')

end RingEquiv

/-! ### Stably sheafy Huber rings -/

variable (A) in
/-- *Wedhorn Definition 8.26*: a Huber ring {lean}`A` with completion {forward_lean}`Â` is _stably
sheafy_ when every complete Hausdorff Huber ring $`B` topologically of finite type over
{forward_lean}`Â`, in the sense of Wedhorn's Proposition and Definition 6.29(i)
({name}`TauCeti.Huber.IsTopologicallyFiniteType`), is sheafy ({name}`TauCeti.Huber.IsSheafyRing`).
The rings $`B` range over an arbitrary universe $`v`. -/
def IsStablySheafyRing : Prop :=
  ∀ (B : Type v) [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsHuberRing B] [CompleteSpace B] [T0Space B] (φ : Completion A →+* B),
    IsTopologicallyFiniteType φ → IsSheafyRing B

/-- Unfolding lemma for the sealed definition {name}`TauCeti.Huber.IsStablySheafyRing`. -/
theorem isStablySheafyRing_iff : IsStablySheafyRing.{u, v} A ↔ ∀ (B : Type v) [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] [CompleteSpace B]
    [T0Space B] (φ : Completion A →+* B), IsTopologicallyFiniteType φ → IsSheafyRing B :=
  (Iff.rfl)

/-- *Stable sheafiness on the rings themselves*: {lean}`A` is stably sheafy exactly when, for every
complete Hausdorff Huber ring $`B` topologically of finite type over {forward_lean}`Â`, every ring
of integral elements $`B^+` of $`B` satisfies {name}`TauCeti.Huber.IsSheafyForEveryPresentation`. -/
theorem isStablySheafyRing_iff_forall_isSheafyForEveryPresentation :
    IsStablySheafyRing.{u, v} A ↔ ∀ (B : Type v) [CommRing B] [UniformSpace B]
      [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] [CompleteSpace B] [T0Space B]
      (φ : Completion A →+* B),
      IsTopologicallyFiniteType φ → ∀ Bplus : Subring B, IsRingOfIntegralElements Bplus →
        IsSheafyForEveryPresentation Bplus := by
  rw [isStablySheafyRing_iff]
  congr!
  exact isSheafyRing_iff_forall_isSheafyForEveryPresentation

/-- *A stably sheafy Huber ring is sheafy*, since the identity of {forward_lean}`Â` is topologically
of finite type. This uses the stable condition for rings $`B` in the universe of {lean}`A`. -/
theorem IsStablySheafyRing.isSheafyRing (h : IsStablySheafyRing.{u, u} A) : IsSheafyRing A :=
  isSheafyRing_completion_iff.mp <| isStablySheafyRing_iff.mp h _ (.id _)
    isStrictlyTopologicallyFiniteType_id.isTopologicallyFiniteType

section StableRingEquiv

variable {B : Type w} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsHuberRing B]

/-- *Stable sheafiness depends only on the completion*: if the completions {forward_lean}`Â` and
$`\hat{B}` of Huber rings {lean}`A` and {lean}`B` are isomorphic as topological rings, then
{lean}`A` is stably sheafy exactly when {lean}`B` is. {lean}`A` and {lean}`B` may lie in different
universes; the rings topologically of finite type on the two sides lie in the same universe. -/
theorem isStablySheafyRing_iff_of_completion_ringEquiv (e : Completion A ≃+* Completion B)
    (he : Continuous e) (he' : Continuous e.symm) :
    IsStablySheafyRing.{u, v} A ↔ IsStablySheafyRing.{w, v} B := by
  simp only [isStablySheafyRing_iff]
  exact ⟨fun h C _ _ _ _ _ _ _ φ hφ ↦ h C (φ.comp e) (hφ.comp_ringEquiv e he he'),
    fun h C _ _ _ _ _ _ _ φ hφ ↦ h C (φ.comp e.symm) (hφ.comp_ringEquiv e.symm he' he)⟩

/-- *Stable sheafiness is invariant under completion*: the completion {forward_lean}`Â` of a Huber
ring {lean}`A` is stably sheafy exactly when {lean}`A` is. -/
@[simp]
theorem isStablySheafyRing_completion_iff : IsStablySheafyRing.{u, v} (Completion A) ↔
    IsStablySheafyRing.{u, v} A :=
  isStablySheafyRing_iff_of_completion_ringEquiv (Completion.completeRingEquivSelf _)
    (Completion.uniformContinuous_completeRingEquivSelf _).continuous
    (Completion.uniformContinuous_completeRingEquivSelf_symm _).continuous

/-- *Stable sheafiness is invariant under isomorphism*: if {lean}`e : A ≃+* B` is an isomorphism of
topological rings between Huber rings, then {lean}`A` is stably sheafy exactly when {lean}`B` is. -/
theorem isStablySheafyRing_iff_of_ringEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) : IsStablySheafyRing.{u, v} A ↔ IsStablySheafyRing.{w, v} B :=
  isStablySheafyRing_iff_of_completion_ringEquiv (Completion.mapRingEquiv e he he')
    (Completion.continuous_mapRingEquiv e he he') (Completion.continuous_mapRingEquiv_symm e he he')

end StableRingEquiv

/-- *Stable sheafiness depends only on the topology*: two uniform additive group structures on the
same commutative ring with equal induced topologies are stably sheafy together. -/
theorem isStablySheafyRing_congr_topology {R : Type u} [CommRing R]
    {u₁ u₂ : UniformSpace R} [hg₁ : @IsUniformAddGroup R u₁ _]
    [ht₁ : @IsTopologicalRing R u₁.toTopologicalSpace _]
    [hh₁ : @IsHuberRing R _ u₁.toTopologicalSpace ht₁]
    [hg₂ : @IsUniformAddGroup R u₂ _]
    [ht₂ : @IsTopologicalRing R u₂.toTopologicalSpace _]
    [hh₂ : @IsHuberRing R _ u₂.toTopologicalSpace ht₂]
    (ht : u₁.toTopologicalSpace = u₂.toTopologicalSpace) :
    @IsStablySheafyRing.{u, v} R _ u₁ hg₁ ht₁ hh₁ ↔
      @IsStablySheafyRing.{u, v} R _ u₂ hg₂ ht₂ hh₂ :=
  @isStablySheafyRing_iff_of_ringEquiv.{u, v, u} R _ u₁ hg₁ ht₁ hh₁ R _ u₂ hg₂ ht₂ hh₂
    (RingEquiv.refl R)
    (@continuous_def R R u₁.toTopologicalSpace u₂.toTopologicalSpace _ |>.mpr fun _ hs ↦ ht ▸ hs)
    (@continuous_def R R u₂.toTopologicalSpace u₁.toTopologicalSpace _ |>.mpr fun _ hs ↦
      ht.symm ▸ hs)

end TauCeti.Huber

end
