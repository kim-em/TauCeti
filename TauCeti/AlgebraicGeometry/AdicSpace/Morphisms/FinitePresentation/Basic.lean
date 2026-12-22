/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.PlusWeaklyFiniteType

import TauCeti.RingTheory.Huber.NoetherianType.TopologicallyFiniteType
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of adic spaces locally of finite presentation

A morphism $`f : X \longrightarrow Y` of adic spaces is _locally of finite presentation_ (Huber
1996, Definition 1.2.1(v)) if locally on affinoid charts $`X|_U \cong \operatorname{Spa}(B, B^+)`
($`B` complete and Hausdorff) and $`Y|_V \cong \operatorname{Spa}(A, A^+)`, $`f` is induced by
$`\varphi : (A, A^+) \to (B, B^+)` such that:

* $`\varphi` is topologically of finite type
  ({name}`TauCeti.Huber.Pair.Hom.IsTopologicallyFiniteType`);
* $`A` belongs to Huber's standing class ({name}`TauCeti.Huber.IsHuberStandard`);
* if $`A` is discrete, then the ring homomorphism underlying $`\varphi` is of finite presentation
  ({name}`RingHom.FinitePresentation`).

Requiring {name}`TauCeti.Huber.IsHuberStandard` for $`A` on the witness chart reflects Huber's
standing hypothesis {lean}`(1.1.1)` even on arbitrary adic spaces. The source of a morphism locally
of finite presentation is always locally of Huber's standing class (hence locally noetherian), and
an open immersion (in particular $`\mathbb{1}_X`) is locally of finite presentation iff its source
is locally of Huber's standing class.

## Main definitions

* {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation`: morphisms of adic spaces locally of
  finite presentation.

## Main results

* {forward (full := TauCeti.AdicSpace.LocallyOfFinitePresentation.locallyOfFiniteType)}`LocallyOfFinitePresentation.locallyOfFiniteType`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.locallyOfPlusWeaklyFiniteType`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.locallyOfWeaklyFiniteType`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.isAdic`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.respectsIso`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.isLocallyNoetherian_source`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.of_isOpenImmersion`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.id`,
  {forward}`TauCeti.AdicSpace.LocallyOfFinitePresentation.of_isEmpty`.
* {forward (full := TauCeti.AdicSpace.locallyOfFinitePresentation_presentationLimitPreAdicSpaceComap)}`locallyOfFinitePresentation_presentationLimitPreAdicSpaceComap`,
  {forward (full := TauCeti.AdicSpace.IsLocallyHuberStandard.of_locallyOfFinitePresentation)}`IsLocallyHuberStandard.of_locallyOfFinitePresentation`,
  {forward (full := TauCeti.AdicSpace.locallyOfFinitePresentation_iff_of_isOpenImmersion)}`locallyOfFinitePresentation_iff_of_isOpenImmersion`,
  {forward (full := TauCeti.AdicSpace.locallyOfFinitePresentation_id_iff)}`locallyOfFinitePresentation_id_iff`.

## Implementation notes

Target rings need not be complete: $`\operatorname{Spa}(A, A^+)` sees only {forward_lean}`Â`, and
{name}`TauCeti.Huber.IsHuberStandard` passes to completions
({name (scope := "TauCeti.RingTheory.Huber.Completion.Noetherian")}`TauCeti.Huber.IsHuberStandard.completion`).

## References

* R. Huber, _Étale cohomology of rigid analytic varieties and adic spaces_, Aspects of
  Mathematics E30 (1996), (1.1.1) and §1.2, Definition 1.2.1(v).
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Example 6.32, Definitions
  8.42 and 8.48.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti

open Huber

universe u

namespace AdicSpace

open PreAdicSpace ValuationSpectrum

/-- *Morphisms locally of finite presentation* (Huber 1996, Definition 1.2.1(v)): a morphism
$`f : X \longrightarrow Y` of adic spaces is _locally of finite presentation_ when every point $`x`
of {lean}`X` has an open neighbourhood $`U`, mapped by $`f` into an open $`V` of {lean}`Y`, together
with Huber pairs $`(A, A^+)` and $`(B, B^+)`, $`B` complete and Hausdorff with
$`\operatorname{Spa}(B, B^+)` having a sheaf as structure presheaf, a morphism
$`\varphi : (A, A^+) \to (B, B^+)`, and isomorphisms identifying {lean}`X` restricted to $`U` with
$`\operatorname{Spa}(B, B^+)` and {lean}`Y` restricted to $`V` with $`\operatorname{Spa}(A, A^+)`,
under which $`f` becomes the morphism induced by $`\varphi`, such that $`\varphi` is topologically
of finite type, $`A` is in Huber's standing class, and $`\varphi` makes $`B` a finitely presented
$`A`-algebra when $`A` is discrete. -/
def LocallyOfFinitePresentation : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  chartLocally (@fun A _ _ _ _ _ _ _ _ _ _ _ φ ↦ φ.IsTopologicallyFiniteType ∧
    IsHuberStandard A ∧ (DiscreteTopology A → φ.toRingHom.FinitePresentation)) f.hom

variable {X Y : AdicSpace.{u}}

/-- Unfolding lemma for {name}`TauCeti.AdicSpace.LocallyOfFinitePresentation`. -/
theorem locallyOfFinitePresentation_iff_chartLocally (f : X ⟶ Y) :
    LocallyOfFinitePresentation f ↔
      chartLocally (@fun A _ _ _ _ _ _ _ _ _ _ _ φ ↦ φ.IsTopologicallyFiniteType ∧
        IsHuberStandard A ∧ (DiscreteTopology A → φ.toRingHom.FinitePresentation)) f.hom :=
  Iff.rfl

/-- *A morphism locally of finite presentation is locally of finite type* (Huber 1996, §1.2):
on each chart it is induced by a morphism of Huber pairs topologically of finite type. -/
theorem LocallyOfFinitePresentation.locallyOfFiniteType {f : X ⟶ Y}
    (hf : LocallyOfFinitePresentation f) : LocallyOfFiniteType f :=
  (locallyOfFiniteType_iff_chartLocally f).mpr <|
    chartLocally_mono (fun _ hφ ↦ hφ.1) ((locallyOfFinitePresentation_iff_chartLocally f).mp hf)

/-- *A morphism locally of finite presentation is locally of +weakly finite type.* -/
theorem LocallyOfFinitePresentation.locallyOfPlusWeaklyFiniteType {f : X ⟶ Y}
    (hf : LocallyOfFinitePresentation f) : LocallyOfPlusWeaklyFiniteType f :=
  hf.locallyOfFiniteType.locallyOfPlusWeaklyFiniteType

/-- *A morphism locally of finite presentation is locally of weakly finite type.* -/
theorem LocallyOfFinitePresentation.locallyOfWeaklyFiniteType {f : X ⟶ Y}
    (hf : LocallyOfFinitePresentation f) : LocallyOfWeaklyFiniteType f :=
  hf.locallyOfFiniteType.locallyOfWeaklyFiniteType

/-- *A morphism locally of finite presentation is adic* (Huber 1996, §1.2). -/
theorem LocallyOfFinitePresentation.isAdic {f : X ⟶ Y}
    (hf : LocallyOfFinitePresentation f) : IsAdic f :=
  hf.locallyOfFiniteType.isAdic

/-- *Being locally of finite presentation is invariant under isomorphisms* of the source and of
the target: it is the inverse image of a chart-local property along the inclusion of adic spaces
into pre-adic spaces. -/
instance LocallyOfFinitePresentation.respectsIso :
    MorphismProperty.RespectsIso (@LocallyOfFinitePresentation.{u}) :=
  MorphismProperty.RespectsIso.inverseImage
    (chartLocally @fun A _ _ _ _ _ _ _ _ _ _ _ φ ↦ φ.IsTopologicallyFiniteType ∧
      IsHuberStandard A ∧ (DiscreteTopology A → φ.toRingHom.FinitePresentation))
    (ObjectProperty.ι PreAdicSpace.isAdic)

/-- *Affinoid morphisms*: let $`\varphi : (A, A^+) \to (B, B^+)` be a morphism of Huber pairs
topologically of finite type, with {lean}`A` in Huber's standing class, {lean}`B` complete and
Hausdorff, both adic spectra adic spaces, and {lean}`φ` finitely presented on rings when {lean}`A`
is discrete. Then the morphism
$`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)` induced by {lean}`φ` is
locally of finite presentation, witnessed over the whole of both spectra. -/
theorem locallyOfFinitePresentation_presentationLimitPreAdicSpaceComap {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] [IsHuberStandard A] {B : Type u}
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B]
    [T2Space B] [IsHuberRing B] {S : Pair A} {T : Pair B} (P : PairOfDefinition A)
    (P' : PairOfDefinition B) (hP : P.ringOfDefinition ≤ S.plus)
    (hP' : P'.ringOfDefinition ≤ T.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (hA : PreAdicSpace.isAdic (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)) (φ : Pair.Hom S T)
    (hφ : φ.IsTopologicallyFiniteType)
    (hfp : DiscreteTopology A → φ.toRingHom.FinitePresentation) :
    LocallyOfFinitePresentation (X := ⟨_, isAdic_presentationLimitPreAdicSpace P' T.plus
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP' hsheaf⟩) (Y := ⟨_, hA⟩)
      (ObjectProperty.homMk (presentationLimitPreAdicSpaceComap φ.toRingHom
        φ.continuous_toRingHom φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP hP' hsheaf)) := by
  rw [locallyOfFinitePresentation_iff_chartLocally, ObjectProperty.homMk_hom]
  exact chartLocally_presentationLimitPreAdicSpaceComap P P' hP hP' hsheaf φ
    ⟨hφ, inferInstance, hfp⟩

/-- *The source of a morphism locally of finite presentation is locally of Huber's standing class*,
with no hypothesis on the target: each source chart $`\operatorname{Spa}(B, B^+)` is topologically
of finite type over a ring $`A` of Huber's standing class, so $`B` is in Huber's standing class
({name}`TauCeti.Huber.IsHuberStandard.of_isTopologicallyFiniteType`). -/
theorem IsLocallyHuberStandard.of_locallyOfFinitePresentation {f : X ⟶ Y}
    (hf : LocallyOfFinitePresentation f) : X.IsLocallyHuberStandard := by
  refine isLocallyHuberStandard_iff.mpr fun x ↦ ?_
  obtain ⟨U, hxU, -, -, A, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, P', hP', φ,
    ⟨hφ, _, -⟩, -, eU, -, -⟩ :=
    (chartLocally_iff _).mp ((locallyOfFinitePresentation_iff_chartLocally f).mp hf) x
  have := IsHuberStandard.of_isTopologicallyFiniteType hφ.isTopologicallyFiniteType_toRingHom
  refine ⟨U, (mem_propOpens_iff _).mpr <| (isHuberStandardAffinoid_iff _).mpr ?_, hxU⟩
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, T, P', hP', ⟨eU⟩⟩

/-- *Unconditional locally noetherian source*: if $`f : X \longrightarrow Y` is locally of finite
presentation, then {lean}`X` is locally noetherian ({lean}`X.IsLocallyNoetherian`), with no
hypothesis on {lean}`Y`. -/
theorem LocallyOfFinitePresentation.isLocallyNoetherian_source {f : X ⟶ Y}
    (hf : LocallyOfFinitePresentation f) : X.IsLocallyNoetherian :=
  (IsLocallyHuberStandard.of_locallyOfFinitePresentation hf).isLocallyNoetherian

/-- *Open immersions out of adic spaces locally of Huber's standing class are locally of finite
presentation*: over each open affinoid $`f(U) \cong U \cong \operatorname{Spa}(A, A^+)` with $`A` in
Huber's standing class, {lean}`f` is the identity of $`\operatorname{Spa}(A, A^+)`. No condition on
{lean}`Y` is needed. -/
theorem LocallyOfFinitePresentation.of_isOpenImmersion (f : X ⟶ Y)
    [PreAdicSpace.IsOpenImmersion f.hom] (hX : X.IsLocallyHuberStandard) :
    LocallyOfFinitePresentation f := by
  refine (locallyOfFinitePresentation_iff_chartLocally f).mpr <| (chartLocally_iff _).mpr
    fun x ↦ ?_
  obtain ⟨U, hU, hxU⟩ := isLocallyHuberStandard_iff.mp hX x
  obtain ⟨A, _, _, _, _, _, _, _, _, S, P, hP, ⟨eU⟩⟩ :=
    (isHuberStandardAffinoid_iff _).mp ((mem_propOpens_iff _).mp hU)
  have hsheaf := isSheaf_of_restrict_iso P hP eU
  -- `f` identifies `U` with the open `f(U)` of `Y`
  let V : Opens Y.obj := f.hom.isOpenEmbedding.isOpenMap.functor.obj U
  let e := IsOpenImmersion.isoOfRangeEq _ _ (IsOpenImmersion.range_ofRestrict_comp_base f.hom U)
  refine ⟨U, hxU, V, fun y hy ↦ ⟨y, hy, rfl⟩, A, inferInstance, inferInstance, inferInstance,
    inferInstance, S, P, hP, A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, P, hP, Pair.Hom.id S,
    ⟨Pair.Hom.isTopologicallyFiniteType_id S, inferInstance, fun _ ↦ by
      rw [Pair.Hom.toRingHom_id]
      exact RingHom.FinitePresentation.id A⟩,
    hsheaf, eU, e.symm ≪≫ eU, ?_⟩
  simp [e]

/-- *An open immersion is locally of finite presentation exactly when its source is locally of
Huber's standing class.* -/
theorem locallyOfFinitePresentation_iff_of_isOpenImmersion (f : X ⟶ Y)
    [PreAdicSpace.IsOpenImmersion f.hom] :
    LocallyOfFinitePresentation f ↔ X.IsLocallyHuberStandard :=
  ⟨IsLocallyHuberStandard.of_locallyOfFinitePresentation,
    LocallyOfFinitePresentation.of_isOpenImmersion f⟩

/-- *Identities of adic spaces locally of Huber's standing class are locally of finite
presentation.* -/
theorem LocallyOfFinitePresentation.id (hX : X.IsLocallyHuberStandard) :
    LocallyOfFinitePresentation (𝟙 X) :=
  of_isOpenImmersion (𝟙 X) hX

/-- *Characterisation of when an identity morphism is locally of finite presentation*:
{lean}`LocallyOfFinitePresentation (𝟙 X) ↔ X.IsLocallyHuberStandard`. -/
theorem locallyOfFinitePresentation_id_iff :
    LocallyOfFinitePresentation (𝟙 X) ↔ X.IsLocallyHuberStandard :=
  locallyOfFinitePresentation_iff_of_isOpenImmersion (𝟙 X)

/-- *Morphisms out of the empty adic space are locally of finite presentation*: the condition
quantifies over the points of the source. -/
theorem LocallyOfFinitePresentation.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] :
    LocallyOfFinitePresentation f :=
  (locallyOfFinitePresentation_iff_chartLocally f).mpr <| (chartLocally_iff _).mpr isEmptyElim

end AdicSpace

end TauCeti
