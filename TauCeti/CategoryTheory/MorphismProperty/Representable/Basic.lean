/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.EquivalenceRelation
import scripts.DocRoles

set_option doc.verso true

/-!
# Relatively representable morphisms: descent, monomorphisms and diagonals

Let $`F : C \to D` be a functor and let $`f : X \longrightarrow Y` in $`D` be relatively
representable with respect to $`F`. Mathlib's
{name (full := CategoryTheory.MorphismProperty.relative_of_snd)}`MorphismProperty.relative_of_snd`
shows that, for $`F` full and faithful, $`f` satisfies
{name}`CategoryTheory.MorphismProperty.relative` for $`P` and $`F` once every base change
{name}`CategoryTheory.Functor.relativelyRepresentable.snd` (of $`hf` at $`g`) along
$`g : F(a) \longrightarrow Y` satisfies $`P`. This file weakens the hypothesis when $`P` descends
along $`Q`: it suffices that each such base change satisfies $`P` after a further base change along
a morphism satisfying $`Q`. It also shows that a relatively representable monomorphism is relatively
a monomorphism, computes the base changes of a relatively representable diagonal
$`X \longrightarrow X \times X`, deduces that the relative diagonals
$`X \longrightarrow X \times_Y X` are then relatively representable, and shows that the kernel pair
$`U \times_Y U` of a relatively representable $`f : F(U) \longrightarrow Y` is an internal
equivalence relation on $`U`, the diagonal when $`f` is a monomorphism. Finally, relative
representability is unchanged when the target is replaced through an equivalence $`e : D \simeq D'`
and $`F` by a functor $`F'` with $`e \circ F \cong F'`.

## Main results

* {forward}`CategoryTheory.MorphismProperty.relative_of_descendsAlong`: if $`P` descends along $`Q`,
  and for every $`g : F(a) \longrightarrow Y` there is $`p : a' \longrightarrow a` satisfying $`Q`
  such that the base change of $`f` along $`g \circ F(p)` satisfies $`P`, then $`f` satisfies
  {name}`CategoryTheory.MorphismProperty.relative` for $`P` and $`F`.
* {forward}`CategoryTheory.MorphismProperty.relative_monomorphisms_of_mono`: if $`F` reflects
  monomorphisms, a relatively representable monomorphism satisfies
  $`\operatorname{relative}(\operatorname{monomorphisms}(C), F)`.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.isPullback_diag_snd`: for
  $`a : F(U) \longrightarrow X` relatively representable, $`b : F(V) \longrightarrow X`, and
  $`G : F(T) \longrightarrow X \times X` with components $`a \circ F(u)` and $`b \circ F(v)`, the
  base change of the diagonal of $`X` along $`G` is the base change of
  $`(\operatorname{fst}, \operatorname{snd}) : U \times_X V \longrightarrow U \times V` along
  $`(u, v) : T \longrightarrow U \times V`.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.pullback_diagonal`: if the diagonal of
  $`X` is relatively representable, so is the relative diagonal $`X \longrightarrow X \times_Y X` of
  every $`g : X \longrightarrow Y`.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.ofPairHom_iff`: for
  $`f : F(U) \longrightarrow Y` relatively representable, the kernel pair $`U \times_Y U` relates
  $`u` to $`v` exactly when $`f \circ F(u) = f \circ F(v)`.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.isEquivalenceRelation`: the kernel pair
  $`U \times_Y U` of a relatively representable $`f : F(U) \longrightarrow Y` is an internal
  equivalence relation.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.fst'_self_eq_snd_of_mono` and
  {forward}`CategoryTheory.Functor.relativelyRepresentable.isIso_snd_self_of_mono`: for a
  monomorphism $`f`, the kernel pair $`U \times_Y U` is the diagonal: its projections agree and are
  isomorphisms.
* {forward}`CategoryTheory.Functor.relativelyRepresentable_equivalence_map_iff` and
  {forward}`CategoryTheory.MorphismProperty.relative_equivalence_map_iff`: transport along an
  equivalence of target categories.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.yoneda_iff_isRepresentable`: when $`C`
  has pullbacks, a morphism of presheaves into $`\operatorname{yoneda}(A)` is relatively
  representable iff its source is representable;
  {forward (full := CategoryTheory.Functor.relativelyRepresentable.isTerminal_from_iff_isRepresentable)}`isTerminal_from_iff_isRepresentable`
  is the case of a terminal target.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.isRepresentable_of_isPullback`: a base
  change of a relatively representable morphism along a morphism from a representable presheaf has
  representable source.
* {forward}`CategoryTheory.Functor.relativelyRepresentable.of_isRepresentable`: when $`C` has
  pullbacks, every morphism between representable presheaves is relatively representable. Hence a
  pullback of representable presheaves over a representable presheaf is representable.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits

namespace MorphismProperty

section

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} [F.Full] [F.Faithful]
  {P Q : MorphismProperty C} {X Y : D} {f : X ⟶ Y}

/-- Let {lean}`F` be full and faithful, {lean}`f` relatively representable with respect to
{lean}`F`, and let {lean}`P` descend along {lean}`Q`. If for every $`g : F(a) \longrightarrow Y`
there is a morphism $`p : a' \longrightarrow a` satisfying {lean}`Q` such that the base change of
{lean}`f` along $`g \circ F(p)` satisfies {lean}`P`, then {lean}`f` satisfies {lean}`P.relative F`.
-/
theorem relative_of_descendsAlong [P.RespectsIso] [P.DescendsAlong Q]
    (hf : F.relativelyRepresentable f)
    (h : ∀ ⦃a : C⦄ (g : F.obj a ⟶ Y), ∃ (a' : C) (p : a' ⟶ a), Q p ∧ P (hf.snd (F.map p ≫ g))) :
    P.relative F f := by
  refine relative_of_snd hf fun a g ↦ ?_
  obtain ⟨a', p, hp, hP⟩ := h g
  let k := hf.lift (hf.fst (F.map p ≫ g)) (hf.snd (F.map p ≫ g) ≫ p)
    (by simpa using hf.w (F.map p ≫ g))
  have sq : IsPullback (F.map k) (F.map (hf.snd (F.map p ≫ g))) (F.map (hf.snd g)) (F.map p) :=
    IsPullback.of_right (by simpa [k] using hf.isPullback (F.map p ≫ g))
      (by simp [k, ← Functor.map_comp]) (hf.isPullback g)
  exact of_isPullback_of_descendsAlong (sq.of_map_of_faithful F).flip hp hP

end

/-- If {lean}`F` reflects monomorphisms, a relatively representable monomorphism {lean}`f` satisfies
{lean}`(monomorphisms C).relative F`. -/
theorem relative_monomorphisms_of_mono {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F : C ⥤ D} [F.ReflectsMonomorphisms] {X Y : D} {f : X ⟶ Y} [Mono f]
    (hf : F.relativelyRepresentable f) : (monomorphisms C).relative F f :=
  ⟨hf, fun _ _ _ _ _ h ↦ have := h.mono_snd_of_mono; F.mono_of_mono_map ‹_›⟩

end MorphismProperty

namespace Functor.relativelyRepresentable

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D}
  {X : D} [HasBinaryProduct X X] (hX : F.relativelyRepresentable (Limits.diag X))
  {U V T : C} {a : F.obj U ⟶ X} {b : F.obj V ⟶ X} {G : F.obj T ⟶ X ⨯ X} {u : T ⟶ U} {v : T ⟶ V}

include hX in
/-- If {lean}`G : F.obj T ⟶ X ⨯ X` has components {lean}`F.map u ≫ a` and {lean}`F.map v ≫ b`, then
the composites of the base change of the diagonal of {lean}`X` along {lean}`G` with
{lean}`F.map u ≫ a` and {lean}`F.map v ≫ b` agree. -/
theorem map_diag_snd_comp_eq (hu : G ≫ prod.fst = F.map u ≫ a)
    (hv : G ≫ prod.snd = F.map v ≫ b) :
    F.map (hX.snd G ≫ u) ≫ a = F.map (hX.snd G ≫ v) ≫ b := by
  have e₁ := hX.w G =≫ prod.fst
  have e₂ := hX.w G =≫ prod.snd
  simp only [Category.assoc, Limits.diag, prod.lift_fst, prod.lift_snd, Category.comp_id, hu,
    hv] at e₁ e₂
  simpa using e₁.symm.trans e₂

include hX in
/-- If the diagonal {lean}`X ⟶ X ⨯ X` is relatively representable, so is the relative diagonal
$`X \longrightarrow X \times_Y X` of every morphism $`g : X \longrightarrow Y`: it is the base
change of the diagonal of {lean}`X` along the monomorphism
$`X \times_Y X \longrightarrow X \times X`. Adapted from David Roe's [Tau Ceti PR
#48078](https://github.com/TauCetiProject/TauCeti/pull/48078). -/
theorem pullback_diagonal {Y : D} (g : X ⟶ Y) [HasPullback g g] :
    F.relativelyRepresentable (pullback.diagonal g) :=
  MorphismProperty.of_isPullback (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X)
    (g := prod.lift (pullback.fst g g) (pullback.snd g g)) ⟨by ext <;> simp⟩) hX

/-- Let {lean}`a : F.obj U ⟶ X` be relatively representable, {lean}`b : F.obj V ⟶ X`, and let
{lean}`G : F.obj T ⟶ X ⨯ X` have components {lean}`F.map u ≫ a` and {lean}`F.map v ≫ b`. Then the
base change of the diagonal of {lean}`X` along {lean}`G` is the base change of
$`(\operatorname{fst}, \operatorname{snd}) : U \times_X V \longrightarrow U \times V` along
{lean}`(u, v) : T ⟶ U ⨯ V`. -/
theorem isPullback_diag_snd [F.Full] [F.Faithful] [HasBinaryProduct U V]
    (ha : F.relativelyRepresentable a) (hu : G ≫ prod.fst = F.map u ≫ a)
    (hv : G ≫ prod.snd = F.map v ≫ b) :
    IsPullback (ha.lift' (hX.snd G ≫ u) (hX.snd G ≫ v) (hX.map_diag_snd_comp_eq hu hv))
      (hX.snd G) (prod.lift (ha.fst' b) (ha.snd b)) (prod.lift u v) := by
  have he (c : PullbackCone (prod.lift (ha.fst' b) (ha.snd b)) (prod.lift u v)) :
      c.fst ≫ ha.fst' b = c.snd ≫ u ∧ c.fst ≫ ha.snd b = c.snd ≫ v :=
    ⟨by simpa using c.condition =≫ prod.fst, by simpa using c.condition =≫ prod.snd⟩
  have ht₁ : hX.fst G = F.map (hX.snd G) ≫ F.map u ≫ a := by
    simpa [hu] using hX.w G =≫ prod.fst
  refine ⟨⟨by ext <;> simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ hX.lift (F.map (c.snd ≫ u) ≫ a) c.snd ?_) (fun c ↦ ?_) (fun c ↦ ?_)
    (fun c m _ hm₂ ↦ ?_)⟩⟩
  · have : F.map (c.snd ≫ u) ≫ a = F.map (c.snd ≫ v) ≫ b := by
      simp only [← (he c).1, ← (he c).2, Functor.map_comp, Category.assoc, (ha.isPullback' b).w]
    apply prod.hom_ext
    · simp [hu]
    · simpa [hv] using this
  · apply ha.hom_ext'
    · simp [(he c).1]
    · simp [(he c).2]
  · exact hX.lift_snd _ _ _
  · apply hX.hom_ext
    · rw [hX.lift_fst, ht₁]
      simp only [← Functor.map_comp_assoc, reassoc_of% hm₂]
    · simp [hm₂]

end Functor.relativelyRepresentable

namespace Functor.relativelyRepresentable

open TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} [F.Full] [F.Faithful]
  {U : C} {Y : D} {f : F.obj U ⟶ Y} (hf : F.relativelyRepresentable f)

include hf in
/-- Two morphisms $`u, v : T \longrightarrow U` are related by the kernel pair $`U \times_Y U` of a
relatively representable {lean}`f : F.obj U ⟶ Y` exactly when {lean}`F.map u ≫ f = F.map v ≫ f`. -/
theorem ofPairHom_iff {T : C} {u v : T ⟶ U} :
    Rel.ofPairHom (hf.fst' f) (hf.snd f) T u v ↔ F.map u ≫ f = F.map v ≫ f := by
  rw [Rel.ofPairHom_iff]
  refine ⟨?_, fun h ↦ ⟨_, hf.lift'_fst u v h, hf.lift'_snd u v h⟩⟩
  rintro ⟨r, rfl, rfl⟩
  simp only [Functor.map_comp, Category.assoc, (hf.isPullback' f).w]

/-- The kernel pair $`U \times_Y U` of a relatively representable {lean}`f : F.obj U ⟶ Y`, with its
two projections to {lean}`U`, is an internal equivalence relation on {lean}`U`. -/
theorem isEquivalenceRelation [HasPullback (hf.snd f) (hf.fst' f)] :
    IsEquivalenceRelation (hf.fst' f) (hf.snd f) := by
  refine isEquivalenceRelation_iff.mpr ⟨⟨fun _ _ _ h₁ h₂ ↦ hf.hom_ext' h₁ h₂⟩, fun T ↦ ?_⟩
  refine ⟨fun u ↦ hf.ofPairHom_iff.mpr rfl, fun h ↦ hf.ofPairHom_iff.mpr ?_,
    fun h h' ↦ hf.ofPairHom_iff.mpr ?_⟩
  · exact (hf.ofPairHom_iff.mp h).symm
  · exact (hf.ofPairHom_iff.mp h).trans (hf.ofPairHom_iff.mp h')

/-- For a relatively representable monomorphism {lean}`f : F.obj U ⟶ Y`, the two projections of the
kernel pair $`U \times_Y U` to {lean}`U` agree. -/
theorem fst'_self_eq_snd_of_mono [Mono f] : hf.fst' f = hf.snd f :=
  F.map_injective ((cancel_mono f).1 (hf.isPullback' f).w)

/-- For a relatively representable monomorphism {lean}`f : F.obj U ⟶ Y`, the second projection of
the kernel pair $`U \times_Y U` to {lean}`U` is an isomorphism. Together with
{name}`fst'_self_eq_snd_of_mono`, the kernel pair is the diagonal relation on {lean}`U`. -/
theorem isIso_snd_self_of_mono [Mono f] : IsIso (hf.snd f) :=
  have := (hf.isPullback' f).flip.isIso_fst_of_mono
  isIso_of_fully_faithful F _

end Functor.relativelyRepresentable

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {D' : Type u₃} [Category.{v₃} D'] {F : C ⥤ D} {F' : C ⥤ D'} {e : D ≌ D'}
  (i : F ⋙ e.functor ≅ F')

include i

/-- Relative representability is invariant under replacing the target category through an
equivalence {lean}`e : D ≌ D'`, the functor {lean}`F` by {lean}`F'` with {lean}`F ⋙ e.functor ≅ F'`.
-/
theorem Functor.relativelyRepresentable_equivalence_map_iff {X Y : D} (f : X ⟶ Y) :
    F'.relativelyRepresentable (e.functor.map f) ↔ F.relativelyRepresentable f := by
  constructor
  · intro h a g
    obtain ⟨b, snd, fst', hb⟩ := h (i.inv.app a ≫ e.functor.map g)
    refine ⟨b, snd, e.functor.preimage (i.hom.app b ≫ fst'), ?_⟩
    rw [← isPullback_equivalence_map_iff i]
    simpa using hb
  · intro h a g'
    obtain ⟨b, snd, fst, hb⟩ := h (e.functor.preimage (i.hom.app a ≫ g'))
    refine ⟨b, snd, i.inv.app b ≫ e.functor.map fst, ?_⟩
    simpa using (isPullback_equivalence_map_iff i).2 hb

/-- The morphism property {name}`CategoryTheory.MorphismProperty.relative` for $`P` is invariant
under replacing the target category through an equivalence {lean}`e : D ≌ D'`, the functor {lean}`F`
by {lean}`F'` with {lean}`F ⋙ e.functor ≅ F'`.
-/
theorem MorphismProperty.relative_equivalence_map_iff (P : MorphismProperty C) {X Y : D}
    (f : X ⟶ Y) : P.relative F' (e.functor.map f) ↔ P.relative F f := by
  refine and_congr (Functor.relativelyRepresentable_equivalence_map_iff i f) ⟨?_, ?_⟩
  · intro h a b g fst snd hb
    exact h (i.inv.app a ≫ e.functor.map g) _ snd ((isPullback_equivalence_map_iff i).2 hb)
  · intro h a b g' fst' snd hb
    refine h (e.functor.preimage (i.hom.app a ≫ g')) (e.functor.preimage (i.hom.app b ≫ fst'))
      snd ?_
    rw [← isPullback_equivalence_map_iff i]
    simpa using hb

end Equivalence

namespace Functor.relativelyRepresentable

open Limits

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]

/-- A morphism of presheaves into a representable presheaf {lean}`yoneda.obj A` is relatively
representable iff its source is representable. -/
lemma yoneda_iff_isRepresentable {G : Cᵒᵖ ⥤ Type v₁} {A : C} (α : G ⟶ yoneda.obj A) :
    yoneda.relativelyRepresentable α ↔ G.IsRepresentable := by
  refine ⟨fun hα ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨B, snd, fst, h⟩ := hα (𝟙 (yoneda.obj A))
    have := h.isIso_fst_of_isIso
    exact .mk' (asIso fst)
  · let e := G.reprW
    have hα : α = e.inv ≫ yoneda.map (yoneda.preimage (e.hom ≫ α)) := by simp
    rw [hα]
    exact (yoneda.relativelyRepresentable).comp_mem _ _
      (Functor.relativelyRepresentable.of_isIso yoneda e.inv)
      (Functor.relativelyRepresentable.map yoneda _)

/-- When {lean}`C` has a terminal object, the morphism from a presheaf {lean}`G` to a terminal
presheaf is relatively representable iff {lean}`G` is representable. -/
lemma isTerminal_from_iff_isRepresentable {t : C} (ht : IsTerminal t) {T : Cᵒᵖ ⥤ Type v₁}
    (hT : IsTerminal T) (G : Cᵒᵖ ⥤ Type v₁) :
    yoneda.relativelyRepresentable (hT.from G) ↔ G.IsRepresentable := by
  let ht' := IsTerminal.isTerminalObj yoneda t ht
  rw [← yoneda_iff_isRepresentable (ht'.from G),
    ← ht'.hom_ext (hT.from G ≫ (hT.uniqueUpToIso ht').hom) (ht'.from G)]
  exact ((yoneda.relativelyRepresentable).cancel_right_of_respectsIso (hT.from G) _).symm

/-- When {lean}`C` has pullbacks, every morphism between representable presheaves is relatively
representable. -/
lemma of_isRepresentable {F G : Cᵒᵖ ⥤ Type v₁} (α : F ⟶ G) [F.IsRepresentable]
    [G.IsRepresentable] : yoneda.relativelyRepresentable α :=
  ((yoneda.relativelyRepresentable).cancel_right_of_respectsIso α G.reprW.inv).1 <|
    (yoneda_iff_isRepresentable _).2 inferInstance

omit [HasPullbacks C] in
/-- A base change of a relatively representable morphism of presheaves along a morphism from a
representable presheaf has representable source. -/
lemma isRepresentable_of_isPullback {P F G H : Cᵒᵖ ⥤ Type v₁} {fst : P ⟶ F} {snd : P ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (h : IsPullback fst snd f g) (hf : yoneda.relativelyRepresentable f)
    [G.IsRepresentable] : P.IsRepresentable := by
  obtain ⟨b, snd', fst', h'⟩ := hf (G.reprW.hom ≫ g)
  have h₂ : IsPullback fst (snd ≫ G.reprW.inv) f (G.reprW.hom ≫ g) :=
    h.of_iso (Iso.refl _) (Iso.refl _) G.reprW.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  exact .mk' (h'.isoIsPullback _ _ h₂)

end Functor.relativelyRepresentable

end CategoryTheory
