/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ChartLocally
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Pair.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of pre-adic spaces locally of finite type

A morphism $`f : X \longrightarrow Y` of pre-adic spaces is _locally of finite type_ (Wedhorn,
Definition 8.48) when every point of $`X` has an open neighbourhood $`U` mapped by $`f` into an open
$`V \subseteq Y` such that $`U \cong \operatorname{Spa}(B, B^+)` and
$`V \cong \operatorname{Spa}(A, A^+)` for Huber pairs, $`B` complete and Hausdorff, under which $`f`
restricted to $`U \to V` is the morphism induced by a morphism of Huber pairs
$`(A, A^+) \to (B, B^+)` topologically of finite type (Wedhorn, Definition 8.42,
{name}`TauCeti.Huber.Pair.Hom.IsTopologicallyFiniteType`). Wedhorn states the definition for
morphisms of adic spaces; it makes sense for every morphism of $`\mathcal{V}^{\mathrm{pre}}`, and is
stated at that generality. The name follows Mathlib's
{name (scope := "Mathlib.AlgebraicGeometry.Morphisms.FiniteType")}`AlgebraicGeometry.LocallyOfFiniteType`
for schemes.

The morphism $`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)` induced by a
morphism of Huber pairs needs the structure presheaf of $`\operatorname{Spa}(B, B^+)` to be a sheaf,
which is part of the data of the definition.

## Main definitions

* {forward}`TauCeti.PreAdicSpace.LocallyOfFiniteType`: Wedhorn Definition 8.48(1).

## Main results

* {forward}`TauCeti.ValuationSpectrum.locallyOfFiniteType_presentationLimitPreAdicSpaceComap`: the
  morphism $`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)` induced by a
  morphism of Huber pairs topologically of finite type is locally of finite type; in particular, so
  is the identity of the adic spectrum of a complete Hausdorff Huber pair with sheafy structure
  presheaf
  ({forward}`TauCeti.ValuationSpectrum.locallyOfFiniteType_id_presentationLimitPreAdicSpace`).
* {forward}`TauCeti.PreAdicSpace.LocallyOfFiniteType.respectsIso`: being locally of finite type is
  invariant under isomorphisms of the source and of the target.
* {forward}`TauCeti.PreAdicSpace.LocallyOfFiniteType.of_iSup_eq_top`: being locally of finite type
  can be checked on an open cover of the source.
* {forward}`TauCeti.PreAdicSpace.LocallyOfFiniteType.ofRestrict_comp_of_forall_exists_le`: the
  restriction of $`f` to an open of the source is locally of finite type once its restrictions to
  smaller opens around every point are.
* {forward}`TauCeti.PreAdicSpace.LocallyOfFiniteType.ofRestrict_comp_of_range_eq`: restrictions of
  $`f` along two open embeddings with the same range are locally of finite type together.
* {forward}`TauCeti.PreAdicSpace.LocallyOfFiniteType.comp_of_isOpenImmersion`: composing with an
  open immersion into a larger target preserves being locally of finite type.
* {forward}`TauCeti.PreAdicSpace.LocallyOfFiniteType.of_iSup_eq_top_restrictPreimage`: being locally
  of finite type can be checked over an open cover of the target.

## Implementation notes

The definition through presentations by adic spectra is modelled on
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Basic")}`TauCeti.PreAdicSpace.IsClosedImmersion`.
Isomorphism invariance holds for every chart-local property
({name}`TauCeti.PreAdicSpace.chartLocally_respectsIso`).

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Definitions 8.42 and 8.48.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace TauCeti

open Huber

universe u

namespace PreAdicSpace

open ValuationSpectrum

variable {X Y Z : PreAdicSpace.{u}}

/-- *Wedhorn Definition 8.48(1)*: a morphism $`f : X \longrightarrow Y` of pre-adic spaces is
*locally of finite type* when every point $`x` of {lean}`X` has an open neighbourhood $`U`, mapped
by {lean}`f` into an open $`V` of {lean}`Y`, together with Huber pairs $`(A, A^+)` and $`(B, B^+)`,
$`B` complete and Hausdorff with $`\operatorname{Spa}(B, B^+)` having a sheaf as structure presheaf,
a morphism $`\varphi : (A, A^+) \to (B, B^+)` topologically of finite type, and isomorphisms
identifying {lean}`X` restricted to $`U` with $`\operatorname{Spa}(B, B^+)` and {lean}`Y` restricted
to $`V` with $`\operatorname{Spa}(A, A^+)`, under which {lean}`f` becomes the morphism induced by
$`\varphi`; that is, {lean}`f` is chart-locally topologically of finite type
({name}`TauCeti.PreAdicSpace.chartLocally`). -/
def LocallyOfFiniteType (f : X ⟶ Y) : Prop :=
  chartLocally (fun φ ↦ φ.IsTopologicallyFiniteType) f

/-- Unfolding lemma for {name}`TauCeti.PreAdicSpace.LocallyOfFiniteType`. -/
theorem locallyOfFiniteType_iff (f : X ⟶ Y) :
    LocallyOfFiniteType f ↔ chartLocally (fun φ ↦ φ.IsTopologicallyFiniteType) f :=
  Iff.rfl

/-- *Being locally of finite type is invariant under isomorphisms* of the source and of the
target. -/
instance LocallyOfFiniteType.respectsIso :
    MorphismProperty.RespectsIso (@LocallyOfFiniteType.{u}) :=
  chartLocally_respectsIso

/-- *Being locally of finite type can be checked on an open cover of the source*: if {lean}`X` is
covered by opens $`U_i` such that every restriction $`U_i \to X \to Y` of {lean}`f` is locally of
finite type, then so is {lean}`f`. An open of a restriction is an open of {lean}`X`, by
{name}`restrictRestrictIso`. -/
theorem LocallyOfFiniteType.of_iSup_eq_top {f : X ⟶ Y} {ι : Type*} (U : ι → Opens X)
    (hU : iSup U = ⊤) (h : ∀ i, LocallyOfFiniteType (X.ofRestrict (U i).isOpenEmbedding ≫ f)) :
    LocallyOfFiniteType f :=
  chartLocally_of_iSup_eq_top U hU h

/-- *Being locally of finite type on an open can be checked on smaller opens*: if every point of an
open {lean}`W` of {lean}`X` has an open neighbourhood $`V \le W` on which {lean}`f` is locally of
finite type, then so is the restriction $`W \to Y` of {lean}`f`. -/
theorem LocallyOfFiniteType.ofRestrict_comp_of_forall_exists_le {f : X ⟶ Y} (W : Opens X)
    (h : ∀ x : W, ∃ V : Opens X, x.val ∈ V ∧ V ≤ W ∧
      LocallyOfFiniteType (X.ofRestrict V.isOpenEmbedding ≫ f)) :
    LocallyOfFiniteType (X.ofRestrict W.isOpenEmbedding ≫ f) := by
  -- the opens `V`, read as opens of the restriction to `W`, cover it
  choose V hxV hVW hV using h
  refine of_iSup_eq_top (fun x ↦ (Opens.map (X.ofRestrict W.isOpenEmbedding).base).obj (V x))
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, Opens.mem_map.mpr (hxV x)⟩) fun x ↦ ?_
  -- the open `V x` of the restriction to `W` is identified with the open `V x` of `X`
  have hO : W.isOpenEmbedding.isOpenMap.functor.obj
      ((Opens.map (X.ofRestrict W.isOpenEmbedding).base).obj (V x)) = V x :=
    (Opens.functor_obj_map_obj W.isOpenEmbedding.isOpenMap (V x)).trans
      (by rw [Opens.isOpenEmbedding_obj_top, inf_eq_right.mpr (hVW x)])
  rw [← Category.assoc, ← restrictRestrictIso_hom_ofRestrict, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType.{u}, hO]
  exact hV x

/-- *Restrictions along open embeddings with the same range*: if two open embeddings {lean}`g` and
{lean}`g'` into {lean}`X` have the same range, then {lean}`f` restricted along {lean}`g` is locally
of finite type as soon as {lean}`f` restricted along {lean}`g'` is. -/
theorem LocallyOfFiniteType.ofRestrict_comp_of_range_eq {f : X ⟶ Y} {V V' : TopCat.{u}}
    {g : V ⟶ X.toTopCat} {g' : V' ⟶ X.toTopCat} (hg : IsOpenEmbedding g)
    (hg' : IsOpenEmbedding g') (e : Set.range g = Set.range g')
    (h : LocallyOfFiniteType (X.ofRestrict hg' ≫ f)) :
    LocallyOfFiniteType (X.ofRestrict hg ≫ f) := by
  rwa [← restrictIsoOfRangeEq_hom_ofRestrict X hg hg' e, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType.{u}]

/-- *Composing with an open immersion into a larger target preserves being locally of finite type*:
an open $`V` of {lean}`Y` over which {lean}`f` is induced by a morphism of Huber pairs is
identified, by the open immersion $`g : Y \longrightarrow Z`, with the open $`g(V)` of {lean}`Z`. -/
theorem LocallyOfFiniteType.comp_of_isOpenImmersion {f : X ⟶ Y} (hf : LocallyOfFiniteType f)
    (g : Y ⟶ Z) [IsOpenImmersion g] : LocallyOfFiniteType (f ≫ g) := by
  refine (chartLocally_iff _).mpr fun x ↦ ?_
  obtain ⟨U, hx, V, hUV, A, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, P', hP', φ, hφ,
    hsheaf, eU, eV, hfac⟩ := (chartLocally_iff _).mp hf x
  -- the open `g(V)` of `Z`, and the identification of the two restrictions
  let V' : Opens Z := g.isOpenEmbedding.isOpenMap.functor.obj V
  have hr : Set.range (Y.ofRestrict V.isOpenEmbedding ≫ g).base =
      Set.range (Z.ofRestrict V'.isOpenEmbedding).base :=
    IsOpenImmersion.range_ofRestrict_comp_base g V
  let e := IsOpenImmersion.isoOfRangeEq _ _ hr
  refine ⟨U, hx, V', fun y hy ↦ ⟨f.base y, hUV hy, rfl⟩, A, inferInstance, inferInstance,
    inferInstance, inferInstance, S, P, hP, B, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, T, P', hP', φ, hφ, hsheaf, eU,
    e.symm ≪≫ eV, ?_⟩
  rw [reassoc_of% hfac]
  simp [e]

/-- *Being locally of finite type can be checked over an open cover of the target*: if {lean}`Y` is
covered by opens $`V_i` such that every restriction $`f^{-1}(V_i) \to V_i` of {lean}`f` is locally
of finite type, then so is {lean}`f`. -/
theorem LocallyOfFiniteType.of_iSup_eq_top_restrictPreimage {f : X ⟶ Y} {ι : Type*}
    (V : ι → Opens Y) (hV : iSup V = ⊤) (h : ∀ i, LocallyOfFiniteType (f.restrictPreimage (V i))) :
    LocallyOfFiniteType f := by
  refine LocallyOfFiniteType.of_iSup_eq_top (fun i ↦ (Opens.map f.base).obj (V i)) ?_ fun i ↦ ?_
  · refine eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hV.symm ▸ trivial : f.base x ∈ iSup V)
    exact ⟨i, hi⟩
  · rw [← Hom.restrictPreimage_ofRestrict]
    exact (h i).comp_of_isOpenImmersion _

end PreAdicSpace

namespace ValuationSpectrum

open PreAdicSpace

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T2Space B] [IsHuberRing B]
  {S : Pair A} {T : Pair B} (P : PairOfDefinition A) (P' : PairOfDefinition B)
  (hP : P.ringOfDefinition ≤ S.plus) (hP' : P'.ringOfDefinition ≤ T.plus)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
    (presentationLimitPresheaf P' T.plus))

/-- *The morphism of adic spectra induced by a morphism of Huber pairs topologically of finite type
is locally of finite type*, witnessed over the whole of $`\operatorname{Spa}(B, B^+)` and
$`\operatorname{Spa}(A, A^+)`, for {lean}`B` complete and Hausdorff with sheafy structure presheaf.
-/
theorem locallyOfFiniteType_presentationLimitPreAdicSpaceComap (φ : Pair.Hom S T)
    (hφ : φ.IsTopologicallyFiniteType) :
    LocallyOfFiniteType (presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
      φ.map_mem_plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem
      T.isRingOfIntegralElements.isPowerBounded_of_mem hP hP' hsheaf) :=
  chartLocally_presentationLimitPreAdicSpaceComap P P' hP hP' hsheaf φ hφ

include hsheaf in
/-- *The identity of the adic spectrum of a complete Hausdorff Huber pair with sheafy structure
presheaf is locally of finite type*: it is induced by the identity of the pair, which is
topologically of finite type. -/
theorem locallyOfFiniteType_id_presentationLimitPreAdicSpace :
    LocallyOfFiniteType (𝟙 (presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hP')) := by
  simpa using locallyOfFiniteType_presentationLimitPreAdicSpaceComap P' P' hP' hP' hsheaf
    (Pair.Hom.id T) (Pair.Hom.isTopologicallyFiniteType_id T)

end ValuationSpectrum

end TauCeti

end
