/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton
public import TauCeti.Topology.CategoryTheory.CoarseSpace.Restrict
public import TauCeti.Topology.CategoryTheory.Latching
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Thin classifying spaces of topological categories and groupoids

For a category $`C` whose total arrow type {name}`Quiver.Total` of $`C` carries a topology, the thin
classifying space {forward}`TauCeti.thinClassifyingSpace` of $`C` is the geometric realization
{name}`CategoryTheory.SimplicialObject.geometricRealization` of {name}`TauCeti.topologicalNerve` of
$`C`: the quotient of
$`\Sigma_{n : \mathbb{N}}\, \operatorname{ComposableArrows}(C, n) \times \Delta^n` by all face and
degeneracy identifications, equipped with its genuine colimit topology in {name}`TopCat` (with no
compactly-generated replacement).

The fat realization uses the underlying semi-simplicial nerve, and imposing the degeneracy
identifications gives the quotient map {forward}`TauCeti.fatToThinClassifyingSpace` of $`C`
({forward}`TauCeti.isQuotientMap_fatToThinClassifyingSpace`) to the thin realization. Adapting the
fat-realization APIs of {module}`TauCeti.Topology.CategoryTheory.Nerve`,
{module}`TauCeti.Topology.CategoryTheory.CoarseSpace`, and
{module}`TauCeti.Topology.CategoryTheory.CoarseSpace.Restrict`, continuous functors and
$`[0, 1]`-families induce {forward}`TauCeti.thinClassifyingSpaceMap` and
{forward}`TauCeti.thinClassifyingSpaceHomotopy`; when the source map {name}`Quiver.Total.left` from
{name}`Quiver.Total` of $`C` to $`C` is continuous, closed full subcategories induce closed
embeddings ({forward}`CategoryTheory.ObjectProperty.isClosedEmbedding_thinClassifyingSpaceMap_ι`)
and saturated open full subgroupoids induce open embeddings
({forward}`CategoryTheory.ObjectProperty.isOpenEmbedding_thinClassifyingSpaceMap_ι`); and for
groupoids with continuous source, {forward}`TauCeti.thinClassifyingSpace.coarseMap` factors
{name}`TauCeti.fatClassifyingSpace.coarseMap` and identifies coarse preimages of saturated open or
closed sets when the inclusion induces an embedding
({forward}`CategoryTheory.ObjectProperty.thinClassifyingSpaceRestrictionHomeomorph`).

Specializing the skeletal pushout and sequential-colimit theorems of
{module}`TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton` proves that
{forward}`TauCeti.thinClassifyingSpace` of $`C` is $`T_4` (hence Hausdorff) in its colimit topology
for:
* any category with a metrizable total arrow space
  ({forward}`TauCeti.thinClassifyingSpace.instT4Space`), and in particular any category with a
  second-countable regular $`T_0` total arrow space
  ({forward}`TauCeti.thinClassifyingSpace.instT4SpaceOfRegularSecondCountable`, covering Hausdorff
  orbifold and Lie groupoids, where second-countability also supplies {name}`LindelofSpace`);
* any category with compact Hausdorff {name}`Quiver.Total` of $`C` and continuous source, target,
  units, and composition, where {forward}`TauCeti.thinClassifyingSpace` of $`C` is $`T_4`, Lindelöf,
  and compactly generated ({forward}`TauCeti.thinClassifyingSpace.t4Space_of_compactSpace`,
  {forward}`TauCeti.thinClassifyingSpace.lindelofSpace_of_compactSpace`,
  {forward}`TauCeti.thinClassifyingSpace.compactlyGeneratedSpace_of_compactSpace`); for compact
  Hausdorff topological groupoids ({name}`TauCeti.IsTopologicalGroupoid` $`C`), {name}`T4Space` is
  provided by
  {forward}`TauCeti.thinClassifyingSpace.instT4SpaceOfCompactSpace`, while {name}`LindelofSpace` and
  {name}`CompactlyGeneratedSpace` follow from the levelwise instances
  {forward}`TauCeti.thinClassifyingSpace.instLindelofSpace` and
  {forward}`TauCeti.thinClassifyingSpace.instUCompactlyGeneratedSpace`.

## References

* G. Segal, _Classifying spaces and spectral sequences_, Publ. Math. IHÉS *34* (1968), 105–112.
* G. Segal, _Categories and cohomology theories_, Topology *13* (1974), 293–312, Appendix A.
* I. Moerdijk, _Classifying spaces and classifying topoi_, LNM *1616*, Springer, 1995.
* I. Moerdijk, _Orbifolds as groupoids: an introduction_, Contemp. Math. *310* (2002), 205–222.
-/

public noncomputable section

open CategoryTheory Opposite Set Simplicial SimplicialObject Topology

universe w v u

namespace TauCeti

open SemiSimplexCategory (toSimplexCategory)
open SimplexCategory (toTop)

section Functoriality

variable (C : Type u) [Category.{v} C] [TopologicalSpace (Quiver.Total C)]

/-- The thin classifying space of a category whose total arrows carry a topology: the thin geometric
realization of its topological nerve, modulo both face and degeneracy operators. -/
@[expose] def thinClassifyingSpace : TopCat.{max u v} := geometricRealization (topologicalNerve C)

/-- The canonical comparison morphism {lean}`fatClassifyingSpace C ⟶ thinClassifyingSpace C`
collapsing degenerate simplices. -/
def fatToThinClassifyingSpace : fatClassifyingSpace C ⟶ thinClassifyingSpace C :=
  fatToGeometricRealization (topologicalNerve C)

theorem fatToThinClassifyingSpace_eq :
    fatToThinClassifyingSpace C = fatToGeometricRealization (topologicalNerve C) := (rfl)

/-- The comparison map {lean}`fatClassifyingSpace C ⟶ thinClassifyingSpace C` is surjective. -/
theorem fatToThinClassifyingSpace_surjective : Function.Surjective (fatToThinClassifyingSpace C) :=
  fatToGeometricRealization_surjective (topologicalNerve C)

/-- The comparison map {lean}`fatClassifyingSpace C ⟶ thinClassifyingSpace C` is a quotient map. -/
theorem isQuotientMap_fatToThinClassifyingSpace : IsQuotientMap (fatToThinClassifyingSpace C) :=
  isQuotientMap_fatToGeometricRealization (topologicalNerve C)

variable {C}

/-- Two morphisms out of {lean}`thinClassifyingSpace C` agree once they agree on every simplex. -/
@[ext] theorem thinClassifyingSpace.hom_ext {Z : TopCat.{max u v}}
    {g h : thinClassifyingSpace C ⟶ Z}
    (H : ∀ (n : ℕ) (F : ComposableArrows C n) (t : toTop.{max u v}.obj ⦋n⦌),
      g (geometricRealization.ι (topologicalNerve C) n (F, t)) =
        h (geometricRealization.ι (topologicalNerve C) n (F, t))) : g = h :=
  geometricRealization.hom_ext (topologicalNerve C) H

@[simp↓] theorem fatToThinClassifyingSpace_ι (m : SemiSimplexCategory)
    (F : ComposableArrows C (toSimplexCategory.obj m).len)
    (t : SemiSimplexCategory.toTop.{max u v}.obj m) :
    fatToThinClassifyingSpace C (fatRealization.ι _ m (F, t)) =
      geometricRealization.ι (topologicalNerve C) (toSimplexCategory.obj m).len (F, t) :=
  fatToGeometricRealization_ι (topologicalNerve C) m F t

variable {D : Type u} [Category.{v} D] [TopologicalSpace (Quiver.Total D)]

/-- The morphism of thin classifying spaces induced by a functor continuous on total arrows. -/
def thinClassifyingSpaceMap (Φ : C ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal) :
    thinClassifyingSpace C ⟶ thinClassifyingSpace D :=
  geometricRealization.map (topologicalNerveMap Φ hΦ)

theorem thinClassifyingSpaceMap_eq (Φ : C ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal) :
    thinClassifyingSpaceMap Φ hΦ = geometricRealization.map (topologicalNerveMap Φ hΦ) := (rfl)

/-- {lean}`thinClassifyingSpaceMap Φ hΦ` applies {lean}`Φ` to the composable arrows of each simplex.
-/
@[simp] theorem thinClassifyingSpaceMap_ι (Φ : C ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal)
    (n : ℕ) (F : ComposableArrows C n) (t : toTop.{max u v}.obj ⦋n⦌) :
    thinClassifyingSpaceMap Φ hΦ (geometricRealization.ι (topologicalNerve C) n (F, t)) =
      geometricRealization.ι (topologicalNerve D) n ((Φ.mapComposableArrows n).obj F, t) :=
  (geometricRealization.map_ι (topologicalNerveMap Φ hΦ) n F t).trans
    (by rw [topologicalNerveMap_app_apply])

/-- Functors agreeing on strings of composable arrows induce the same morphism on
{lean}`thinClassifyingSpace C`. -/
theorem thinClassifyingSpaceMap_eq_of_mapComposableArrows_obj {Φ Ψ : C ⥤ D}
    (hΦ : Continuous Φ.toPrefunctor.mapTotal) (hΨ : Continuous Ψ.toPrefunctor.mapTotal)
    (h : ∀ n F, (Φ.mapComposableArrows n).obj F = (Ψ.mapComposableArrows n).obj F) :
    thinClassifyingSpaceMap Φ hΦ = thinClassifyingSpaceMap Ψ hΨ :=
  thinClassifyingSpace.hom_ext fun n F t ↦ (thinClassifyingSpaceMap_ι Φ hΦ n F t).trans <|
    (congrArg (fun G ↦ geometricRealization.ι (topologicalNerve D) n (G, t)) (h n F)).trans
      (thinClassifyingSpaceMap_ι Ψ hΨ n F t).symm

variable (C) in
@[simp] theorem thinClassifyingSpaceMap_id :
    thinClassifyingSpaceMap (𝟭 C) (Prefunctor.mapTotal_id (Q := C) ▸ continuous_id) =
      𝟙 (thinClassifyingSpace C) :=
  (congrArg geometricRealization.map (topologicalNerveMap_id C)).trans geometricRealization.map_id

theorem thinClassifyingSpaceMap_comp {E : Type u} [Category.{v} E]
    [TopologicalSpace (Quiver.Total E)] (Φ : C ⥤ D) (Ψ : D ⥤ E)
    (hΦ : Continuous Φ.toPrefunctor.mapTotal) (hΨ : Continuous Ψ.toPrefunctor.mapTotal) :
    thinClassifyingSpaceMap (Φ ⋙ Ψ)
        (Prefunctor.mapTotal_comp Φ.toPrefunctor Ψ.toPrefunctor ▸ hΨ.comp hΦ) =
      thinClassifyingSpaceMap Φ hΦ ≫ thinClassifyingSpaceMap Ψ hΨ :=
  (congrArg geometricRealization.map (topologicalNerveMap_comp Φ Ψ hΦ hΨ)).trans
    (geometricRealization.map_comp _ _)

/-- The comparison {lean}`fatClassifyingSpace ⟶ thinClassifyingSpace` is natural in {lean}`C`. -/
@[reassoc (attr := simp)] theorem fatClassifyingSpaceMap_comp_fatToThinClassifyingSpace
    (Φ : C ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal) :
    fatClassifyingSpaceMap Φ hΦ ≫ fatToThinClassifyingSpace D =
      fatToThinClassifyingSpace C ≫ thinClassifyingSpaceMap Φ hΦ := by
  simp only [fatClassifyingSpaceMap_eq, fatToThinClassifyingSpace_eq, thinClassifyingSpaceMap_eq]
  exact fatRealization_map_comp_fatToGeometricRealization (topologicalNerveMap Φ hΦ)

/-- A $`[0, 1]`-family of functors $`\Phi s` depending continuously on $`(s, a)` induces a homotopy
between the maps of thin classifying spaces induced by {lean}`Φ 0` and {lean}`Φ 1`. -/
def thinClassifyingSpaceHomotopy (Φ : unitInterval → C ⥤ D)
    (hΦ : Continuous fun p : unitInterval × Quiver.Total C ↦ (Φ p.1).toPrefunctor.mapTotal p.2) :
    ContinuousMap.Homotopy (thinClassifyingSpaceMap (Φ 0) (hΦ.comp (.prodMk_right 0))).hom
      (thinClassifyingSpaceMap (Φ 1) (hΦ.comp (.prodMk_right 1))).hom :=
  geometricRealization.homotopy (fun s ↦ topologicalNerveMap (Φ s) (hΦ.comp (.prodMk_right s)))
    fun _ ↦ (ComposableArrows.continuous_uncurry_mapComposableArrows_obj hΦ).congr fun _ ↦
      (topologicalNerveMap_app_apply _ _ _ _).symm

@[simp] theorem thinClassifyingSpaceHomotopy_apply_ι (Φ : unitInterval → C ⥤ D)
    (hΦ : Continuous fun p : unitInterval × Quiver.Total C ↦ (Φ p.1).toPrefunctor.mapTotal p.2)
    (s : unitInterval) (n : ℕ) (F : ComposableArrows C n) (t : toTop.{max u v}.obj ⦋n⦌) :
    thinClassifyingSpaceHomotopy Φ hΦ (s, geometricRealization.ι (topologicalNerve C) n (F, t)) =
      geometricRealization.ι (topologicalNerve D) n (((Φ s).mapComposableArrows n).obj F, t) :=
  (geometricRealization.homotopy_apply_ι
    (fun s ↦ topologicalNerveMap (Φ s) (hΦ.comp (.prodMk_right s))) _ s n F t).trans
    (by rw [topologicalNerveMap_app_apply])

end Functoriality

namespace thinClassifyingSpace

section CoarseSpace

variable {C : Type u} [Category.{u} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))

/-- The coarse projection from {lean}`thinClassifyingSpace C` to
{lean}`Quotient (isIsomorphicSetoid C)`. -/
def coarseMap : thinClassifyingSpace C ⟶ TopCat.of (Quotient (isIsomorphicSetoid C)) :=
  geometricRealization.augment (topologicalNerve.coarseAugmentation hs)

theorem coarseMap_eq_augment :
    coarseMap hs = geometricRealization.augment (topologicalNerve.coarseAugmentation hs) := (rfl)

@[simp↓] theorem coarseMap_ι (n : ℕ) (F : ComposableArrows C n) (t : toTop.{u}.obj ⦋n⦌) :
    coarseMap hs (geometricRealization.ι (topologicalNerve C) n (F, t)) =
      Quotient.mk (isIsomorphicSetoid C) (F.obj 0) :=
  (geometricRealization.augment_ι (topologicalNerve.coarseAugmentation hs) n F t).trans
    (topologicalNerve.coarseAugmentation_app_apply hs (op ⦋n⦌) F)

/-- The coarse projection of {lean}`fatClassifyingSpace C` descends along
{name}`fatToThinClassifyingSpace`. -/
@[reassoc (attr := simp)] theorem fatToThinClassifyingSpace_comp_coarseMap :
    fatToThinClassifyingSpace C ≫ coarseMap hs = fatClassifyingSpace.coarseMap hs := by
  rw [fatToThinClassifyingSpace_eq, coarseMap_eq_augment, fatClassifyingSpace.coarseMap_eq_augment]
  exact geometricRealization.fatToGeometricRealization_comp_augment _

/-- The coarse projection from {lean}`thinClassifyingSpace C` is surjective. -/
theorem coarseMap_surjective : Function.Surjective (coarseMap hs) :=
  .of_comp (g := fatToThinClassifyingSpace C) <| by
    rw [← TopCat.coe_comp, fatToThinClassifyingSpace_comp_coarseMap]
    exact fatClassifyingSpace.coarseMap_surjective hs

/-- With continuous units, {name}`coarseMap` on {lean}`thinClassifyingSpace C` is a topological
quotient map. -/
theorem isQuotientMap_coarseMap (hu : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :
    IsQuotientMap (coarseMap hs) :=
  IsQuotientMap.of_comp (fatToThinClassifyingSpace C).hom.continuous (coarseMap hs).hom.continuous
    (by rw [← TopCat.coe_comp, fatToThinClassifyingSpace_comp_coarseMap]
        exact fatClassifyingSpace.isQuotientMap_coarseMap hs hu)

end CoarseSpace

section PointSetTopology

open geometricRealization (skeleton)

variable {C : Type u} [Category.{v} C] [TopologicalSpace (Quiver.Total C)]

/-- When every nerve level {lean}`ComposableArrows C` $`n` is Lindelöf (for instance when
{lean}`Quiver.Total C` is second-countable or {lean}`C` is a compact Hausdorff topological
groupoid), {lean}`thinClassifyingSpace C` is Lindelöf in its colimit topology. -/
instance instLindelofSpace [∀ n : ℕ, LindelofSpace (ComposableArrows C n)] :
    LindelofSpace (thinClassifyingSpace C) :=
  have : ∀ n : ℕ, LindelofSpace ((topologicalNerve C).obj (op ⦋n⦌)) :=
    fun n ↦ inferInstanceAs (LindelofSpace (ComposableArrows C n))
  inferInstanceAs (LindelofSpace (geometricRealization (topologicalNerve C)))

/-- For any fixed test-space universe $`w`, when every nerve level {lean}`ComposableArrows C` $`n`
satisfies {lean}`UCompactlyGeneratedSpace.{w}` (for instance when {lean}`Quiver.Total C` is
first-countable or {lean}`C` is a compact Hausdorff topological groupoid with $`w = \max(u, v)`),
{lean}`thinClassifyingSpace C` satisfies {lean}`UCompactlyGeneratedSpace.{w}` in its colimit
topology. -/
instance instUCompactlyGeneratedSpace
    [∀ n : ℕ, UCompactlyGeneratedSpace.{w} (ComposableArrows C n)] :
    UCompactlyGeneratedSpace.{w} (thinClassifyingSpace C) :=
  have : ∀ n : ℕ, UCompactlyGeneratedSpace.{w} ((topologicalNerve C).obj (op ⦋n⦌)) :=
    fun n ↦ inferInstanceAs (UCompactlyGeneratedSpace.{w} (ComposableArrows C n))
  inferInstanceAs (UCompactlyGeneratedSpace.{w} (geometricRealization (topologicalNerve C)))

/-- When {lean}`Quiver.Total C` is $`T_1`, {lean}`thinClassifyingSpace C` is $`T_1` in its colimit
topology. -/
instance instT1Space [T1Space (Quiver.Total C)] : T1Space (thinClassifyingSpace C) :=
  inferInstanceAs (T1Space (geometricRealization (topologicalNerve C)))

/-- When {lean}`Quiver.Total C` is $`T_1`, every compact subset of {lean}`thinClassifyingSpace C`
lies in a single skeleton stage. -/
theorem exists_subset_range_skeleton_toRealization_of_isCompact [T1Space (Quiver.Total C)]
    {K : Set (thinClassifyingSpace C)} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ Set.range (skeleton.toRealization (topologicalNerve C) n) :=
  geometricRealization.exists_subset_range_skeleton_toRealization_of_isCompact _ hK

/-- When the identity arrows are closed in {lean}`Quiver.Total C`, every skeletal stage inclusion
into {lean}`thinClassifyingSpace C` is a closed embedding. -/
theorem isClosedEmbedding_skeleton_toRealization
    (hunit : IsClosed (Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))) (n : ℕ) :
    IsClosedEmbedding (skeleton.toRealization (topologicalNerve C) n) :=
  geometricRealization.isClosedEmbedding_skeleton_toRealization _
    (fun j ↦ isClosedEmbedding_topologicalNerve_σ hunit j) n

/-- When {lean}`Quiver.Total C` is Hausdorff, every skeletal stage inclusion into
{lean}`thinClassifyingSpace C` is a closed embedding, with no assumption on identity arrows. -/
theorem isClosedEmbedding_skeleton_toRealization_of_t2Space [T2Space (Quiver.Total C)] (n : ℕ) :
    IsClosedEmbedding (skeleton.toRealization (topologicalNerve C) n) :=
  geometricRealization.isClosedEmbedding_skeleton_toRealization _
    (fun j ↦ isClosedEmbedding_σ (topologicalNerve C) j) n

/-- When {lean}`Quiver.Total C` is $`T_1` and identity arrows are closed, continuous maps from
compact spaces into {lean}`thinClassifyingSpace C` factor continuously through a finite skeleton. -/
theorem exists_lift_skeleton_of_compactSpace [T1Space (Quiver.Total C)]
    (hunit : IsClosed (Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)))
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (g : C(K, thinClassifyingSpace C)) :
    ∃ (n : ℕ) (g' : C(K, (skeleton (topologicalNerve C)).obj n)),
      (skeleton.toRealization (topologicalNerve C) n).hom.comp g' = g :=
  geometricRealization.exists_lift_skeleton_of_compactSpace _
    (fun j ↦ isClosedEmbedding_topologicalNerve_σ hunit j) g

/-- When {lean}`Quiver.Total C` is Hausdorff, continuous maps from compact spaces into
{lean}`thinClassifyingSpace C` factor continuously through a finite skeleton, with no assumption on
identity arrows. -/
theorem exists_lift_skeleton_of_compactSpace_of_t2Space [T2Space (Quiver.Total C)]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (g : C(K, thinClassifyingSpace C)) :
    ∃ (n : ℕ) (g' : C(K, (skeleton (topologicalNerve C)).obj n)),
      (skeleton.toRealization (topologicalNerve C) n).hom.comp g' = g :=
  geometricRealization.exists_lift_skeleton_of_compactSpace _
    (fun j ↦ isClosedEmbedding_σ (topologicalNerve C) j) g

/-- *Separation of {lean}`thinClassifyingSpace C` for metrizable arrow spaces.* For any category
whose total arrow space is metrizable, {lean}`thinClassifyingSpace C` is $`T_4` (hence Hausdorff) in
its colimit topology. -/
instance instT4Space [TopologicalSpace.MetrizableSpace (Quiver.Total C)] :
    T4Space (thinClassifyingSpace C) :=
  inferInstanceAs (T4Space (geometricRealization (topologicalNerve C)))

/-- *Separation of {lean}`thinClassifyingSpace C` for second-countable regular arrow spaces.* For
any category whose total arrow space is $`T_0`, regular, and second-countable (covering Hausdorff
orbifold and Lie groupoids), {lean}`thinClassifyingSpace C` is $`T_4` (hence Hausdorff, and
paracompact together with the {name}`LindelofSpace` instance from second-countability) in its
colimit topology. -/
instance instT4SpaceOfRegularSecondCountable [T0Space (Quiver.Total C)]
    [RegularSpace (Quiver.Total C)] [SecondCountableTopology (Quiver.Total C)] :
    T4Space (thinClassifyingSpace C) :=
  -- `Mathlib.Topology.Metrizable.Urysohn` is imported privately so downstream callers get this
  -- instance without importing Urysohn metrization.
  have : TopologicalSpace.MetrizableSpace (Quiver.Total C) := inferInstance
  instT4Space

section CompactCategory

variable [TopologicalSpace C] [CompactSpace (Quiver.Total C)]
  (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
  (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
  (hu : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
  (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
    p.val.1.comp p.val.2 p.property)
include hs ht hu hc

private theorem compactSpace_composableArrows [T2Space C] :
    ∀ n : ℕ, CompactSpace (ComposableArrows C n) :=
  ComposableArrows.compactSpace_of_compactSpace hs hu
    (by simpa only [Quiver.Total.comp_def] using hc) ht

/-- *Separation of {lean}`thinClassifyingSpace C` for compact Hausdorff categories.* If
{lean}`Quiver.Total C` is compact Hausdorff and source, target, units, and composition are
continuous, then {lean}`thinClassifyingSpace C` is $`T_4` in its colimit topology. -/
theorem t4Space_of_compactSpace [T2Space (Quiver.Total C)] : T4Space (thinClassifyingSpace C) := by
  have : T2Space C := .of_injective_continuous (fun _ _ h ↦ congrArg Quiver.Total.left h) hu
  have := compactSpace_composableArrows hs ht hu hc
  exact inferInstanceAs (T4Space (geometricRealization (topologicalNerve C)))

/-- If {lean}`C` is Hausdorff, {lean}`Quiver.Total C` is compact, and source, target, units, and
composition are continuous, then {lean}`thinClassifyingSpace C` is Lindelöf in its colimit topology.
-/
theorem lindelofSpace_of_compactSpace [T2Space C] : LindelofSpace (thinClassifyingSpace C) := by
  have := compactSpace_composableArrows hs ht hu hc
  exact inferInstanceAs (LindelofSpace (geometricRealization (topologicalNerve C)))

/-- If {lean}`Quiver.Total C` is compact Hausdorff and source, target, units, and composition are
continuous, then {lean}`thinClassifyingSpace C` is compactly generated in its colimit topology. -/
theorem compactlyGeneratedSpace_of_compactSpace [T2Space (Quiver.Total C)] :
    CompactlyGeneratedSpace (thinClassifyingSpace C) := by
  have : T2Space C := .of_injective_continuous (fun _ _ h ↦ congrArg Quiver.Total.left h) hu
  have := compactSpace_composableArrows hs ht hu hc
  exact inferInstanceAs (CompactlyGeneratedSpace (geometricRealization (topologicalNerve C)))

end CompactCategory

end PointSetTopology

section TopologicalGroupoidInstances

open IsTopologicalGroupoid

variable (C : Type u) [Category.{v} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C] [T2Space (Quiver.Total C)]
  [CompactSpace (Quiver.Total C)]

/-- The thin classifying space of any compact Hausdorff topological groupoid is $`T_4` in its
colimit topology, without second-countability or étaleness. -/
instance instT4SpaceOfCompactSpace : T4Space (thinClassifyingSpace C) :=
  t4Space_of_compactSpace continuous_source continuous_target continuous_unit continuous_comp

end TopologicalGroupoidInstances

end thinClassifyingSpace

end TauCeti

namespace CategoryTheory.ObjectProperty

open TauCeti

section GeneralCategory

variable {C : Type u} [Category.{v} C] [TopologicalSpace (Quiver.Total C)] (P : ObjectProperty C)

/-- Inclusion of any full subcategory induces an injection on thin classifying spaces. -/
theorem thinClassifyingSpaceMap_ι_injective :
    Function.Injective (thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι) :=
  geometricRealization.map_injective fun _ ↦ by
    rw [coe_topologicalNerveMap_app]
    exact (ComposableArrows.isEmbedding_mapComposableArrows_obj
      isEmbedding_total_fullSubcategory).injective

/-- When the source map {lean}`Quiver.Total.left : Quiver.Total C → C` is continuous, inclusion of a
closed full subcategory induces a closed embedding on thin classifying spaces. -/
theorem isClosedEmbedding_thinClassifyingSpaceMap_ι [TopologicalSpace C]
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C)) (hP : IsClosed {x | P x}) :
    IsClosedEmbedding (thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι) :=
  geometricRealization.isClosedEmbedding_map fun n ↦ by
    rw [coe_topologicalNerveMap_app]; exact P.isClosedEmbedding_mapComposableArrows_ι hs hP n

/-- For a groupoid with continuous source {lean}`Quiver.Total.left : Quiver.Total C → C`, the
inclusion of a saturated open full subgroupoid induces an open embedding on thin classifying spaces.
-/
theorem isOpenEmbedding_thinClassifyingSpaceMap_ι [IsGroupoid C] [TopologicalSpace C]
    [P.IsClosedUnderIsomorphisms]
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C)) (hP : IsOpen {x | P x}) :
    IsOpenEmbedding (thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι) :=
  geometricRealization.isOpenEmbedding_map
    (fun n ↦ by
      rw [coe_topologicalNerveMap_app]; exact P.isOpenEmbedding_mapComposableArrows_ι hs hP n)
    fun m n f (F : ComposableArrows C n) hF ↦ by
      rw [topologicalNerve_map_apply, coe_topologicalNerveMap_app] at hF
      have h0 : P (F.obj (f.toOrderHom 0)) := by
        rw [← nerve.map_obj f F 0]
        exact (P.range_mapComposableArrows_ι_of_isClosedUnderIsomorphisms m).subset hF
      rw [coe_topologicalNerveMap_app]
      exact (P.range_mapComposableArrows_ι_of_isClosedUnderIsomorphisms n).superset
        (P.prop_of_iso (asIso (F.map (homOfLE (Fin.zero_le _)))).symm h0)

end GeneralCategory

section SaturatedGroupoid

variable {C : Type u} [Category.{u} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
  (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))

/-- The preimage of a saturated coarse subset in {lean}`thinClassifyingSpace C` is the image of the
thin classifying space of the corresponding full restriction. -/
theorem preimage_coarseMap_eq_range_thinClassifyingSpaceMap_ι :
    thinClassifyingSpace.coarseMap hs ⁻¹' (_root_.Quotient.mk (isIsomorphicSetoid C) '' {x | P x}) =
      range (thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι) :=
  geometricRealization.preimage_augment_eq_range_map (ε := topologicalNerve.coarseAugmentation hs)
    (fun n ↦ P.range_topologicalNerveMap_ι hs (op ⦋n⦌))

/-- When the ambient groupoid {lean}`C` has continuous source {lean}`hs` and the inclusion of a
saturated full subgroupoid {lean}`P` induces an embedding {lean}`hι` on thin classifying spaces (for
instance when the subgroupoid's object set {lean}`{x | P x}` is open via
{name}`isOpenEmbedding_thinClassifyingSpaceMap_ι` or closed via
{name}`isClosedEmbedding_thinClassifyingSpaceMap_ι`), {lean}`thinClassifyingSpace P.FullSubcategory`
is homeomorphic to the corresponding coarse-map preimage in {lean}`thinClassifyingSpace C`. -/
def thinClassifyingSpaceRestrictionHomeomorph
    (hι : IsEmbedding (thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι)) :
    thinClassifyingSpace P.FullSubcategory ≃ₜ
      (thinClassifyingSpace.coarseMap hs ⁻¹'
        (_root_.Quotient.mk (isIsomorphicSetoid C) '' {x | P x})) :=
  hι.toHomeomorph.trans
    (Homeomorph.setCongr (P.preimage_coarseMap_eq_range_thinClassifyingSpaceMap_ι hs).symm)

@[simp↓] theorem thinClassifyingSpaceRestrictionHomeomorph_apply_val
    (hι : IsEmbedding (thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι))
    (z : thinClassifyingSpace P.FullSubcategory) :
    (P.thinClassifyingSpaceRestrictionHomeomorph hs hι z).val =
      thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι z := by
  rw [thinClassifyingSpaceRestrictionHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    hι.toHomeomorph_apply_coe]

@[simp↓] theorem thinClassifyingSpaceMap_ι_thinClassifyingSpaceRestrictionHomeomorph_symm_apply
    (hι : IsEmbedding (thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι))
    (z : thinClassifyingSpace.coarseMap hs ⁻¹'
      (_root_.Quotient.mk (isIsomorphicSetoid C) '' {x | P x})) :
    thinClassifyingSpaceMap P.ι P.continuous_mapTotal_ι
      ((P.thinClassifyingSpaceRestrictionHomeomorph hs hι).symm z) = z.val :=
  (P.thinClassifyingSpaceRestrictionHomeomorph_apply_val hs hι _).symm.trans
    (congrArg Subtype.val ((P.thinClassifyingSpaceRestrictionHomeomorph hs hι).apply_symm_apply z))

end SaturatedGroupoid

end CategoryTheory.ObjectProperty
