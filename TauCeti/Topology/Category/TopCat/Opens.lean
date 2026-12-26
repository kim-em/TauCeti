/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts
import scripts.DocRoles

set_option doc.verso true

/-!
# Preimages and images of opens along isomorphisms and inclusions

For an isomorphism $`f : X \cong Y` in {name}`TopCat`, taking preimages along
{name}`CategoryTheory.Iso.hom` of $`f` and along {name}`CategoryTheory.Iso.inv` of $`f` are the two
directions of the order isomorphism {name}`Homeomorph.opensCongr` of the homeomorphism
{forward_lean}`TopCat.homeoOfIso f`, so the two round trips are the identity on opens. Mathlib
records this as the equivalence of categories {name}`TopologicalSpace.Opens.mapMapIso`; this file
records the two round trips as equalities of opens, the form met when an open of $`Y` is compared
with the preimage of its preimage.

The image in $`X` of an open subset of an open set $`U` lies in $`U`. For opens $`V \le W` of $`X`,
an open $`Q` of $`W` pulled back to $`V` along the inclusion and pushed forward to $`X` lies in the
image of $`Q` in $`X`. The inclusion of $`V` into $`W` is an open embedding, and an open subset of a
Hausdorff space is Hausdorff. A compact subset of $`X` lying in an open set $`U` is the image of a
compact subset of $`U`. For an injective open map $`f`, the point $`f(y)` lies in the image of an
open $`V` exactly when $`y` lies in $`V`.

For opens $`V \le U` of $`X`, the opens of $`V` can be viewed in the subspace $`U` in two ways: by
direct image along the inclusion of $`V` into $`U`, or through the open $`V` of $`U`, which is
homeomorphic to $`V`. The two descriptions agree, as do the resulting image opens in $`X`.

## Main results

* {forward}`TopologicalSpace.Opens.map_hom_obj_map_inv_obj`,
  {forward}`TopologicalSpace.Opens.map_inv_obj_map_hom_obj`: for an isomorphism $`f`, the
  preimage along $`f` of the preimage along $`f^{-1}` of an open is that open, and the other way
  round.
* {forward}`TopologicalSpace.Opens.isOpenEmbedding_obj_le`: the image in $`X` of an open of $`U`
  lies in $`U`.
* {forward}`TopologicalSpace.Opens.functor_obj_map_homOfLE_obj_le`: for opens $`V \le W`, the image
  in $`X` of the preimage in $`V` of an open of $`W` lies in the image of that open.
* {forward}`TopologicalSpace.Opens.isOpenEmbedding_toTopCat_map`: the inclusion of $`V` into $`W` is
  an open embedding.
* {forward}`TopologicalSpace.Opens.isOpenMap_functor_obj_inf_compl`: for a closed $`S` with trace
  $`T` on $`U`, the image in $`X` of an open $`V \setminus T` of $`U` is the image of $`V` cut down
  to $`X \setminus S`.
* {forward}`TopologicalSpace.Opens.exists_compacts_map_inclusion'_eq`: a compact subset of $`X`
  lying in an open set $`U` is the image of a compact subset of $`U` under its inclusion.
* {forward}`TopologicalSpace.Opens.exists_compacts_map_inclusion'_eq_sdiff`: a compact subset of
  $`X` minus an open neighborhood of $`X \setminus U` is the image of a compact subset of $`U`.
* {forward}`TopologicalSpace.Opens.inclusionSites`,
  {forward}`TopologicalSpace.Opens.inclusionSitesCompIso`: for $`V \le U`, the opens of $`V` viewed
  in $`U`, and the identification of their images in $`X`;
  {forward}`TopologicalSpace.Opens.coe_inclusionSites_obj` and
  {forward}`TopologicalSpace.Opens.mem_inclusionSites_obj` describe the carrier in $`U` as the image
  along {name}`Set.inclusion`.
* {forward}`TopologicalSpace.Opens.relativeOpen`, {forward}`TopologicalSpace.Opens.relativeOpenIso`,
  {forward}`TopologicalSpace.Opens.relativeSites`: the open $`V` of the subspace $`U`, its
  homeomorphism with $`V`, and the induced equivalence of opens.
* {forward}`TopologicalSpace.Opens.relativeRestrictionSitesIso`,
  {forward}`TopologicalSpace.Opens.nestedOpen_image_eq`: the two ways of viewing an open of $`V` in
  $`U`, and in $`X`, agree.
* {forward}`IsOpenMap.apply_mem_functor_obj_iff`: for an injective open map $`f`, the point $`f(y)`
  lies in the image of an open $`V` exactly when $`y` lies in $`V`.
* {forward}`Homeomorph.opensCongr_inverse_refl`, {forward}`Homeomorph.opensCongr_inverse_trans`,
  {forward}`Homeomorph.opensCongr_inverse_op_trans`: the inverse-opens functors of the order
  equivalences {name}`Homeomorph.opensCongr`, possibly across base universes, satisfy identity and
  composition laws.
-/

public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

variable {X Y : TopCat.{u}} (f : X ≅ Y)

/-- The preimage along {lean}`f.hom` of the preimage along {lean}`f.inv` of an open {lean}`U` of
{lean}`X` is {lean}`U`. -/
@[simp]
theorem map_hom_obj_map_inv_obj (U : Opens X) :
    (Opens.map f.hom).obj ((Opens.map f.inv).obj U) = U := by
  rw [← map_comp_obj, f.hom_inv_id, map_id_obj]

/-- The preimage along {lean}`f.inv` of the preimage along {lean}`f.hom` of an open {lean}`U` of
{lean}`Y` is {lean}`U`. -/
@[simp]
theorem map_inv_obj_map_hom_obj (U : Opens Y) :
    (Opens.map f.inv).obj ((Opens.map f.hom).obj U) = U := by
  rw [← map_comp_obj, f.inv_hom_id, map_id_obj]

/-- The image in {lean}`X` of an open subset of an open set {lean}`U` lies in {lean}`U`. -/
@[simp]
theorem isOpenEmbedding_obj_le (U : Opens X) (V : Opens ((toTopCat X).obj U)) :
    U.isOpenEmbedding.functor.obj V ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

/-- For opens $`V \le W` of {lean}`X` and an open {lean}`Q` of {lean}`W`, the image in {lean}`X` of
the preimage of {lean}`Q` in {lean}`V` lies in the image of {lean}`Q` in {lean}`X`. -/
theorem functor_obj_map_homOfLE_obj_le {V W : Opens X} (h : V ≤ W) (Q : Opens W) :
    V.isOpenEmbedding.functor.obj ((Opens.map ((Opens.toTopCat X).map (homOfLE h))).obj Q) ≤
      W.isOpenEmbedding.functor.obj Q := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hx, rfl⟩

/-- The inclusion of an open set {lean}`V` into a larger open set {lean}`W` is an open embedding. -/
lemma isOpenEmbedding_toTopCat_map {V W : Opens X} (h : V ⟶ W) :
    Topology.IsOpenEmbedding ((toTopCat X).map h) :=
  isOpenEmbedding_of_le h.le

/-- The inclusion of {lean}`V` into {lean}`W` followed by the inclusion of {lean}`W` is the
inclusion of {lean}`V`. -/
@[reassoc (attr := simp)]
lemma toTopCat_map_comp_inclusion' {V W : Opens X} (h : V ⟶ W) :
    (toTopCat X).map h ≫ inclusion' W = inclusion' V :=
  rfl

/-- A compact subset of {lean}`X` lying in an open set {lean}`U` is the image of a compact subset of
{lean}`U`. -/
lemma exists_compacts_map_inclusion'_eq {U : Opens X} {K : Compacts X} (hK : (K : Set X) ⊆ U) :
    ∃ K' : Compacts ((toTopCat X).obj U),
      (K'.map (inclusion' U) (map_continuous _) : Set X) = K := by
  obtain ⟨K', hK'⟩ := (Compacts.range_map U.isOpenEmbedding.isInducing).ge
    (by rwa [set_range_inclusion'])
  exact ⟨K', congrArg SetLike.coe hK'⟩

/-- A compact subset of {lean}`X` minus an open neighborhood of the complement of an open set
{lean}`U` is the image of a compact subset of {lean}`U`. -/
lemma exists_compacts_map_inclusion'_eq_sdiff {U : Opens X} (K : Compacts X) {N : Opens X}
    (hN : (U : Set X)ᶜ ⊆ N) :
    ∃ K' : Compacts ((toTopCat X).obj U),
      (K'.map (inclusion' U) (map_continuous _) : Set X) = (K : Set X) \ N :=
  exists_compacts_map_inclusion'_eq (K := ⟨_, K.isCompact.diff N.isOpen⟩)
    fun _ hx ↦ by_contra fun h ↦ hx.2 (hN h)

/-- For a closed subset {lean}`S` of {lean}`X` with trace $`T = j^{-1} S` on an open set {lean}`U`,
the image in {lean}`X` of an open $`V \setminus T` of {lean}`U` is the image of {lean}`V` cut down
to $`X \setminus S`. -/
lemma isOpenMap_functor_obj_inf_compl (U : Opens X) {S : Closeds X}
    {T : Closeds ((toTopCat X).obj U)} (hT : (T : Set ((toTopCat X).obj U)) = inclusion' U ⁻¹' S)
    (V : Opens ((toTopCat X).obj U)) :
    U.isOpenEmbedding.isOpenMap.functor.obj (V ⊓ T.compl) =
      U.isOpenEmbedding.isOpenMap.functor.obj V ⊓ S.compl := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hyT⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, fun hyS ↦ hyT (hT ▸ hyS)⟩
  · rintro ⟨⟨y, hy, rfl⟩, hyS⟩
    exact ⟨y, ⟨hy, fun hyT ↦ hyS (by rwa [hT] at hyT)⟩, rfl⟩

/-- A compact subset of an open set {lean}`U` is the preimage in {lean}`U` of its image in
{lean}`X`. -/
lemma preimage_inclusion'_compacts_map (U : Opens X) (K : Compacts ((toTopCat X).obj U)) :
    inclusion' U ⁻¹' (K.map (inclusion' U) (map_continuous _) : Set X) = K :=
  Set.preimage_image_eq _ U.isOpenEmbedding.injective

/-- The image in {lean}`X` of a compact subset of an open set {lean}`U` lies in {lean}`U`. -/
lemma compacts_map_inclusion'_subset (U : Opens X) (K : Compacts ((toTopCat X).obj U)) :
    (K.map (inclusion' U) (map_continuous _) : Set X) ⊆ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

/-- An open subset of a Hausdorff space is Hausdorff. -/
instance t2Space_toTopCat_obj [T2Space X] (V : Opens X) : T2Space ((toTopCat X).obj V) :=
  inferInstanceAs (T2Space V)

end TopologicalSpace.Opens

/-! ### Nested open subsets -/

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {U V : Opens X}

/-- For $`V \le U`, the opens of {lean}`V` viewed as opens of the subspace {lean}`U`, by direct
image along the inclusion $`V \to U`. -/
@[expose]
def inclusionSites (h : V ≤ U) : Opens V ⥤ Opens U :=
  Topology.IsOpenEmbedding.functor (X := TopCat.of V) (Y := TopCat.of U)
    (f := (Opens.toTopCat X).map (homOfLE h)) (isOpenEmbedding_of_le h)

/-- The open of {lean}`U` underlying an open {lean}`D` of {lean}`V` is the image of {lean}`D` along
the inclusion $`V \to U`. -/
@[simp]
lemma coe_inclusionSites_obj (h : V ≤ U) (D : Opens V) :
    ((inclusionSites h).obj D : Set U) = Set.inclusion h '' D :=
  rfl

/-- A point of {lean}`U` lies in the open of {lean}`U` underlying an open {lean}`D` of {lean}`V`
exactly when it is the inclusion of a point of {lean}`D`. -/
lemma mem_inclusionSites_obj (h : V ≤ U) (D : Opens V) (x : U) :
    x ∈ (inclusionSites h).obj D ↔ ∃ y ∈ D, Set.inclusion h y = x :=
  Iff.rfl

/-- Taking an open of {lean}`V` to {lean}`U` and then to {lean}`X` is taking it to {lean}`X`
directly. -/
def inclusionSitesCompIso (h : V ≤ U) :
    inclusionSites h ⋙ U.isOpenEmbedding.functor ≅ V.isOpenEmbedding.functor :=
  NatIso.ofComponents (fun T ↦ eqToIso (by
    apply Opens.ext
    -- The opens functor of `U` has source `Opens ((toTopCat X).obj U)`, so `rw` cannot see the
    -- composite; state both sides as direct images along the subtype values.
    change Subtype.val '' ((inclusionSites h).obj T : Set U) = Subtype.val '' (T : Set V)
    rw [coe_inclusionSites_obj, ← Set.image_comp]
    rfl)) (by intro T T' f; exact Subsingleton.elim _ _)

/-- The open V viewed as an open of the subspace U. -/
abbrev relativeOpen (_h : V ≤ U) : Opens U := (Opens.map U.inclusion').obj V
/-- The relative open in U is canonically the same topological space as V. -/
def relativeHomeomorph (h : V ≤ U) : (relativeOpen h) ≃ₜ V where
  toFun w := ⟨w.val.val, w.property⟩
  invFun v := ⟨⟨v.val, h v.property⟩, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
/-- The relative-open homeomorphism forgets the intermediate subtype. -/
@[simp]
lemma relativeHomeomorph_apply (h : V ≤ U) (w : relativeOpen h) :
    relativeHomeomorph h w = ⟨w.val.val, w.property⟩ := by
  rfl

/-- Its inverse inserts the membership proof in the intermediate open. -/
@[simp]
lemma relativeHomeomorph_symm_apply (h : V ≤ U) (v : V) :
    (relativeHomeomorph h).symm v = ⟨⟨v.val, h v.property⟩, v.property⟩ := by
  rfl

/-- The canonical isomorphism from the relative open to the direct open subspace. -/
def relativeOpenIso (h : V ≤ U) :
    TopCat.of (relativeOpen h) ≅ TopCat.of V :=
  @TopCat.isoOfHomeo (TopCat.of (relativeOpen h)) (TopCat.of V) (relativeHomeomorph h)
/-- The relative-open identification forgets the intermediate subtype. -/
@[simp]
lemma relativeOpenIso_hom_apply (h : V ≤ U) (w : relativeOpen h) :
    (relativeOpenIso h).hom w = ⟨w.val.val, w.property⟩ := by
  rfl

/-- The inverse identification inserts the proof that the point belongs to {lean}`U`. -/
@[simp]
lemma relativeOpenIso_inv_apply (h : V ≤ U) (v : V) :
    (relativeOpenIso h).inv v = ⟨⟨v.val, h v.property⟩, v.property⟩ := by
  rfl

/-- The inverse image open is tested on the same underlying point of {lean}`V`. -/
@[simp]
lemma mem_map_relativeOpenIso_hom_obj (h : V ≤ U) (D : Opens V) (w : relativeOpen h) :
    w ∈ (Opens.map (relativeOpenIso h).hom).obj D ↔ (⟨w.val.val, w.property⟩ : V) ∈ D :=
  Iff.rfl

/-- The site equivalence induced by the relative-open homeomorphism. -/
abbrev relativeSites (h : V ≤ U) : Opens (relativeOpen h) ≌ Opens V :=
  (Opens.mapMapIso (relativeOpenIso h)).symm

/-- The direct-image opens functor for the relative open in the intermediate subspace. -/
abbrev relativeInclusionSites (h : V ≤ U) : Opens (relativeOpen h) ⥤ Opens U :=
  @Topology.IsOpenEmbedding.functor (TopCat.of (relativeOpen h)) (TopCat.of U)
    (Opens.inclusion' (X := TopCat.of U) (relativeOpen h))
    (Opens.isOpenEmbedding (X := TopCat.of U) (relativeOpen h))

/-- Pulling an open of {lean}`V` back to the relative open and pushing it into {lean}`U` is viewing
it in {lean}`U` directly. -/
def relativeRestrictionSitesIso (h : V ≤ U) :
    Opens.map (relativeOpenIso h).hom ⋙ (relativeInclusionSites h) ≅
      inclusionSites h :=
  NatIso.ofComponents (fun D ↦ eqToIso (by
    apply Opens.ext
    let f : relativeOpen h → V := (relativeHomeomorph h)
    let g : V → U := fun v ↦ ⟨v.val, h v.property⟩
    -- `Opens.map` is direct image; the relative homeomorphism supplies its preimage carrier.
    change Subtype.val '' (f ⁻¹' (D : Set V)) = g '' (D : Set V)
    calc
      Subtype.val '' (f ⁻¹' (D : Set V)) = g '' (f '' (f ⁻¹' (D : Set V))) := by
        rw [← Set.image_comp]
        rfl
      _ = g '' (D : Set V) :=
        congrArg (g '' ·) (Set.image_preimage_eq _ (relativeHomeomorph h).surjective)))
    (by intro D D' f; exact Subsingleton.elim _ _)

private def totalNestedSitesIso (h : V ≤ U) :
    (relativeSites h).inverse ⋙ relativeInclusionSites h ⋙ U.isOpenEmbedding.functor ≅
      V.isOpenEmbedding.functor :=
  Functor.isoWhiskerRight (relativeRestrictionSitesIso h) U.isOpenEmbedding.functor ≪≫
    inclusionSitesCompIso h
/-- The composed image open in X equals the direct image of the open in V. -/
lemma nestedOpen_image_eq (h : V ≤ U) (D : Opens V) :
    U.isOpenEmbedding.functor.obj
      ((relativeInclusionSites h).obj ((relativeSites h).inverse.obj D)) =
      V.isOpenEmbedding.functor.obj D := by
  exact le_antisymm (leOfHom ((totalNestedSitesIso h).hom.app D))
    (leOfHom ((totalNestedSitesIso h).inv.app D))

end TopologicalSpace.Opens

namespace IsOpenMap

/-- For an injective open map {lean}`f`, the point {lean}`f y` lies in the image of an open set
{lean}`V` exactly when {lean}`y` lies in {lean}`V`. -/
theorem apply_mem_functor_obj_iff {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenMap f)
    (hf' : Function.Injective f) {y : Y} {V : TopologicalSpace.Opens Y} :
    f y ∈ hf.functor.obj V ↔ y ∈ V :=
  hf'.mem_set_image

end IsOpenMap

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y)

/-- The inverse-opens functor of the identity homeomorphism is the native identity functor. -/
theorem opensCongr_inverse_refl :
    (Homeomorph.refl X).opensCongr.equivalence.inverse = 𝟭 (TopologicalSpace.Opens X) := by
  rfl

/-- Inverse-opens transport follows the actual composite in the contravariant order. -/
theorem opensCongr_inverse_trans {Z : Type*} [TopologicalSpace Z] (k : Y ≃ₜ Z) :
    (h.trans k).opensCongr.equivalence.inverse =
      k.opensCongr.equivalence.inverse ⋙ h.opensCongr.equivalence.inverse := by
  rfl

/-- The actual inverse-opens precomposition functors compose in the same order after
$`\operatorname{op}`. -/
theorem opensCongr_inverse_op_trans {Z : Type*} [TopologicalSpace Z] (k : Y ≃ₜ Z) :
    (h.trans k).opensCongr.equivalence.inverse.op =
      k.opensCongr.equivalence.inverse.op ⋙ h.opensCongr.equivalence.inverse.op := by
  rfl

end Homeomorph

end
