/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Precomposition on right mapping spaces

For a vertex $`y` of a quasicategory $`X`, the right mapping spaces $`\operatorname{Hom}^R_X(x, y)`
are the fibres of the right fibration $`X_{/y} \longrightarrow X`
({name}`SSet.rightMappingSpace.sliceModelFiberIso`). Transport in this right fibration along an edge
$`e : x' \longrightarrow x` is precomposition with $`e`, a map
$`\operatorname{Hom}^R_X(x, y) \longrightarrow \operatorname{Hom}^R_X(x', y)` well defined up to
homotopy.

## Main definitions

* {forward}`SSet.rightMappingSpace.fiberMap`: the map of right mapping spaces induced by a map of
  slice models lying over a map of simplicial sets.
* {forward}`SSet.rightMappingSpace.precomp`: precomposition with an edge, as a map of right mapping
  spaces.
* {forward}`SSet.rightMappingSpace.homotopyFiberMap`: the homotopy of maps of right mapping spaces
  induced by a homotopy of maps of slice models.

## Main results

* {forward}`SSet.rightMappingSpace.homotopy_precomp`: a family of edges of $`X_{/y}` lying over $`e`
  computes precomposition with $`e` up to homotopy.
* {forward}`SSet.rightMappingSpace.homotopy_precomp_of_homMk_eq`,
  {forward (full := SSet.rightMappingSpace.homotopy_precomp_id)}`homotopy_precomp_id` and
  {forward (full := SSet.rightMappingSpace.homotopy_precomp_comp)}`homotopy_precomp_comp`:
  precomposition only depends on the class of the edge in the homotopy category, and is functorial
  up to homotopy.
* {forward}`SSet.rightMappingSpace.homotopy_precomp_fiberMap`: precomposition commutes up to
  homotopy with the maps induced by maps of slice models.
* {forward}`SSet.rightMappingSpace.homMk_eq_homMk_comp_homMk`: an edge of $`X_{/y}` from a morphism
  $`f : x_0 \longrightarrow y` to a morphism $`g : x_1 \longrightarrow y` exhibits $`f` as the
  composite of its image in $`X` with $`g`.
* {forward}`SSet.rightMappingSpace.homMk_eq_of_homotopy` and
  {forward}`SSet.rightMappingSpace.exists_homotopy_of_homMk_eq`: homotopies of maps of slice models
  and classes in the homotopy category of their values at the cone vertex.
* {forward}`SSet.rightMappingSpace.exists_sliceModel_postcomp`: postcomposition with an edge as a
  map of slice models.

## References

* J. Lurie, _Higher Topos Theory_, §2.1.1 and §1.2.2.
* J. Lurie, _Kerodon_, §5.2.2 (contravariant transport) and §4.6.5 (composition in mapping
  spaces).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

namespace rightMappingSpace

variable {X : SSet.{u}} {x x' y : X _⦋0⦌}

/-! ### Maps induced by maps of slice models -/

section fiberMap

variable {X' : SSet.{u}} {y' : X' _⦋0⦌} (k : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y')
  (l : X ⟶ X') (hk : k ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l)

variable (x) in
/-- A map $`k : X_{/y} \longrightarrow X'_{/y'}` of slice models over a map
$`l : X \longrightarrow X'` restricts to maps of the fibres over {lean}`x` and {lean}`l.app _ x`,
that is, to a map
$`\operatorname{Hom}^R_X(x, y) \longrightarrow \operatorname{Hom}^R_{X'}(l x, y')`. -/
noncomputable def fiberMap :
    (X.rightMappingSpace x y : SSet.{u}) ⟶ (X'.rightMappingSpace (l.app _ x) y' : SSet.{u}) :=
  fiber.lift (toSliceModel x y ≫ k) (sliceModelπ X' y') (l.app _ x)
      (by rw [Category.assoc, hk, toSliceModel_sliceModelπ_assoc, const_comp]) ≫
    (sliceModelFiberIso _ y').hom

variable (x) in
/-- The map induced on right mapping spaces is the restriction of the map of slice models. -/
@[reassoc (attr := simp)]
lemma fiberMap_toSliceModel :
    fiberMap x k l hk ≫ toSliceModel (l.app _ x) y' = toSliceModel x y ≫ k := by
  rw [fiberMap, Category.assoc, sliceModelFiberIso_hom_toSliceModel, fiber.lift_ι]

variable (x y) in
/-- The map of slice models induced by a map of simplicial sets induces the map of right mapping
spaces that it induces directly. -/
@[simp]
lemma fiberMap_sliceModelMap :
    fiberMap x (sliceModelMap y l) l (sliceModelMap_sliceModelπ y l) = map x y l := by
  rw [← cancel_mono (toSliceModel _ _), fiberMap_toSliceModel, map_toSliceModel]

variable (x y) in
/-- The identity of a slice model induces the identity of right mapping spaces. -/
@[simp]
lemma fiberMap_id :
    fiberMap x (𝟙 (sliceModel X y : SSet.{u})) (𝟙 X) (by rw [Category.id_comp, Category.comp_id]) =
      𝟙 _ := by
  rw [← cancel_mono (toSliceModel _ _), fiberMap_toSliceModel, Category.id_comp, Category.comp_id]
  -- The vertex `(𝟙 X) x` is `x` only up to unfolding the identity.
  rfl

variable (x) in
/-- The maps of right mapping spaces induced by composable maps of slice models compose. -/
lemma fiberMap_comp {X'' : SSet.{u}} {y'' : X'' _⦋0⦌}
    (k' : (sliceModel X' y' : SSet.{u}) ⟶ sliceModel X'' y'') (l' : X' ⟶ X'')
    (hk' : k' ≫ sliceModelπ X'' y'' = sliceModelπ X' y' ≫ l') :
    fiberMap x (k ≫ k') (l ≫ l') (by rw [Category.assoc, hk', reassoc_of% hk]) =
      fiberMap x k l hk ≫ fiberMap (l.app _ x) k' l' hk' := by
  rw [← cancel_mono (toSliceModel (l'.app _ (l.app _ x)) y''), Category.assoc,
    fiberMap_toSliceModel, fiberMap_toSliceModel_assoc]
  -- The vertices `(l ≫ l') x` and `l' (l x)` agree only up to unfolding the composite.
  exact fiberMap_toSliceModel x (k ≫ k') (l ≫ l') _

end fiberMap

/-! ### Precomposition -/

section precomp

variable [X.Quasicategory] {K : SSet.{u}}

variable (y) in
/-- Precomposition with an edge $`e : x' \longrightarrow x` of a quasicategory, a map
$`\operatorname{Hom}^R_X(x, y) \longrightarrow \operatorname{Hom}^R_X(x', y)`: the transport along
{lean}`e` in the right fibration $`X_{/y} \longrightarrow X`, whose fibres are the right mapping
spaces with target {lean}`y`. It is well defined up to homotopy
({forward}`SSet.rightMappingSpace.homotopy_precomp`). -/
noncomputable def precomp (e : Edge x' x) :
    (X.rightMappingSpace x y : SSet.{u}) ⟶ (X.rightMappingSpace x' y : SSet.{u}) :=
  (sliceModelFiberIso x y).inv ≫ RightFibration.transport (sliceModelπ X y) e ≫
    (sliceModelFiberIso x' y).hom

variable (y) in
/-- Precomposition with {lean}`e` is joined to the identity by a family of edges of $`X_{/y}` lying
over {lean}`e`. -/
lemma exists_homotopy_precomp_toSliceModel (e : Edge x' x) :
    ∃ H : Homotopy (precomp y e ≫ toSliceModel x' y) (toSliceModel x y),
      H.h ≫ sliceModelπ X y = snd _ Δ[1] ≫ yonedaEquiv.symm e.edge := by
  obtain ⟨H, hH⟩ :=
    fiber.hasLiftOver_iff.1 (RightFibration.hasLiftOver_transport (sliceModelπ X y) e)
  have h₀ : ι₀ ≫ H.h = RightFibration.transport (sliceModelπ X y) e ≫
      (fiber (sliceModelπ X y) x').ι := H.h₀
  have h₁ : ι₁ ≫ H.h = 𝟙 _ ≫ (fiber (sliceModelπ X y) x).ι := H.h₁
  refine ⟨Homotopy.mk' ((sliceModelFiberIso x y).inv ▷ Δ[1] ≫ H.h) ?_ ?_, ?_⟩
  · rw [ι₀_comp_assoc, h₀, precomp, Category.assoc, Category.assoc,
      sliceModelFiberIso_hom_toSliceModel]
  · rw [ι₁_comp_assoc, h₁, Category.id_comp, sliceModelFiberIso_inv_ι]
  · rw [Homotopy.mk'_h, Category.assoc, hH, whiskerRight_snd_assoc]

/-- *A family of edges of $`X_{/y}` over {lean}`e` computes precomposition with {lean}`e`.* If
families {lean}`a` of vertices of $`\operatorname{Hom}^R_X(x', y)` and {lean}`b` of vertices of
$`\operatorname{Hom}^R_X(x, y)` are joined by a family of edges of $`X_{/y}` lying over
$`e : x' \longrightarrow x`, then {lean}`b` followed by precomposition with {lean}`e` is homotopic
to {lean}`a`. -/
lemma homotopy_precomp {e : Edge x' x} {a : K ⟶ (X.rightMappingSpace x' y : SSet.{u})}
    {b : K ⟶ (X.rightMappingSpace x y : SSet.{u})}
    (H : Homotopy (a ≫ toSliceModel x' y) (b ≫ toSliceModel x y))
    (hH : H.h ≫ sliceModelπ X y = snd K Δ[1] ≫ yonedaEquiv.symm e.edge) :
    Nonempty (Homotopy (b ≫ precomp y e) a) := by
  have h₀ : ι₀ ≫ H.h = a ≫ toSliceModel x' y := H.h₀
  have h₁ : ι₁ ≫ H.h = b ≫ toSliceModel x y := H.h₁
  obtain ⟨T⟩ := RightFibration.homotopy_transport (sliceModelπ X y)
    (e := e) (a := a ≫ (sliceModelFiberIso x' y).inv) (b := b ≫ (sliceModelFiberIso x y).inv)
    (fiber.hasLiftOver_iff.2
      ⟨Homotopy.mk' H.h (by rw [h₀, Category.assoc, sliceModelFiberIso_inv_ι])
        (by rw [h₁, Category.assoc, sliceModelFiberIso_inv_ι]), hH⟩)
  have t₀ : ι₀ ≫ T.h = (b ≫ (sliceModelFiberIso x y).inv) ≫
      RightFibration.transport (sliceModelπ X y) e := T.h₀
  have t₁ : ι₁ ≫ T.h = a ≫ (sliceModelFiberIso x' y).inv := T.h₁
  refine ⟨Homotopy.mk' (T.h ≫ (sliceModelFiberIso x' y).hom) ?_ ?_⟩
  · rw [reassoc_of% t₀]
    simp only [precomp]
  · rw [reassoc_of% t₁, Iso.inv_hom_id, Category.comp_id]

/-- Precomposition only depends, up to homotopy, on the class of the edge in the homotopy
category. -/
lemma homotopy_precomp_of_homMk_eq {e e' : Edge x' x}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    Nonempty (Homotopy (precomp y e) (precomp y e')) := by
  obtain ⟨T⟩ := RightFibration.homotopy_transport_of_homMk_eq (sliceModelπ X y) h
  exact ⟨(T.precomp _).postcomp _⟩

variable (y) in
/-- Precomposition with an identity edge is homotopic to the identity. -/
lemma homotopy_precomp_id (x : X _⦋0⦌) : Nonempty (Homotopy (precomp y (Edge.id x)) (𝟙 _)) := by
  obtain ⟨T⟩ := RightFibration.homotopy_transport_id (sliceModelπ X y) x
  refine ⟨Homotopy.mk' ((T.precomp _).postcomp (sliceModelFiberIso x y).hom).h
    ((T.precomp _).postcomp _).h₀ ?_⟩
  exact ((T.precomp _).postcomp _).h₁.trans (by simp)

variable (y) in
/-- Precomposition is compatible with composition up to homotopy: for a $`2`-simplex exhibiting
{lean}`g` as a composite of {lean}`e` and {lean}`f`, precomposing with {lean}`f` and then with
{lean}`e` is homotopic to precomposing with {lean}`g`. -/
lemma homotopy_precomp_comp {x'' : X _⦋0⦌} {e : Edge x'' x'} {f : Edge x' x} {g : Edge x'' x}
    (t : Edge.CompStruct e f g) :
    Nonempty (Homotopy (precomp y f ≫ precomp y e) (precomp y g)) := by
  obtain ⟨T⟩ := RightFibration.homotopy_transport_comp (sliceModelπ X y) t
  refine ⟨Homotopy.mk' ((T.precomp _).postcomp (sliceModelFiberIso x'' y).hom).h ?_
    ((T.precomp _).postcomp _).h₁⟩
  exact ((T.precomp _).postcomp _).h₀.trans (by simp [precomp])

/-- *Precomposition commutes with maps of slice models.* For a map
$`k : X_{/y} \longrightarrow X'_{/y'}` of slice models over a map $`l : X \longrightarrow X'` of
quasicategories, precomposing with {lean}`e` and then applying {lean}`k` is homotopic to applying
{lean}`k` and then precomposing with the image of {lean}`e`. -/
lemma homotopy_precomp_fiberMap {X' : SSet.{u}} [X'.Quasicategory] {y' : X' _⦋0⦌}
    (k : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y') (l : X ⟶ X')
    (hk : k ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l) (e : Edge x' x) :
    Nonempty (Homotopy (fiberMap x k l hk ≫ precomp y' (e.map l))
      (precomp y e ≫ fiberMap x' k l hk)) := by
  obtain ⟨H, hH⟩ := exists_homotopy_precomp_toSliceModel y e
  have h₀ : ι₀ ≫ H.h = precomp y e ≫ toSliceModel x' y := H.h₀
  have h₁ : ι₁ ≫ H.h = toSliceModel x y := H.h₁
  refine homotopy_precomp (Homotopy.mk' (H.h ≫ k) ?_ ?_) ?_
  · rw [reassoc_of% h₀, Category.assoc, fiberMap_toSliceModel]
  · rw [reassoc_of% h₁, fiberMap_toSliceModel]
  · rw [Homotopy.mk'_h, Category.assoc, hk, reassoc_of% hH, Edge.map_edge,
      ← yonedaEquiv_symm_comp]

end precomp

/-! ### Edges of slice models -/

section edge

/-- *Edges of $`X_{/y}` are triangles.* An edge of $`X_{/y}` from the image of a morphism
$`s_0 : x_0 \longrightarrow y` to the image of a morphism $`s_1 : x_1 \longrightarrow y`, lying over
$`e : x_0 \longrightarrow x_1`, is a $`2`-simplex exhibiting {lean}`s₀` as the composite of
{lean}`e` and {lean}`s₁`. -/
noncomputable def compStructOfEdge {x₀ x₁ : X _⦋0⦌}
    {s₀ : (X.rightMappingSpace x₀ y : SSet.{u}) _⦋0⦌}
    {s₁ : (X.rightMappingSpace x₁ y : SSet.{u}) _⦋0⦌}
    (E : Edge ((toSliceModel x₀ y).app _ s₀) ((toSliceModel x₁ y).app _ s₁)) (e : Edge x₀ x₁)
    (he : (sliceModelπ X y).app _ E.edge = e.edge) :
    Edge.CompStruct e (obj₀Equiv s₁) (obj₀Equiv s₀) :=
  Edge.CompStruct.mk (E.edge.val : X _⦋2⦌)
    (by
      rw [← he, sliceModelπ_app y E.edge, SimplexCategory.joinVertexInl_mk]
      -- `X.δ 2` is `X.map` of the face map `δ 2`, which is `joinVertexInl` at `⦋1⦌`.
      rfl)
    (by
      have h := congrArg Subtype.val E.tgt_eq
      rw [toSliceModel_app_val] at h
      rw [obj₀Equiv_apply_edge, ← h]
      exact (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ (0 : Fin 2)) E.edge.val :).symm)
    (by
      have h := congrArg Subtype.val E.src_eq
      rw [toSliceModel_app_val] at h
      rw [obj₀Equiv_apply_edge, ← h]
      exact (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ (1 : Fin 2)) E.edge.val :).symm)

/-- An edge of $`X_{/y}` from the image of $`s_0 : x_0 \longrightarrow y` to the image of
$`s_1 : x_1 \longrightarrow y` lying over {lean}`e` exhibits the class of {lean}`s₀` as the class of
{lean}`e` followed by the class of {lean}`s₁`. -/
lemma homMk_eq_homMk_comp_homMk {x₀ x₁ : X _⦋0⦌}
    {s₀ : (X.rightMappingSpace x₀ y : SSet.{u}) _⦋0⦌}
    {s₁ : (X.rightMappingSpace x₁ y : SSet.{u}) _⦋0⦌}
    (E : Edge ((toSliceModel x₀ y).app _ s₀) ((toSliceModel x₁ y).app _ s₁)) (e : Edge x₀ x₁)
    (he : (sliceModelπ X y).app _ E.edge = e.edge) :
    HomotopyCategory.homMk (obj₀Equiv s₀) =
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk (obj₀Equiv s₁) :=
  (HomotopyCategory.homMk_comp_homMk (compStructOfEdge E e he)).symm

/-- In a quasicategory, two vertices of $`\operatorname{Hom}^R_X(x, y)` with the same class in the
homotopy category are joined by an edge of $`X_{/y}` lying over the degenerate edge at {lean}`x`. -/
lemma exists_edge_toSliceModel_of_homMk_eq [X.Quasicategory]
    {s₀ s₁ : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌}
    (h : HomotopyCategory.homMk (obj₀Equiv s₀) = HomotopyCategory.homMk (obj₀Equiv s₁)) :
    ∃ E : Edge ((toSliceModel x y).app _ s₀) ((toSliceModel x y).app _ s₁),
      (sliceModelπ X y).app _ E.edge = X.σ 0 x := by
  obtain ⟨t⟩ := (HomotopyCategory.homMk_eq_homMk_iff _ _).1 h.symm
  refine ⟨((edgeEquiv s₀ s₁).symm t).map (toSliceModel x y), ?_⟩
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, toSliceModel_sliceModelπ, const_app_one,
    Edge.id_edge]

end edge

/-! ### Maps of slice models and the homotopy category -/

section sliceModel

open HomotopyCategory

variable {X' : SSet.{u}} {y' : X' _⦋0⦌}

/-- A homotopy $`T : a \longrightarrow b` of maps $`X_{/y} \longrightarrow X'_{/y'}` lying over a
homotopy $`H : l \longrightarrow l'` gives at the cone vertex an edge of $`X'_{/y'}` lying over the
component of {lean}`H` at {lean}`y`, so a factorization of classes in the homotopy category. -/
lemma homMk_eq_of_homotopy {l l' : X ⟶ X'} (H : Homotopy l l')
    {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'} (T : Homotopy a b)
    (hT : T.h ≫ sliceModelπ X' y' = sliceModelπ X y ▷ Δ[1] ≫ H.h)
    {s₀ : (X'.rightMappingSpace (l.app _ y) y' : SSet.{u}) _⦋0⦌}
    {s₁ : (X'.rightMappingSpace (l'.app _ y) y' : SSet.{u}) _⦋0⦌}
    (h₀ : (toSliceModel _ _).app _ s₀ = a.app _ (sliceModelVertex y))
    (h₁ : (toSliceModel _ _).app _ s₁ = b.app _ (sliceModelVertex y))
    (e : Edge (l.app _ y) (l'.app _ y))
    (he : e.edge = yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ H.h)) :
    homMk (obj₀Equiv s₀) = homMk e ≫ homMk (obj₀Equiv s₁) := by
  have t₀ : ι₀ ≫ T.h = a := T.h₀
  have t₁ : ι₁ ≫ T.h = b := T.h₁
  let E : Edge ((toSliceModel _ _).app _ s₀) ((toSliceModel _ _).app _ s₁) :=
    Edge.mk (T.h.app _ (verticalEdge (sliceModelVertex y)))
      (by rw [← δ_naturality_apply, δ_one_verticalEdge, ← NatTrans.comp_app_apply, t₀, h₀])
      (by rw [← δ_naturality_apply, δ_zero_verticalEdge, ← NatTrans.comp_app_apply, t₁, h₁])
  refine homMk_eq_homMk_comp_homMk E e ?_
  simp only [E, Edge.mk_edge]
  rw [he, yonedaEquiv_comp, yonedaEquiv_lift_const_id, ← NatTrans.comp_app_apply,
    hT, NatTrans.comp_app_apply, whiskerRight_app_verticalEdge, sliceModelπ_app_sliceModelVertex]

/-- Two maps $`X_{/y} \longrightarrow X'_{/y'}` over the same map whose values at the cone vertex
have the same class in the homotopy category are homotopic over that map. -/
lemma exists_homotopy_of_homMk_eq [X'.Quasicategory] {x' : X' _⦋0⦌}
    {u : (sliceModel X y : SSet.{u}) ⟶ X'} {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'}
    (ha : a ≫ sliceModelπ X' y' = u) (hb : b ≫ sliceModelπ X' y' = u)
    (hu : u.app _ (sliceModelVertex y) = x') {s₀ s₁ : (X'.rightMappingSpace x' y' : SSet.{u}) _⦋0⦌}
    (h₀ : (toSliceModel _ _).app _ s₀ = a.app _ (sliceModelVertex y))
    (h₁ : (toSliceModel _ _).app _ s₁ = b.app _ (sliceModelVertex y))
    (h : homMk (obj₀Equiv s₀) = homMk (obj₀Equiv s₁)) :
    ∃ H : Homotopy a b, H.h ≫ sliceModelπ X' y' = fst _ _ ≫ u := by
  obtain ⟨E, hE⟩ := exists_edge_toSliceModel_of_homMk_eq h
  exact sliceModel.exists_homotopy_of_edge (sliceModelπ X' y') ha hb (E.ofEq h₀ h₁)
    (hE.trans (by rw [hu]))

/-- *Postcomposition with an edge as a map of slices.* For an edge
$`\varepsilon : z \longrightarrow y` of a quasicategory, there is a map
$`X_{/z} \longrightarrow X_{/y}` over {lean}`X` sending the identity of {lean}`z` to a vertex in the
class of {lean}`ε`. -/
lemma exists_sliceModel_postcomp [X.Quasicategory] {z : X _⦋0⦌} (ε : Edge z y) :
    ∃ (κ : (sliceModel X z : SSet.{u}) ⟶ sliceModel X y)
      (s : (X.rightMappingSpace z y : SSet.{u}) _⦋0⦌),
      κ ≫ sliceModelπ X y = sliceModelπ X z ≫ 𝟙 X ∧
        (toSliceModel z y).app _ s = κ.app _ (sliceModelVertex z) ∧
        homMk (obj₀Equiv s) = homMk ε := by
  obtain ⟨κ, E, hκ, hE⟩ := sliceModel.exists_comp_eq_of_mem_fiber (sliceModelπ X y)
    (sliceModelπ X z) ((toSliceModel z y).app _ (obj₀Equiv.symm ε))
    (by rw [sliceModelπ_app_toSliceModel_app, sliceModelπ_app_sliceModelVertex])
  have hz : (sliceModelπ X y).app _ (κ.app _ (sliceModelVertex z)) = z := by
    rw [← NatTrans.comp_app_apply, hκ, sliceModelπ_app_sliceModelVertex]
  obtain ⟨s, hs⟩ := exists_toSliceModel_app_eq _ hz
  refine ⟨κ, s, by rw [hκ, Category.comp_id], hs, ?_⟩
  have := homMk_eq_homMk_comp_homMk (E.ofEq hs.symm rfl) (Edge.id z)
    (hE.trans (by rw [sliceModelπ_app_sliceModelVertex, Edge.id_edge]))
  rw [this, homMk_id, Category.id_comp, Equiv.apply_symm_apply]

/-- A homotopy of maps of slice models over maps of simplicial sets restricts to a homotopy of
the maps induced on right mapping spaces, after their inclusions into the slice model. -/
noncomputable def homotopyFiberMap {l l' : X ⟶ X'}
    {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'}
    (ha : a ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l)
    (hb : b ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l') (T : Homotopy a b) (x : X _⦋0⦌) :
    Homotopy (fiberMap x a l ha ≫ toSliceModel _ _) (fiberMap x b l' hb ≫ toSliceModel _ _) :=
  Homotopy.mk' (toSliceModel x y ▷ Δ[1] ≫ T.h)
    (by rw [ι₀_comp_assoc, fiberMap_toSliceModel]; exact congrArg _ T.h₀)
    (by rw [ι₁_comp_assoc, fiberMap_toSliceModel]; exact congrArg _ T.h₁)

/-- The homotopy {name}`homotopyFiberMap` is the restriction of the homotopy of maps of slice
models. -/
@[simp]
lemma homotopyFiberMap_h {l l' : X ⟶ X'}
    {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'}
    (ha : a ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l)
    (hb : b ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l') (T : Homotopy a b) (x : X _⦋0⦌) :
    (homotopyFiberMap ha hb T x).h = toSliceModel x y ▷ Δ[1] ≫ T.h := by
  rw [homotopyFiberMap, Homotopy.mk'_h]

end sliceModel

end rightMappingSpace

end SSet
