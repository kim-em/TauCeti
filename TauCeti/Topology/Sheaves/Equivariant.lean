/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Geometry.RingedSpace.PresheafedSpace
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Functors
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct images of equivariant presheaves

Let a group $`\Gamma` act on a space $`X` together with a presheaf $`Q`, as a functor
$`E : \operatorname{SingleObj}(\Gamma) \longrightarrow \operatorname{PresheafedSpace}(A)`: each
$`g \in \Gamma` acts by a homeomorphism $`g : X \longrightarrow X` and a coefficient morphism
$`Q \longrightarrow g_* Q`, compatibly with composition. This is a $`\Gamma`-equivariant presheaf on
$`X`. Let $`\pi : X \longrightarrow Y` be invariant, $`g \gg \pi = \pi` for every $`g`, for instance
the quotient map $`X \longrightarrow X/\Gamma`. Then $`\Gamma` acts on the direct image $`\pi_* Q`,
where $`g` acts on the sections $`Q(\pi^{-1} V)` over the invariant open $`\pi^{-1} V` by the
coefficient morphism of $`g^{-1}` ({forward}`TauCeti.Topology.pushforwardAction`).

Mathlib's
{name (scope := "Mathlib.Geometry.RingedSpace.PresheafedSpace.HasColimits")}`AlgebraicGeometry.PresheafedSpace.pushforwardDiagramToColimit`
builds the same direct images, valued in the opposite category, for the colimit of the underlying
spaces only; here $`\pi` is any invariant map.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)
  {Y : TopCat.{u}} (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)

/-- *The action of a group on a direct image.* For an action {lean}`E` of {lean}`Γ` on a space $`X`
with a presheaf $`Q`, given by homeomorphisms $`g : X \longrightarrow X` with coefficient morphisms
$`Q \longrightarrow g_* Q`, and a map $`\pi : X \longrightarrow Y` with $`g \gg \pi = \pi` for every
$`g`, the element $`g` acts on $`\pi_* Q`, whose sections over $`V` are those of $`Q` over the
invariant open $`\pi^{-1} V`, by the coefficient morphism $`Q \longrightarrow (g^{-1})_* Q` of
$`g^{-1}`, followed by the identification $`\pi_* (g^{-1})_* Q = (g^{-1} \gg \pi)_* Q = \pi_* Q`. -/
@[expose, simps]
def pushforwardAction : SingleObj Γ ⥤ Y.Presheaf A where
  obj _ := (TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf
  map g := (TopCat.Presheaf.pushforward A π).map
      (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c ≫
    (TopCat.Presheaf.Pushforward.comp _ π _).inv ≫
    (TopCat.Presheaf.pushforwardEq
      (hπ (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)) _).hom
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    ext V
    rw [TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app, IsIso.inv_id,
      PresheafedSpace.congr_app (E.map_id _), PresheafedSpace.id_c_app, NatTrans.id_app]
    -- morphisms of opens are unique, so the three restrictions compose to the identity
    exact (Functor.comp_map_comp_map_eq_self _ _ _).trans (Functor.map_eq_id _ _)
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    ext V
    rw [TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app, NatTrans.comp_app,
      TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app,
      TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app]
    have h : E.map (inv (f ≫ g)) = E.map (inv g) ≫ E.map (inv f) := by
      rw [IsIso.inv_comp, E.map_comp]
    rw [PresheafedSpace.congr_app h, PresheafedSpace.comp_c_app]
    -- move the coefficient morphism of `g⁻¹` past the restriction by naturality
    simp only [TopCat.Presheaf.pushforward_obj_obj, Functor.op_obj, PresheafedSpace.comp_base,
      Opens.map_comp_obj, Category.assoc, NatTrans.naturality_assoc,
      TopCat.Presheaf.pushforward_obj_map]
    -- morphisms of opens are unique, so the remaining restrictions agree
    exact congrArg (_ ≫ _ ≫ ·) (Functor.map_comp_map_eq_map_comp_map _ _ _ _ _)

/-- The action on the direct image on sections: {lean}`g` acts on $`Q(\pi^{-1} V)` by the
coefficient morphism of $`g^{-1}`, followed by the restriction along
$`\pi^{-1} V = g^{-1}(\pi^{-1} V)`. -/
theorem pushforwardAction_map_app (g : SingleObj.star Γ ⟶ SingleObj.star Γ) (V : (Opens Y)ᵒᵖ) :
    ((pushforwardAction E π hπ).map g).app V =
      (E.map (inv g)).c.app (op ((Opens.map π).obj V.unop)) ≫
        (E.obj (SingleObj.star Γ)).presheaf.map
          (eqToHom (congrArg (fun f ↦ (Opens.map f).op.obj V) (hπ (inv g)))) := by
  rw [pushforwardAction_map, TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app]

end TauCeti.Topology
