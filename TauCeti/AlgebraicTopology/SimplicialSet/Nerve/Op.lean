/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.CategoryTheory.EqToHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The nerve of the opposite category

The nerve of the opposite category $`C^{\mathrm{op}}` is the opposite of the nerve of $`C`
({forward}`CategoryTheory.nerve.opIso`): an $`n`-simplex of
$`\operatorname{nerve}(C^{\mathrm{op}})`, a sequence of $`n` composable morphisms of
$`C^{\mathrm{op}}`, is the same as the reversed sequence of composable morphisms of $`C`, which is
an $`n`-simplex of $`\operatorname{nerve}(C)^{\mathrm{op}}`. On simplices it is given by Mathlib's
equivalence {name}`CategoryTheory.ComposableArrows.opEquivalence`. This isomorphism transports
results about terminal vertices of nerves to results about initial vertices of nerves by duality.

## Main definitions

* {forward}`CategoryTheory.nerve.opIso` $`C`: the isomorphism
  $`\operatorname{nerve}(C^{\mathrm{op}}) \cong \operatorname{nerve}(C)^{\mathrm{op}}`.

## Main results

* {forward}`CategoryTheory.nerve.opIso_hom_app_obj`: the vertex $`i` of the image of a simplex $`G`
  of $`\operatorname{nerve}(C^{\mathrm{op}})` is the vertex $`\operatorname{rev}(i)` of $`G`.
* {forward}`CategoryTheory.nerve.opIso_hom_app_map`: the arrow $`i \longrightarrow j` of the image
  of a simplex $`G` of $`\operatorname{nerve}(C^{\mathrm{op}})` is the opposite of the arrow
  $`\operatorname{rev}(j) \longrightarrow \operatorname{rev}(i)` of $`G`.
* {forward}`CategoryTheory.nerve.opIso_inv_app_obj` and
  {forward}`CategoryTheory.nerve.opIso_inv_app_map`: the same descriptions for the inverse
  isomorphism.
* {forward}`CategoryTheory.nerve.opIso_hom_app_nerveEquiv_symm`: on vertices, the isomorphism is the
  identification of the objects of $`C^{\mathrm{op}}` with those of $`C`.
* {forward}`CategoryTheory.nerve.opIso_hom_app_edgeMk_edge`: on edges, it sends the $`1`-simplex
  $`f^{\mathrm{op}}` of $`\operatorname{nerve}(C^{\mathrm{op}})` to the $`1`-simplex $`f` of
  $`\operatorname{nerve}(C)`.
* {forward}`CategoryTheory.nerve.opIso_hom_naturality`: the isomorphism is natural in functors.
-/

public section

open CategoryTheory Opposite Simplicial

universe v u

namespace CategoryTheory.nerve

variable (C : Type u) [Category.{v} C]

/-- The nerve of the opposite category is the opposite of the nerve: an $`n`-simplex of
{lean}`nerve Cᵒᵖ`, a sequence of composable morphisms of $`C^{\mathrm{op}}`, is the reversed
sequence of composable morphisms of {lean}`C`. -/
noncomputable def opIso : nerve Cᵒᵖ ≅ (nerve C).op :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun G := ((ComposableArrows.opEquivalence C _).inverse.obj G).unop
      invFun F := (ComposableArrows.opEquivalence C _).functor.obj (op F)
      -- Reversing the vertices twice is the identity, up to `Fin.rev_rev`.
      left_inv G := ComposableArrows.ext (fun i ↦ congrArg G.obj (Fin.rev_rev i))
        (fun _ _ ↦ Functor.map_homOfLE_eq G (Fin.rev_rev _) (Fin.rev_rev _) _)
      right_inv F := ComposableArrows.ext (fun i ↦ congrArg F.obj (Fin.rev_rev i))
        (fun _ _ ↦ Functor.map_homOfLE_eq F (Fin.rev_rev _) (Fin.rev_rev _) _) })
    (fun _ ↦ by
      ext G
      -- The simplicial operators of `(nerve C)ᵒᵖ` act through `SimplexCategory.rev`, which
      -- conjugates by `Fin.rev`.
      exact ComposableArrows.ext (fun i ↦ congrArg (fun j ↦ unop (G.obj j)) (Fin.rev_rev _).symm)
        (fun _ _ ↦ Functor.unop_map_homOfLE_eq G (Fin.rev_rev _).symm (Fin.rev_rev _).symm _))

/-- The vertex {lean}`i` of the image under {name}`opIso` of a simplex {lean}`G` of
{lean}`nerve Cᵒᵖ` is the vertex {lean}`i.rev` of {lean}`G`. -/
@[simp]
lemma opIso_hom_app_obj {n : ℕ} (G : (nerve Cᵒᵖ) _⦋n⦌) (i : Fin (n + 1)) :
    ((nerve C).opObjEquiv ((opIso C).hom.app _ G)).obj i = unop (G.obj i.rev) :=
  (rfl)

/-- The arrow $`i \longrightarrow j` of the image under {name}`opIso` of a simplex {lean}`G` of
{lean}`nerve Cᵒᵖ` is the opposite of the arrow {lean}`j.rev ⟶ i.rev` of {lean}`G`. -/
@[simp]
lemma opIso_hom_app_map {n : ℕ} (G : (nerve Cᵒᵖ) _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    ((nerve C).opObjEquiv ((opIso C).hom.app _ G)).map (homOfLE h) =
      eqToHom (opIso_hom_app_obj C G i) ≫ (G.map (homOfLE (Fin.rev_le_rev.2 h))).unop ≫
        eqToHom (opIso_hom_app_obj C G j).symm :=
  -- Both transports are identities once `opIso` is unfolded.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The vertex {lean}`i` of the image under {lean}`(opIso C).inv` of a simplex {lean}`F` of
$`\operatorname{nerve}(C)^{\mathrm{op}}` is the vertex {lean}`i.rev` of {lean}`F`. -/
@[simp]
lemma opIso_inv_app_obj {n : ℕ} (F : (nerve C).op _⦋n⦌) (i : Fin (n + 1)) :
    ((opIso C).inv.app _ F).obj i = op (((nerve C).opObjEquiv F).obj i.rev) :=
  (rfl)

/-- The arrow $`i \longrightarrow j` of the image under {lean}`(opIso C).inv` of a simplex {lean}`F`
of $`\operatorname{nerve}(C)^{\mathrm{op}}` is the opposite of the arrow {lean}`j.rev ⟶ i.rev` of
{lean}`F`. -/
@[simp]
lemma opIso_inv_app_map {n : ℕ} (F : (nerve C).op _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    ((opIso C).inv.app _ F).map (homOfLE h) =
      eqToHom (opIso_inv_app_obj C F i) ≫
        (((nerve C).opObjEquiv F).map (homOfLE (Fin.rev_le_rev.2 h))).op ≫
          eqToHom (opIso_inv_app_obj C F j).symm :=
  -- Both transports are identities once `opIso` is unfolded.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On vertices, {name}`opIso` is the identification of the objects of $`C^{\mathrm{op}}` with those
of {lean}`C`. -/
@[simp]
lemma opIso_hom_app_nerveEquiv_symm (x : Cᵒᵖ) :
    (opIso C).hom.app (op ⦋0⦌) (nerveEquiv.symm x) =
      (SSet.opObjEquiv (X := nerve C) (n := op ⦋0⦌)).symm (nerveEquiv.symm x.unop) :=
  ComposableArrows.ext₀ rfl

/-- On $`1`-simplices, {name}`opIso` sends the opposite {lean}`f.op` of an arrow to {lean}`f`. -/
lemma opIso_hom_app_edgeMk_edge {X Y : C} (f : X ⟶ Y) :
    (nerve C).opObjEquiv ((opIso C).hom.app (op ⦋1⦌) (edgeMk f.op).edge) = (edgeMk f).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [ComposableArrows.hom, ComposableArrows.map', opIso_hom_app_map]
  simp [edgeMk_edge]

variable {C} in
/-- The isomorphism
$`\operatorname{nerve}(C^{\mathrm{op}}) \cong \operatorname{nerve}(C)^{\mathrm{op}}` is natural in
{lean}`C`: it intertwines the nerve of the opposite {lean}`F.op` of a functor with the opposite of
the nerve of {lean}`F`. -/
@[reassoc]
lemma opIso_hom_naturality {D : Type u} [Category.{v} D] (F : C ⥤ D) :
    nerveMap F.op ≫ (opIso D).hom = (opIso C).hom ≫ SSet.opFunctor.map (nerveMap F) := by
  ext n G
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  apply (nerve D).opObjEquiv.injective
  -- Both sides send the vertex `i` of the string `G` to `F.obj (unop (G.obj i.rev))`, and its
  -- arrows to the images under `F` of the opposite arrows of `G`, up to identity transports.
  -- This is definitional: `nerveMap` postcomposes with `F` and `opIso` applies
  -- `ComposableArrows.opEquivalence`, which commute on the nose (Mathlib's
  -- `Functor.mapComposableArrowsOpIso` is `Iso.refl _`).
  exact ComposableArrows.ext (fun _ ↦ rfl)
    (fun _ _ ↦ ((Category.id_comp _).trans (Category.comp_id _)).symm)

end CategoryTheory.nerve
