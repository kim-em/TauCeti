/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Op
import scripts.DocRoles

set_option doc.verso true

/-!
# The classifying space of the opposite category

The classifying space $`B(C^{\mathrm{op}})` of the opposite of a category $`C` is canonically
homeomorphic to $`BC` ({forward}`TauCeti.CategoryTheory.classifyingSpace.opHomeomorph`). A string of
composable arrows of $`C^{\mathrm{op}}` is the reversed string of composable arrows of $`C`
({name}`CategoryTheory.nerve.opIso`), and the homeomorphism sends the point of such a string with
barycentric coordinates $`w` to the point of the reversed string with the reversed coordinates
({name}`SSet.toTopOpIso`). No functor between $`C` and $`C^{\mathrm{op}}` is involved. The
homeomorphism

* sends the vertex $`[\operatorname{op} X]` to the vertex $`[X]`
  ({forward (full := TauCeti.CategoryTheory.classifyingSpace.opHomeomorph_vertex)}`classifyingSpace.opHomeomorph_vertex`);
* sends the edge path of $`f^{\mathrm{op}}` to the edge path of $`f` traversed backwards
  ({forward (full := TauCeti.CategoryTheory.classifyingSpace.opHomeomorph_edge)}`classifyingSpace.opHomeomorph_edge`,
  {forward (full := TauCeti.CategoryTheory.classifyingSpace.opHomeomorph_symm_edge)}`classifyingSpace.opHomeomorph_symm_edge`);
* is natural in functors: it intertwines $`B(F^{\mathrm{op}})` with $`BF`
  ({forward (full := TauCeti.CategoryTheory.classifyingSpace.opHomeomorph_classifyingSpaceMap_op)}`classifyingSpace.opHomeomorph_classifyingSpaceMap_op`).

This lets statements about classifying spaces proved for one variance, such as the contractibility
of comma categories over an object, be transported to the dual variance.

## References

* D. Quillen, _Higher algebraic K-theory: I_, Lecture Notes in Math. 341 (1973), §1, formula (3),
  p. 91.
* C. A. Weibel, _The K-book_, Grad. Stud. Math. 145 (2013), Chapter IV, p. IV.25.
-/

public section

open CategoryTheory Opposite Simplicial Convexity

universe v u

namespace TauCeti.CategoryTheory.classifyingSpace

variable (C : Type u) [Category.{v} C]

/-- The classifying space of the opposite $`C^{\mathrm{op}}` of a category is homeomorphic to the
classifying space of {lean}`C`: a point of the realized string of composable arrows $`G` of
$`C^{\mathrm{op}}` with barycentric coordinates $`w` corresponds to the point of the reversed string
of arrows of {lean}`C` with the reversed coordinates. -/
noncomputable def opHomeomorph : classifyingSpace Cᵒᵖ ≃ₜ classifyingSpace C :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (nerve.opIso C) ≪≫ SSet.toTopOpIso (nerve C))

variable {C}

/-- The homeomorphism $`B(C^{\mathrm{op}}) \simeq_{\mathrm{t}} BC` is the realization of
{lean}`nerve.opIso C` followed by the homeomorphism {lean}`SSet.toTopOpIso (nerve C)`. -/
lemma opHomeomorph_apply (p : classifyingSpace Cᵒᵖ) :
    opHomeomorph C p = (SSet.toTopOpIso (nerve C)).hom (SSet.toTop.map (nerve.opIso C).hom p) := by
  rw [opHomeomorph, TopCat.homeoOfIso_apply, Iso.trans_hom, Functor.mapIso_hom,
    ConcreteCategory.comp_apply]

/-- The realization of {lean}`nerve.opIso C` carries the edge path of the opposite {lean}`f.op` of
an arrow to the path of the opposite edge of {lean}`nerve.edgeMk f`. -/
lemma toTop_map_opIso_hom_edge {X Y : C} (f : X ⟶ Y) (t : unitInterval) :
    SSet.toTop.map (nerve.opIso C).hom (edge f.op t) =
      (SSet.Edge.opEquiv (nerve.edgeMk f)).toTopPath t := by
  rw [edge_eq_toTopPath]
  -- `rw` cannot unfold the edge path here: its endpoints are typed as composable arrows, so the
  -- motive is not type correct.
  refine (congrArg _ ((nerve.edgeMk f.op).toTopPath_apply t)).trans ?_
  rw [SSet.toTop_map_toTopObjMk, SSet.Edge.toTopPath_apply]
  exact congrArg (SSet.toTopObjMk · _)
    (((nerve C).opObjEquiv.eq_symm_apply.2 (nerve.opIso_hom_app_edgeMk_edge C f)).trans
      (SSet.Edge.opEquiv_edge _).symm)

/-- The homeomorphism $`B(C^{\mathrm{op}}) \simeq_{\mathrm{t}} BC` sends the point of a string
{lean}`G` of composable arrows of $`C^{\mathrm{op}}` with barycentric coordinates {lean}`w` to the
point of the reversed string of arrows of {lean}`C` with the reversed coordinates. -/
@[simp]
lemma opHomeomorph_toTopObjMk {n : ℕ} (G : (nerve Cᵒᵖ) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    opHomeomorph C (SSet.toTopObjMk G w) =
      SSet.toTopObjMk ((nerve C).opObjEquiv ((nerve.opIso C).hom.app _ G)) (w.map Fin.rev) := by
  rw [opHomeomorph_apply, SSet.toTop_map_toTopObjMk, SSet.toTopOpIso_hom_toTopObjMk]

/-- The inverse homeomorphism $`BC \simeq_{\mathrm{t}} B(C^{\mathrm{op}})` sends the point of a
string {lean}`G` of composable arrows of {lean}`C` with barycentric coordinates {lean}`w` to the
point of the reversed string of arrows of $`C^{\mathrm{op}}` with the reversed coordinates. -/
@[simp]
lemma opHomeomorph_symm_toTopObjMk {n : ℕ} (G : (nerve C) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (opHomeomorph C).symm (SSet.toTopObjMk G w) =
      SSet.toTopObjMk ((nerve.opIso C).inv.app _ ((nerve C).opObjEquiv.symm G))
        (w.map Fin.rev) := by
  rw [Homeomorph.symm_apply_eq, opHomeomorph_toTopObjMk, Iso.inv_hom_id_app_apply,
    Equiv.apply_symm_apply, StdSimplex.map_finRev_map_finRev]

/-- The homeomorphism $`B(C^{\mathrm{op}}) \simeq_{\mathrm{t}} BC` sends the vertex {lean}`[op X]`
to the vertex $`[X]`. -/
@[simp]
lemma opHomeomorph_vertex (X : C) : opHomeomorph C (vertex (op X)) = vertex X := by
  rw [opHomeomorph_apply]
  refine (congrArg (SSet.toTopOpIso (nerve C)).hom (SSet.toTop_map_toTopPoint _ _)).trans ?_
  rw [nerve.opIso_hom_app_nerveEquiv_symm, SSet.toTopOpIso_hom_toTopPoint]
  exact congrArg SSet.toTopPoint ((nerve C).opObjEquiv.apply_symm_apply _)

/-- The inverse homeomorphism $`BC \simeq_{\mathrm{t}} B(C^{\mathrm{op}})` sends the vertex $`[X]`
to the vertex {lean}`[op X]`.
-/
@[simp]
lemma opHomeomorph_symm_vertex (X : C) : (opHomeomorph C).symm (vertex X) = vertex (op X) :=
  (opHomeomorph C).symm_apply_eq.2 (opHomeomorph_vertex X).symm

/-- The homeomorphism $`B(C^{\mathrm{op}}) \simeq_{\mathrm{t}} BC` sends the edge path of the
opposite {lean}`f.op` of an arrow to the edge path of {lean}`f` traversed backwards. -/
@[simp]
lemma opHomeomorph_edge {X Y : C} (f : X ⟶ Y) (t : unitInterval) :
    opHomeomorph C (edge f.op t) = (edge f).symm t := by
  rw [opHomeomorph_apply, toTop_map_opIso_hom_edge, edge_eq_toTopPath]
  exact SSet.toTopOpIso_hom_opEquiv_toTopPath _ (nerve.edgeMk f) t

/-- The inverse homeomorphism $`BC \simeq_{\mathrm{t}} B(C^{\mathrm{op}})` sends the edge path of an
arrow {lean}`f` to the edge path of its opposite {lean}`f.op` traversed backwards. -/
@[simp]
lemma opHomeomorph_symm_edge {X Y : C} (f : X ⟶ Y) (t : unitInterval) :
    (opHomeomorph C).symm (edge f t) = (edge f.op).symm t := by
  rw [Homeomorph.symm_apply_eq, _root_.Path.symm_apply, Function.comp_apply, opHomeomorph_edge,
    _root_.Path.symm_apply, Function.comp_apply, unitInterval.symm_symm]

variable {D : Type u} [Category.{v} D]

/-- The homeomorphisms $`B(C^{\mathrm{op}}) \simeq_{\mathrm{t}} BC` are natural in functors: they
intertwine the classifying space of the opposite {lean}`F.op` of a functor with the classifying
space of {lean}`F`. -/
lemma opHomeomorph_classifyingSpaceMap_op (F : C ⥤ D) (p : classifyingSpace Cᵒᵖ) :
    opHomeomorph D (F.op.classifyingSpaceMap p) = F.classifyingSpaceMap (opHomeomorph C p) := by
  simp only [opHomeomorph_apply, ← ConcreteCategory.comp_apply, Category.assoc,
    ← SSet.toTopOpIso_hom_naturality, ← SSet.toTop.map_comp_assoc, nerve.opIso_hom_naturality]

end TauCeti.CategoryTheory.classifyingSpace
