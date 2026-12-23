/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.FieldExtension
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Iso
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual graph of a pointed prestable curve

Over a separably closed field $`K`, the dual graph {name}`AlgebraicGeometry.Scheme.dualGraph` of a
prestable curve records the irreducible components of its normalization, their genera and the
branches over the nodes, and places markings at given points of the smooth locus. For a pointed
prestable curve over $`K`, the markings are the values of its sections at the point of
$`\operatorname{Spec} K` ({name}`TauCeti.AlgebraicGeometry.PointedPrestableFamily.markingPoint`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraph`: the dual graph of a pointed
  prestable curve over a separably closed field, with its markings.
* {forward}`TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphIsoOfIso`: the isomorphism of
  dual graphs induced by an isomorphism of pointed prestable curves.
* {forward}`TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphPullbackIso`: the isomorphism
  of the dual graphs of a pointed prestable curve over an algebraically closed field and of its
  extension of scalars to a separably closed field.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraph_reindex`: reindexing the
  markings of the curve reindexes the markings of its dual graph.

In the namespace {name}`TauCeti.AlgebraicGeometry.PointedPrestableFamily`:

* {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.coe_dualGraphVertexEquiv_dualGraphIsoOfIso_vertexEquiv)}`coe_dualGraphVertexEquiv_dualGraphIsoOfIso_vertexEquiv`:
  the isomorphism of dual graphs carries a component of the blowup to its image under the induced
  isomorphism of blowups.
* {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.image_blowupToBase_comp_dualGraphIsoOfIso_vertexEquiv)}`image_blowupToBase_comp_dualGraphIsoOfIso_vertexEquiv`:
  it therefore matches the images of the components in the curves.
* {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphEdgeEquiv_dualGraphIsoOfIso_edgeEquiv)}`dualGraphEdgeEquiv_dualGraphIsoOfIso_edgeEquiv`:
  the isomorphism of dual graphs carries a node to its image under the map of total spaces.
* {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphIsoOfIso_refl)}`dualGraphIsoOfIso_refl`,
  {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphIsoOfIso_symm)}`dualGraphIsoOfIso_symm`
  and
  {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphIsoOfIso_trans)}`dualGraphIsoOfIso_trans`:
  the construction is compatible with identities, inverses and composites.
* {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphPullbackIso_vertexEquiv_coe)}`dualGraphPullbackIso_vertexEquiv_coe`
  and
  {forward (full := TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphPullbackIso_edgeEquiv_apply)}`dualGraphPullbackIso_edgeEquiv_apply`:
  under extension of scalars, components correspond by preimage under the induced map of blowups and
  nodes by image.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace PointedPrestableFamily

variable {K : Type u} [Field K] {m n : ℕ} (P : PointedPrestableFamily (Spec (.of K)) n)

/-- The *dual graph* of a pointed prestable curve over a separably closed field: the dual graph
{name}`AlgebraicGeometry.Scheme.dualGraph` of its total space, with the $`i`th marking at the point
of the $`i`th section. -/
abbrev dualGraph [IsSepClosed K] : DualGraph.{u} (Fin n) :=
  P.total.dualGraph P.markingPoint

/-- The dual graph of a reindexed pointed prestable curve is the dual graph with reindexed
markings. -/
@[simp]
theorem dualGraph_reindex [IsSepClosed K] (e : Fin m ↪ Fin n) :
    (P.reindex e).dualGraph = P.dualGraph.reindex e := by
  rw [dualGraph, show (P.reindex e).markingPoint = P.markingPoint ∘ e from
    funext (P.markingPoint_reindex e)]
  exact P.total.dualGraph_comp P.markingPoint e

/-- An isomorphism of pointed prestable curves over a separably closed field induces an isomorphism
of their dual graphs: the isomorphism {name}`AlgebraicGeometry.Scheme.dualGraphIsoOfIso` induced by
the isomorphism of total spaces, which lies over $`\operatorname{Spec} K` and matches the markings.
-/
def dualGraphIsoOfIso [IsSepClosed K] {P Q : PointedPrestableFamily (Spec (.of K)) n}
    (e : P ≅ Q) : P.dualGraph.Iso Q.dualGraph :=
  Scheme.dualGraphIsoOfIso (K := K) (X := P.total) (Y := Q.total)
    ((Over.forget _).mapIso (toOver.mapIso e)) (Over.w (toOver.map e.hom)) _ _
    e.hom.hom_markingPoint

/-- The isomorphism of dual graphs carries a component of the blowup of the total space of {lean}`P`
to its image under the induced isomorphism of blowups. -/
@[simp]
theorem coe_dualGraphVertexEquiv_dualGraphIsoOfIso_vertexEquiv [IsSepClosed K]
    {P Q : PointedPrestableFamily (Spec (.of K)) n} (e : P ≅ Q) (v : P.dualGraph.Vertex) :
    (Q.total.dualGraphVertexEquiv Q.markingPoint ((dualGraphIsoOfIso e).vertexEquiv v) :
        Set (Q.total.singularLocus K).blowup) =
      (Scheme.singularLocusBlowupIso (R := K) (X := P.total) (Y := Q.total)
          ((Over.forget _).mapIso (toOver.mapIso e)) (Over.w (toOver.map e.hom))).hom ''
        (P.total.dualGraphVertexEquiv P.markingPoint v) :=
  Scheme.coe_dualGraphVertexEquiv_dualGraphIsoOfIso_vertexEquiv ..

/-- The image of the component of the blowup of the total space of {lean}`Q` corresponding to a
vertex {lean}`v`, under the blowup morphism followed by a morphism {lean}`f` out of the total space,
is the image of the component {lean}`v` of the blowup of the total space of {lean}`P` under the
blowup morphism followed by the map of total spaces {lean}`e.hom.hom` and {lean}`f`. -/
theorem image_blowupToBase_comp_dualGraphIsoOfIso_vertexEquiv [IsSepClosed K]
    {P Q : PointedPrestableFamily (Spec (.of K)) n} (e : P ≅ Q) {Z : Scheme.{u}}
    (f : Q.total ⟶ Z) (v : P.dualGraph.Vertex) :
    ((Q.total.singularLocus K).blowupToBase ≫ f) ''
        (Q.total.dualGraphVertexEquiv Q.markingPoint ((dualGraphIsoOfIso e).vertexEquiv v) :
          Set (Q.total.singularLocus K).blowup) =
      ((P.total.singularLocus K).blowupToBase ≫ e.hom.hom ≫ f) ''
        (P.total.dualGraphVertexEquiv P.markingPoint v : Set (P.total.singularLocus K).blowup) :=
  Scheme.image_blowupToBase_comp_dualGraphIsoOfIso_vertexEquiv ..

/-- The isomorphism of dual graphs carries a node of the total space of {lean}`P` to its image under
the map of total spaces {lean}`e.hom.hom`. -/
@[simp]
theorem dualGraphEdgeEquiv_dualGraphIsoOfIso_edgeEquiv [IsSepClosed K]
    {P Q : PointedPrestableFamily (Spec (.of K)) n} (e : P ≅ Q) (x : P.dualGraph.Edge) :
    (Q.total.dualGraphEdgeEquiv Q.markingPoint ((dualGraphIsoOfIso e).edgeEquiv x) : Q.total) =
      e.hom.hom (P.total.dualGraphEdgeEquiv P.markingPoint x) :=
  Scheme.dualGraphEdgeEquiv_dualGraphIsoOfIso_edgeEquiv ..

/-- The isomorphism of dual graphs induced by the identity is the identity. -/
@[simp]
theorem dualGraphIsoOfIso_refl [IsSepClosed K] :
    dualGraphIsoOfIso (Iso.refl P) = DualGraph.Iso.refl _ :=
  Scheme.dualGraphIsoOfIso_refl ..

/-- The isomorphism of dual graphs induced by the inverse isomorphism is the inverse. -/
theorem dualGraphIsoOfIso_symm [IsSepClosed K] {P Q : PointedPrestableFamily (Spec (.of K)) n}
    (e : P ≅ Q) : dualGraphIsoOfIso e.symm = (dualGraphIsoOfIso e).symm :=
  Scheme.dualGraphIsoOfIso_symm (K := K) (X := P.total) (Y := Q.total)
    ((Over.forget _).mapIso (toOver.mapIso e))
    (Over.w (toOver.map e.hom)) _ _ e.hom.hom_markingPoint

/-- The isomorphism of dual graphs induced by a composite of isomorphisms is the composite. -/
theorem dualGraphIsoOfIso_trans [IsSepClosed K] {P Q R : PointedPrestableFamily (Spec (.of K)) n}
    (e : P ≅ Q) (e' : Q ≅ R) :
    dualGraphIsoOfIso (e ≪≫ e') = (dualGraphIsoOfIso e).trans (dualGraphIsoOfIso e') :=
  Scheme.dualGraphIsoOfIso_trans (K := K) (X := P.total) (Y := Q.total) (Z := R.total)
    ((Over.forget _).mapIso (toOver.mapIso e))
    (Over.w (toOver.map e.hom)) _ _ e.hom.hom_markingPoint
    ((Over.forget _).mapIso (toOver.mapIso e')) (Over.w (toOver.map e'.hom)) _
    e'.hom.hom_markingPoint

section FieldExtension

variable [IsAlgClosed K] (L : Type u) [Field L] [Algebra K L] [IsSepClosed L]

/-- *The marked dual graph is invariant under extension of an algebraically closed field.* The
base change of a pointed prestable curve over an algebraically closed field {lean}`K` to a separably
closed field {lean}`L` has the same marked dual graph: components correspond by preimage under the
induced map of blowups, nodes by image, and the markings by image. -/
def dualGraphPullbackIso :
    (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Iso P.dualGraph :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking _ _ fun i ↦
    P.pullback_fst_markingPoint L i

/-- The vertex map of {name}`dualGraphPullbackIso` identifies components of the blowups by preimage
under the induced map of blowups. -/
@[simp]
theorem dualGraphPullbackIso_vertexEquiv_coe
    (w : (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Vertex) :
    ((P.total.singularLocus K).blowupMapOfEq
        (Scheme.singularLocus_eq_comap_of_isPullback (P.isPullback_pullback_scalarMap L))) ⁻¹'
      (P.total.dualGraphVertexEquiv P.markingPoint
        ((P.dualGraphPullbackIso L).vertexEquiv w)).val =
        ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).total.dualGraphVertexEquiv
          (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).markingPoint w).val :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking_vertexEquiv_coe _ _ _ w

/-- The edge map of {name}`dualGraphPullbackIso` sends a node to its image under the first
projection of the base change. -/
@[simp]
theorem dualGraphPullbackIso_edgeEquiv_apply
    (y : (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Edge) :
    (P.total.dualGraphEdgeEquiv P.markingPoint ((P.dualGraphPullbackIso L).edgeEquiv y) :
        P.total) =
      Limits.pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).total.dualGraphEdgeEquiv
          (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).markingPoint y).val :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking_edgeEquiv_apply _ _ _ y

end FieldExtension

end PointedPrestableFamily

end TauCeti.AlgebraicGeometry
