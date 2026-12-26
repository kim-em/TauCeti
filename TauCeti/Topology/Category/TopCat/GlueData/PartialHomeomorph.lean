/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Topology.Category.TopCat.GlueData
public import TauCeti.Topology.Category.TopCat.GlueData.Star
public import TauCeti.Topology.ContinuousOn.ClosedGraph
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing two spaces along an open partial homeomorphism

Let $`e : Y \rightharpoonup X` be an open partial homeomorphism, from the open subset
$`\operatorname{source}(e)` of $`Y` onto the open subset $`\operatorname{target}(e)` of $`X`. Gluing
$`X` and $`Y` along $`e` identifies each point $`y` of $`\operatorname{source}(e)` with its image
$`e(y)`, and nothing else. This is the star gluing ({name}`TauCeti.starGlueData`) of the two pieces
$`X` and $`Y` about the centre $`X`, the piece $`X` attached to it by the identity and the piece
$`Y` by $`e`: {forward}`OpenPartialHomeomorph.glueData`, whose pieces are indexed by
{lean}`ULift Bool`, $`X` at {name}`true` and $`Y` at {name}`false`.

Both canonical maps are open embeddings, they jointly cover the glued space, and a point $`x` of
$`X` and a point $`y` of $`Y` have the same image exactly when $`y \in \operatorname{source}(e)` and
$`e(y) = x` ({forward}`OpenPartialHomeomorph.glueInl_eq_glueInr_iff`). Continuous maps out of the
glued space are glued from continuous maps on $`X` and $`Y` which agree along $`e`
({forward}`OpenPartialHomeomorph.glueDesc`). The glued space is Hausdorff exactly when $`X` and $`Y`
are and the graph of $`e` on its source is closed in $`Y \times X`
({forward}`OpenPartialHomeomorph.t2Space_glueData_iff`): $`e` must not converge at any point of the
frontier of its source. For the double of $`X` along an open subset $`U`, the gluing along the
identity of $`U`, this holds exactly when $`U` is closed.

Outside $`X`, the glued space is the image of the complement of the source of $`e`
({forward}`OpenPartialHomeomorph.bijOn_glueInr_compl_source`).

*Cylindrical ends.* Let $`X` be the interior of a manifold with boundary $`S`, and $`e` a collar
$`S \times \mathbb{R} \rightharpoonup X` with source $`S \times (-\infty, 0)`, the boundary sitting
at $`t = 0`. Gluing along $`e` continues the collar coordinate $`t` to all of $`\mathbb{R}`: outside
$`X`, the glued space is the end $`S \times [0, \infty)`
({forward}`OpenPartialHomeomorph.bijOn_glueInr_Ici`, stated for any linearly ordered $`R` in place
of $`\mathbb{R}`). For Hausdorff $`S`, it is Hausdorff as soon as the collar extends continuously to
$`S \times (-\infty, 0]` in a Hausdorff space containing $`X`, with the slice $`S \times \{0\}`
outside $`X` ({forward}`OpenPartialHomeomorph.t2Space_glueData_of_continuousOn`, with
$`F = S \times (-\infty, 0]`). For the collar of the boundary of a Liouville domain $`W` by the
backward Liouville flow, this is the underlying space $`W \cup (\partial W \times [0, \infty))` of
the completion of $`W`, in the logarithm $`t = \log r` of its radial coordinate $`r`.

## Main declarations

* {forward}`OpenPartialHomeomorph.glueData`: $`X` and $`Y` glued along $`e`.
* {forward}`OpenPartialHomeomorph.glueInl`, {forward}`OpenPartialHomeomorph.glueInr`: the canonical
  open embeddings of $`X` and $`Y`.
* {forward}`OpenPartialHomeomorph.glueInl_eq_glueInr_iff`: the gluing relation.
* {forward}`OpenPartialHomeomorph.glueDesc`: the continuous map out of the glued space glued from
  continuous maps on $`X` and $`Y` which agree along $`e`.
* {forward}`OpenPartialHomeomorph.range_glueInl_union_range_glueInr`: the two pieces cover the glued
  space.
* {forward}`OpenPartialHomeomorph.compl_range_glueInl`,
  {forward}`OpenPartialHomeomorph.compl_range_glueInr`: outside one piece, the glued space is the
  image of the rest of the other piece.
* {forward}`OpenPartialHomeomorph.bijOn_glueInr_compl_source`: outside $`X`, the glued space is the
  complement of the source of $`e` in $`Y`.
* {forward}`OpenPartialHomeomorph.t2Space_glueData_iff`: the Hausdorff criterion.
* {forward}`OpenPartialHomeomorph.bijOn_glueInr_Ici`: outside $`X`, a space with a cylindrical end
  $`S \times R` attached along $`S \times (-\infty, a)` is the end $`S \times [a, \infty)`.
* {forward}`OpenPartialHomeomorph.t2Space_glueData_of_continuousOn`: the glued space is Hausdorff
  when $`e` extends continuously beyond its source, for instance a collar to the boundary.

## References

* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  §2(a) (the completion of a Liouville domain).
-/

public section

open CategoryTheory TopologicalSpace Set Topology

universe u

namespace TauCeti

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (X Y) in
/-- The two pieces of a gluing of {lean}`X` and {lean}`Y`: {lean}`X` at {name}`true` and {lean}`Y`
at {name}`false`. -/
@[expose] def partialHomeomorphGluePiece : ULift.{u} Bool → Type u
  | ⟨true⟩ => X
  | ⟨false⟩ => Y

/-- The topologies of the two pieces of a gluing of {lean}`X` and {lean}`Y`. -/
instance instTopologicalSpacePartialHomeomorphGluePiece :
    ∀ i, TopologicalSpace (partialHomeomorphGluePiece X Y i)
  | ⟨true⟩ => inferInstanceAs (TopologicalSpace X)
  | ⟨false⟩ => inferInstanceAs (TopologicalSpace Y)

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (e : OpenPartialHomeomorph Y X)

/-- The attaching sets of the two pieces: all of {lean}`X`, and the source of {lean}`e` in
{lean}`Y`. -/
@[expose] def glueSource : ∀ i, Opens (partialHomeomorphGluePiece X Y i)
  | ⟨true⟩ => ⊤
  | ⟨false⟩ => ⟨e.source, e.open_source⟩

/-- The images of the attaching sets of the two pieces in {lean}`X`: all of {lean}`X`, and the
target of {lean}`e`. -/
@[expose] def glueTarget : ULift.{u} Bool → Opens X
  | ⟨true⟩ => ⊤
  | ⟨false⟩ => ⟨e.target, e.open_target⟩

/-- The attaching maps of the two pieces to {lean}`X`: the identity of {lean}`X`, and {lean}`e` from
its source onto its target. -/
@[expose] def glueMap : ∀ i, e.glueSource i ≃ₜ e.glueTarget i
  | ⟨true⟩ => Homeomorph.refl _
  | ⟨false⟩ => e.toHomeomorphSourceTarget

/-- The attaching set of the piece {lean}`X` is all of {lean}`X`. -/
@[simp] theorem glueSource_true : e.glueSource ⟨true⟩ = ⊤ := (rfl)

/-- The attaching set of the piece {lean}`Y` is the source of {lean}`e`. -/
@[simp] theorem glueSource_false : e.glueSource ⟨false⟩ = ⟨e.source, e.open_source⟩ := (rfl)

/-- The piece {lean}`X` is attached onto all of {lean}`X`. -/
@[simp] theorem glueTarget_true : e.glueTarget ⟨true⟩ = ⊤ := (rfl)

/-- The piece {lean}`Y` is attached onto the target of {lean}`e`. -/
@[simp] theorem glueTarget_false : e.glueTarget ⟨false⟩ = ⟨e.target, e.open_target⟩ := (rfl)

/-- The piece {lean}`X` is attached to {lean}`X` by the identity. -/
@[simp] theorem coe_glueMap_true_apply (x : e.glueSource ⟨true⟩) :
    (e.glueMap ⟨true⟩ x : X) = (x : partialHomeomorphGluePiece X Y ⟨true⟩) :=
  (rfl)

/-- The piece {lean}`Y` is attached to {lean}`X` by {lean}`e`. -/
@[simp] theorem coe_glueMap_false_apply (y : e.glueSource ⟨false⟩) :
    (e.glueMap ⟨false⟩ y : X) = e (y : partialHomeomorphGluePiece X Y ⟨false⟩) :=
  (rfl)

/-- *The gluing of {lean}`X` and {lean}`Y` along an open partial homeomorphism
$`e : Y \rightharpoonup X`*: every point $`y` of the source of {lean}`e` is identified with $`e(y)`.
The pieces are {lean}`X` at {name}`true` and {lean}`Y` at {name}`false`. -/
noncomputable abbrev glueData : TopCat.GlueData.{u} :=
  starGlueData e.glueMap

/-- The canonical map of {lean}`X` into the gluing along {lean}`e`. -/
noncomputable def glueInl : C(X, e.glueData.toGlueData.glued) :=
  (e.glueData.toGlueData.ι ⟨true⟩).hom

/-- The canonical map of {lean}`Y` into the gluing along {lean}`e`. -/
noncomputable def glueInr : C(Y, e.glueData.toGlueData.glued) :=
  (e.glueData.toGlueData.ι ⟨false⟩).hom

/-- The canonical map of {lean}`X` into the gluing along {lean}`e` is the canonical map of its
piece. -/
theorem coe_glueInl :
    ⇑(e.glueInl) = e.glueData.toGlueData.ι ⟨true⟩ :=
  (rfl)

/-- The canonical map of {lean}`Y` into the gluing along {lean}`e` is the canonical map of its
piece. -/
theorem coe_glueInr :
    ⇑(e.glueInr) = e.glueData.toGlueData.ι ⟨false⟩ :=
  (rfl)

/-- The canonical map of {lean}`X` into the gluing along {lean}`e` is an open embedding. -/
theorem isOpenEmbedding_glueInl : IsOpenEmbedding (e.glueInl) :=
  e.glueData.ι_isOpenEmbedding ⟨true⟩

/-- The canonical map of {lean}`Y` into the gluing along {lean}`e` is an open embedding. -/
theorem isOpenEmbedding_glueInr : IsOpenEmbedding (e.glueInr) :=
  e.glueData.ι_isOpenEmbedding ⟨false⟩

variable {e}

/-- *The gluing relation.* A point {lean}`x` of {lean}`X` and a point {lean}`y` of {lean}`Y` have
the same image in the gluing along {lean}`e` exactly when {lean}`y` lies in the source of {lean}`e`
and {lean}`e y = x`. -/
@[simp]
theorem glueInl_eq_glueInr_iff {x : X} {y : Y} :
    e.glueInl x = e.glueInr y ↔ y ∈ e.source ∧ e y = x :=
  (starGlueData_ι_eq_iff_of_ne (ψ := e.glueMap) (i := ⟨true⟩) (j := ⟨false⟩)
    (by simp) (x := x) (y := y)).trans <| by
    simp only [coe_glueMap_true_apply, coe_glueMap_false_apply]
    exact ⟨fun ⟨_, hy, h⟩ ↦ ⟨hy, h.symm⟩, fun ⟨hy, h⟩ ↦ ⟨trivial, hy, h.symm⟩⟩

/-- The gluing relation, read from the piece {lean}`Y`. -/
@[simp]
theorem glueInr_eq_glueInl_iff {x : X} {y : Y} :
    e.glueInr y = e.glueInl x ↔ y ∈ e.source ∧ e y = x :=
  eq_comm.trans glueInl_eq_glueInr_iff

/-- Distinct points of {lean}`X` stay distinct in the gluing along {lean}`e`. -/
@[simp]
theorem glueInl_inj {x x' : X} : e.glueInl x = e.glueInl x' ↔ x = x' :=
  (isOpenEmbedding_glueInl e).injective.eq_iff

/-- Distinct points of {lean}`Y` stay distinct in the gluing along {lean}`e`. -/
@[simp]
theorem glueInr_inj {y y' : Y} : e.glueInr y = e.glueInr y' ↔ y = y' :=
  (isOpenEmbedding_glueInr e).injective.eq_iff

/-- A point of the source of {lean}`e` and its image under {lean}`e` have the same image in the
gluing along {lean}`e`. -/
theorem glueInl_apply_eq_glueInr {y : Y} (hy : y ∈ e.source) :
    e.glueInl (e y) = e.glueInr y :=
  glueInl_eq_glueInr_iff.2 ⟨hy, rfl⟩

variable (e) in
/-- Every point of the gluing along {lean}`e` is the image of a point of {lean}`X` or of a point of
{lean}`Y`. -/
theorem exists_glueInl_eq_or_exists_glueInr_eq (z : e.glueData.toGlueData.glued) :
    (∃ x, e.glueInl x = z) ∨ ∃ y, e.glueInr y = z := by
  obtain ⟨⟨b⟩, w, rfl⟩ := e.glueData.ι_jointly_surjective z
  cases b
  · exact Or.inr ⟨w, rfl⟩
  · exact Or.inl ⟨w, rfl⟩

variable (e) in
/-- The images of {lean}`X` and {lean}`Y` cover the gluing along {lean}`e`. -/
theorem range_glueInl_union_range_glueInr :
    range (e.glueInl) ∪ range (e.glueInr) = univ :=
  eq_univ_of_forall (exists_glueInl_eq_or_exists_glueInr_eq e)

/-- The points of the gluing along {lean}`e` outside the image of {lean}`X` are the images of the
points of {lean}`Y` outside the source of {lean}`e`. -/
theorem compl_range_glueInl :
    (range (e.glueInl))ᶜ = e.glueInr '' e.sourceᶜ := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := exists_glueInl_eq_or_exists_glueInr_eq e z
    · exact (hz ⟨x, rfl⟩).elim
    · exact ⟨y, fun hy ↦ hz ⟨e y, glueInl_apply_eq_glueInr hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩ ⟨x, hx⟩
    exact hy (glueInl_eq_glueInr_iff.1 hx).1

/-- The points of the gluing along {lean}`e` outside the image of {lean}`Y` are the images of the
points of {lean}`X` outside the target of {lean}`e`. -/
theorem compl_range_glueInr :
    (range (e.glueInr))ᶜ = e.glueInl '' e.targetᶜ := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := exists_glueInl_eq_or_exists_glueInr_eq e z
    · refine ⟨x, fun hx ↦ hz ⟨e.symm x, ?_⟩, rfl⟩
      rw [← glueInl_apply_eq_glueInr (e.map_target hx), e.right_inv hx]
    · exact (hz ⟨y, rfl⟩).elim
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy⟩
    obtain ⟨hys, rfl⟩ := glueInl_eq_glueInr_iff.1 hy.symm
    exact hx (e.map_source hys)

variable (e) in
/-- The canonical map of {lean}`Y` is a bijection from the complement of the source of {lean}`e`
onto the complement of the image of {lean}`X` in the gluing along {lean}`e`. -/
theorem bijOn_glueInr_compl_source : BijOn e.glueInr e.sourceᶜ (range e.glueInl)ᶜ := by
  rw [compl_range_glueInl]
  exact (isOpenEmbedding_glueInr e).injective.injOn.bijOn_image

variable (e) in
/-- The canonical map of {lean}`X` is a bijection from the complement of the target of {lean}`e`
onto the complement of the image of {lean}`Y` in the gluing along {lean}`e`. -/
theorem bijOn_glueInl_compl_target : BijOn e.glueInl e.targetᶜ (range e.glueInr)ᶜ := by
  rw [compl_range_glueInr]
  exact (isOpenEmbedding_glueInl e).injective.injOn.bijOn_image

/-! ### Maps out of the gluing -/

section glueDesc

variable {Z : Type*} [TopologicalSpace Z] {f : C(X, Z)} {g : C(Y, Z)}

variable (e) in
/-- The maps {lean}`f` and {lean}`g` on the two pieces. -/
private def glueDescPiece (f : C(X, Z)) (g : C(Y, Z)) :
    ∀ i : ULift.{u} Bool, C(e.glueData.U i, Z)
  | ⟨true⟩ => f
  | ⟨false⟩ => g

/-- Maps on {lean}`X` and {lean}`Y` which agree along {lean}`e` agree on points identified in the
gluing. -/
private theorem glueDescPiece_eq_of_ι_eq (h : ∀ y ∈ e.source, f (e y) = g y)
    {i j : ULift.{u} Bool} {a : e.glueData.U i} {b : e.glueData.U j}
    (hab : e.glueData.toGlueData.ι i a = e.glueData.toGlueData.ι j b) :
    glueDescPiece e f g i a = glueDescPiece e f g j b := by
  obtain ⟨⟨⟩ | ⟨⟩⟩ := i <;> obtain ⟨⟨⟩ | ⟨⟩⟩ := j
  · exact congrArg g (glueInr_inj.1 hab)
  · obtain ⟨hb, rfl⟩ := glueInr_eq_glueInl_iff.1 hab
    exact (h a hb).symm
  · obtain ⟨hb, rfl⟩ := glueInl_eq_glueInr_iff.1 hab
    exact h b hb
  · exact congrArg f (glueInl_inj.1 hab)

variable (e f g) in
/-- *Maps out of the gluing along {lean}`e`.* Continuous maps {lean}`f` on {lean}`X` and {lean}`g`
on {lean}`Y` which agree along {lean}`e`, $`f(e(y)) = g(y)` on the source of {lean}`e`, glue to a
continuous map on the gluing. -/
noncomputable def glueDesc (h : ∀ y ∈ e.source, f (e y) = g y) :
    C(e.glueData.toGlueData.glued, Z) :=
  IsQuotientMap.lift (f := .sigma fun i ↦ (e.glueData.toGlueData.ι i).hom)
    e.glueData.isOpenQuotientMap_sigma_ι.isQuotientMap (.sigma (glueDescPiece e f g))
    fun _ _ hab ↦ glueDescPiece_eq_of_ι_eq h hab

/-- The map glued from {lean}`f` and {lean}`g` restricts to {lean}`f` and {lean}`g` on the pieces.
-/
private theorem glueDesc_comp_sigma (h : ∀ y ∈ e.source, f (e y) = g y) :
    (e.glueDesc f g h).comp (.sigma fun i ↦ (e.glueData.toGlueData.ι i).hom) =
      .sigma (glueDescPiece e f g) :=
  IsQuotientMap.lift_comp _ _ _

/-- The map glued from {lean}`f` and {lean}`g` is {lean}`f` on {lean}`X`. -/
@[simp]
theorem glueDesc_glueInl (h : ∀ y ∈ e.source, f (e y) = g y) (x : X) :
    e.glueDesc f g h (e.glueInl x) = f x :=
  DFunLike.congr_fun (glueDesc_comp_sigma h) ⟨⟨true⟩, x⟩

/-- The map glued from {lean}`f` and {lean}`g` is {lean}`g` on {lean}`Y`. -/
@[simp]
theorem glueDesc_glueInr (h : ∀ y ∈ e.source, f (e y) = g y) (y : Y) :
    e.glueDesc f g h (e.glueInr y) = g y :=
  DFunLike.congr_fun (glueDesc_comp_sigma h) ⟨⟨false⟩, y⟩

/-- A continuous map out of the gluing along {lean}`e` is determined by its values on {lean}`X` and
{lean}`Y`. -/
@[ext]
theorem glued_continuousMap_ext {φ φ' : C(e.glueData.toGlueData.glued, Z)}
    (hl : ∀ x, φ (e.glueInl x) = φ' (e.glueInl x))
    (hr : ∀ y, φ (e.glueInr y) = φ' (e.glueInr y)) : φ = φ' := by
  ext z
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := exists_glueInl_eq_or_exists_glueInr_eq e z
  · exact hl x
  · exact hr y

/-- The map glued from {lean}`f` and {lean}`g` is the only continuous map out of the gluing along
{lean}`e` which is {lean}`f` on {lean}`X` and {lean}`g` on {lean}`Y`. -/
theorem glueDesc_unique (h : ∀ y ∈ e.source, f (e y) = g y)
    {φ : C(e.glueData.toGlueData.glued, Z)} (hl : ∀ x, φ (e.glueInl x) = f x)
    (hr : ∀ y, φ (e.glueInr y) = g y) : φ = e.glueDesc f g h :=
  glued_continuousMap_ext (fun x ↦ by rw [hl, glueDesc_glueInl])
    fun y ↦ by rw [hr, glueDesc_glueInr]

end glueDesc

/-- The relation between the piece {lean}`X` and the piece {lean}`Y` of the gluing along {lean}`e`
is the graph of {lean}`e`, read with its two factors exchanged. -/
private theorem chartRel_true_false :
    e.glueData.chartRel ⟨true⟩ ⟨false⟩ = Prod.swap ⁻¹' e.source.graphOn e :=
  Set.ext fun p ↦ e.glueData.mem_chartRel_iff.trans
    (glueInl_eq_glueInr_iff.trans (Set.mem_graphOn (x := p.swap)).symm)

/-- The relation between the piece {lean}`Y` and the piece {lean}`X` of the gluing along {lean}`e`
is the graph of {lean}`e`. -/
private theorem chartRel_false_true :
    e.glueData.chartRel ⟨false⟩ ⟨true⟩ = e.source.graphOn e :=
  Set.ext fun (_ : Y × X) ↦ e.glueData.mem_chartRel_iff.trans
    (glueInr_eq_glueInl_iff.trans Set.mem_graphOn.symm)

/-- *Hausdorff criterion for the gluing along an open partial homeomorphism.* The gluing of
{lean}`X` and {lean}`Y` along {lean}`e` is Hausdorff exactly when {lean}`X` and {lean}`Y` are
Hausdorff and the graph {lean}`{(y, e y) | y ∈ e.source}` of {lean}`e` on its source is closed in
$`Y \times X`. -/
theorem t2Space_glueData_iff :
    T2Space e.glueData.toGlueData.glued ↔
      T2Space X ∧ T2Space Y ∧ IsClosed (e.source.graphOn e) := by
  rw [e.glueData.t2Space_iff_isClosed_chartRel]
  refine ⟨fun h ↦ ⟨?_, ?_, chartRel_false_true (e := e) ▸ h ⟨false⟩ ⟨true⟩⟩, fun ⟨hX, hY, hg⟩ ↦ ?_⟩
  · exact t2_iff_isClosed_diagonal.2 (e.glueData.chartRel_self ⟨true⟩ ▸ h ⟨true⟩ ⟨true⟩)
  · exact t2_iff_isClosed_diagonal.2 (e.glueData.chartRel_self ⟨false⟩ ▸ h ⟨false⟩ ⟨false⟩)
  rintro ⟨i⟩ ⟨j⟩
  cases i <;> cases j
  · exact e.glueData.chartRel_self ⟨false⟩ ▸ t2_iff_isClosed_diagonal.1 hY
  · exact chartRel_false_true (e := e) ▸ hg
  · rw [chartRel_true_false]
    exact hg.preimage continuous_swap
  · exact e.glueData.chartRel_self ⟨true⟩ ▸ t2_iff_isClosed_diagonal.1 hX

/-- The gluing of Hausdorff spaces along an open partial homeomorphism with closed graph is
Hausdorff. -/
theorem t2Space_glueData [T2Space X] [T2Space Y]
    (he : IsClosed (e.source.graphOn e)) :
    T2Space e.glueData.toGlueData.glued :=
  t2Space_glueData_iff.2 ⟨‹_›, ‹_›, he⟩

/-- *Hausdorffness from an extension beyond the source.* The gluing of a space {lean}`X` with a
Hausdorff space {lean}`Y` along {lean}`e` is Hausdorff when {lean}`e` extends beyond its source as
in {name}`TauCeti.isClosed_graphOn_of_continuousOn`, which shows that the graph of {lean}`e` on its
source is closed; then {lean}`X` is Hausdorff, since it injects continuously into a Hausdorff space.
-/
theorem t2Space_glueData_of_continuousOn [T2Space Y] {W : Type*} [TopologicalSpace W] [T2Space W]
    {j : X → W} (hj : Continuous j) (hj' : Function.Injective j) {c : Y → W} {F : Set Y}
    (hF : IsClosed F) (hc : ContinuousOn c F) (hsF : e.source ⊆ F)
    (hce : ∀ y ∈ e.source, c y = j (e y)) (hcF : ∀ y ∈ F \ e.source, c y ∉ range j) :
    T2Space e.glueData.toGlueData.glued :=
  haveI : T2Space X := .of_injective_continuous hj' hj
  t2Space_glueData (isClosed_graphOn_of_continuousOn hj hj' hF hc hsF hce hcF)

/-! ### Cylindrical ends -/

section CylindricalEnd

variable {S R : Type u} [TopologicalSpace S] [TopologicalSpace R] [LinearOrder R] {a : R}
  {e : OpenPartialHomeomorph (S × R) X}

/-- *The end of a space with a cylindrical end attached.* Let {lean}`X` be glued to $`S \times R`
along {lean}`e` with source $`S \times (-\infty, a)`, a collar of a missing boundary
$`S \times \{a\}`. Then the canonical map of the cylinder is a bijection from the end
$`S \times [a, \infty)` onto the complement of {lean}`X` in the glued space. The main case is
$`R = \mathbb{R}` and $`a = 0`. -/
theorem bijOn_glueInr_Ici (he : e.source = Prod.snd ⁻¹' Iio a) :
    BijOn e.glueInr (Prod.snd ⁻¹' Ici a) (range e.glueInl)ᶜ := by
  rw [← compl_Iio, preimage_compl, ← he]
  exact bijOn_glueInr_compl_source e

end CylindricalEnd

end OpenPartialHomeomorph
