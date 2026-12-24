/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Polygon.Basic
public import TauCeti.Logic.Equiv.Fin.Rotate
public import TauCeti.Data.Fin.SuccAbove

import Mathlib.Algebra.Group.Fin.Basic
import TauCeti.Analysis.Convex.Between
import scripts.DocRoles

set_option doc.verso true

/-!
# Relabelling, inserting vertices and images of polygons

Four operations on Mathlib's {forward_lean}`Polygon P n`, a cyclic list of vertices. The cyclic
relabelling {forward}`Polygon.rotate` moves the base point of the vertex list one step along the
polygon; it has the same edges in the same cyclic order, so it presents the same oriented polygon.
The reversal {forward}`Polygon.reverse` keeps the base vertex and lists the vertices in the opposite
cyclic order; it has the same edges, so it presents the same polygon with the opposite orientation.
Inserting a vertex, {forward}`Polygon.insertVertex` applied to $`\operatorname{poly}`, $`i` and
$`c`, puts the new vertex $`c` between vertex $`i` and the next one, which replaces edge $`i` by the
two segments through $`c`. The image $`\operatorname{map}(f, \operatorname{poly})` of a polygon
under a map $`f` is the polygon whose vertices are the images of those of $`\operatorname{poly}`;
for an affine map $`f`, its edges are the images of the edges of $`\operatorname{poly}`
({forward}`Polygon.edgeSet_map`).

## Main definitions

* {forward}`Polygon.rotate`: the cyclic relabelling of the vertices of a polygon.
* {forward}`Polygon.reverse`: the polygon with its vertices listed in the opposite cyclic order.
* {forward}`Polygon.insertVertex`: the polygon with a new vertex inserted after vertex $`i`.
* {forward}`Polygon.map` of $`\operatorname{poly}` under $`f`: the polygon with vertices
  $`f(\operatorname{poly}(i))`.

The file also records the elementary description of the boundary of a polygon as the union of
the paths of its edges, and the fact that the vertices lie on the boundary.

## Main results

* {forward}`Polygon.mem_boundary_iff`: a point lies on the boundary exactly when it lies on some
  edge.
* {forward}`Polygon.apply_mem_boundary`: every vertex lies on the boundary.
* {forward}`Polygon.boundary_rotate`: the cyclic relabelling has the same boundary.
* {forward}`Polygon.boundary_reverse`: the reversal has the same boundary.
* {forward}`Polygon.boundary_insertVertex`: inserting a vertex $`c` after vertex $`i` replaces edge
  $`i` by the segments from vertex $`i` to $`c` and from $`c` to the next vertex.
* {forward}`Polygon.edgeSet_subset_boundary_insertVertex`,
  {forward}`Polygon.affineSegment_union_subset_boundary_insertVertex` and
  {forward}`Polygon.exists_mem_edgeSet_of_mem_boundary_insertVertex`: the old edges other than $`i`
  and the two new edges lie on the new boundary, and every other point of it lies on an old edge
  $`k \ne i`.
* {forward}`Polygon.boundary_insertVertex_edgePath`: subdividing an edge at one of its points does
  not change the boundary.
* {forward}`Polygon.boundary_map`: the boundary of the image under an affine map is the image of the
  boundary.
-/

public section

open Set Function

namespace Polygon

variable {R V P : Type*} {n : ℕ}

/-! ### Relabelling and inserting vertices -/

/-- The cyclic relabelling of a polygon: vertex $`i` of {lean}`poly.rotate` is vertex $`i + 1` of
{lean}`poly`. It has the same edges in the same cyclic order ({forward}`Polygon.edgeSet_rotate`), so
it presents the same oriented polygon. -/
def rotate (poly : Polygon P n) : Polygon P n :=
  ⟨poly.vertices ∘ finRotate n⟩

@[simp]
theorem rotate_apply (poly : Polygon P n) (i : Fin n) : poly.rotate i = poly (finRotate n i) :=
  (rfl)

/-- The reversal of a polygon: vertex $`i` of {lean}`poly.reverse` is vertex $`-i` of {lean}`poly`.
It keeps vertex $`0` and lists the other vertices in the opposite cyclic order, so it has the same
edges ({forward}`Polygon.edgeSet_reverse`), traversed in the opposite direction: it presents the
same polygon with the opposite orientation. -/
def reverse (poly : Polygon P n) : Polygon P n :=
  ⟨poly.vertices ∘ Neg.neg⟩

@[simp]
theorem reverse_apply (poly : Polygon P n) (i : Fin n) : poly.reverse i = poly (-i) :=
  (rfl)

/-- Reversing a polygon twice gives the polygon back. -/
@[simp]
theorem reverse_reverse (poly : Polygon P n) : poly.reverse.reverse = poly := by
  cases poly
  simp only [reverse, comp_def, neg_neg]

/-- The polygon with the new vertex {lean}`c` inserted after vertex {lean}`i`, at position $`i + 1`.
Its edges are those of {lean}`poly`, except that the edge from vertex {lean}`i` to the next vertex
is replaced by the edges from vertex {lean}`i` to {lean}`c` and from {lean}`c` to the next vertex
({forward}`Polygon.boundary_insertVertex`). -/
def insertVertex (poly : Polygon P n) (i : Fin n) (c : P) : Polygon P (n + 1) :=
  ⟨Fin.insertNth i.succ c poly.vertices⟩

variable (poly : Polygon P n) (i : Fin n) (c : P)

/-- The vertices of {lean}`poly.insertVertex i c` are those of {lean}`poly` with {lean}`c` inserted
at $`i + 1`. -/
theorem insertVertex_vertices :
    (poly.insertVertex i c).vertices = Fin.insertNth i.succ c poly.vertices :=
  (rfl)

@[simp]
theorem insertVertex_apply_succ_self : poly.insertVertex i c i.succ = c :=
  Fin.insertNth_apply_same (α := fun _ ↦ P) _ _ _

@[simp]
theorem insertVertex_apply_succAbove (k : Fin n) :
    poly.insertVertex i c (i.succ.succAbove k) = poly k :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ P) _ _ _ _

@[simp]
theorem insertVertex_apply_castSucc_self : poly.insertVertex i c i.castSucc = poly i := by
  rw [← Fin.succAbove_succ_self, insertVertex_apply_succAbove]

/-- The vertex after the new vertex {lean}`c` is the vertex after {lean}`i` in {lean}`poly`. -/
theorem insertVertex_apply_finRotate_succ_self :
    poly.insertVertex i c (finRotate (n + 1) i.succ) = poly (finRotate n i) := by
  rw [Fin.finRotate_succ_eq_succ_succAbove, insertVertex_apply_succAbove]

/-- Inserting a vertex into an edge $`\operatorname{poly}(i) \to \operatorname{poly}(i + 1)` keeps
all edges nondegenerate, as long as the new vertex differs from both endpoints. -/
theorem hasNondegenerateEdges_insertVertex (hp : poly.HasNondegenerateEdges)
    (hac : poly i ≠ c) (hcb : c ≠ poly (finRotate n i)) :
    (poly.insertVertex i c).HasNondegenerateEdges := fun j ↦ by
  rcases Fin.eq_succ_or_eq_castSucc_or_eq_succAbove i j with rfl | rfl | ⟨k, hk, rfl⟩
  · rw [insertVertex_apply_succ_self, insertVertex_apply_finRotate_succ_self]
    exact hcb
  · rw [Fin.finRotate_castSucc, insertVertex_apply_castSucc_self, insertVertex_apply_succ_self]
    exact hac
  · rw [Fin.finRotate_succ_succAbove_of_ne hk, insertVertex_apply_succAbove,
      insertVertex_apply_succAbove]
    exact hp k

/-- The vertices of {lean}`poly.insertVertex i c` by position: vertex {lean}`j` of {lean}`poly` for
$`j \le i`, then {lean}`c` at position $`i + 1`, then vertex $`j - 1` of {lean}`poly` at every later
position {lean}`j`. -/
theorem insertVertex_apply (j : Fin (n + 1)) :
    poly.insertVertex i c j =
      if h : (j : ℕ) ≤ i then poly ⟨j, by omega⟩
      else if (j : ℕ) = i + 1 then c else poly ⟨j - 1, by omega⟩ := by
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i.succ j
  · simp
  · rw [insertVertex_apply_succAbove]
    have hv := Fin.val_succAbove i.succ k
    simp only [Fin.val_succ] at hv
    split_ifs at hv <;> split_ifs <;> first | omega | (congr 1; ext; simp; omega)

/-- Inserting {lean}`x` after vertex {lean}`i` and then {lean}`y` between vertex {lean}`i` and
{lean}`x` gives the same polygon as inserting {lean}`y` after vertex {lean}`i` and then {lean}`x`
after {lean}`y`: both put $`y, x` between vertex {lean}`i` and the next vertex. -/
theorem insertVertex_insertVertex_castSucc (x y : P) :
    (poly.insertVertex i x).insertVertex i.castSucc y =
      (poly.insertVertex i y).insertVertex i.succ x := by
  refine congrArg Polygon.mk (funext fun j => ?_)
  simp only [← insertVertex_vertices, insertVertex_apply, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

section EdgePath

variable [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- Edge {lean}`j` of the cyclic relabelling {lean}`poly.rotate` runs along edge $`j + 1` of
{lean}`poly`. -/
@[simp]
theorem edgePath_rotate (j : Fin n) : poly.rotate.edgePath R j = poly.edgePath R (finRotate n j) :=
  (rfl)

/-- Away from the new vertex, the edges of {lean}`poly.insertVertex i c` run along the edges of
{lean}`poly`. -/
theorem edgePath_insertVertex_succAbove {k : Fin n} (hk : k ≠ i) :
    (poly.insertVertex i c).edgePath R (i.succ.succAbove k) = poly.edgePath R k := by
  rw [edgePath, edgePath, Fin.finRotate_succ_succAbove_of_ne hk, insertVertex_apply_succAbove,
    insertVertex_apply_succAbove]

/-- The first new edge of {lean}`poly.insertVertex i c` runs from vertex {lean}`i` to the new vertex
{lean}`c`. -/
@[simp]
theorem edgePath_insertVertex_castSucc_self :
    (poly.insertVertex i c).edgePath R i.castSucc = AffineMap.lineMap (poly i) c := by
  rw [edgePath, finRotate_apply, Fin.coeSucc_eq_succ, insertVertex_apply_castSucc_self,
    insertVertex_apply_succ_self]

/-- The second new edge of {lean}`poly.insertVertex i c` runs from the new vertex {lean}`c` to the
vertex after {lean}`i`. -/
@[simp]
theorem edgePath_insertVertex_succ_self :
    (poly.insertVertex i c).edgePath R i.succ = AffineMap.lineMap c (poly (finRotate n i)) := by
  rw [edgePath, insertVertex_apply_succ_self, insertVertex_apply_finRotate_succ_self]

/-- Moving along an edge by {lean}`c` translates a point of it by {lean}`c` times the edge
direction. -/
theorem edgePath_add (k : Fin n) (r c : R) : poly.edgePath R k (r + c) =
    c • (poly (finRotate n k) -ᵥ poly k) +ᵥ poly.edgePath R k r := by
  simp only [edgePath, AffineMap.lineMap_apply, vadd_vadd, ← add_smul, add_comm]

/-- In a module, edge {lean}`k` of a polygon starts at vertex {lean}`k` and moves along the edge
vector to the next vertex. -/
theorem edgePath_apply (poly : Polygon V n) (k : Fin n) (t : R) :
    poly.edgePath R k t = poly k + t • (poly (finRotate n k) - poly k) := by
  rw [edgePath, AffineMap.lineMap_apply_module', add_comm]

end EdgePath

/-! ### Points of the boundary -/

section Boundary

variable [Ring R] [PartialOrder R] [AddCommGroup V] [Module R V] [AddTorsor V P]
  {poly : Polygon P n} {x : P}

/-- A point lies on the boundary of a polygon exactly when it lies on the path of some edge, at
a parameter in $`[0, 1]`. -/
theorem mem_boundary_iff :
    x ∈ poly.boundary R ↔ ∃ i, ∃ t ∈ Icc (0 : R) 1, poly.edgePath R i t = x := by
  simp only [boundary, mem_iUnion, edgeSet_eq_image_edgePath, mem_image]

/-- The point of an edge at a parameter in $`[0, 1]` lies on the edge. -/
theorem edgePath_mem_edgeSet (k : Fin n) {r : R} (hr : r ∈ Icc (0 : R) 1) :
    poly.edgePath R k r ∈ poly.edgeSet R k := by
  rw [edgeSet_eq_image_edgePath]
  exact mem_image_of_mem _ hr

variable [ZeroLEOneClass R] (poly : Polygon P n) (i : Fin n)

variable (R) in
/-- Vertex {lean}`i` is the starting point of edge {lean}`i`. -/
theorem apply_mem_edgeSet_self : poly i ∈ poly.edgeSet R i :=
  ⟨0, left_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_zero _ _⟩

variable (R) in
/-- The vertex after vertex {lean}`i` is the end point of edge {lean}`i`. -/
theorem apply_finRotate_mem_edgeSet : poly (finRotate n i) ∈ poly.edgeSet R i :=
  ⟨1, right_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_one _ _⟩

variable (R) in
/-- Every vertex of a polygon lies on its boundary. -/
theorem apply_mem_boundary : poly i ∈ poly.boundary R :=
  mem_iUnion.2 ⟨i, poly.apply_mem_edgeSet_self R i⟩

end Boundary

/-! ### Edges after relabelling and inserting vertices -/

section Edges

variable [Ring R] [PartialOrder R] [AddCommGroup V] [Module R V] [AddTorsor V P]

@[simp]
theorem edgeSet_rotate (j : Fin n) : poly.rotate.edgeSet R j = poly.edgeSet R (finRotate n j) := by
  rw [edgeSet, edgeSet, rotate_apply, rotate_apply]

/-- Cyclically relabelling the vertices does not change the boundary: the edges of
{lean}`poly.rotate` are those of {lean}`poly`, reindexed by {lean}`finRotate n`. -/
@[simp]
theorem boundary_rotate : poly.rotate.boundary R = poly.boundary R := by
  simp only [boundary, edgeSet_rotate]
  exact (finRotate n).surjective.iUnion_comp (poly.edgeSet R)

variable [IsOrderedRing R] in
/-- Edge {lean}`j` of the reversal {lean}`poly.reverse` is edge $`-(j + 1)` of {lean}`poly`,
traversed backwards. -/
@[simp]
theorem edgeSet_reverse (j : Fin n) :
    poly.reverse.edgeSet R j = poly.edgeSet R (-finRotate n j) := by
  rw [edgeSet, edgeSet, reverse_apply, reverse_apply, Fin.finRotate_neg_finRotate,
    affineSegment_comm]

variable [IsOrderedRing R] in
/-- Reversing a polygon does not change its boundary: the edges of {lean}`poly.reverse` are those of
{lean}`poly`, reindexed by $`j \mapsto -(j + 1)`. -/
@[simp]
theorem boundary_reverse : poly.reverse.boundary R = poly.boundary R := by
  simp only [boundary, edgeSet_reverse]
  exact ((finRotate n).trans (Equiv.neg (Fin n))).surjective.iUnion_comp (poly.edgeSet R)

/-- The first new edge runs from vertex {lean}`i` to the new vertex {lean}`c`. -/
@[simp]
theorem edgeSet_insertVertex_castSucc_self :
    (poly.insertVertex i c).edgeSet R i.castSucc = affineSegment R (poly i) c := by
  rw [edgeSet, finRotate_apply, Fin.coeSucc_eq_succ, insertVertex_apply_castSucc_self,
    insertVertex_apply_succ_self]

/-- The second new edge runs from the new vertex {lean}`c` to the vertex after {lean}`i`. -/
@[simp]
theorem edgeSet_insertVertex_succ_self :
    (poly.insertVertex i c).edgeSet R i.succ = affineSegment R c (poly (finRotate n i)) := by
  rw [edgeSet, insertVertex_apply_succ_self, insertVertex_apply_finRotate_succ_self]

/-- Every edge of {lean}`poly` other than edge {lean}`i` is an edge of
{lean}`poly.insertVertex i c`. -/
theorem edgeSet_insertVertex_succAbove {k : Fin n} (hk : k ≠ i) :
    (poly.insertVertex i c).edgeSet R (i.succ.succAbove k) = poly.edgeSet R k := by
  rw [edgeSet, Fin.finRotate_succ_succAbove_of_ne hk, insertVertex_apply_succAbove,
    insertVertex_apply_succAbove, edgeSet]

/-- Every edge of {lean}`poly.insertVertex i c` other than the first new edge is an edge of
{lean}`poly` other than edge {lean}`i`, or the second new edge, from {lean}`c` to the vertex after
{lean}`i`. -/
theorem edgeSet_insertVertex_subset_of_ne_castSucc {k : Fin (n + 1)} (hk : k ≠ i.castSucc) :
    (poly.insertVertex i c).edgeSet R k ⊆
      (⋃ (l : Fin n) (_ : l ≠ i), poly.edgeSet R l) ∪ affineSegment R c (poly (finRotate n i)) := by
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i.succ k
  · rw [edgeSet_insertVertex_succ_self]
    exact subset_union_right
  · have hl : l ≠ i := by
      rintro rfl
      exact hk (Fin.succAbove_succ_self l)
    rw [edgeSet_insertVertex_succAbove _ _ _ hl]
    exact subset_union_of_subset_left
      (subset_iUnion₂ (s := fun l (_ : l ≠ i) => poly.edgeSet R l) l hl) _

/-- Every edge of {lean}`poly.insertVertex i c` other than the second new edge is an edge of
{lean}`poly` other than edge {lean}`i`, or the first new edge, from vertex {lean}`i` to {lean}`c`.
-/
theorem edgeSet_insertVertex_subset_of_ne_succ {k : Fin (n + 1)} (hk : k ≠ i.succ) :
    (poly.insertVertex i c).edgeSet R k ⊆
      (⋃ (l : Fin n) (_ : l ≠ i), poly.edgeSet R l) ∪ affineSegment R (poly i) c := by
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i.succ k
  · exact absurd rfl hk
  · by_cases hl : l = i
    · subst hl
      rw [Fin.succAbove_succ_self, edgeSet_insertVertex_castSucc_self]
      exact subset_union_right
    · rw [edgeSet_insertVertex_succAbove _ _ _ hl]
      exact subset_union_of_subset_left
        (subset_iUnion₂ (s := fun l (_ : l ≠ i) => poly.edgeSet R l) l hl) _

/-- Inserting the vertex {lean}`c` after vertex {lean}`i` replaces edge {lean}`i` by the segments
from vertex {lean}`i` to {lean}`c` and from {lean}`c` to the next vertex. -/
theorem boundary_insertVertex :
    (poly.insertVertex i c).boundary R = (⋃ (k : Fin n) (_ : k ≠ i), poly.edgeSet R k) ∪
      (affineSegment R (poly i) c ∪ affineSegment R c (poly (finRotate n i))) := by
  ext x
  simp only [boundary, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i.succ j
    · exact .inr (.inr (by rwa [edgeSet_insertVertex_succ_self] at hj))
    · by_cases hk : k = i
      · subst hk
        rw [Fin.succAbove_succ_self, edgeSet_insertVertex_castSucc_self] at hj
        exact .inr (.inl hj)
      · exact .inl ⟨k, hk, by rwa [edgeSet_insertVertex_succAbove _ _ _ hk] at hj⟩
  · rintro (⟨k, hk, hx⟩ | hx | hx)
    · exact ⟨i.succ.succAbove k, by rwa [edgeSet_insertVertex_succAbove _ _ _ hk]⟩
    · exact ⟨i.castSucc, by rwa [edgeSet_insertVertex_castSucc_self]⟩
    · exact ⟨i.succ, by rwa [edgeSet_insertVertex_succ_self]⟩

/-- The two new edges of {lean}`poly.insertVertex i c` lie on its boundary. -/
theorem affineSegment_union_subset_boundary_insertVertex :
    affineSegment R (poly i) c ∪ affineSegment R c (poly (finRotate n i)) ⊆
      (poly.insertVertex i c).boundary R := by
  rw [boundary_insertVertex]
  exact subset_union_right

/-- An edge $`k \ne i` of {lean}`poly` is an edge of {lean}`poly.insertVertex i c`, so lies on its
boundary. -/
theorem edgeSet_subset_boundary_insertVertex {k : Fin n} (hk : k ≠ i) :
    poly.edgeSet R k ⊆ (poly.insertVertex i c).boundary R := by
  rw [boundary_insertVertex]
  exact subset_union_of_subset_left
    (subset_iUnion₂ (s := fun k (_ : k ≠ i) => poly.edgeSet R k) k hk) _

/-- A point of the boundary of {lean}`poly.insertVertex i c` off the two new edges lies on an edge
$`k \ne i` of {lean}`poly`. -/
theorem exists_mem_edgeSet_of_mem_boundary_insertVertex {x : P}
    (hx : x ∈ (poly.insertVertex i c).boundary R)
    (hxc : x ∉ affineSegment R (poly i) c ∪ affineSegment R c (poly (finRotate n i))) :
    ∃ k, k ≠ i ∧ x ∈ poly.edgeSet R k := by
  rw [boundary_insertVertex] at hx
  simpa only [mem_iUnion, exists_prop] using hx.resolve_right hxc

end Edges

/-! ### Subdividing an edge -/

section Subdivide

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V] [Module R V]
  [AddTorsor V P] {s : R}

/-- A point of an edge splits it into the segments from its start to the point and from the point
to its end. -/
theorem edgeSet_eq_affineSegment_union (hs : s ∈ Icc (0 : R) 1) :
    poly.edgeSet R i = affineSegment R (poly i) (poly.edgePath R i s) ∪
      affineSegment R (poly.edgePath R i s) (poly (finRotate n i)) := by
  rw [edgeSet]
  exact TauCeti.affineSegment_eq_union_of_mem_affineSegment ⟨s, hs, rfl⟩

/-- *Subdividing an edge does not change the boundary* of a polygon. -/
theorem boundary_insertVertex_edgePath (hs : s ∈ Icc (0 : R) 1) :
    (poly.insertVertex i (poly.edgePath R i s)).boundary R = poly.boundary R := by
  rw [boundary_insertVertex, ← edgeSet_eq_affineSegment_union poly i hs, boundary]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨k, -, hx⟩ | hx)
    exacts [⟨k, hx⟩, ⟨i, hx⟩]
  · rintro ⟨k, hx⟩
    by_cases hk : k = i
    · exact .inr (hk ▸ hx)
    · exact .inl ⟨k, hk, hx⟩

end Subdivide

/-! ### Images under maps -/

section Map

variable {V' P' : Type*}

/-- The *image of a polygon* under a map {lean}`f`: the polygon with vertices
$`f(\operatorname{poly}(i))`. -/
def map (f : P → P') (poly : Polygon P n) : Polygon P' n :=
  ⟨fun i ↦ f (poly i)⟩

/-- The vertices of the image of a polygon are the images of its vertices. -/
@[simp]
theorem map_apply (f : P → P') (poly : Polygon P n) (i : Fin n) : poly.map f i = f (poly i) :=
  (rfl)

/-- The image of a polygon under the identity is the polygon itself. -/
@[simp]
theorem map_id (poly : Polygon P n) : poly.map id = poly :=
  (rfl)

/-- Taking images of polygons is compatible with composition of maps. -/
theorem map_map {P'' : Type*} (f : P → P') (g : P' → P'') (poly : Polygon P n) :
    (poly.map f).map g = poly.map (g ∘ f) :=
  (rfl)

variable [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P] [AddCommGroup V'] [Module R V']
  [AddTorsor V' P'] (f : P →ᵃ[R] P') (poly : Polygon P n)

/-- The edges of the image of a polygon under an affine map are the images of its edges. -/
theorem edgePath_map (i : Fin n) : (poly.map f).edgePath R i = f.comp (poly.edgePath R i) :=
  (f.comp_lineMap _ _).symm

variable [PartialOrder R]

/-- The edge sets of the image of a polygon under an affine map are the images of its edge
sets. -/
@[simp]
theorem edgeSet_map (i : Fin n) : (poly.map f).edgeSet R i = f '' poly.edgeSet R i := by
  rw [edgeSet_eq_image_edgePath, edgeSet_eq_image_edgePath, edgePath_map, AffineMap.coe_comp,
    image_comp]

/-- The boundary of the image of a polygon under an affine map is the image of its boundary. -/
@[simp]
theorem boundary_map : (poly.map f).boundary R = f '' poly.boundary R := by
  simp only [boundary, edgeSet_map, image_iUnion]

end Map

end Polygon
