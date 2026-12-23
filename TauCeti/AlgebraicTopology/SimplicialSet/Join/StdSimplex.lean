/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Joins of standard simplices

The join $`\Delta[n] \star \Delta[m]` is the standard simplex $`\Delta[n + m + 1]`, with
$`\Delta[n]` and $`\Delta[m]` as the faces spanned by the first $`n + 1` and the last $`m + 1`
vertices. Under this isomorphism the joins of horns and boundaries are horns: for $`n \ne 0`, the
subcomplex $`(\Lambda[n, i] \star \Delta[m]) \cup (\Delta[n] \star \partial\Delta[m])` of
$`\Delta[n] \star \Delta[m]` is the horn $`\Lambda[n + m + 1, i]`, and for $`m \ne 0`,
$`(\partial\Delta[n] \star \Delta[m]) \cup (\Delta[n] \star \Lambda[m, j])` is the horn
$`\Lambda[n + m + 1, n + 1 + j]`, while
$`(\partial\Delta[n] \star \Delta[m]) \cup (\Delta[n] \star \partial\Delta[m])` is the boundary
$`\partial\Delta[n + m + 1]`. Hence the pushout-join of a horn inclusion
$`\Lambda[n, i] \longrightarrow \Delta[n]` with $`0 < i` and a boundary inclusion
$`\partial\Delta[m] \longrightarrow \Delta[m]` is an inner anodyne extension, and so is the
pushout-join of $`\partial\Delta[n] \longrightarrow \Delta[n]` and
$`\Lambda[m, j] \longrightarrow \Delta[m]` with $`j < m`. These are the generating cases of the
lifting properties showing that slices and coslices of quasicategories are quasicategories, whose
projections are right and left fibrations.

## Main definitions

* {forward_lean}`SSet.join.stdSimplexIso n m`: the isomorphism
  $`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`.
* {forward_lean}`SSet.join.coneIso n`: the cone $`\Delta[0] \star \Delta[n]` as $`\Delta[n + 1]`,
  with the cone point as the vertex $`0`; {forward}`SSet.join.coneIso_hom_eq` identifies it with
  {forward_lean (ns := SSet.join)}`stdSimplexIso 0 n`, and {forward}`SSet.join.coneIso_zero`
  identifies {forward_lean (ns := SSet.join)}`coneIso 0` with
  {forward_lean (ns := SSet.join)}`stdSimplexIso 0 0`, which is the projection to $`\Delta[1]` by
  {forward}`SSet.join.stdSimplexIso_zero_zero_hom`.
* {forward_lean}`SSet.join.joinVertexIso k`: the join
  {forward_lean (ns := SSet.join)}`join (stdSimplex.obj k) Δ[0]` with a final vertex as
  {forward_lean (ns := SSet.join)}`stdSimplex.obj (SimplexCategory.joinVertex.obj k)`, that is
  $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]` for $`k = [n]`, with $`\Delta[n]` as the face
  opposite to the last vertex; {forward}`SSet.join.joinVertexIso_zero` identifies
  {forward}`SSet.join.joinVertexIso` at $`[0]` with {forward_lean (ns := SSet.join)}`coneIso 0`.
* {forward_lean}`SSet.join.coneEdgeEquiv x y`: maps $`\Delta[0] \star \Delta[0] \longrightarrow X`
  sending the cone point to $`y` and the base to $`x` are the edges from $`y` to $`x`.

## Main results

* {forward}`SSet.join.yonedaEquiv_inl_comp_stdSimplexIso_hom`,
  {forward}`SSet.join.yonedaEquiv_inr_comp_stdSimplexIso_hom`: under
  {forward}`SSet.join.stdSimplexIso`, the vertex $`j` of $`\Delta[n]` is the vertex $`j` of
  $`\Delta[n + m + 1]` and the vertex $`j` of $`\Delta[m]` is the vertex $`n + 1 + j`. In particular
  ({forward}`SSet.join.yonedaEquiv_inl_comp_stdSimplexIso_hom_eq_edge`), $`\Delta[1]` is the edge of
  $`\Delta[1 + m + 1]` from $`0` to $`1`.
* {forward}`SSet.join.val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom`,
  {forward}`SSet.join.val_yonedaEquiv_comp_inr_comp_stdSimplexIso_hom`: a simplex of $`\Delta[n]`
  keeps its vertices in $`\Delta[n + m + 1]`, and the vertices of a simplex of $`\Delta[m]` are
  shifted by $`n + 1`.
* {forward}`SSet.join.inl_comp_stdSimplexIso_hom`,
  {forward}`SSet.join.mkOfSucc_zero_comp_stdSimplexIso_inv`,
  {forward}`SSet.join.mkOfSucc_succ_comp_stdSimplexIso_inv`: under
  $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the cone point is the vertex $`0`, the first
  edge of the spine is the cone on the vertex $`0` of $`\Delta[n]`, and the other edges of the spine
  are those of $`\Delta[n]`.
* {forward}`SSet.join.map_comp_coneIso_hom`, {forward}`SSet.join.vertexJoin_map_comp_coneIso_inv`:
  $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]` is natural in $`\Delta[n]`, where maps act on
  $`\Delta[n + 1]` by fixing the cone point ({name}`SimplexCategory.vertexJoin`).
* {forward}`SSet.join.δ_succ_comp_coneIso_inv`: under
  $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the face opposite to the vertex $`i + 1` is the
  cone on the face opposite to $`i`.
* {forward}`SSet.join.map_comp_joinVertexIso_hom`,
  {forward}`SSet.join.joinVertex_map_comp_joinVertexIso_inv`:
  $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]` is natural in $`\Delta[n]`, where maps of
  $`\Delta[n + 1]` fix the last vertex ({name}`SimplexCategory.joinVertex`).
* {forward}`SSet.join.hom_ext_of_isStrictSegal`: maps from the cone $`\Delta[0] \star \Delta[n]` to
  a strict Segal simplicial set are determined by their restrictions to the base $`\Delta[n]` and to
  the edge from the cone point to the vertex $`0`.
* {forward}`SSet.join.exists_iso_stdSimplex`: a standard simplex over $`\Delta[1]` whose vertex $`0`
  lies over $`0` is the join of a standard simplex with an empty simplicial set or a standard
  simplex.
* {forward}`SSet.join.exists_eq_comp_map`: a map from such a join $`\Delta[a] \star Y` to
  $`\Delta[k] \star L` over $`\Delta[1]` is the join of an operator $`[a] \longrightarrow [k]` with
  a map $`Y \longrightarrow L`.
* {forward}`SSet.join.preimage_unionJoin_horn_boundary`:
  $`(\Lambda[n, i] \star \Delta[m]) \cup (\Delta[n] \star \partial\Delta[m])` corresponds to
  $`\Lambda[n + m + 1, i]`, for $`n \ne 0`.
* {forward}`SSet.join.preimage_unionJoin_boundary_horn`:
  $`(\partial\Delta[n] \star \Delta[m]) \cup (\Delta[n] \star \Lambda[m, j])` corresponds to
  $`\Lambda[n + m + 1, n + 1 + j]`, for $`m \ne 0`.
* {forward}`SSet.join.unionJoinBoundaryHornOneOneIso`: the pushout-join
  $`(\partial\Delta[n] \star \Delta[1]) \cup (\Delta[n] \star \Lambda[1, 1])` is the horn
  $`\Lambda[n + 2, n + 2]`, with the edge $`\Delta[1]` as the final edge of the horn.
* {forward}`SSet.join.preimage_unionJoin_boundary_boundary`:
  $`(\partial\Delta[n] \star \Delta[m]) \cup (\Delta[n] \star \partial\Delta[m])` corresponds to
  $`\partial\Delta[n + m + 1]`.
* {forward}`SSet.join.preimage_range_map_boundary_ι_id`: $`\partial\Delta[n] \star \Delta[0]`
  corresponds to the horn $`\Lambda[n + 1, n + 1]`;
  {forward}`SSet.join.preimage_range_map_id_boundary_ι`: $`\Delta[0] \star \partial\Delta[n]`
  corresponds to the horn $`\Lambda[n + 1, 0]`.
* {forward}`SSet.join.innerAnodyneExtensions_unionJoin_horn_boundary`,
  {forward}`SSet.join.innerAnodyneExtensions_unionJoin_boundary_horn`: the corresponding
  pushout-joins are inner anodyne extensions.

## Implementation notes

The isomorphism sends a simplex of $`\Delta[n] \star \Delta[m]`, described by its join data, to the
simplex of $`\Delta[n + m + 1]` whose vertices are the images of its vertices in $`\Delta[n]`, and
in $`\Delta[m]` shifted by $`n + 1`; its inverse is the map given by the universal property of the
join from the join data on $`\Delta[n + m + 1]` that splits its vertices after $`n`. To identify the
pushout-join with the horn, note that a simplex $`x` of $`\Delta[n + m + 1]` that misses a vertex
misses it in all faces of its parts in $`\Delta[n]` and $`\Delta[m]`; conversely, if $`x` misses no
vertex other than the horn vertex, a face of its part in $`\Delta[n]` and a face of its part in
$`\Delta[m]` are constructed, as sections of $`x`, that meet all the corresponding vertices.

## References

* J. Lurie, _Higher Topos Theory_, §1.2.8 and Lemma 2.1.2.3.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

namespace join

variable {n m d : ℕ}

/-- The map {lean}`⦋n + m + 1⦌ ⟶ ⦋1⦌` sending the first $`n + 1` vertices to $`0` and the others to
$`1`. -/
private def splitHom (n m : ℕ) : ⦋n + m + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ if (j : ℕ) ≤ n then 0 else 1, fun a b hab ↦ by
    simp only [Fin.le_def] at hab
    dsimp only
    split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩

/-- The map {lean}`⦋n + m + 1⦌ ⟶ ⦋n⦌` collapsing the last $`m + 1` vertices onto {lean}`n`. -/
private def leftHom (n m : ℕ) : ⦋n + m + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ ⟨min j n, by omega⟩, fun a b hab ↦ by
    simp only [Fin.le_def] at hab ⊢
    omega⟩

/-- The map {lean}`⦋n + m + 1⦌ ⟶ ⦋m⦌` collapsing the first $`n + 1` vertices onto $`0`. -/
private def rightHom (n m : ℕ) : ⦋n + m + 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ ⟨j - (n + 1), by omega⟩, fun a b hab ↦ by
    simp only [Fin.le_def] at hab ⊢
    omega⟩

private lemma map_splitHom_app_apply (x : Δ[n + m + 1] _⦋d⦌) (j : Fin (d + 1)) :
    (stdSimplex.map (splitHom n m)).app _ x j = if (x j : ℕ) ≤ n then 0 else 1 :=
  (rfl)

/-- The join data on $`\Delta[n + m + 1]` splitting it into its first $`n + 1` and its last $`m + 1`
vertices. -/
private def splitData (n m : ℕ) : JoinData Δ[n + m + 1] Δ[n] Δ[m] where
  p := stdSimplex.map (splitHom n m)
  left := (joinFiber _ 0).ι ≫ stdSimplex.map (leftHom n m)
  right := (joinFiber _ 1).ι ≫ stdSimplex.map (rightHom n m)

section vertex

variable (e : JoinData Δ[d] Δ[n] Δ[m])

/-- The vertex of $`\Delta[n]` to which {lean}`e` sends a vertex {lean}`j` of $`\Delta[d]` over
$`0`. -/
private def leftVertex (j : Fin (d + 1)) (hj : yonedaEquiv e.p j = 0) : Fin (n + 1) :=
  e.left.app _ ⟨stdSimplex.obj₀Equiv.symm j, (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hj⟩ 0

/-- The vertex of $`\Delta[m]` to which {lean}`e` sends a vertex {lean}`j` of $`\Delta[d]` not over
$`0`. -/
private def rightVertex (j : Fin (d + 1)) (hj : ¬ yonedaEquiv e.p j = 0) : Fin (m + 1) :=
  e.right.app _ ⟨stdSimplex.obj₀Equiv.symm j,
    (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 (Fin.eq_one_of_ne_zero _ hj)⟩ 0

/-- The vertices of the simplex of $`\Delta[n + m + 1]` attached to join data {lean}`e` on
$`\Delta[d]`: a vertex over $`0` goes to its image in $`\Delta[n]`, and a vertex over $`1` goes to
$`n + 1` plus its image in $`\Delta[m]`. -/
private def vertex (j : Fin (d + 1)) : Fin (n + m + 2) :=
  if hj : yonedaEquiv e.p j = 0 then Fin.castLE (by omega) (leftVertex e j hj)
  else Fin.cast (by omega) (Fin.natAdd (n + 1) (rightVertex e j hj))

private lemma vertex_of_eq_zero {j : Fin (d + 1)} (hj : yonedaEquiv e.p j = 0) :
    (vertex e j : ℕ) = leftVertex e j hj := by
  rw [vertex, dite_eq_left hj, Fin.val_castLE]

private lemma vertex_of_ne_zero {j : Fin (d + 1)} (hj : ¬ yonedaEquiv e.p j = 0) :
    (vertex e j : ℕ) = n + 1 + rightVertex e j hj := by
  rw [vertex, dite_eq_right hj, Fin.val_cast, Fin.val_natAdd]

/-- The vertex of the image of a simplex {lean}`y` over $`0` under the map to $`\Delta[n]` is the
image of the vertex of {lean}`y`. -/
private lemma left_app_apply {a : ℕ} (y : Δ[d] _⦋a⦌) (hy : y ∈ (joinFiber e.p 0).obj _)
    (t : Fin (a + 1)) (ht : yonedaEquiv e.p (y t) = 0) :
    e.left.app _ ⟨y, hy⟩ t = leftVertex e (y t) ht :=
  stdSimplex.subcomplex_hom_app_apply _ _ _ _ _

private lemma right_app_apply {a : ℕ} (y : Δ[d] _⦋a⦌) (hy : y ∈ (joinFiber e.p 1).obj _)
    (t : Fin (a + 1)) (ht : ¬ yonedaEquiv e.p (y t) = 0) :
    e.right.app _ ⟨y, hy⟩ t = rightVertex e (y t) ht :=
  stdSimplex.subcomplex_hom_app_apply _ _ _ _ _

private lemma monotone_vertex : Monotone (vertex e) := by
  intro j k hjk
  have hp : yonedaEquiv e.p j ≤ yonedaEquiv e.p k := stdSimplex.monotone_apply _ hjk
  rw [Fin.le_def]
  by_cases hj : yonedaEquiv e.p j = 0 <;> by_cases hk : yonedaEquiv e.p k = 0
  · rw [vertex_of_eq_zero e hj, vertex_of_eq_zero e hk, leftVertex, leftVertex]
    exact joinFiber_hom_vertex_le e.left hjk hj hk
  · rw [vertex_of_eq_zero e hj, vertex_of_ne_zero e hk]
    omega
  · rw [hk, Fin.eq_one_of_ne_zero _ hj] at hp
    exact absurd hp (by decide)
  · rw [vertex_of_ne_zero e hj, vertex_of_ne_zero e hk, rightVertex, rightVertex]
    have := joinFiber_hom_vertex_le e.right hjk (Fin.eq_one_of_ne_zero _ hj)
      (Fin.eq_one_of_ne_zero _ hk)
    rw [Fin.le_def] at this
    omega

private lemma vertex_precomp {d' : ℕ} (g : Δ[d'] ⟶ Δ[d]) (j : Fin (d' + 1)) :
    vertex (e.precomp g) j = vertex e (yonedaEquiv g j) := by
  have hp : yonedaEquiv (e.precomp g).p j = yonedaEquiv e.p (yonedaEquiv g j) := by
    rw [JoinData.precomp_p, stdSimplex.yonedaEquiv_comp_apply]
  have hv := stdSimplex.hom_app_obj₀Equiv_symm g j
  apply Fin.ext
  by_cases hj : yonedaEquiv e.p (yonedaEquiv g j) = 0
  · rw [vertex_of_eq_zero _ (hp.trans hj), vertex_of_eq_zero _ hj, leftVertex, leftVertex,
      JoinData.precomp_left_app]
    simp only [hv]
  · rw [vertex_of_ne_zero _ (hp ▸ hj), vertex_of_ne_zero _ hj, rightVertex, rightVertex,
      JoinData.precomp_right_app]
    simp only [hv]

end vertex

/-- The simplex of $`\Delta[n + m + 1]` with vertices $`\operatorname{vertex}(e)`, for the join data
$`e` of a simplex {lean}`s` of $`\Delta[n] \star \Delta[m]`. -/
private def toStdSimplexObj (s : (join Δ[n] Δ[m]) _⦋d⦌) : Δ[n + m + 1] _⦋d⦌ :=
  stdSimplex.objMk ⟨vertex (objEquiv s), monotone_vertex _⟩

private lemma toStdSimplexObj_apply (s : (join Δ[n] Δ[m]) _⦋d⦌) (j : Fin (d + 1)) :
    toStdSimplexObj s j = vertex (objEquiv s) j :=
  (rfl)

variable (n m) in
/-- The map $`\Delta[n] \star \Delta[m] \longrightarrow \Delta[n + m + 1]` sending a simplex with
join data $`e` to the simplex with vertices $`\operatorname{vertex}(e)`. -/
private def toStdSimplex : join Δ[n] Δ[m] ⟶ Δ[n + m + 1] where
  app d := ↾fun s ↦ toStdSimplexObj (d := d.unop.len) s
  naturality d d' f := by
    ext s
    induction d using Opposite.rec with | op d
    induction d' using Opposite.rec with | op d'
    induction d using SimplexCategory.rec with | _ d
    induction d' using SimplexCategory.rec with | _ d'
    refine stdSimplex.ext _ _ fun j ↦ ?_
    simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
    rw [toStdSimplexObj_apply, objEquiv_map, vertex_precomp, stdSimplex.obj_map_apply,
      toStdSimplexObj_apply, yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]

private lemma toStdSimplex_app_apply (s : (join Δ[n] Δ[m]) _⦋d⦌) (j : Fin (d + 1)) :
    (toStdSimplex n m).app _ s j = vertex (objEquiv s) j :=
  (rfl)

private lemma yonedaEquiv_splitData_p (k : Fin (n + m + 2)) :
    yonedaEquiv (splitData n m).p k = if (k : ℕ) ≤ n then 0 else 1 := by
  rw [splitData, stdSimplex.yonedaEquiv_eq_app_id, map_splitHom_app_apply,
    stdSimplex.yonedaEquiv_id_apply]

private lemma splitData_left_app_apply {a : ℕ} (y : (joinFiber (splitData n m).p 0).obj (op ⦋a⦌))
    (t : Fin (a + 1)) : ((splitData n m).left.app _ y t : ℕ) = min (y.val t : ℕ) n :=
  (rfl)

private lemma splitData_right_app_apply {a : ℕ} (y : (joinFiber (splitData n m).p 1).obj (op ⦋a⦌))
    (t : Fin (a + 1)) : ((splitData n m).right.app _ y t : ℕ) = y.val t - (n + 1) :=
  (rfl)

private lemma vertex_splitData (k : Fin (n + m + 2)) : vertex (splitData n m) k = k := by
  have hp := yonedaEquiv_splitData_p (n := n) (m := m) k
  apply Fin.ext
  by_cases hk : (k : ℕ) ≤ n
  · rw [ite_eq_left hk] at hp
    rw [vertex_of_eq_zero _ hp, leftVertex, splitData_left_app_apply]
    simp only [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.const_apply]
    omega
  · rw [ite_eq_right hk] at hp
    rw [vertex_of_ne_zero _ (by rw [hp]; decide), rightVertex, splitData_right_app_apply]
    simp only [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.const_apply]
    omega

private lemma vertex_splitData_precomp (x : Δ[n + m + 1] _⦋d⦌) (j : Fin (d + 1)) :
    vertex ((splitData n m).precomp (yonedaEquiv.symm x)) j = x j := by
  rw [vertex_precomp, Equiv.apply_symm_apply, vertex_splitData]

private lemma toStdSimplex_comp_homEquiv_symm :
    toStdSimplex n m ≫ homEquiv.symm (splitData n m) = 𝟙 _ := by
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ d
  apply objEquiv.injective
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    homEquiv_symm_app, Equiv.apply_symm_apply, NatTrans.id_app, ConcreteCategory.id_apply]
  set x := (toStdSimplex n m).app _ s
  have hx (k : Fin (d + 1)) : x k = vertex (objEquiv s) k := toStdSimplex_app_apply s k
  refine JoinData.ext ?_ ?_ ?_
  · refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
    rw [JoinData.precomp_p, yonedaEquiv_comp, Equiv.apply_symm_apply, splitData,
      map_splitHom_app_apply, hx]
    by_cases hj : yonedaEquiv (objEquiv s).p j = 0
    · rw [vertex_of_eq_zero _ hj, ite_eq_left (Nat.lt_succ_iff.1 (Fin.isLt _)), hj]
    · rw [vertex_of_ne_zero _ hj, ite_eq_right (by omega), Fin.eq_one_of_ne_zero _ hj]
  · intro k y hy hy'
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ k
    refine stdSimplex.ext _ _ fun t ↦ Fin.ext ?_
    have ht := yonedaEquiv_apply_of_mem_joinFiber hy' t
    rw [JoinData.precomp_left_app, splitData_left_app_apply, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply, hx, vertex_of_eq_zero _ ht, left_app_apply _ _ _ _ ht]
    omega
  · intro k y hy hy'
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ k
    refine stdSimplex.ext _ _ fun t ↦ Fin.ext ?_
    have ht : ¬ yonedaEquiv (objEquiv s).p (y t) = 0 := by
      rw [yonedaEquiv_apply_of_mem_joinFiber hy' t]
      decide
    rw [JoinData.precomp_right_app, splitData_right_app_apply, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply, hx, vertex_of_ne_zero _ ht, right_app_apply _ _ _ _ ht]
    omega

private lemma homEquiv_symm_comp_toStdSimplex :
    homEquiv.symm (splitData n m) ≫ toStdSimplex n m = 𝟙 _ := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  refine stdSimplex.ext _ _ fun j ↦ ?_
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    NatTrans.id_app, ConcreteCategory.id_apply]
  rw [toStdSimplex_app_apply, homEquiv_symm_app, Equiv.apply_symm_apply,
    vertex_splitData_precomp]

variable (n m) in
/-- *The join of standard simplices*: $`\Delta[n] \star \Delta[m]` is isomorphic to
$`\Delta[n + m + 1]`, with $`\Delta[n]` and $`\Delta[m]` as the faces spanned by the first $`n + 1`
and the last $`m + 1` vertices. -/
noncomputable def stdSimplexIso : join Δ[n] Δ[m] ≅ Δ[n + m + 1] where
  hom := toStdSimplex n m
  inv := homEquiv.symm (splitData n m)
  hom_inv_id := toStdSimplex_comp_homEquiv_symm
  inv_hom_id := homEquiv_symm_comp_toStdSimplex

private lemma objEquiv_stdSimplexIso_inv_app (x : Δ[n + m + 1] _⦋d⦌) :
    objEquiv ((stdSimplexIso n m).inv.app _ x) = (splitData n m).precomp (yonedaEquiv.symm x) := by
  rw [stdSimplexIso, homEquiv_symm_app, Equiv.apply_symm_apply]

private lemma stdSimplexIso_hom_app_apply (s : (join Δ[n] Δ[m]) _⦋d⦌) (j : Fin (d + 1)) :
    (stdSimplexIso n m).hom.app _ s j = vertex (objEquiv s) j :=
  (rfl)

/-- The vertex {lean}`j` of $`\Delta[n + m + 1]` lies over the vertex $`0` of $`\Delta[1]` in
$`\Delta[n] \star \Delta[m]` exactly when $`j \le n`. -/
@[simp]
lemma yonedaEquiv_stdSimplexIso_inv_comp_π (j : Fin (n + m + 2)) :
    yonedaEquiv ((stdSimplexIso n m).inv ≫ π Δ[n] Δ[m]) j = if (j : ℕ) ≤ n then 0 else 1 := by
  rw [yonedaEquiv_comp, π_app, stdSimplex.yonedaEquiv_eq_app_id (stdSimplexIso n m).inv,
    objEquiv_stdSimplexIso_inv_app, JoinData.precomp_p, stdSimplex.yonedaEquiv_comp_apply,
    Equiv.apply_symm_apply, yonedaEquiv_splitData_p, stdSimplex.yonedaEquiv_id_apply]

/-- Under $`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, $`\Delta[n]` is the face on the
first $`n + 1` vertices. -/
@[simp]
lemma yonedaEquiv_inl_comp_stdSimplexIso_hom (j : Fin (n + 1)) :
    yonedaEquiv (inl Δ[n] Δ[m] ≫ (stdSimplexIso n m).hom) j = Fin.castLE (by omega) j := by
  have he : objEquiv (yonedaEquiv (inl Δ[n] Δ[m])) = (univ Δ[n] Δ[m]).precomp (inl Δ[n] Δ[m]) := by
    rw [← univ_precomp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hp : yonedaEquiv (objEquiv (yonedaEquiv (inl Δ[n] Δ[m]))).p j = 0 := by
    rw [he, JoinData.precomp_p, univ_p, inl_π, stdSimplex.yonedaEquiv_eq_app_id,
      stdSimplex.const_app_apply]
  apply Fin.ext
  rw [yonedaEquiv_comp, stdSimplexIso_hom_app_apply, vertex_of_eq_zero _ hp, Fin.val_castLE,
    leftVertex, JoinData.congr_left_app he _ _ (by rwa [← he, obj₀Equiv_symm_mem_joinFiber_iff]),
    JoinData.precomp_left_app]
  exact congrArg (fun v : Δ[n] _⦋0⦌ ↦ (v 0 : ℕ)) (univ_left_app_inl_app _ _)

/-- Under $`\Delta[1] \star \Delta[m] \cong \Delta[1 + m + 1]`, $`\Delta[1]` is the edge from $`0`
to $`1`. -/
lemma yonedaEquiv_inl_comp_stdSimplexIso_hom_eq_edge (m : ℕ) :
    yonedaEquiv (inl Δ[1] Δ[m] ≫ (stdSimplexIso 1 m).hom) =
      stdSimplex.edge (1 + m + 1) 0 1 (Fin.zero_le _) := by
  refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [yonedaEquiv_inl_comp_stdSimplexIso_hom]
  fin_cases j <;> rfl

/-- Under $`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, $`\Delta[m]` is the face on the last
$`m + 1` vertices. -/
@[simp]
lemma yonedaEquiv_inr_comp_stdSimplexIso_hom (j : Fin (m + 1)) :
    yonedaEquiv (inr Δ[n] Δ[m] ≫ (stdSimplexIso n m).hom) j =
      Fin.cast (by omega) (Fin.natAdd (n + 1) j) := by
  have he : objEquiv (yonedaEquiv (inr Δ[n] Δ[m])) = (univ Δ[n] Δ[m]).precomp (inr Δ[n] Δ[m]) := by
    rw [← univ_precomp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hp : ¬ yonedaEquiv (objEquiv (yonedaEquiv (inr Δ[n] Δ[m]))).p j = 0 := by
    rw [he, JoinData.precomp_p, univ_p, inr_π, stdSimplex.yonedaEquiv_eq_app_id,
      stdSimplex.const_app_apply]
    decide
  apply Fin.ext
  rw [yonedaEquiv_comp, stdSimplexIso_hom_app_apply, vertex_of_ne_zero _ hp, Fin.val_cast,
    Fin.val_natAdd, rightVertex, JoinData.congr_right_app he _ _
      (by rw [← he, obj₀Equiv_symm_mem_joinFiber_iff]; exact Fin.eq_one_of_ne_zero _ hp),
    JoinData.precomp_right_app]
  exact congrArg (fun v : Δ[m] _⦋0⦌ ↦ n + 1 + (v 0 : ℕ)) (univ_right_app_inr_app _ _)

/-- The value in $`\mathbb{N}` of {name}`SSet.join.yonedaEquiv_inl_comp_stdSimplexIso_hom`: under
$`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, the vertex {lean}`j` of $`\Delta[n]` is the
vertex {lean}`j`. -/
lemma val_yonedaEquiv_inl_comp_stdSimplexIso_hom (j : Fin (n + 1)) :
    (yonedaEquiv (inl Δ[n] Δ[m] ≫ (stdSimplexIso n m).hom) j : ℕ) = j :=
  congrArg Fin.val (yonedaEquiv_inl_comp_stdSimplexIso_hom j)

/-- The value in $`\mathbb{N}` of {name}`SSet.join.yonedaEquiv_inr_comp_stdSimplexIso_hom`: under
$`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, the vertex {lean}`j` of $`\Delta[m]` is the
vertex $`n + 1 + j`. -/
lemma val_yonedaEquiv_inr_comp_stdSimplexIso_hom (j : Fin (m + 1)) :
    (yonedaEquiv (inr Δ[n] Δ[m] ≫ (stdSimplexIso n m).hom) j : ℕ) = n + 1 + j :=
  congrArg Fin.val (yonedaEquiv_inr_comp_stdSimplexIso_hom j)

/-- A simplex {lean}`F` of $`\Delta[n]`, pushed into $`\Delta[n + m + 1]` through
$`\Delta[n] \star \Delta[m]`, has the same vertices as {lean}`F`. -/
lemma val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom (F : Δ[d] ⟶ Δ[n]) (j : Fin (d + 1)) :
    (yonedaEquiv (F ≫ inl Δ[n] Δ[m] ≫ (stdSimplexIso n m).hom) j : ℕ) = yonedaEquiv F j := by
  rw [stdSimplex.yonedaEquiv_comp_apply, val_yonedaEquiv_inl_comp_stdSimplexIso_hom]

/-- A simplex {lean}`F` of $`\Delta[m]`, pushed into $`\Delta[n + m + 1]` through
$`\Delta[n] \star \Delta[m]`, has its vertices shifted by $`n + 1`. -/
lemma val_yonedaEquiv_comp_inr_comp_stdSimplexIso_hom (F : Δ[d] ⟶ Δ[m]) (j : Fin (d + 1)) :
    (yonedaEquiv (F ≫ inr Δ[n] Δ[m] ≫ (stdSimplexIso n m).hom) j : ℕ) =
      n + 1 + yonedaEquiv F j := by
  rw [stdSimplex.yonedaEquiv_comp_apply, val_yonedaEquiv_inr_comp_stdSimplexIso_hom]

section cone

/-! ### Cones $`\Delta[0] \star \Delta[n]` -/

/-- Under $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the cone point is the vertex $`0`. -/
@[reassoc]
lemma inl_comp_stdSimplexIso_hom (n : ℕ) :
    inl Δ[0] Δ[n] ≫ (stdSimplexIso 0 n).hom =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ 0) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  rw [yonedaEquiv_inl_comp_stdSimplexIso_hom, yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
  fin_cases i
  rfl

variable (n) in
/-- The cone $`\Delta[0] \star \Delta[n]` is the standard simplex $`\Delta[n + 1]`: the isomorphism
{lean}`stdSimplexIso 0 n`, with its target $`\Delta[0 + n + 1]` written as $`\Delta[n + 1]`. -/
noncomputable def coneIso : join Δ[0] Δ[n] ≅ (Δ[n + 1] : SSet.{u}) :=
  (stdSimplexIso 0 n).trans (stdSimplex.mapIso (eqToIso (by simp : ⦋0 + n + 1⦌ = ⦋n + 1⦌)))

/-- Under $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the cone point is the vertex $`0`. -/
@[reassoc (attr := simp)]
lemma inl_comp_coneIso_hom :
    inl Δ[0] Δ[n] ≫ (coneIso.{u} n).hom = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) := by
  rw [coneIso, Iso.trans_hom, Functor.mapIso_hom, inl_comp_stdSimplexIso_hom_assoc,
    ← Functor.map_comp]
  congr 1
  ext i : 3
  simp [SimplexCategory.eqToHom_toOrderHom]

/-- Under $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the base $`\Delta[n]` is the face
opposite to the vertex $`0`.
-/
@[reassoc (attr := simp)]
lemma inr_comp_coneIso_hom :
    inr Δ[0] Δ[n] ≫ (coneIso.{u} n).hom = stdSimplex.δ 0 := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  rw [coneIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    stdSimplex.yonedaEquiv_comp_apply, yonedaEquiv_inr_comp_stdSimplexIso_hom]
  ext
  simp [CosimplicialObject.δ, SimplexCategory.δ, SimplexCategory.eqToHom_toOrderHom]

/-- The vertex $`0` of $`\Delta[n + 1]` is the cone point of $`\Delta[0] \star \Delta[n]`. -/
@[reassoc (attr := simp)]
lemma const_zero_comp_coneIso_inv :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ (coneIso.{u} n).inv = inl _ _ := by
  rw [Iso.comp_inv_eq, inl_comp_coneIso_hom]

/-- The face of $`\Delta[n + 1]` opposite to the vertex $`0` is the base of
$`\Delta[0] \star \Delta[n]`. -/
@[reassoc (attr := simp)]
lemma δ_zero_comp_coneIso_inv : stdSimplex.δ 0 ≫ (coneIso.{u} n).inv = inr _ _ := by
  rw [Iso.comp_inv_eq, inr_comp_coneIso_hom]

/-- The isomorphism $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]` is natural in $`\Delta[n]`,
where maps of $`\Delta[n + 1]` fix the cone point $`0` ({name}`SimplexCategory.vertexJoin`). -/
@[reassoc]
lemma map_comp_coneIso_hom {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    map (𝟙 Δ[0]) (stdSimplex.map f) ≫ (coneIso.{u} n).hom =
      (coneIso m).hom ≫ stdSimplex.map (SimplexCategory.vertexJoin.map f) := by
  -- `rw` does not see `Δ[m + 1]` as the source of `stdSimplex.map (vertexJoin.map f)`, so the
  -- composites with it are computed by `Eq.trans`.
  refine hom_ext_stdSimplex ?_ ?_
  · rw [inl_map_assoc, Category.id_comp, inl_comp_coneIso_hom]
    exact ((inl_comp_coneIso_hom_assoc _).trans ((Functor.map_comp _ _ _).symm.trans
      (congrArg _ (SimplexCategory.const_zero_comp_vertexJoin_map f)))).symm
  · rw [inr_map_assoc, inr_comp_coneIso_hom]
    exact ((Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (SimplexCategory.δ_zero_comp_vertexJoin_map f).symm).trans
        (Functor.map_comp _ _ _))).trans (inr_comp_coneIso_hom_assoc _).symm

/-- The inverse of $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]` is natural in $`\Delta[n]`,
where maps of $`\Delta[n + 1]` fix the cone point $`0` ({name}`SimplexCategory.vertexJoin`). -/
@[reassoc]
lemma vertexJoin_map_comp_coneIso_inv {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.map (SimplexCategory.vertexJoin.map f) ≫ (coneIso.{u} n).inv =
      (coneIso m).inv ≫ map (𝟙 Δ[0]) (stdSimplex.map f) := by
  -- As for `map_comp_coneIso_hom`, the composites are computed by `Eq.trans`.
  exact (Iso.inv_hom_id_assoc (coneIso m) _).symm.trans (congrArg ((coneIso m).inv ≫ ·)
    ((map_comp_coneIso_hom_assoc f _).symm.trans
      ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))))

variable (n) in
/-- The cone isomorphism is {lean}`stdSimplexIso 0 n`, followed by the identification of its target
$`\Delta[0 + n + 1]` with $`\Delta[n + 1]`. For a numeral {lean}`n` this identification is the
identity, so that, for instance, {lean}`(coneIso 2).hom` is {lean}`(stdSimplexIso 0 2).hom`. -/
lemma coneIso_hom_eq : (coneIso.{u} n).hom = (stdSimplexIso 0 n).hom ≫ eqToHom (by simp) := by
  simp [coneIso, eqToHom_map]

/-- Under $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the face of $`\Delta[n + 2]` opposite to
the vertex $`i + 1` is the cone on the face of $`\Delta[n + 1]` opposite to the vertex {lean}`i`. -/
@[reassoc]
lemma δ_succ_comp_coneIso_inv (i : Fin (n + 2)) :
    stdSimplex.δ i.succ ≫ (coneIso.{u} (n + 1)).inv =
      (coneIso n).inv ≫ map (𝟙 Δ[0]) (stdSimplex.δ i) := by
  have h := vertexJoin_map_comp_coneIso_inv.{u} (SimplexCategory.δ i)
  rw [SimplexCategory.vertexJoin_map_δ] at h
  -- `h` is the claim, with `Δ[n + 1]` written as `stdSimplex.obj (vertexJoin.obj ⦋n⦌)`.
  exact h

/-- For $`n = 0`, the cone isomorphism is
{lean}`(stdSimplexIso 0 0 : join Δ[0] Δ[0] ≅ Δ[1])`. -/
lemma coneIso_zero : coneIso.{u} 0 = stdSimplexIso 0 0 :=
  Iso.ext (by simp [coneIso])

/-- The projection $`\Delta[0] \star \Delta[0] \longrightarrow \Delta[1]` is the isomorphism
{lean}`SSet.join.stdSimplexIso 0 0`. -/
lemma stdSimplexIso_zero_zero_hom :
    (stdSimplexIso.{u} 0 0).hom = π (Δ[0] : SSet.{u}) Δ[0] := by
  refine hom_ext_stdSimplex ?_ ?_
  · rw [inl_π]
    refine stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun j ↦ ?_
    exact (yonedaEquiv_inl_comp_stdSimplexIso_hom j).trans (by fin_cases j; rfl)
  · rw [inr_π]
    refine stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun j ↦ ?_
    exact (yonedaEquiv_inr_comp_stdSimplexIso_hom j).trans (by fin_cases j; rfl)

/-- Under $`\Delta[0] \star \Delta[0] \cong \Delta[1]`, the cone point is the source of the edge. -/
lemma δ_one_comp_stdSimplexIso_inv :
    stdSimplex.δ 1 ≫ (stdSimplexIso 0 0).inv = inl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq, inl_comp_stdSimplexIso_hom]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  rfl

/-- Under $`\Delta[0] \star \Delta[0] \cong \Delta[1]`, the base of the cone is the target of the
edge. -/
lemma δ_zero_comp_stdSimplexIso_inv :
    stdSimplex.δ 0 ≫ (stdSimplexIso 0 0).inv = inr (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  -- `rw` cannot match the instance arguments of the coercion here, so the vertex of the base is
  -- read off from `yonedaEquiv_inr_comp_stdSimplexIso_hom` by `Eq.trans`.
  refine Eq.trans ?_ (yonedaEquiv_inr_comp_stdSimplexIso_hom i).symm
  fin_cases i
  rfl

/-- Under $`\Delta[0] \star \Delta[0] \cong \Delta[1]`, the cone point is the vertex $`0`. -/
@[reassoc]
lemma inl_comp_stdSimplexIso_zero_zero_hom :
    inl (Δ[0] : SSet.{u}) Δ[0] ≫ (stdSimplexIso 0 0).hom = stdSimplex.δ 1 := by
  rw [← δ_one_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Under $`\Delta[0] \star \Delta[0] \cong \Delta[1]`, the base of the cone is the vertex $`1`. -/
@[reassoc]
lemma inr_comp_stdSimplexIso_zero_zero_hom :
    inr (Δ[0] : SSet.{u}) Δ[0] ≫ (stdSimplexIso 0 0).hom = stdSimplex.δ 0 := by
  rw [← δ_zero_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Maps $`\Delta[0] \star \Delta[0] \longrightarrow X` sending the cone point to {lean}`y` and the
base to {lean}`x` are the edges from {lean}`y` to {lean}`x`, through
$`\Delta[0] \star \Delta[0] \cong \Delta[1]`. -/
noncomputable def coneEdgeEquiv {X : SSet.{u}} (x y : X _⦋0⦌) :
    {τ : join Δ[0] Δ[0] ⟶ X // inl _ _ ≫ τ = const y ∧ inr _ _ ≫ τ = const x} ≃ Edge y x where
  toFun τ := Edge.mk (yonedaEquiv ((stdSimplexIso 0 0).inv ≫ τ.val))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% δ_one_comp_stdSimplexIso_inv, τ.property.1,
      yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% δ_zero_comp_stdSimplexIso_inv,
        τ.property.2,
      yonedaEquiv_const])
  invFun e := ⟨(stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.edge,
    by rw [← δ_one_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero],
    by rw [← δ_zero_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_zero]⟩
  left_inv τ := Subtype.ext (by simp)
  right_inv e := Edge.ext (by simp)

/-- The edge attached to a map $`\tau : \Delta[0] \star \Delta[0] \longrightarrow X` is its
composite with $`\Delta[1] \cong \Delta[0] \star \Delta[0]`. -/
@[simp]
lemma coneEdgeEquiv_apply_edge {X : SSet.{u}} (x y : X _⦋0⦌)
    (τ : {τ : join Δ[0] Δ[0] ⟶ X // inl _ _ ≫ τ = const y ∧ inr _ _ ≫ τ = const x}) :
    (coneEdgeEquiv x y τ).edge = yonedaEquiv ((stdSimplexIso 0 0).inv ≫ τ.val) :=
  (rfl)

/-- The map $`\Delta[0] \star \Delta[0] \longrightarrow X` attached to an edge {lean}`e` is the
composite of $`\Delta[0] \star \Delta[0] \cong \Delta[1]` with {lean}`e`. -/
@[simp]
lemma coneEdgeEquiv_symm_apply_coe {X : SSet.{u}} (x y : X _⦋0⦌) (e : Edge y x) :
    ((coneEdgeEquiv x y).symm e).val = (stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.edge :=
  (rfl)

/-- Under $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the first edge of the spine of
$`\Delta[n + 1]` is the cone on the vertex $`0` of $`\Delta[n]`. -/
lemma mkOfSucc_zero_comp_stdSimplexIso_inv (n : ℕ) :
    stdSimplex.map (SimplexCategory.mkOfSucc 0) ≫ (stdSimplexIso 0 n).inv =
      (stdSimplexIso 0 0).inv ≫ map (𝟙 _) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  -- The vertices `0` and `1` of an edge `F` are the vertices of its faces `δ 1` and `δ 0`.
  have hδ₁ (F : Δ[0 + 0 + 1] ⟶ Δ[0 + n + 1]) :
      yonedaEquiv F 0 = yonedaEquiv (stdSimplex.δ 1 ≫ F) 0 := by
    simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
  have hδ₀ (F : Δ[0 + 0 + 1] ⟶ Δ[0 + n + 1]) :
      yonedaEquiv F 1 = yonedaEquiv (stdSimplex.δ 0 ≫ F) 0 := by
    simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
  refine yonedaEquiv.injective (stdSimplex.ext _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [hδ₁ ((stdSimplexIso 0 0).inv ≫ _), reassoc_of% δ_one_comp_stdSimplexIso_inv]
    simp only [inl_map_assoc, Category.id_comp, yonedaEquiv_inl_comp_stdSimplexIso_hom,
      Fin.castLE_zero, yonedaEquiv_map]
    exact SimplexCategory.mkOfSucc_homToOrderHom_zero 0
  · rw [hδ₀ ((stdSimplexIso 0 0).inv ≫ _), reassoc_of% δ_zero_comp_stdSimplexIso_inv]
    simp only [inr_map_assoc, yonedaEquiv_comp _ (inr _ _ ≫ (stdSimplexIso 0 n).hom),
      stdSimplex.hom_app_apply, yonedaEquiv_inr_comp_stdSimplexIso_hom, yonedaEquiv_map]
    -- Both sides are the vertex `1`: `mkOfSucc 0` sends `1` to `1`, and the constant map sends `0`
    -- to `0`; `simp` cannot see this through the dimension `⦋0 + 0 + 1⦌` of the edge.
    rfl

/-- Under $`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`, the edges of the spine of
$`\Delta[n + 1]` other than the first one are the edges of the spine of $`\Delta[n]`. -/
lemma mkOfSucc_succ_comp_stdSimplexIso_inv (n : ℕ) (j : Fin (0 + n)) :
    stdSimplex.map (SimplexCategory.mkOfSucc j.succ) ≫ (stdSimplexIso 0 n).inv =
      stdSimplex.map (SimplexCategory.mkOfSucc (j.cast (by omega) : Fin n)) ≫ inr _ _ := by
  rw [Iso.comp_inv_eq]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  simp only [Category.assoc, yonedaEquiv_comp _ (inr _ _ ≫ (stdSimplexIso 0 n).hom),
    stdSimplex.hom_app_apply, yonedaEquiv_inr_comp_stdSimplexIso_hom, yonedaEquiv_map]
  -- `simp` does not index the vertices of the edges produced by `yonedaEquiv_map` under
  -- `stdSimplex.objEquiv_symm_apply`, so it is applied to both sides by `rw`.
  rw [stdSimplex.objEquiv_symm_apply, stdSimplex.objEquiv_symm_apply]
  fin_cases i <;> simp [Fin.ext_iff] <;> omega

/-- Maps from the cone $`\Delta[0] \star \Delta[n]` to a strict Segal simplicial set, such as the
nerve of a category, are determined by their restrictions to the base $`\Delta[n]` and to the edge
$`\Delta[0] \star \{0\}` from the cone point to the vertex $`0`: these contain the spine of
$`\Delta[0] \star \Delta[n] \cong \Delta[n + 1]`. -/
theorem hom_ext_of_isStrictSegal {X : SSet.{u}} [X.IsStrictSegal] {n : ℕ}
    {σ σ' : join Δ[0] Δ[n] ⟶ X}
    (h₀ : map (𝟙 _) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫ σ =
      map (𝟙 _) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫ σ')
    (h : inr _ _ ≫ σ = inr _ _ ≫ σ') : σ = σ' := by
  rw [← cancel_epi (stdSimplexIso 0 n).inv]
  apply yonedaEquiv.injective
  refine (IsStrictSegal.segal (X := X) _).injective (Path.ext' fun i ↦ ?_)
  rw [spine_arrow, spine_arrow, yonedaEquiv_naturality, yonedaEquiv_naturality]
  cases i using Fin.cases with
  | zero => simp only [reassoc_of% mkOfSucc_zero_comp_stdSimplexIso_inv, h₀]
  | succ j => simp only [reassoc_of% mkOfSucc_succ_comp_stdSimplexIso_inv, h]

end cone

/-- A standard simplex over $`\Delta[1]` whose vertex $`0` lies over $`0` is, over $`\Delta[1]`, the
join of the standard simplex on its vertices over $`0` with a simplicial set which is either empty
or a standard simplex. -/
lemma exists_iso_stdSimplex {n : ℕ} (p : Δ[n] ⟶ Δ[1]) (hp : yonedaEquiv p 0 = 0) :
    ∃ (a : ℕ) (Y : SSet.{u}) (e : Δ[n] ≅ join Δ[a] Y), e.hom ≫ π _ _ = p ∧
      (¬ Y.Nonempty ∨ ∃ b, Y = Δ[b]) := by
  by_cases h : ∃ j, yonedaEquiv p j = 1
  · -- The first vertex over `1` is the successor of some vertex `a`.
    obtain ⟨j₀, h₁, hmin⟩ := WellFounded.has_min wellFounded_lt {j | yonedaEquiv p j = 1} h
    obtain ⟨a, ha⟩ : ∃ a, (j₀ : ℕ) = a + 1 := Nat.exists_eq_succ_of_ne_zero fun h₀ ↦ by
      have : yonedaEquiv p j₀ = 1 := h₁
      simp [show j₀ = 0 from Fin.ext h₀, hp] at this
    obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 1 := ⟨n - (a + 1), by omega⟩
    have ha (j) : yonedaEquiv p j = if (j : ℕ) ≤ a then 0 else 1 := by
      split_ifs with hj
      · by_contra h'
        exact hmin j (Fin.eq_one_of_ne_zero _ h') (Fin.lt_def.2 (by omega))
      · have h₂ : yonedaEquiv p j₀ ≤ yonedaEquiv p j :=
          stdSimplex.monotone_apply _ (Fin.le_def.2 (by omega))
        exact le_antisymm (Fin.le_last _) (h₁ ▸ h₂)
    exact ⟨a, Δ[b], (stdSimplexIso a b).symm,
      yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ by simp [ha j]), .inr ⟨b, rfl⟩⟩
  · have := isIso_inl (K := (Δ[n] : SSet.{u})) (Subcomplex.not_nonempty_bot (X := Δ[0]))
    refine ⟨n, _, asIso (inl Δ[n] ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})), ?_,
      .inl Subcomplex.not_nonempty_bot⟩
    rw [asIso_hom, inl_π]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
    rw [stdSimplex.yonedaEquiv_eq_app_id, stdSimplex.const_app_apply]
    have := fun h' ↦ h ⟨j, Fin.eq_one_of_ne_zero _ h'⟩
    exact .symm (by simpa using this)

/-- A simplex of $`\Delta[k] \star L` whose domain is identified with $`\Delta[a] \star Y` over
$`\Delta[1]` is the join of an operator {lean}`⦋a⦌ ⟶ ⦋k⦌` with a map $`Y \longrightarrow L`. -/
lemma exists_eq_comp_map {n a k : ℕ} {Y L : SSet.{u}} {e : Δ[n] ≅ join Δ[a] Y}
    {z : Δ[n] ⟶ join Δ[k] L} (h : e.hom ≫ π _ _ = z ≫ π _ _) :
    ∃ (u : ⦋a⦌ ⟶ ⦋k⦌) (ρ : Y ⟶ L), z = e.hom ≫ map (stdSimplex.map u) ρ := by
  obtain ⟨u, ρ, hu⟩ := exists_eq_map (F := e.inv ≫ z) (by simp [← h])
  obtain ⟨u, rfl⟩ := stdSimplex.map_surjective u
  exact ⟨u, ρ, by simp [← hu]⟩

section joinVertex

/-! ### Joins $`\Delta[n] \star \Delta[0]` with a final vertex -/

variable (k : SimplexCategory)

/-- The join $`\Delta[n] \star \Delta[0]` with a final vertex is the standard simplex
$`\Delta[n + 1]`, with $`\Delta[n]` as the face opposite to the last vertex: for
{forward_lean}`k = ⦋n⦌`, the isomorphism {forward_lean}`stdSimplexIso n 0`, with its target written
as {lean}`stdSimplex.obj (SimplexCategory.joinVertex.obj k)` so that it is natural in {lean}`k`
({forward}`SSet.join.map_comp_joinVertexIso_hom`). -/
noncomputable def joinVertexIso :
    join (stdSimplex.obj k) Δ[0] ≅ stdSimplex.obj (SimplexCategory.joinVertex.obj k) :=
  stdSimplexIso.{u} k.len 0

/-- Under $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]`, $`\Delta[n]` is the face opposite to the
last vertex. -/
@[reassoc (attr := simp)]
lemma inl_comp_joinVertexIso_hom :
    inl (stdSimplex.obj k) Δ[0] ≫ (joinVertexIso.{u} k).hom =
      stdSimplex.map (SimplexCategory.joinVertexInl k) := by
  induction k using SimplexCategory.rec with | _ n
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  refine (yonedaEquiv_inl_comp_stdSimplexIso_hom (m := 0) i).trans ?_
  rw [yonedaEquiv_map]
  -- `rw` does not see `Δ[n + 1]` as the type of the vertex, so the vertex of the face is read off
  -- by `Eq.trans`.
  refine Eq.trans ?_ (stdSimplex.objEquiv_symm_apply (n := n + 1) _ i).symm
  rw [SimplexCategory.joinVertexInl_mk]
  ext
  simp [SimplexCategory.δ]

/-- Under $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]`, the vertex of $`\Delta[0]` is the last
vertex. -/
@[reassoc (attr := simp)]
lemma inr_comp_joinVertexIso_hom :
    inr (stdSimplex.obj k) Δ[0] ≫ (joinVertexIso.{u} k).hom =
      stdSimplex.map (SimplexCategory.joinVertexInr k) := by
  induction k using SimplexCategory.rec with | _ n
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  refine (yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := 0) i).trans ?_
  rw [yonedaEquiv_map]
  -- As for `inl_comp_joinVertexIso_hom`, the vertex is read off by `Eq.trans`.
  refine Eq.trans ?_ (stdSimplex.objEquiv_symm_apply (n := n + 1) _ i).symm
  rw [SimplexCategory.joinVertexInr_mk]
  fin_cases i
  ext
  simp

/-- The face of $`\Delta[n + 1]` opposite to the last vertex is $`\Delta[n]` in
$`\Delta[n] \star \Delta[0]`. -/
@[reassoc (attr := simp)]
lemma joinVertexInl_comp_joinVertexIso_inv :
    stdSimplex.map (SimplexCategory.joinVertexInl k) ≫ (joinVertexIso.{u} k).inv =
      inl (stdSimplex.obj k) Δ[0] := by
  rw [Iso.comp_inv_eq, inl_comp_joinVertexIso_hom]

/-- The last vertex of $`\Delta[n + 1]` is the vertex of $`\Delta[0]` in
$`\Delta[n] \star \Delta[0]`. -/
@[reassoc (attr := simp)]
lemma joinVertexInr_comp_joinVertexIso_inv :
    stdSimplex.map (SimplexCategory.joinVertexInr k) ≫ (joinVertexIso.{u} k).inv =
      inr (stdSimplex.obj k) Δ[0] := by
  rw [Iso.comp_inv_eq, inr_comp_joinVertexIso_hom]

/-- For $`n = 0`, the isomorphism $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]` is the cone
isomorphism $`\Delta[0] \star \Delta[0] \cong \Delta[1]`. -/
lemma joinVertexIso_zero : joinVertexIso.{u} ⦋0⦌ = coneIso 0 :=
  coneIso_zero.symm

variable {k} {k' : SimplexCategory}

/-- The isomorphism $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]` is natural in $`\Delta[n]`,
where maps of $`\Delta[n + 1]` fix the last vertex ({name}`SimplexCategory.joinVertex`). -/
@[reassoc]
lemma map_comp_joinVertexIso_hom (f : k ⟶ k') :
    map (stdSimplex.map f) (𝟙 Δ[0]) ≫ (joinVertexIso.{u} k').hom =
      (joinVertexIso k).hom ≫ stdSimplex.map (SimplexCategory.joinVertex.map f) := by
  -- `hom_ext_stdSimplex` sees the target as `Δ[k'.len + 1]`, on which the lemmas about
  -- `joinVertexIso` do not rewrite, so both restrictions are computed first.
  have h₁ : inl _ _ ≫ map (stdSimplex.map f) (𝟙 Δ[0]) ≫ (joinVertexIso.{u} k').hom =
      inl _ _ ≫ (joinVertexIso k).hom ≫ stdSimplex.map (SimplexCategory.joinVertex.map f) := by
    rw [inl_map_assoc, inl_comp_joinVertexIso_hom, inl_comp_joinVertexIso_hom_assoc,
      ← Functor.map_comp, ← Functor.map_comp, SimplexCategory.joinVertexInl_comp_joinVertex_map]
  have h₂ : inr _ _ ≫ map (stdSimplex.map f) (𝟙 Δ[0]) ≫ (joinVertexIso.{u} k').hom =
      inr _ _ ≫ (joinVertexIso k).hom ≫ stdSimplex.map (SimplexCategory.joinVertex.map f) := by
    rw [inr_map_assoc, Category.id_comp, inr_comp_joinVertexIso_hom,
      inr_comp_joinVertexIso_hom_assoc, ← Functor.map_comp,
      SimplexCategory.joinVertexInr_comp_joinVertex_map]
  exact hom_ext_stdSimplex h₁ h₂

/-- The inverse of $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]` is natural in $`\Delta[n]`,
where maps of $`\Delta[n + 1]` fix the last vertex ({name}`SimplexCategory.joinVertex`). -/
@[reassoc]
lemma joinVertex_map_comp_joinVertexIso_inv (f : k ⟶ k') :
    stdSimplex.map (SimplexCategory.joinVertex.map f) ≫ (joinVertexIso.{u} k').inv =
      (joinVertexIso k).inv ≫ map (stdSimplex.map f) (𝟙 Δ[0]) := by
  rw [Iso.comp_inv_eq, Category.assoc, map_comp_joinVertexIso_hom, Iso.inv_hom_id_assoc]

/-- Under $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]`, the face opposite to the last vertex is
$`\Delta[n]`. -/
@[reassoc]
lemma δ_last_comp_stdSimplexIso_inv (n : ℕ) :
    stdSimplex.δ (Fin.last (n + 1)) ≫ (stdSimplexIso.{u} n 0).inv = inl Δ[n] Δ[0] := by
  have h := joinVertexInl_comp_joinVertexIso_inv.{u} ⦋n⦌
  rw [SimplexCategory.joinVertexInl_mk] at h
  -- `h` is the claim, with `stdSimplexIso n 0` written as `joinVertexIso ⦋n⦌`.
  exact h

/-- Under $`\Delta[n] \star \Delta[0] \cong \Delta[n + 1]`, the face of $`\Delta[n + 2]` opposite to
a vertex {lean}`i` other than the last one is the join of the face of $`\Delta[n + 1]` opposite to
{lean}`i` with the last vertex. -/
@[reassoc]
lemma δ_castSucc_comp_stdSimplexIso_inv {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.δ i.castSucc ≫ (stdSimplexIso.{u} (n + 1) 0).inv =
      (stdSimplexIso n 0).inv ≫ map (stdSimplex.δ i) (𝟙 Δ[0]) := by
  have h := joinVertex_map_comp_joinVertexIso_inv.{u} (SimplexCategory.δ i)
  rw [SimplexCategory.joinVertex_map_δ] at h
  -- `h` is the claim, with `stdSimplexIso n 0` written as `joinVertexIso ⦋n⦌`.
  exact h

end joinVertex

section horn

/-! ### Pushout-joins of horns and boundaries -/

variable (x : Δ[n + m + 1] _⦋d⦌)

private lemma yonedaEquiv_splitData_precomp_p (t : Fin (d + 1)) :
    yonedaEquiv ((splitData n m).precomp (yonedaEquiv.symm x)).p t =
      if (x t : ℕ) ≤ n then 0 else 1 := by
  rw [JoinData.precomp_p, stdSimplex.yonedaEquiv_comp_apply, Equiv.apply_symm_apply,
    yonedaEquiv_splitData_p]

private lemma le_of_mem_joinFiber_zero {a : ℕ} {y : Δ[d] _⦋a⦌}
    (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 0).obj _)
    (t : Fin (a + 1)) : (x (y t) : ℕ) ≤ n := by
  have h := yonedaEquiv_apply_of_mem_joinFiber hy t
  rw [yonedaEquiv_splitData_precomp_p] at h
  by_contra h'
  rw [ite_eq_right h'] at h
  exact absurd h (by decide)

private lemma lt_of_mem_joinFiber_one {a : ℕ} {y : Δ[d] _⦋a⦌}
    (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 1).obj _)
    (t : Fin (a + 1)) : n < x (y t) := by
  have h := yonedaEquiv_apply_of_mem_joinFiber hy t
  rw [yonedaEquiv_splitData_precomp_p] at h
  by_contra h'
  rw [ite_eq_left (by omega)] at h
  exact absurd h (by decide)

private lemma splitData_precomp_left_app_apply {a : ℕ} (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 0).obj _)
    (t : Fin (a + 1)) :
    (((splitData n m).precomp (yonedaEquiv.symm x)).left.app _ ⟨y, hy⟩ t : ℕ) = x (y t) := by
  rw [JoinData.precomp_left_app, splitData_left_app_apply]
  simp only [stdSimplex.hom_app_apply, Equiv.apply_symm_apply]
  have := le_of_mem_joinFiber_zero x hy t
  omega

private lemma splitData_precomp_right_app_apply {a : ℕ} (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 1).obj _)
    (t : Fin (a + 1)) :
    (((splitData n m).precomp (yonedaEquiv.symm x)).right.app _ ⟨y, hy⟩ t : ℕ) =
      x (y t) - (n + 1) := by
  rw [JoinData.precomp_right_app, splitData_right_app_apply]
  simp only [stdSimplex.hom_app_apply, Equiv.apply_symm_apply]

/-- A section over the first $`n + 1` vertices of a simplex {lean}`x` of $`\Delta[n + m + 1]`: the
vertex $`j` goes to the last vertex of {lean}`x` with image at most $`\max(j, x(0))`. -/
private def lowerSection : Fin (n + 1) →o Fin (d + 1) where
  toFun j := (Finset.univ.filter fun t ↦ (x t : ℕ) ≤ max (j : ℕ) (x 0 : ℕ)).max' ⟨0, by simp⟩
  monotone' j j' h := Finset.max'_subset _ fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at ht h ⊢
    omega

private lemma apply_lowerSection_le (j : Fin (n + 1)) :
    (x (lowerSection x j) : ℕ) ≤ max (j : ℕ) (x 0 : ℕ) := by
  have h := Finset.max'_mem
    (Finset.univ.filter fun t ↦ (x t : ℕ) ≤ max (j : ℕ) (x 0 : ℕ)) ⟨0, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

/-- The section {lean}`lowerSection x` hits every vertex $`j \le n` that {lean}`x` hits. -/
private lemma apply_lowerSection_eq {j : Fin (n + 1)} {t : Fin (d + 1)} (ht : (x t : ℕ) = j) :
    (x (lowerSection x j) : ℕ) = j := by
  have h₀ : x 0 ≤ x t := stdSimplex.monotone_apply x (Fin.zero_le t)
  have h₁ := apply_lowerSection_le x j
  have h₂ : x t ≤ x (lowerSection x j) := stdSimplex.monotone_apply x
    (Finset.le_max' _ _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega))
  rw [Fin.le_def] at h₀ h₂
  omega

private lemma lowerSection_mem (h₀ : (x 0 : ℕ) ≤ n) :
    stdSimplex.objMk (n := ⦋d⦌) (m := op ⦋n⦌) (lowerSection x) ∈
      (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 0).obj _ := by
  refine (mem_joinFiber_iff _ _ _).2 fun t ↦ ?_
  rw [stdSimplex.hom_app_apply, yonedaEquiv_splitData_precomp_p, stdSimplex.objMk_apply]
  have := apply_lowerSection_le x t
  exact ite_eq_left (by omega)

/-- A section over the last $`m + 1` vertices of a simplex {lean}`x` of $`\Delta[n + m + 1]`: the
vertex $`j` goes to the first vertex of {lean}`x` with image at least
$`\min(n + 1 + j, x(d))`. -/
private def upperSection : Fin (m + 1) →o Fin (d + 1) where
  toFun j := (Finset.univ.filter fun t ↦ min (n + 1 + j) (x (Fin.last d) : ℕ) ≤ x t).min'
    ⟨Fin.last d, by simp⟩
  monotone' j j' h := Finset.min'_subset _ fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at ht h ⊢
    omega

private lemma le_apply_upperSection (j : Fin (m + 1)) :
    min (n + 1 + j) (x (Fin.last d) : ℕ) ≤ x (upperSection x j) := by
  have h := Finset.min'_mem
    (Finset.univ.filter fun t ↦ min (n + 1 + j) (x (Fin.last d) : ℕ) ≤ x t) ⟨Fin.last d, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

/-- The section {lean}`upperSection x` hits every vertex $`n + 1 + j` that {lean}`x` hits. -/
private lemma apply_upperSection_eq {j : Fin (m + 1)} {t : Fin (d + 1)}
    (ht : (x t : ℕ) = n + 1 + j) : (x (upperSection x j) : ℕ) = n + 1 + j := by
  have h₀ : x t ≤ x (Fin.last d) := stdSimplex.monotone_apply x (Fin.le_last t)
  have h₁ := le_apply_upperSection x j
  have h₂ : x (upperSection x j) ≤ x t := stdSimplex.monotone_apply x
    (Finset.min'_le _ _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega))
  rw [Fin.le_def] at h₀ h₂
  omega

private lemma upperSection_mem (hlast : n < (x (Fin.last d) : ℕ)) :
    stdSimplex.objMk (n := ⦋d⦌) (m := op ⦋m⦌) (upperSection x) ∈
      (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 1).obj _ := by
  refine (mem_joinFiber_iff _ _ _).2 fun t ↦ ?_
  rw [stdSimplex.hom_app_apply, yonedaEquiv_splitData_precomp_p, stdSimplex.objMk_apply]
  have := le_apply_upperSection x t
  exact ite_eq_right (by omega)

variable {x}

/-- If a simplex {lean}`x` of $`\Delta[n + m + 1]` misses a vertex $`j \le n`, so does every face of
its part in $`\Delta[n]`. -/
private lemma notMem_range_left {j : Fin (n + m + 2)} (hjn : (j : ℕ) ≤ n) (hjx : j ∉ Set.range x)
    {a : ℕ} (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 0).obj _) :
    ⟨j, by omega⟩ ∉ Set.range (((splitData n m).precomp (yonedaEquiv.symm x)).left.app _ ⟨y, hy⟩) :=
  fun ⟨t, ht⟩ ↦ hjx ⟨y t, Fin.ext (by rw [← splitData_precomp_left_app_apply x y hy t, ht])⟩

/-- If a simplex {lean}`x` of $`\Delta[n + m + 1]` misses a vertex $`j > n`, so does every face of
its part in $`\Delta[m]`, at $`j - (n + 1)`. -/
private lemma notMem_range_right {j : Fin (n + m + 2)} (hjn : n < j) (hjx : j ∉ Set.range x)
    {a : ℕ} (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 1).obj _) :
    ⟨j - (n + 1), by omega⟩ ∉
      Set.range (((splitData n m).precomp (yonedaEquiv.symm x)).right.app _ ⟨y, hy⟩) := by
  rintro ⟨t, ht⟩
  have h := splitData_precomp_right_app_apply x y hy t
  have := lt_of_mem_joinFiber_one x hy t
  rw [ht] at h
  exact hjx ⟨y t, Fin.ext (by simp only at h; omega)⟩

/-- If a simplex {lean}`x` of $`\Delta[n + m + 1]` with first vertex at most {lean}`n` hits a vertex
$`j \le n`, the part in $`\Delta[n]` of a face of {lean}`x` hits {lean}`j`. -/
private lemma mem_range_left (h₀ : (x 0 : ℕ) ≤ n) {j : Fin (n + 1)} {t : Fin (d + 1)}
    (ht : (x t : ℕ) = j) :
    j ∈ Set.range (((splitData n m).precomp (yonedaEquiv.symm x)).left.app _
      ⟨_, lowerSection_mem x h₀⟩) :=
  ⟨j, Fin.ext (by rw [splitData_precomp_left_app_apply, stdSimplex.objMk_apply,
    apply_lowerSection_eq x ht])⟩

/-- If a simplex {lean}`x` of $`\Delta[n + m + 1]` with last vertex above {lean}`n` hits a vertex
$`n + 1 + j`, the part in $`\Delta[m]` of a face of {lean}`x` hits {lean}`j`. -/
private lemma mem_range_right (hlast : n < (x (Fin.last d) : ℕ)) {j : Fin (m + 1)}
    {t : Fin (d + 1)} (ht : (x t : ℕ) = n + 1 + j) :
    j ∈ Set.range (((splitData n m).precomp (yonedaEquiv.symm x)).right.app _
      ⟨_, upperSection_mem x hlast⟩) :=
  ⟨j, Fin.ext (by rw [splitData_precomp_right_app_apply, stdSimplex.objMk_apply,
    apply_upperSection_eq x ht]; omega)⟩

/-- If a simplex {lean}`x` of $`\Delta[n + m + 1]` hits a vertex $`j \le n`, its first vertex is at
most {lean}`n`. -/
private lemma apply_zero_le {j : Fin (n + m + 2)} (hjn : (j : ℕ) ≤ n) (hjx : j ∈ Set.range x) :
    (x 0 : ℕ) ≤ n := by
  obtain ⟨t, rfl⟩ := hjx
  have h : x 0 ≤ x t := stdSimplex.monotone_apply x (Fin.zero_le t)
  exact (Fin.le_def.1 h).trans hjn

/-- If a simplex {lean}`x` of $`\Delta[n + m + 1]` hits a vertex $`j > n`, its last vertex is above
{lean}`n`. -/
private lemma lt_apply_last {j : Fin (n + m + 2)} (hjn : n < (j : ℕ)) (hjx : j ∈ Set.range x) :
    n < (x (Fin.last d) : ℕ) := by
  obtain ⟨t, rfl⟩ := hjx
  have h : x t ≤ x (Fin.last d) := stdSimplex.monotone_apply x (Fin.le_last t)
  exact hjn.trans_le (Fin.le_def.1 h)

variable (x) in
/-- The lower-block boundary test used in {name}`mem_horn_natAdd_iff`: the left part of the split
simplex lies in the boundary exactly when the original simplex misses a lower-block vertex. -/
private lemma left_boundary_iff :
    (∀ (k : SimplexCategoryᵒᵖ) (y : Δ[d].obj k)
      (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 0).obj k),
      ((splitData n m).precomp (yonedaEquiv.symm x)).left.app k ⟨y, hy⟩ ∈ ∂Δ[n].obj k) ↔
      ∃ j : Fin (n + m + 2), (j : ℕ) ≤ n ∧ j ∉ Set.range x := by
  constructor
  · intro h
    by_contra hx
    have hx' (j : Fin (n + m + 2)) (hj : (j : ℕ) ≤ n) : j ∈ Set.range x := by
      by_contra hjx
      exact hx ⟨j, hj, hjx⟩
    have h₀ := apply_zero_le (j := 0) (by simp) (hx' 0 (by simp))
    obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range _).1 (h _ _ (lowerSection_mem x h₀))
    obtain ⟨t, ht⟩ := hx' (Fin.castLE (by omega) l) (by rw [Fin.val_castLE]; omega)
    exact hl (mem_range_left h₀ (by rw [ht, Fin.val_castLE]))
  · rintro ⟨j, hjn, hjx⟩ k y hy
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ a
    exact (mem_boundary_iff_notMem_range _).2 ⟨_, notMem_range_left hjn hjx y hy⟩

variable (x) in
/-- The upper-block boundary test: the right part of the split simplex lies in the boundary exactly
when the original simplex misses an upper-block vertex. -/
private lemma right_boundary_iff :
    (∀ (k : SimplexCategoryᵒᵖ) (y : Δ[d].obj k)
      (hy : y ∈ (joinFiber ((splitData n m).precomp (yonedaEquiv.symm x)).p 1).obj k),
      ((splitData n m).precomp (yonedaEquiv.symm x)).right.app k ⟨y, hy⟩ ∈ ∂Δ[m].obj k) ↔
      ∃ j : Fin (n + m + 2), n < (j : ℕ) ∧ j ∉ Set.range x := by
  constructor
  · intro h
    by_contra hx
    have hx' (j : Fin (n + m + 2)) (hj : n < (j : ℕ)) : j ∈ Set.range x := by
      by_contra hjx
      exact hx ⟨j, hj, hjx⟩
    have hlast := lt_apply_last (j := Fin.last _) (by simp) (hx' _ (by simp))
    obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range _).1 (h _ _ (upperSection_mem x hlast))
    obtain ⟨t, ht⟩ := hx' ⟨n + 1 + l, by omega⟩ (by simp only; omega)
    exact hl (mem_range_right hlast (by rw [ht]))
  · rintro ⟨j, hjn, hjx⟩ k y hy
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ a
    exact (mem_boundary_iff_notMem_range _).2 ⟨_, notMem_range_right hjn hjx y hy⟩

variable (x) in
/-- A simplex {lean}`x` of $`\Delta[n + m + 1]` lies in the horn $`\Lambda[n + m + 1, i]`, for
$`i \le n` and $`n \ne 0`, exactly when its image in $`\Delta[n] \star \Delta[m]` has its part in
$`\Delta[n]` in $`\Lambda[n, i]` or its part in $`\Delta[m]` in $`\partial\Delta[m]`. -/
private lemma mem_horn_castLE_iff (hn : n ≠ 0) (i : Fin (n + 1)) :
    x ∈ Λ[n + m + 1, Fin.castLE (by omega) i].obj _ ↔
      (stdSimplexIso n m).inv.app _ x ∈ (Subcomplex.unionJoin Λ[n, i] ∂Δ[m]).obj _ := by
  rw [Subcomplex.mem_unionJoin_iff, objEquiv_stdSimplexIso_inv_app, mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨j, hji, hjx⟩
    by_cases hjn : (j : ℕ) ≤ n
    · refine Or.inl fun k y hy ↦ ?_
      induction k using Opposite.rec with | op k
      induction k using SimplexCategory.rec with | _ a
      exact (mem_horn_iff_notMem_range _ _).2 ⟨_, fun h ↦ hji (Fin.ext (by
        rw [Fin.val_castLE, ← h])), notMem_range_left hjn hjx y hy⟩
    · exact Or.inr ((right_boundary_iff x).2 ⟨j, by omega, hjx⟩)
  · intro h
    by_contra hx
    have hx' (j : Fin (n + m + 2)) (hj : (j : ℕ) ≠ i) : j ∈ Set.range x := by
      by_contra hjx
      exact hx ⟨j, fun h ↦ hj (by rw [h, Fin.val_castLE]), hjx⟩
    rcases h with h | h
    · -- The first vertex of `x` is at most `n`, since `x` hits a vertex `0` or `1` other than `i`.
      obtain ⟨a, han, hai⟩ : ∃ a : ℕ, a ≤ n ∧ a ≠ i :=
        ⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
      have h₀ := apply_zero_le (j := ⟨a, by omega⟩) han (hx' _ hai)
      obtain ⟨j, hji, hj⟩ := (mem_horn_iff_notMem_range _ _).1 (h _ _ (lowerSection_mem x h₀))
      obtain ⟨t, ht⟩ := hx' (Fin.castLE (by omega) j) (by simpa [Fin.ext_iff] using hji)
      exact hj (mem_range_left h₀ (by rw [ht, Fin.val_castLE]))
    · obtain ⟨j, hjn, hjx⟩ := (right_boundary_iff x).1 h
      exact hjx (hx' j (by omega))

variable (x) in
/-- A simplex {lean}`x` of $`\Delta[n + m + 1]` lies in the horn $`\Lambda[n + m + 1, n + 1 + j]`,
for $`j \le m` and $`m \ne 0`, exactly when its image in $`\Delta[n] \star \Delta[m]` has its part
in $`\Delta[n]` in $`\partial\Delta[n]` or its part in $`\Delta[m]` in $`\Lambda[m, j]`. -/
private lemma mem_horn_natAdd_iff (hm : m ≠ 0) (j : Fin (m + 1)) :
    x ∈ Λ[n + m + 1, Fin.cast (by omega) (Fin.natAdd (n + 1) j)].obj _ ↔
      (stdSimplexIso n m).inv.app _ x ∈ (Subcomplex.unionJoin ∂Δ[n] Λ[m, j]).obj _ := by
  rw [Subcomplex.mem_unionJoin_iff, objEquiv_stdSimplexIso_inv_app, mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨l, hlj, hlx⟩
    by_cases hln : (l : ℕ) ≤ n
    · exact Or.inl ((left_boundary_iff x).2 ⟨l, hln, hlx⟩)
    · refine Or.inr fun k y hy ↦ ?_
      induction k using Opposite.rec with | op k
      induction k using SimplexCategory.rec with | _ a
      exact (mem_horn_iff_notMem_range _ _).2 ⟨_, fun h ↦ hlj (Fin.ext (by
        rw [Fin.val_cast, Fin.val_natAdd, ← h]; simp only; omega)),
        notMem_range_right (by omega) hlx y hy⟩
  · intro h
    by_contra hx
    have hx' (l : Fin (n + m + 2)) (hl : (l : ℕ) ≠ n + 1 + j) : l ∈ Set.range x := by
      by_contra hlx
      exact hx ⟨l, fun h ↦ hl (by rw [h, Fin.val_cast, Fin.val_natAdd]), hlx⟩
    rcases h with h | h
    · obtain ⟨l, hln, hlx⟩ := (left_boundary_iff x).1 h
      exact hlx (hx' l (by omega))
    · -- The last vertex of `x` is above `n`, since `x` hits a vertex `n + 1` or `n + 2` other than
      -- `n + 1 + j`.
      obtain ⟨a, ham, haj⟩ : ∃ a : ℕ, a ≤ m ∧ a ≠ j :=
        ⟨if (j : ℕ) = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
      have hlast := lt_apply_last (j := ⟨n + 1 + a, by omega⟩) (by simp only; omega)
        (hx' _ (by simp only; omega))
      obtain ⟨l, hlj, hl⟩ := (mem_horn_iff_notMem_range _ _).1 (h _ _ (upperSection_mem x hlast))
      obtain ⟨t, ht⟩ := hx' ⟨n + 1 + l, by omega⟩ (by simpa [Fin.ext_iff] using hlj)
      exact hl (mem_range_right hlast (by rw [ht]))

variable (x) in
/-- A simplex {lean}`x` of $`\Delta[n + m + 1]` lies in the boundary $`\partial\Delta[n + m + 1]`
exactly when its image in $`\Delta[n] \star \Delta[m]` has its part in $`\Delta[n]` in
$`\partial\Delta[n]` or its part in $`\Delta[m]` in $`\partial\Delta[m]`. -/
private lemma mem_boundary_iff :
    x ∈ ∂Δ[n + m + 1].obj _ ↔
      (stdSimplexIso n m).inv.app _ x ∈ (Subcomplex.unionJoin ∂Δ[n] ∂Δ[m]).obj _ := by
  rw [Subcomplex.mem_unionJoin_iff, objEquiv_stdSimplexIso_inv_app, mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨j, hjx⟩
    by_cases hjn : (j : ℕ) ≤ n
    · exact Or.inl ((left_boundary_iff x).2 ⟨j, hjn, hjx⟩)
    · exact Or.inr ((right_boundary_iff x).2 ⟨j, by omega, hjx⟩)
  · intro h
    by_contra hx
    have hx' (j : Fin (n + m + 2)) : j ∈ Set.range x := by
      by_contra hjx
      exact hx ⟨j, hjx⟩
    rcases h with h | h
    · obtain ⟨l, _, hlx⟩ := (left_boundary_iff x).1 h
      exact hlx (hx' l)
    · obtain ⟨l, _, hlx⟩ := (right_boundary_iff x).1 h
      exact hlx (hx' l)

variable (x) in
/-- A simplex {lean}`x` of $`\Delta[n + 0 + 1]` lies in the horn $`\Lambda[n + 0 + 1, n + 1]`
opposite to the last vertex exactly when the part in $`\Delta[n]` of its image in
$`\Delta[n] \star \Delta[0]` lies in $`\partial\Delta[n]`. This uses the lower-block argument of
{name}`mem_horn_natAdd_iff`, shared in {name}`left_boundary_iff`. -/
private lemma mem_horn_last_iff (x : Δ[n + 0 + 1] _⦋d⦌) :
    x ∈ Λ[n + 0 + 1, Fin.last _].obj _ ↔
      (stdSimplexIso n 0).inv.app _ x ∈ (Subcomplex.range (map ∂Δ[n].ι (𝟙 Δ[0]))).obj _ := by
  rw [mem_range_map_ι_id_iff, objEquiv_stdSimplexIso_inv_app, left_boundary_iff,
    mem_horn_iff_notMem_range]
  simp only [exists_prop, Ne, Fin.ext_iff, Fin.val_last]
  exact exists_congr fun j ↦ and_congr_left fun _ ↦ by omega

/-- A simplex {lean}`x` of $`\Delta[0 + n + 1]` lies in the horn $`\Lambda[0 + n + 1, 0]` opposite
to the first vertex exactly when the part in $`\Delta[n]` of its image in
$`\Delta[0] \star \Delta[n]` lies in $`\partial\Delta[n]`. -/
private lemma mem_horn_zero_iff (x : Δ[0 + n + 1] _⦋d⦌) :
    x ∈ Λ[0 + n + 1, 0].obj _ ↔
      (stdSimplexIso 0 n).inv.app _ x ∈ (Subcomplex.range (map (𝟙 Δ[0]) ∂Δ[n].ι)).obj _ := by
  rw [mem_range_map_id_ι_iff, objEquiv_stdSimplexIso_inv_app, right_boundary_iff,
    mem_horn_iff_notMem_range]
  simp only [exists_prop, Ne, Fin.ext_iff, Fin.val_zero]
  exact exists_congr fun j ↦ and_congr_left fun _ ↦ by omega

end horn

variable (n m) in
/-- *The pushout-join of two boundaries is a boundary.* Under
$`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, the subcomplex
$`(\partial\Delta[n] \star \Delta[m]) \cup (\Delta[n] \star \partial\Delta[m])` of
$`\Delta[n] \star \Delta[m]` corresponds to the boundary $`\partial\Delta[n + m + 1]`. -/
theorem preimage_unionJoin_boundary_boundary :
    (Subcomplex.unionJoin ∂Δ[n] ∂Δ[m]).preimage (stdSimplexIso n m).inv = ∂Δ[n + m + 1] := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_boundary_iff x]

variable (m) in
/-- *The pushout-join of a horn and a boundary is a horn.* Under
$`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, the subcomplex
$`(\Lambda[n, i] \star \Delta[m]) \cup (\Delta[n] \star \partial\Delta[m])` of
$`\Delta[n] \star \Delta[m]` corresponds to the horn $`\Lambda[n + m + 1, i]`, for $`n \ne 0` and
every $`i \le n`. -/
theorem preimage_unionJoin_horn_boundary (hn : n ≠ 0) (i : Fin (n + 1)) :
    (Subcomplex.unionJoin Λ[n, i] ∂Δ[m]).preimage (stdSimplexIso n m).inv =
      Λ[n + m + 1, Fin.castLE (by omega) i] := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_horn_castLE_iff x hn i]

variable (n) in
/-- *The pushout-join of a boundary and a horn is a horn.* Under
$`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, the subcomplex
$`(\partial\Delta[n] \star \Delta[m]) \cup (\Delta[n] \star \Lambda[m, j])` of
$`\Delta[n] \star \Delta[m]` corresponds to the horn $`\Lambda[n + m + 1, n + 1 + j]`, for
$`m \ne 0` and every $`j \le m`. -/
theorem preimage_unionJoin_boundary_horn (hm : m ≠ 0) (j : Fin (m + 1)) :
    (Subcomplex.unionJoin ∂Δ[n] Λ[m, j]).preimage (stdSimplexIso n m).inv =
      Λ[n + m + 1, Fin.cast (by omega) (Fin.natAdd (n + 1) j)] := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_horn_natAdd_iff x hm j]

variable (n) in
/-- *The join of a boundary and a vertex is a horn.* Under
$`\Delta[n] \star \Delta[0] \cong \Delta[n + 0 + 1]`, the image of
$`\partial\Delta[n] \star \Delta[0]` in $`\Delta[n] \star \Delta[0]` corresponds to the horn
$`\Lambda[n + 0 + 1, n + 1]` opposite to the last vertex. -/
theorem preimage_range_map_boundary_ι_id :
    (Subcomplex.range (map ∂Δ[n].ι (𝟙 Δ[0]))).preimage (stdSimplexIso n 0).inv =
      Λ[n + 0 + 1, Fin.last _] := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_horn_last_iff x]

variable (n) in
/-- *The join of a vertex and a boundary is a horn.* Under
$`\Delta[0] \star \Delta[n] \cong \Delta[0 + n + 1]`, the image of
$`\Delta[0] \star \partial\Delta[n]` in $`\Delta[0] \star \Delta[n]` corresponds to the horn
$`\Lambda[0 + n + 1, 0]` opposite to the first vertex. -/
theorem preimage_range_map_id_boundary_ι :
    (Subcomplex.range (map (𝟙 Δ[0]) ∂Δ[n].ι)).preimage (stdSimplexIso 0 n).inv =
      Λ[0 + n + 1, 0] := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_horn_zero_iff x]

variable (m) in
/-- *The pushout-join of a horn $`\Lambda[n, i]` with $`0 < i` and a boundary is inner anodyne*: the
inclusion of $`(\Lambda[n, i] \star \Delta[m]) \cup (\Delta[n] \star \partial\Delta[m])` into
$`\Delta[n] \star \Delta[m]` is isomorphic to the inner horn inclusion
$`\Lambda[n + m + 1, i] \longrightarrow \Delta[n + m + 1]`. -/
theorem innerAnodyneExtensions_unionJoin_horn_boundary {i : Fin (n + 1)} (hi : 0 < i) :
    innerAnodyneExtensions (Subcomplex.unionJoin Λ[n, i] ∂Δ[m]).ι := by
  have hi' : 0 < (i : ℕ) := Fin.lt_def.1 hi
  refine (Subcomplex.morphismProperty_ι_iff_of_preimage_eq _ (stdSimplexIso n m)
    (preimage_unionJoin_horn_boundary m (by omega) i)).2 ?_
  exact innerAnodyneExtensions.horn_ι (Fin.lt_def.2 (by rw [Fin.val_castLE]; exact hi'))
    (Fin.lt_def.2 (by rw [Fin.val_castLE, Fin.val_last]; omega))

variable (n) in
/-- *The pushout-join of a boundary and a horn $`\Lambda[m, j]` with $`j < m` is inner anodyne*: the
inclusion of $`(\partial\Delta[n] \star \Delta[m]) \cup (\Delta[n] \star \Lambda[m, j])` into
$`\Delta[n] \star \Delta[m]` is isomorphic to the inner horn inclusion
$`\Lambda[n + m + 1, n + 1 + j] \longrightarrow \Delta[n + m + 1]`. -/
theorem innerAnodyneExtensions_unionJoin_boundary_horn {j : Fin (m + 1)} (hj : j < Fin.last m) :
    innerAnodyneExtensions (Subcomplex.unionJoin ∂Δ[n] Λ[m, j]).ι := by
  have hj' : (j : ℕ) < m := by rwa [Fin.lt_def, Fin.val_last] at hj
  refine (Subcomplex.morphismProperty_ι_iff_of_preimage_eq _ (stdSimplexIso n m)
    (preimage_unionJoin_boundary_horn n (by omega) j)).2 ?_
  exact innerAnodyneExtensions.horn_ι
    (Fin.lt_def.2 (by rw [Fin.val_cast, Fin.val_natAdd, Fin.val_zero]; omega))
    (Fin.lt_def.2 (by rw [Fin.val_cast, Fin.val_natAdd, Fin.val_last]; omega))

/-- Under $`\Delta[n] \star \Delta[m] \cong \Delta[n + m + 1]`, the last vertex of the union
boundary comes from the last vertex of the right join factor. -/
lemma const_last_comp_boundary_ι_comp_isoOfPreimageEq_inv (n m : ℕ) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + m⦌ (Fin.last _)) ≫ boundary.ι 0 ≫
      (Subcomplex.isoOfPreimageEq (stdSimplexIso.{u} n m)
        (preimage_unionJoin_boundary_boundary n m)).inv =
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) ≫ join.inr _ _) ≫
          Subcomplex.unionJoin.ι₁ ∂Δ[n] ∂Δ[m] := by
  rw [← cancel_mono (Subcomplex.unionJoin ∂Δ[n] ∂Δ[m]).ι,
    ← cancel_mono (stdSimplexIso.{u} n m).hom]
  simp only [Category.assoc, Subcomplex.isoOfPreimageEq_inv_ι, boundary.ι_ι_assoc,
    Iso.inv_hom_id, Category.comp_id, Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc,
    Category.id_comp]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  rw [stdSimplex.yonedaEquiv_comp_apply, stdSimplex.yonedaEquiv_comp_apply,
    yonedaEquiv_inr_comp_stdSimplexIso_hom]
  ext
  simp [CosimplicialObject.δ, SimplexCategory.δ]
  omega

variable (n) in
/-- The isomorphism of the pushout-join
$`(\partial\Delta[n] \star \Delta[1]) \cup (\Delta[n] \star \Lambda[1, 1])` with the horn
$`\Lambda[n + 2, n + 2]` induced by $`\Delta[n] \star \Delta[1] \cong \Delta[n + 2]`: the case
$`m = 1`, $`j = 1` of {name}`SSet.join.preimage_unionJoin_boundary_horn`. -/
noncomputable def unionJoinBoundaryHornOneOneIso :
    (Subcomplex.unionJoin ∂Δ[n] Λ[1, 1] : SSet.{u}) ≅ Λ[n + 2, Fin.last (n + 2)] :=
  -- The horn vertex `Fin.cast _ (Fin.natAdd (n + 1) 1)` of `Δ[n + 1 + 1]` is `Fin.last (n + 2)`
  -- by definition, `n + 1 + 1` and `n + 2` being definitionally equal.
  Subcomplex.isoOfPreimageEq (stdSimplexIso n 1) (preimage_unionJoin_boundary_horn n one_ne_zero 1)

variable (n) in
/-- Read in $`\Delta[n] \star \Delta[1]` and $`\Delta[n + 2]`,
{name}`SSet.join.unionJoinBoundaryHornOneOneIso` is {name}`SSet.join.stdSimplexIso`. -/
@[reassoc (attr := simp)]
lemma unionJoinBoundaryHornOneOneIso_hom_ι :
    (unionJoinBoundaryHornOneOneIso.{u} n).hom ≫ Λ[n + 2, Fin.last (n + 2)].ι =
      (Subcomplex.unionJoin ∂Δ[n] Λ[1, 1]).ι ≫ (stdSimplexIso n 1).hom :=
  Subcomplex.isoOfPreimageEq_hom_ι _ _

variable (n) in
/-- Read in $`\Delta[n + 2]` and $`\Delta[n] \star \Delta[1]`, the inverse of
{name}`SSet.join.unionJoinBoundaryHornOneOneIso` is the inverse of {name}`SSet.join.stdSimplexIso`.
-/
@[reassoc (attr := simp)]
lemma unionJoinBoundaryHornOneOneIso_inv_ι :
    (unionJoinBoundaryHornOneOneIso.{u} n).inv ≫ (Subcomplex.unionJoin ∂Δ[n] Λ[1, 1]).ι =
      Λ[n + 2, Fin.last (n + 2)].ι ≫ (stdSimplexIso n 1).inv :=
  Subcomplex.isoOfPreimageEq_inv_ι _ _

variable (n) in
/-- Under {name}`SSet.join.unionJoinBoundaryHornOneOneIso`, the edge $`\Delta[1]` of the
pushout-join is the final edge of $`\Lambda[n + 2, n + 2]`, from $`n + 1` to $`n + 2`. -/
@[simp]
lemma yonedaEquiv_inr_comp_unionJoinBoundaryHornOneOneIso_hom :
    dsimp% yonedaEquiv (join.inr (∂Δ[n] : SSet.{u}) Δ[1] ≫
        Subcomplex.unionJoin.ι₁ ∂Δ[n] Λ[1, 1] ≫ (unionJoinBoundaryHornOneOneIso n).hom) =
      horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        (Fin.le_last _) (by simp) := by
  refine injective_of_mono (Subcomplex.ι.{u} Λ[n + 2, Fin.last (n + 2)] |>.app _) ?_
  rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, unionJoinBoundaryHornOneOneIso_hom_ι,
    Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc, Category.id_comp]
  refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [yonedaEquiv_inr_comp_stdSimplexIso_hom]
  fin_cases j <;> rfl

end join

end SSet
