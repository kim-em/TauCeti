/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.Data.Finset.Sort
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import TauCeti.Order.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complements on standard simplices

A map of simplicial sets $`q : \Delta[m] \longrightarrow \Delta[n]` is determined by its vertex map,
the $`m`-simplex {forward_lean (ns := SSet.Edge)}`yonedaEquiv q` of $`\Delta[n]`, and it acts on the
simplices of $`\Delta[m]` by composing with it. Standard simplices are nerves of finite linear
orders, hence quasicategories. These facts let one handle maps from horns and simplices to
$`\Delta[n]`, for instance to $`\Delta[1]` when splitting a simplex into an initial and a final
segment.

An injective $`m`-simplex of $`\Delta[n]` is the increasing enumeration of its set of vertices, and
the faces of the increasing enumeration of a set $`J` enumerate the sets $`J` with one element
removed.

## Main results

* {forward}`SSet.stdSimplex.hom_app_apply`: the vertices of the image of a simplex under a map of
  standard simplices.
* {forward}`SSet.stdSimplex.const_app_apply`: the constant map at a vertex of $`\Delta[n]` sends
  every simplex to the constant simplex at that vertex.
* {forward}`SSet.stdSimplex.eq_const_of_forall_yonedaEquiv_apply` recognizes a constant map between
  standard simplices from its values on vertices.
* {forward}`SSet.stdSimplex.eq_const_of_yonedaEquiv_zero_eq_last` recognizes the constant map at the
  last vertex from the image of the first vertex alone.
* {forward}`SSet.stdSimplex.map_const`: simplicial operators fix the constant simplices of
  $`\Delta[n]`.
* {forward}`SSet.stdSimplex.map_const_zero`: the constant operator $`[0] \longrightarrow [n]` at
  $`x` induces the vertex $`x` of $`\Delta[n]`.
* {forward}`SSet.stdSimplex.asOrderHom_monotone_functor_eq_const`: a simplex of $`\Delta[n]` all of
  whose vertices are $`b` is, as a functor of finite linear orders, the constant functor at $`b`.
* {forward}`SSet.stdSimplex.δ_objMk_orderEmbOfFin`: the faces of the increasing enumeration of a set
  of vertices.
* {forward}`SSet.stdSimplex.objMk_orderEmbOfFin_image`: an injective simplex is the increasing
  enumeration of its set of vertices.
* {forward}`SSet.stdSimplex.subcomplex_hom_app_apply`: the vertices of the image of a simplex under
  a map from a subcomplex of a standard simplex to a standard simplex.
* {forward}`SSet.stdSimplex.hom_app_obj₀Equiv_symm`: a map $`g` of standard simplices sends the
  vertex $`j` to the vertex $`\operatorname{yonedaEquiv}(g, j)`.
* {forward}`SSet.stdSimplex.yonedaEquiv_comp_apply`,
  {forward}`SSet.stdSimplex.yonedaEquiv_map_apply`: the vertices of a composite of maps of standard
  simplices, and of {forward_lean (ns := SSet.Edge)}`stdSimplex.map g`.
* {forward}`SSet.stdSimplex.δ_comp_δ_zero`: the faces of the $`0`th face,
  $`\delta(j) \gg \delta(0) = \delta(0) \gg \delta(j + 1)`.
* {forward}`SSet.stdSimplex.hom_ext`: maps from a simplicial set to $`\Delta[k]` are determined by
  their values on vertices.
* {forward}`SSet.stdSimplex.σ_app_apply`, {forward}`SSet.stdSimplex.const_comp_σ`: the degeneracy
  $`\sigma i : \Delta[n + 1] \longrightarrow \Delta[n]` on the vertices of a simplex and on constant
  maps.
* {forward}`SSet.stdSimplex.const_comp_δ`: the face
  $`\delta k : \Delta[n] \longrightarrow \Delta[n + 1]` on constant maps.
* {forward}`SSet.stdSimplex.hom_ext_σ`: maps to $`\Delta[n + 1]` are determined by their composites
  with any two different degeneracies.
* {forward}`SSet.stdSimplex.edge_edge_apply_zero`, {forward}`SSet.stdSimplex.edge_edge_apply_one`:
  the endpoints of an edge of $`\Delta[n]` are its vertices $`0` and $`1`.
* {forward}`SSet.stdSimplex.nonempty_edge_iff`: $`\Delta[n]` has an edge from $`a` to $`b` exactly
  when $`a \le b`, and it is then unique ({forward}`SSet.stdSimplex.subsingleton_edge`).
* {forward}`SSet.stdSimplex.quasicategory`: standard simplices are quasicategories.
* {forward}`SSet.stdSimplex.isConnected`: standard simplices are connected.
* {forward}`SSet.stdSimplex.contraction`: the homotopy from the constant map at the initial vertex
  of $`\Delta[n]` to its identity, which fixes the initial vertex
  ({forward}`SSet.stdSimplex.lift_const_zero_contraction_h`); for $`n = 1` it is the minimum of the
  two coordinates of $`\Delta[1] \otimes \Delta[1]`.
* {forward}`SSet.stdSimplex.objEquiv_objMk₁_zero`, {forward}`SSet.stdSimplex.objEquiv_objMk₁_last`:
  the extreme simplices {forward_lean (ns := SSet.stdSimplex)}`objMk₁ 0` and
  {forward_lean (ns := SSet.stdSimplex)}`objMk₁ (Fin.last _)` of $`\Delta[1]` are constant.
* {forward}`SSet.stdSimplex.objEquiv_symm_notMem_boundary_iff`: a simplex of $`\Delta[n]` lies
  outside the boundary $`\partial\Delta[n]` exactly when its underlying morphism of
  {name}`SimplexCategory` is an epimorphism.
* {forward}`SSet.horn_one_ι_eq_const`: each horn $`\Lambda[1, i]` of $`\Delta[1]` is the vertex
  $`i`.
* {forward}`SSet.Edge.yonedaEquiv_symm_edge_app_zero`,
  {forward}`SSet.Edge.yonedaEquiv_symm_edge_app_one`: the map $`\Delta[1] \longrightarrow X` given
  by an edge sends the vertices $`0` and $`1` to its source and target.
* {forward}`SSet.eq_const_yonedaEquiv`: a map from $`\Delta[0]` is the constant map at its vertex.
* {forward}`SSet.mem_nonDegenerate_of_mono`: a simplex whose map from the standard simplex is a
  monomorphism is nondegenerate.
* {forward}`SSet.fstStdSimplexZeroIso`: the projection $`K \otimes \Delta[0] \longrightarrow K` is
  an isomorphism.

* {forward}`SSet.boundary.isConnected`: the boundary $`\partial\Delta[n + 2]` is connected.
* {forward}`SSet.boundary.edgeZero`: the degenerate edge at vertex $`0` of $`\partial\Delta[n + 1]`,
  whose underlying simplex is constant ({forward}`SSet.boundary.edgeZero_val`). In the boundary this
  edge corresponds to the constant map at vertex zero
  ({forward}`SSet.boundary.edgeZero_eq_yonedaEquiv_const`).
-/

public section

open CategoryTheory Finset Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

namespace SSet

/-- A map from $`\Delta[0]` is the constant map at its vertex. -/
lemma eq_const_yonedaEquiv {X : SSet.{u}} (f : Δ[0] ⟶ X) : f = const (yonedaEquiv f) :=
  yonedaEquiv.injective (yonedaEquiv_const _).symm

/-- A simplex whose map from the standard simplex is a monomorphism is nondegenerate. -/
lemma mem_nonDegenerate_of_mono {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌)
    [Mono (yonedaEquiv.symm x)] : x ∈ X.nonDegenerate n := by
  rw [← yonedaEquiv_symm_app_id x, nonDegenerate_iff_of_mono,
    stdSimplex.mem_nonDegenerate_iff_mono, stdSimplex.objEquiv_yonedaEquiv_id]
  infer_instance

/-- The boundary $`\partial\Delta[0]` of the standard $`0`-simplex is empty. -/
lemma not_nonempty_boundary_zero : ¬ (∂Δ[0] : SSet.{u}).Nonempty :=
  (notNonempty_iff_hasDimensionLT_zero _).2 inferInstance

/-- A map of standard simplices lands in the boundary iff it is not surjective. -/
lemma boundary.range_map_le_iff {a k : ℕ} (u : ⦋a⦌ ⟶ ⦋k⦌) :
    Subcomplex.range (stdSimplex.{u}.map u) ≤ ∂Δ[k] ↔ ¬ Function.Surjective u := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, mem_boundary_iff_notMem_range]
  simp only [Function.Surjective, not_forall, Set.mem_range, yonedaEquiv_map]
  -- The vertices of the simplex `objEquiv.symm u` are the values of `u`, and the coercion of `u` to
  -- a function is `u.toOrderHom`: both hold by definition, and no lemma states the second.
  exact Iff.rfl

/-- An operator factors through the boundary iff it is not surjective. -/
lemma boundary.exists_comp_ι_eq_iff {a k : ℕ} (u : ⦋a⦌ ⟶ ⦋k⦌) :
    (∃ w, w ≫ ∂Δ[k].ι = stdSimplex.{u}.map u) ↔ ¬ Function.Surjective u := by
  rw [← boundary.range_map_le_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (Subfunctor.range_comp_le _ _).trans (by simp),
    fun h ↦ ⟨Subcomplex.lift _ h, Subcomplex.lift_ι _ _⟩⟩

/-- The last boundary vertex maps to the last vertex of the simplex. -/
@[reassoc]
lemma boundary.lastVertex_ι (n : ℕ) :
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ boundary.ι 0) ≫
      ∂Δ[n + 1].ι =
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)) := by
  rw [Category.assoc, boundary.ι_ι]
  refine (stdSimplex.map_comp _ _).symm.trans (congrArg stdSimplex.map ?_)
  have hv : (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom (Fin.last n) =
      Fin.last (n + 1) := by simp [SimplexCategory.δ, Fin.succAbove_of_le_castSucc]
  simpa only [SimplexCategory.const_comp] using
    congrArg (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌) hv

end SSet

namespace SSet.stdSimplex

/-- Restricting the cut simplex at $`j + 1` to the initial segment through {lean}`j` is constant
zero. -/
@[simp]
lemma minRetraction_comp_objMk₁ {n : ℕ} (j : Fin (n + 1)) :
    SimplexCategory.minRetraction j ≫ objEquiv (objMk₁.{u} j.succ) =
      SimplexCategory.const ⦋n⦌ ⦋1⦌ 0 := by
  ext i : 3
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.minRetraction_apply, objEquiv_toOrderHom_apply, SimplexCategory.const_apply]
  rw [objMk₁_apply_eq_zero_iff, Fin.castSucc_lt_succ_iff]
  exact min_le_right i j

/-- Reversal exchanges the zero and one segments of an interval cut simplex. -/
@[simp]
lemma rev_map_objEquiv_objMk₁ {n : ℕ} (j : Fin (n + 2)) :
    dsimp% SimplexCategory.rev.map (objEquiv (objMk₁.{u} j)) = objEquiv (objMk₁.{u} j.rev) := by
  ext i : 3
  -- Normalize the source and target ordinals before reversing their vertex functions.
  change (objMk₁.{u} j i.rev).rev = objMk₁.{u} j.rev i
  rw [objMk₁_apply, objMk₁_apply]
  split_ifs <;> apply Fin.ext <;>
    simp_all only [Fin.val_zero, Fin.val_one, Fin.val_rev, Fin.val_castSucc,
      Fin.lt_def] <;> omega

/-- Restricting the cut simplex at {lean}`j` to the final segment starting at {lean}`j` is constant
one. -/
@[simp]
lemma maxRetraction_comp_objMk₁ {n : ℕ} (j : Fin (n + 1)) :
    SimplexCategory.maxRetraction j ≫ objEquiv (objMk₁.{u} j.castSucc) =
      SimplexCategory.const ⦋n⦌ ⦋1⦌ 1 := by
  have h := congrArg (fun f ↦ SimplexCategory.rev.map f)
    (minRetraction_comp_objMk₁.{u} j.rev)
  simpa only [Functor.map_comp, SimplexCategory.maxRetraction_def, rev_map_objEquiv_objMk₁,
    Fin.rev_succ, Fin.rev_rev, SimplexCategory.rev_map_const,
    show (0 : Fin 2).rev = 1 from rfl] using h

/-- A map of standard simplices $`q : \Delta[m] \longrightarrow \Delta[n]` sends a simplex {lean}`x`
of $`\Delta[m]` to the simplex whose {lean}`j`-th vertex is the image of the {lean}`j`-th vertex of
{lean}`x` under the vertex map of {lean}`q`. -/
lemma hom_app_apply {m n d : ℕ} (q : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (x : Δ[m] _⦋d⦌)
    (j : Fin (d + 1)) : q.app _ x j = yonedaEquiv q (x j) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply q]
  -- The map `yonedaEquiv.symm s` acts on `x` by precomposing `s` with `x`.
  rfl

/-- The constant map at the vertex {lean}`e` of $`\Delta[n]` sends every simplex to a simplex all of
whose vertices are {lean}`e`. -/
lemma const_app_apply {X : SSet.{u}} {n d : ℕ} (e : Fin (n + 1)) (x : X _⦋d⦌)
    (j : Fin (d + 1)) : (SSet.const (stdSimplex.const n e _) : X ⟶ Δ[n]).app _ x j = e :=
  (rfl)

/-- The vertex map {lean}`asOrderHom x` of a simplex {lean}`x` of $`\Delta[n]` evaluates like
{lean}`x` itself: both are the vertex function of the morphism {lean}`objEquiv x : ⦋d⦌ ⟶ ⦋n⦌` of the
simplex category. -/
@[simp]
lemma coe_asOrderHom {n d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) : ⇑(asOrderHom x) = ⇑x :=
  rfl

/-- A simplex {lean}`s` of $`\Delta[n]` all of whose vertices are {lean}`b`, seen through its vertex
map as a functor {forward_lean}`Fin (m + 1) ⥤ Fin (n + 1)`, is the constant functor at {lean}`b`. -/
lemma asOrderHom_monotone_functor_eq_const {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (s : (Δ[n] : SSet.{u}).obj m) (b : Fin (n + 1)) (hs : ∀ k, asOrderHom s k = b) :
    (asOrderHom s).monotone.functor = (Functor.const _).obj b :=
  CategoryTheory.Functor.ext hs fun _ _ _ ↦ Subsingleton.elim _ _

/-- The {lean}`i`-th face of the simplex of $`\Delta[n]` enumerating a set {lean}`J` of vertices in
increasing order enumerates {lean}`J` with its {lean}`i`-th smallest element removed. -/
lemma δ_objMk_orderEmbOfFin {n m : ℕ} (J : Finset (Fin (n + 1))) (h : #J = m + 2)
    (i : Fin (m + 2)) :
    (Δ[n] : SSet.{u}).δ i (objMk (m := op ⦋m + 1⦌) (J.orderEmbOfFin h).toOrderHom) =
      objMk (m := op ⦋m⦌) ((J.erase (J.orderEmbOfFin h i)).orderEmbOfFin
        (by rw [card_erase_of_mem (J.orderEmbOfFin_mem h i), h]; rfl)).toOrderHom := by
  refine ext _ _ fun k ↦ ?_
  rw [δ_apply, objMk_apply, objMk_apply]
  exact congrFun (orderEmbOfFin_unique
    (by rw [card_erase_of_mem (J.orderEmbOfFin_mem h i), h]; rfl)
    (f := fun k ↦ J.orderEmbOfFin h (i.succAbove k))
    (fun k ↦ mem_erase.2 ⟨fun hk ↦ i.succAbove_ne k ((J.orderEmbOfFin h).injective hk),
      J.orderEmbOfFin_mem h _⟩)
    ((J.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove i))) k

/-- A simplex {lean}`x` of $`\Delta[n]` whose vertices are pairwise distinct, that is whose set of
vertices has $`m + 1` elements, enumerates its set of vertices in increasing order. -/
lemma objMk_orderEmbOfFin_image {n m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (h : #(univ.image x) = m + 1) :
    objMk (m := op ⦋m⦌) ((univ.image x).orderEmbOfFin h).toOrderHom = x := by
  have hx : Function.Injective x :=
    Set.injOn_univ.1 (by simpa using card_image_iff.1 (h.trans (by simp)))
  refine ext _ _ fun k ↦ ?_
  rw [objMk_apply]
  exact (congrFun (orderEmbOfFin_unique h (f := x) (fun k ↦ mem_image_of_mem _ (mem_univ k))
    ((monotone_apply x).strictMono_of_injective hx)) k).symm

/-- The top simplex of $`\Delta[n]`, corresponding to its identity map, has {lean}`j` as its
{lean}`j`-th vertex. -/
@[simp]
lemma yonedaEquiv_id_apply (n : ℕ) (j : Fin (n + 1)) : yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) j = j :=
  (rfl)

/-- The constant simplex at the vertex {lean}`k` of $`\Delta[n]` has all its vertices equal to
{lean}`k`. -/
@[simp]
lemma const_apply (n : ℕ) (k : Fin (n + 1)) (d : ℕ) (t : Fin (d + 1)) :
    stdSimplex.const n k (op ⦋d⦌) t = k :=
  (rfl)

/-- Simplicial operators fix the constant simplices of $`\Delta[n]`: the image of the simplex
concentrated in the vertex {lean}`k` is again concentrated in {lean}`k`. -/
@[simp]
lemma map_const (n : ℕ) (k : Fin (n + 1)) {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') :
    Δ[n].map f (stdSimplex.const n k m) = stdSimplex.const n k m' :=
  -- `Δ[n].map f` precomposes with `f.unop`, and a constant map precomposed is constant.
  (rfl)

/-- The vertices of the image of a simplex {lean}`x` of $`\Delta[n]` under a simplicial operator
{lean}`f` are the vertices of {lean}`x` indexed through {lean}`f`. -/
@[simp]
lemma obj_map_apply {n d d' : ℕ} (f : op ⦋d⦌ ⟶ op ⦋d'⦌) (x : Δ[n] _⦋d⦌) (j : Fin (d' + 1)) :
    Δ[n].map f x j = x (f.unop.toOrderHom j) :=
  (rfl)

/-- The edge of $`\Delta[n]` from {lean}`a` to {lean}`b` starts at {lean}`a`. -/
@[simp]
lemma edge_apply_zero (n : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b) : edge n a b hab 0 = a :=
  (rfl)

/-- The edge of $`\Delta[n]` from {lean}`a` to {lean}`b` ends at {lean}`b`. -/
@[simp]
lemma edge_apply_one (n : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b) : edge n a b hab 1 = b :=
  (rfl)

/-- A map {lean}`g` from a subcomplex {name}`S` of $`\Delta[d]` to $`\Delta[n]` acts on vertices:
the {lean}`t`-th vertex of the image of a simplex {lean}`x` of {name}`S` is the image of the
{lean}`t`-th vertex of {lean}`x`. -/
lemma subcomplex_hom_app_apply {d n a : ℕ} {S : (Δ[d] : SSet.{u}).Subcomplex}
    (g : (S : SSet.{u}) ⟶ Δ[n]) (x : Δ[d] _⦋a⦌) (hx : x ∈ S.obj _) (t : Fin (a + 1))
    (ht : obj₀Equiv.symm (x t) ∈ S.obj (op ⦋0⦌)) :
    g.app _ ⟨x, hx⟩ t = g.app _ ⟨obj₀Equiv.symm (x t), ht⟩ 0 := by
  have h : (⟨obj₀Equiv.symm (x t), ht⟩ : S.obj (op ⦋0⦌)) =
      (S : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ t).op ⟨x, hx⟩ :=
    Subtype.ext (stdSimplex.ext _ _ fun _ ↦ by simp)
  rw [h, NatTrans.naturality_apply, obj_map_apply]
  simp

/-- The simplex of {lean}`X` corresponding to a map $`f : \Delta[n] \longrightarrow X` is the image
under {lean}`f` of the top simplex of $`\Delta[n]`. -/
lemma yonedaEquiv_eq_app_id {X : SSet.{u}} {n : ℕ} (f : Δ[n] ⟶ X) :
    yonedaEquiv f = f.app _ (yonedaEquiv (𝟙 Δ[n])) := by
  rw [← yonedaEquiv_comp, Category.id_comp]

/-- A map between standard simplices that sends every vertex to {lean}`e` is the constant map at
{lean}`e`. -/
lemma eq_const_of_forall_yonedaEquiv_apply {m n : ℕ} {q : (Δ[m] : SSet.{u}) ⟶ Δ[n]}
    {e : Fin (n + 1)} (h : ∀ v, yonedaEquiv q v = e) :
    q = SSet.const (stdSimplex.const n e _) := by
  refine yonedaEquiv.injective (ext _ _ fun v ↦ (h v).trans ?_)
  rw [yonedaEquiv_eq_app_id, const_app_apply]

/-- A map between standard simplices that sends the first vertex to the last target vertex
is constant at that vertex. -/
lemma eq_const_of_yonedaEquiv_zero_eq_last {m n : ℕ} {q : (Δ[m] : SSet.{u}) ⟶ Δ[n]}
    (h : yonedaEquiv q 0 = Fin.last n) : q = SSet.const (stdSimplex.const n (Fin.last n) _) := by
  refine eq_const_of_forall_yonedaEquiv_apply fun j ↦ le_antisymm (Fin.le_last _) ?_
  rw [← h]
  exact monotone_apply _ (Fin.zero_le j)

/-- A map of standard simplices $`g : \Delta[d'] \longrightarrow \Delta[d]` sends the vertex
{lean}`j` of $`\Delta[d']` to the vertex {lean}`yonedaEquiv g j` of $`\Delta[d]`. -/
lemma hom_app_obj₀Equiv_symm {d d' : ℕ} (g : (Δ[d'] : SSet.{u}) ⟶ Δ[d]) (j : Fin (d' + 1)) :
    g.app _ (obj₀Equiv.symm j) = obj₀Equiv.symm (yonedaEquiv g j) :=
  stdSimplex.ext _ _ fun t ↦ by
    rw [hom_app_apply, obj₀Equiv_symm_apply, const_apply, obj₀Equiv_symm_apply, const_apply]

/-- The vertex {lean}`j` of the composite of maps of standard simplices
$`F : \Delta[d] \longrightarrow \Delta[a]` and $`G : \Delta[a] \longrightarrow \Delta[k]` is the
vertex of {lean}`G` at the vertex {lean}`j` of {lean}`F`. -/
@[simp]
lemma yonedaEquiv_comp_apply {d a k : ℕ} (F : Δ[d] ⟶ (Δ[a] : SSet.{u}))
    (G : Δ[a] ⟶ (Δ[k] : SSet.{u})) (j : Fin (d + 1)) :
    yonedaEquiv (F ≫ G) j = yonedaEquiv G (yonedaEquiv F j) := by
  rw [yonedaEquiv_comp, hom_app_apply]

/-- The vertex {lean}`j` of {lean}`stdSimplex.map g : Δ[d] ⟶ Δ[a]` is the image of {lean}`j` under
{lean}`g`. -/
@[simp]
lemma yonedaEquiv_map_apply {d a : ℕ} (g : ⦋d⦌ ⟶ ⦋a⦌) (j : Fin (d + 1)) :
    yonedaEquiv.{u} (stdSimplex.map g) j = g.toOrderHom j := by
  rw [yonedaEquiv_map, objEquiv_symm_apply]

/-- The constant operator {lean}`⦋0⦌ ⟶ ⦋n⦌` at {lean}`x` induces the vertex {lean}`x` of
$`\Delta[n]`. -/
lemma map_const_zero (n : ℕ) (x : Fin (n + 1)) :
    stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ x) = SSet.const (obj₀Equiv.symm x) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [yonedaEquiv_map_apply, yonedaEquiv_const]
  simp

/-- The faces of a face: $`\delta(j) \gg \delta(0) = \delta(0) \gg \delta(j + 1)`. -/
@[reassoc]
lemma δ_comp_δ_zero {n : ℕ} (j : Fin (n + 2)) :
    stdSimplex.{u}.δ j ≫ stdSimplex.δ 0 = stdSimplex.δ 0 ≫ stdSimplex.δ j.succ := by
  simpa using (stdSimplex.{u}.δ_comp_δ (Fin.zero_le j)).symm

/-- Maps from a simplicial set to a standard simplex are determined by their values on vertices. -/
lemma hom_ext {X : SSet.{u}} {k : ℕ} {σ σ' : X ⟶ Δ[k]}
    (h : ∀ y : X _⦋0⦌, σ.app _ y = σ'.app _ y) : σ = σ' := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  refine stdSimplex.ext _ _ fun i ↦ ?_
  -- The vertex i of the image of x is the image of the vertex i of x.
  have hσ := congrArg (· 0) (σ.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x)
  have hσ' := congrArg (· 0) (σ'.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x)
  rw [obj_map_apply, Quiver.Hom.unop_op, SimplexCategory.const_apply] at hσ hσ'
  exact hσ.symm.trans ((congrArg (· 0) (h _)).trans hσ')

/-- The degeneracy $`\sigma i : \Delta[n + 1] \longrightarrow \Delta[n]` acts on the vertices of a
simplex by {lean}`Fin.predAbove i`. -/
@[simp]
lemma σ_app_apply {n d : ℕ} (i : Fin (n + 1)) (x : (Δ[n + 1] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    (stdSimplex.{u}.σ i : Δ[n + 1] ⟶ Δ[n]).app _ x j = i.predAbove (x j) :=
  (rfl)

/-- The degeneracy $`\sigma i : \Delta[n + 1] \longrightarrow \Delta[n]` sends the constant map at
the vertex {lean}`e` to the constant map at {lean}`i.predAbove e`. -/
@[reassoc (attr := simp high)]
lemma const_comp_σ {X : SSet.{u}} {n : ℕ} (i : Fin (n + 1)) (e : Fin (n + 2)) :
    (SSet.const (stdSimplex.const (n + 1) e _) : X ⟶ Δ[n + 1]) ≫ stdSimplex.σ i =
      SSet.const (stdSimplex.const n (i.predAbove e) _) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const (stdSimplex.ext _ _ fun _ ↦ rfl)

/-- The face $`\delta k : \Delta[n] \longrightarrow \Delta[n + 1]` sends the constant map at the
vertex {lean}`e` to the constant map at {lean}`k.succAbove e`. -/
@[reassoc (attr := simp high)]
lemma const_comp_δ {X : SSet.{u}} {n : ℕ} (k : Fin (n + 2)) (e : Fin (n + 1)) :
    (SSet.const (stdSimplex.const n e _) : X ⟶ Δ[n]) ≫ stdSimplex.δ k =
      SSet.const (stdSimplex.const (n + 1) (k.succAbove e) _) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const (stdSimplex.ext _ _ fun _ ↦ rfl)

/-- The vertex {lean}`a` of $`\Delta[1]` is the face opposite to the other vertex {lean}`a.rev`.
This combines {name}`SSet.stdSimplex.δ_one_eq_const` and {name}`SSet.stdSimplex.δ_zero_eq_const`. -/
lemma const_const_eq_δ_rev (a : Fin 2) :
    (SSet.const (stdSimplex.const 1 a _) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ a.rev := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
  fin_cases a <;> fin_cases t <;> rfl

/-- Maps to $`\Delta[n + 1]` are equal when their composites with two different degeneracies
$`\Delta[n + 1] \longrightarrow \Delta[n]` are: no two vertices are identified by both. -/
lemma hom_ext_σ {X : SSet.{u}} {n : ℕ} {f g : X ⟶ Δ[n + 1]} {i j : Fin (n + 1)} (hij : i ≠ j)
    (hi : f ≫ stdSimplex.σ i = g ≫ stdSimplex.σ i)
    (hj : f ≫ stdSimplex.σ j = g ≫ stdSimplex.σ j) : f = g := by
  refine hom_ext fun y ↦ stdSimplex.ext _ _ fun k ↦ ?_
  have hi' := congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ s k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hi _) y)
  have hj' := congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ s k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hj _) y)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, σ_app_apply] at hi' hj'
  exact Fin.eq_of_predAbove_eq hij hi' hj'

/-- The vertex $`0` of an edge of $`\Delta[n]` from {lean}`y` to {lean}`x` is the vertex {lean}`y`,
the face $`\delta 1` of the edge. -/
@[simp]
lemma edge_edge_apply_zero {n : ℕ} {y x : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge y x) :
    e.edge 0 = y 0 :=
  (δ_apply e.edge 1 0).symm.trans (congrArg (fun s : Δ[n] _⦋0⦌ ↦ s 0) e.src_eq)

/-- The vertex $`1` of an edge of $`\Delta[n]` from {lean}`y` to {lean}`x` is the vertex {lean}`x`,
the face $`\delta 0` of the edge. -/
@[simp]
lemma edge_edge_apply_one {n : ℕ} {y x : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge y x) :
    e.edge 1 = x 0 :=
  (δ_apply e.edge 0 0).symm.trans (congrArg (fun s : Δ[n] _⦋0⦌ ↦ s 0) e.tgt_eq)

/-- A standard simplex has at most one edge between any two vertices: an edge of $`\Delta[n]` is
determined by its endpoints. -/
instance subsingleton_edge {n : ℕ} (y x : (Δ[n] : SSet.{u}) _⦋0⦌) : Subsingleton (Edge y x) where
  allEq e e' := Edge.ext (stdSimplex.ext _ _ (Fin.forall_fin_two.2
    ⟨(edge_edge_apply_zero e).trans (edge_edge_apply_zero e').symm,
      (edge_edge_apply_one e).trans (edge_edge_apply_one e').symm⟩))

/-- The standard simplex $`\Delta[n]` has an edge from the vertex {lean}`a` to the vertex {lean}`b`
exactly when $`a \le b`. -/
lemma nonempty_edge_iff {n : ℕ} (a b : Fin (n + 1)) :
    Nonempty (Edge (obj₀Equiv.{u}.symm a) (obj₀Equiv.symm b)) ↔ a ≤ b :=
  ⟨fun ⟨e⟩ ↦ (edge_edge_apply_zero e).symm.trans_le
      ((monotone_apply e.edge (by decide)).trans_eq (edge_edge_apply_one e)),
    fun h ↦ ⟨Edge.mk (edge n a b h) (obj₀Equiv.injective (edge_apply_zero.{u} n a b h))
      (obj₀Equiv.injective (edge_apply_one.{u} n a b h))⟩⟩

/-- Standard simplices are quasicategories, being isomorphic to nerves of linear orders. -/
instance quasicategory (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (isoNerve n).hom) h₀ hₙ
    exact ⟨σ ≫ (isoNerve n).inv, by rw [← Category.assoc, ← hσ]; simp⟩

/-- Standard simplices are connected: the edge from $`0` to $`k` joins every vertex $`k` to the
initial vertex. -/
instance isConnected (n : ℕ) : (Δ[n] : SSet.{u}).IsConnected where
  allEq := π₀.rec fun x ↦ π₀.rec fun y ↦ by
    suffices h : ∀ k : Fin (n + 1), π₀.mk (obj₀Equiv.symm k) = π₀.mk (obj₀Equiv.symm 0) by
      rw [← obj₀Equiv.symm_apply_apply x, ← obj₀Equiv.symm_apply_apply y]
      exact (h _).trans (h _).symm
    intro k
    exact (π₀.sound (Edge.mk (x₀ := obj₀Equiv.symm 0) (x₁ := obj₀Equiv.symm k)
      (edge.{u} n 0 k (Fin.zero_le k)) (ext _ _ fun i ↦ by fin_cases i; rfl)
      (ext _ _ fun i ↦ by fin_cases i; rfl))).symm

/-- The contraction of the standard simplex $`\Delta[n]` onto its initial vertex: the homotopy from
the constant map at $`0` to the identity which is $`0` over the vertex $`0` of $`\Delta[1]` and the
identity over the vertex $`1`. -/
noncomputable def contraction (n : ℕ) :
    Homotopy (SSet.const (obj₀Equiv.symm 0)) (𝟙 Δ[n]) where
  h :=
    { app m := ↾fun p ↦ objMk
        ⟨fun k ↦ if asOrderHom p.2 k = 0 then 0 else asOrderHom p.1 k,
          fun k l hkl ↦ by
            dsimp only
            split_ifs with hk hl hl
            · exact le_rfl
            · exact Fin.zero_le _
            · exact absurd (Fin.le_zero_iff.1 (hl ▸ (asOrderHom p.2).monotone hkl)) hk
            · exact (asOrderHom p.1).monotone hkl⟩
      -- The formula is computed vertexwise, so it commutes with reindexing by definition.
      naturality m m' φ := by
        ext p
        rfl }
  -- Over the vertex `0` of `Δ[1]` every vertex is sent to `0`, and over `1` it is unchanged.
  h₀ := by
    ext ⟨⟨m⟩⟩ p
    rfl
  h₁ := by
    ext ⟨⟨m⟩⟩ p
    rfl
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- The contraction replaces each vertex by zero when its interval coordinate is zero. -/
@[simp]
lemma contraction_h_app_apply {n d : ℕ}
    (p : (Δ[n] : SSet.{u}) _⦋d⦌ × (Δ[1] : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    dsimp% (contraction n).h.app _ p k =
      if p.2 k = 0 then 0 else p.1 k :=
  (rfl)

/-- The contraction of $`\Delta[n]` onto its initial vertex fixes that vertex. -/
@[reassoc]
lemma lift_const_zero_contraction_h {Z : SSet.{u}} (n : ℕ) (f : Z ⟶ Δ[1]) :
    lift (SSet.const (obj₀Equiv.symm 0)) f ≫ (contraction n).h =
      SSet.const (obj₀Equiv.symm 0) := by
  ext ⟨⟨m⟩⟩ z i
  -- Evaluate the pairing, keeping the contraction behind its component API.
  refine congrArg Fin.val ((contraction_h_app_apply
    (((SSet.const (obj₀Equiv.symm (0)) : Z ⟶ Δ[n]).app _ z), f.app _ z) i).trans ?_)
  have hc : (SSet.const (obj₀Equiv.symm (0)) : Z ⟶ Δ[n]).app _ z i = 0 :=
    const_app_apply _ z i
  simp only [hc, ite_self]
  exact hc.symm

/-- The {lean}`m`-simplex of $`\Delta[1]` taking $`0` times the value $`0` is constant at $`1`. -/
@[simp]
lemma objEquiv_objMk₁_zero (m : ℕ) :
    dsimp% objEquiv (objMk₁.{u} (0 : Fin (m + 2))) = SimplexCategory.const ⦋m⦌ ⦋1⦌ 1 := by
  ext i : 3
  exact (objMk₁_apply_eq_one_iff.{u} (0 : Fin (m + 2)) i).2 (Fin.zero_le _)

/-- The {lean}`m`-simplex of $`\Delta[1]` taking $`m + 1` times the value $`0` is constant at $`0`.
-/
@[simp]
lemma objEquiv_objMk₁_last (m : ℕ) :
    dsimp% objEquiv (objMk₁.{u} (Fin.last (m + 1))) = SimplexCategory.const ⦋m⦌ ⦋1⦌ 0 := by
  ext i : 3
  exact (objMk₁_apply_eq_zero_iff.{u} (Fin.last (m + 1)) i).2 (Fin.castSucc_lt_last i)

/-- An {lean}`m`-simplex of $`\Delta[n]` lies outside the boundary $`\partial\Delta[n]` exactly when
its underlying morphism {lean}`⦋m⦌ ⟶ ⦋n⦌` is an epimorphism. -/
lemma objEquiv_symm_notMem_boundary_iff {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    objEquiv.symm f ∉ (boundary.{u} n).obj (op ⦋m⦌) ↔ Epi f := by
  simp only [boundary, Set.mem_ofPred, not_not, SimplexCategory.epi_iff_surjective]
  rw [coe_asOrderHom_objEquiv_symm]
  -- The concrete structure of `SimplexCategory` is given by `SimplexCategory.Hom.toOrderHom`.
  exact Iff.rfl

/-- The standard simplex functor {lean}`SimplexCategory ⥤ SSet` is dense. -/
instance isDense : stdSimplex.{u}.IsDense := inferInstanceAs uliftYoneda.{u}.IsDense

end SSet.stdSimplex

namespace SSet

/-- The horn $`\Lambda[1, i]` is the vertex {lean}`i` of $`\Delta[1]`: every simplex of it is
constant at {lean}`i`. -/
lemma horn_one_ι_eq_const (i : Fin 2) : Λ[1, i].ι = const (stdSimplex.obj₀Equiv.{u}.symm i) := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨σ, hσ⟩ := x
  refine stdSimplex.ext _ _ fun k ↦ ?_
  rw [mem_horn_iff_notMem_range] at hσ
  obtain ⟨j, hj, hj'⟩ := hσ
  have hk : σ k ≠ j := fun h ↦ hj' ⟨k, h⟩
  rw [stdSimplex.obj₀Equiv_symm_apply]
  -- The inclusion `Λ[1, i].ι` sends `⟨σ, hσ⟩` to `σ`.
  exact (by omega : σ k = i).trans (stdSimplex.const_app_apply i _ k).symm

/-- The map $`\Delta[1] \longrightarrow X` given by an edge from {lean}`x₀` to {lean}`x₁` sends the
vertex $`0` to {lean}`x₀`. -/
lemma Edge.yonedaEquiv_symm_edge_app_zero {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌} (e : Edge x₀ x₁) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = x₀ := by
  have h : yonedaEquiv (stdSimplex.δ 1) = stdSimplex.obj₀Equiv.{u}.symm 0 := by
    rw [stdSimplex.δ_one_eq_const]
    rfl
  rw [← h, ← yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    e.src_eq]

/-- The map $`\Delta[1] \longrightarrow X` given by an edge from {lean}`x₀` to {lean}`x₁` sends the
vertex $`1` to {lean}`x₁`. -/
lemma Edge.yonedaEquiv_symm_edge_app_one {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌} (e : Edge x₀ x₁) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = x₁ := by
  have h : yonedaEquiv (stdSimplex.δ 0) = stdSimplex.obj₀Equiv.{u}.symm 1 := by
    rw [stdSimplex.δ_zero_eq_const]
    rfl
  rw [← h, ← yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    e.tgt_eq]

/-- The projection $`K \otimes \Delta[0] \longrightarrow K` is an isomorphism, $`\Delta[0]` being
terminal. -/
def fstStdSimplexZeroIso (K : SSet.{u}) : K ⊗ Δ[0] ≅ K where
  hom := fst K Δ[0]
  inv := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  hom_inv_id :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)

@[simp]
lemma fstStdSimplexZeroIso_hom (K : SSet.{u}) : (fstStdSimplexZeroIso K).hom = fst K Δ[0] :=
  (rfl)

@[simp]
lemma fstStdSimplexZeroIso_inv (K : SSet.{u}) :
    (fstStdSimplexZeroIso K).inv = lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) :=
  (rfl)

/-- The projection $`K \otimes \Delta[0] \longrightarrow K` is an isomorphism. -/
instance (K : SSet.{u}) : IsIso (fst K Δ[0]) :=
  (fstStdSimplexZeroIso K).isIso_hom

/-- The boundary $`\partial\Delta[n + 2]` is connected: it contains every edge of $`\Delta[n + 2]`,
in particular the edge from $`0` to each vertex. -/
instance boundary.isConnected (n : ℕ) : (∂Δ[n + 2] : SSet.{u}).IsConnected where
  nonempty := ⟨⟨stdSimplex.obj₀Equiv.symm 0, by simp [boundary_obj_eq_univ]⟩⟩
  allEq := π₀.rec fun x ↦ π₀.rec fun y ↦ by
    -- Every vertex and every edge of `Δ[n + 2]` lies in its boundary.
    let v (k : Fin (n + 3)) : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm k, by simp [boundary_obj_eq_univ]⟩
    suffices h : ∀ k, π₀.mk (v k) = π₀.mk (v 0) by
      have hv (z : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌) : z = v (stdSimplex.obj₀Equiv z.val) :=
        Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
      rw [hv x, hv y]
      exact (h _).trans (h _).symm
    intro k
    exact (π₀.sound (Edge.mk (x₀ := v 0) (x₁ := v k)
      ⟨stdSimplex.edge.{u} _ 0 k (Fin.zero_le k), by simp [boundary_obj_eq_univ]⟩
      (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
      (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)))).symm

/-- The degenerate edge at vertex $`0` of the boundary of a positive-dimensional simplex. -/
noncomputable def boundary.edgeZero (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) _⦋1⦌ :=
  (∂Δ[n + 1] : SSet.{u}).σ 0
    ⟨stdSimplex.obj₀Equiv.symm 0, by simp [boundary_obj_eq_univ]⟩

/-- The underlying simplex of {name}`boundary.edgeZero` is constant at vertex $`0`. -/
@[simp]
lemma boundary.edgeZero_val (n : ℕ) :
    (boundary.edgeZero.{u} n).val = stdSimplex.const (n + 1) 0 _ :=
  stdSimplex.ext _ _ fun _ ↦ rfl

/-- The edge over the first vertex of the simplex boundary is degenerate. -/
lemma boundary.edgeZero_eq_yonedaEquiv_const (n : ℕ) :
    boundary.edgeZero.{u} n = yonedaEquiv (const (boundary.vertex n 0)) := by
  apply Subtype.ext
  rw [boundary.edgeZero_val]
  -- The inclusion of the boundary acts by projection from the subtype.
  change _ = ∂Δ[n + 1].ι.app _ (yonedaEquiv (const (boundary.vertex n 0)))
  rw [← yonedaEquiv_comp, const_comp]
  -- Projecting the chosen vertex lets us use its value in the standard simplex.
  change _ = yonedaEquiv (const (boundary.vertex n 0).val)
  rw [boundary.vertex_val]
  exact stdSimplex.ext _ _ fun _ ↦ rfl

/-- A simplex in a product is the pairing of the two representing maps. -/
lemma exists_yonedaEquiv_lift_eq {U V : SSet.{u}} {d : ℕ} (x : (U ⊗ V) _⦋d⦌) :
    ∃ (a : Δ[d] ⟶ U) (b : Δ[d] ⟶ V), yonedaEquiv (lift a b) = x := by
  obtain ⟨g, rfl⟩ := yonedaEquiv.surjective x
  exact ⟨g ≫ fst _ _, g ≫ snd _ _, by simp⟩

/-- A commuting triangle carries each represented simplex to the same simplex of the base. -/
lemma yonedaEquiv_symm_comp_of_triangle {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    {f : X ⟶ Y} (hf : f ≫ q = p) {n : ℕ} (x : X _⦋n⦌) :
    yonedaEquiv.symm (f.app _ x) ≫ q = yonedaEquiv.symm (p.app _ x) := by
  rw [yonedaEquiv_symm_comp, ← hf, NatTrans.comp_app, types_comp_apply]

end SSet
