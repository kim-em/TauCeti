/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Vertices of simplices

The $`i`-th vertex of an $`n`-simplex $`s` of a simplicial set $`X` is its image
$`X(\operatorname{const}(\lbrack 0 \rbrack, \lbrack n \rbrack, i)^{\mathrm{op}})(s)` under the map
$`\lbrack 0 \rbrack \to \lbrack n \rbrack` picking $`i`. The vertices of the image of $`s` under a
simplicial operator are vertices of $`s`, and any two vertices $`i \le j` of $`s` span an edge of
$`X`. Consequently a map on vertices that is monotone along the edges of $`X` is monotone along the
vertices of every simplex.

## Main results

* {forward}`SSet.map_const_map`: the vertices of the image of a simplex under a simplicial operator.
* {forward}`SSet.monotone_map_const`: a map on vertices that is monotone along edges is monotone
  along the vertices of each simplex.
* {forward}`SSet.map_const_castSucc_of_δ_last`: the first $`n + 1` vertices of an $`(n + 1)`-simplex
  whose last face is constant at $`x` are $`x`.
* {forward}`SSet.map_const_succ_of_δ_zero`: the last $`n + 1` vertices of an $`(n + 1)`-simplex
  whose face opposite to the initial vertex is constant at $`y` are $`y`.
* {forward}`SSet.δ_zero_σ_one_σ_one`: the face $`0` of $`s_1 s_1 e` is the degenerate $`2`-simplex
  at the target of the edge $`e`.
* {forward}`SSet.yonedaEquiv_const_one`, {forward}`SSet.const_app_one`: the constant map
  $`\Delta[1] \longrightarrow X` at a vertex $`x` is the degenerate edge at $`x`, and every constant
  map at $`x` sends $`1`-simplices to it.
* {forward}`SSet.lift_id_const_app_one`, {forward}`SSet.lift_const_id_app_one`: the graphs of a
  constant map at $`x` send a $`1`-simplex $`e` to the pair of $`e` and the degenerate edge at $`x`,
  in either order.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X : SSet.{u}}

/-- Pulling back a totally degenerate simplex along a simplicial operator gives the totally
degenerate simplex at the same vertex. -/
@[simp]
theorem map_map_const_zero (X : SSet.{u}) {m m' : SimplexCategory} (f : m' ⟶ m) (x : X _⦋0⦌) :
    X.map f.op (X.map (SimplexCategory.const m ⦋0⦌ 0).op x) =
      X.map (SimplexCategory.const m' ⦋0⦌ 0).op x := by
  rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (f ≫ _)]

/-- The face $`0` of the degenerate $`3`-simplex $`s_1 s_1 e` on an edge {lean}`e` is the degenerate
$`2`-simplex on the target of {lean}`e`. -/
lemma δ_zero_σ_one_σ_one (e : X _⦋1⦌) :
    X.δ 0 (X.σ 1 (X.σ 1 e)) = X.σ 0 (X.σ 0 (X.δ 0 e)) :=
  (δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := 0) (Fin.zero_le _) _).trans
    (congrArg _ (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _))

/-- The {lean}`i`-th vertex of the image of a simplex {lean}`s` under {lean}`X.map f` is the
$`f(i)`-th vertex of {lean}`s`. -/
lemma map_const_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (s : X.obj n)
    (i : Fin (m.unop.len + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ m.unop i).op (X.map f s) =
      X.map (SimplexCategory.const ⦋0⦌ n.unop (f.unop.toOrderHom i)).op s := by
  rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp, SimplexCategory.const_comp]
  rfl

/-- A map on vertices that is monotone along edges is monotone along the vertices of each
simplex, since any two vertices of a simplex span an edge. -/
lemma monotone_map_const {P : Type*} [Preorder P] (g : X _⦋0⦌ → P)
    (hg : ∀ ⦃x y⦄, X.Edge x y → g x ≤ g y) {n : SimplexCategoryᵒᵖ} (s : X.obj n) :
    Monotone fun i ↦ g (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op s) := by
  intro i j h
  refine hg (SSet.Edge.mk (X.map (SimplexCategory.mkOfLe i j h).op s) ?_ ?_) <;>
  · rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext a
    fin_cases a
    rfl

/-- If the face of an $`(n + 1)`-simplex {lean}`σ` opposite to its last vertex is the constant
simplex at a vertex {lean}`x`, then the vertex {lean}`j.castSucc` of {lean}`σ` is {lean}`x`, since
it is the vertex {lean}`j` of that face. -/
lemma map_const_castSucc_of_δ_last {n : ℕ} {σ : X _⦋n + 1⦌} {x : X _⦋0⦌}
    (hσ : X.δ (Fin.last (n + 1)) σ = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x)
    (j : Fin (n + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j.castSucc).op σ = x := by
  have h := congrArg (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) hσ
  rw [SimplicialObject.δ_def, map_const_map, map_const_map] at h
  simpa [SimplexCategory.δ, Fin.succAbove_last] using h

/-- If the face of an $`(n + 1)`-simplex {lean}`σ` opposite to its initial vertex is the constant
simplex at a vertex {lean}`y`, then the vertex {lean}`j.succ` of {lean}`σ` is {lean}`y`, since it is
the vertex {lean}`j` of that face. -/
lemma map_const_succ_of_δ_zero {n : ℕ} {σ : X _⦋n + 1⦌} {y : X _⦋0⦌}
    (hσ : X.δ 0 σ = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op y) (j : Fin (n + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j.succ).op σ = y := by
  have h := congrArg (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) hσ
  rw [SimplicialObject.δ_def, map_const_map, map_const_map] at h
  simpa [SimplexCategory.δ, Fin.succAbove_zero] using h

/-- The constant map $`\Delta[1] \longrightarrow X` at a vertex {lean}`x` is the degenerate edge at
{lean}`x`. -/
lemma yonedaEquiv_const_one (x : X _⦋0⦌) :
    yonedaEquiv (const x : Δ[1] ⟶ X) = (Edge.id x).edge := by
  rw [Edge.id_edge, ← comp_const (stdSimplex.σ 0), ← yonedaEquiv_symm_zero,
    stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]

/-- A constant map at a vertex {lean}`x` sends every $`1`-simplex to the degenerate edge at
{lean}`x`. -/
lemma const_app_one {W : SSet.{u}} (x : X _⦋0⦌) (e : W _⦋1⦌) :
    (const x : W ⟶ X).app _ e = (Edge.id x).edge := by
  rw [← yonedaEquiv_const_one, ← comp_const (yonedaEquiv.symm e), yonedaEquiv_comp,
    Equiv.apply_symm_apply]

open MonoidalCategory CartesianMonoidalCategory in
/-- The graph of a constant map at {lean}`x` sends a vertex {lean}`z` to $`(z, x)`. -/
lemma lift_id_const_app_zero {W : SSet.{u}} (x : X _⦋0⦌) (z : W _⦋0⦌) :
    (lift (𝟙 W) (const x)).app _ z = (z, x) := by
  apply Prod.ext
  · have h := congrArg (fun k ↦ k.app (op ⦋0⦌) z) (lift_fst (𝟙 W) (const x))
    simp only [NatTrans.comp_app] at h
    exact h
  · have h := congrArg (fun k ↦ k.app (op ⦋0⦌) z) (lift_snd (𝟙 W) (const x))
    simp only [NatTrans.comp_app] at h
    exact h.trans (by simp [const_app, SimplexCategory.const_eq_id])

open MonoidalCategory CartesianMonoidalCategory in
/-- The graph $`W \longrightarrow W \otimes X` of a constant map at a vertex {lean}`x` sends a
$`1`-simplex {lean}`e` to the pair of {lean}`e` and the degenerate edge at {lean}`x`. -/
lemma lift_id_const_app_one {W : SSet.{u}} (x : X _⦋0⦌) (e : W _⦋1⦌) :
    (lift (𝟙 W) (const x)).app _ e = (e, (Edge.id x).edge) :=
  -- A simplex of `W ⊗ X` is a pair, and the first component of the graph is the identity.
  Prod.ext rfl (const_app_one x e)

open MonoidalCategory CartesianMonoidalCategory in
/-- The graph $`W \longrightarrow X \otimes W` of a constant map at a vertex {lean}`x` sends a
$`1`-simplex {lean}`e` to the pair of the degenerate edge at {lean}`x` and {lean}`e`. -/
lemma lift_const_id_app_one {W : SSet.{u}} (x : X _⦋0⦌) (e : W _⦋1⦌) :
    (lift (const x) (𝟙 W)).app _ e = ((Edge.id x).edge, e) :=
  Prod.ext (const_app_one x e) rfl

end SSet
