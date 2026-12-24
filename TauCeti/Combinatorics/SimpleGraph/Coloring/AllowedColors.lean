/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Allowed colors at a vertex

Let $`G` be a simple graph on a finite vertex type $`V`, and let $`\alpha` be a finite type of
colors. For a map $`x : V \to \alpha`, proper or not, the colors allowed at a vertex $`w` are those
carried by no neighbor of $`w` ({forward}`SimpleGraph.allowedColors`). There are at least as many of
them as the number of colors minus the degree of $`w`, and they depend only on the colors of the
neighbors of $`w`; if two maps agree off one vertex, then at every vertex all but at most one of the
colors allowed for the first are allowed for the second. When $`x` is a proper coloring, the colors
allowed at $`w` are exactly those that keep it proper when given to $`w`. These are the moves of
single-site recoloring dynamics such as Glauber dynamics.

## Main definitions

* {forward}`SimpleGraph.allowedColors`: the colors carried by no neighbor of a vertex.

## Main statements

* {forward}`SimpleGraph.sub_degree_le_card_allowedColors`: at least the number of colors minus the
  degree of $`w` colors are allowed at $`w`.
* {forward}`SimpleGraph.card_allowedColors_le_card_inter_add_one`: for two maps that agree off one
  vertex, at most one color allowed for the first is not allowed for the second.
* {forward}`SimpleGraph.mem_allowedColors_iff_forall_adj_update_ne`: recoloring a vertex of a proper
  coloring keeps it proper exactly when the new color is allowed.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {α : Type*} [Fintype α] [DecidableEq α]

/-- The colors allowed at the vertex {lean}`w` of a coloring {lean}`x`: those carried by no neighbor
of {lean}`w`. -/
def allowedColors (x : V → α) (w : V) : Finset α :=
  ((G.neighborFinset w).image x)ᶜ

variable {G}

/-- A color is allowed at {lean}`w` exactly when no neighbor of {lean}`w` carries it. -/
@[simp]
theorem mem_allowedColors {x : V → α} {w : V} {c : α} :
    c ∈ G.allowedColors x w ↔ ∀ u, G.Adj w u → x u ≠ c := by
  simp [allowedColors]

/-- At least the number of colors minus the degree of {lean}`w` colors are allowed at {lean}`w`. -/
theorem sub_degree_le_card_allowedColors (x : V → α) (w : V) :
    Fintype.card α - G.degree w ≤ #(G.allowedColors x w) := by
  rw [allowedColors, card_compl, ← card_neighborFinset_eq_degree]
  exact Nat.sub_le_sub_left card_image_le _

/-- With more colors than the degree of {lean}`w`, some color is allowed at {lean}`w`. -/
theorem allowedColors_nonempty (x : V → α) {w : V} (hw : G.degree w < Fintype.card α) :
    (G.allowedColors x w).Nonempty :=
  card_pos.1 ((Nat.sub_pos_of_lt hw).trans_le (sub_degree_le_card_allowedColors x w))

/-- With more colors than the maximum degree, some color is allowed at every vertex. -/
theorem allowedColors_nonempty_of_maxDegree_lt (hq : G.maxDegree < Fintype.card α) (x : V → α)
    (w : V) : (G.allowedColors x w).Nonempty :=
  allowedColors_nonempty x ((G.degree_le_maxDegree w).trans_lt hq)

/-- The allowed colors at {lean}`w` depend only on the colors of the neighbors of {lean}`w`. -/
theorem allowedColors_congr {x y : V → α} {w : V} (h : ∀ u, G.Adj w u → x u = y u) :
    G.allowedColors x w = G.allowedColors y w := by
  ext c
  simp only [mem_allowedColors]
  exact forall₂_congr fun u hu ↦ by rw [h u hu]

/-- If two colorings agree on the neighbors of {lean}`w` outside {lean}`S`, at most {lean}`#S`
colors allowed at {lean}`w` are lost. The colorings need not be proper. -/
theorem card_allowedColors_le_card_inter_add_card {x y : V → α} (w : V) (S : Finset V)
    (h : ∀ u, G.Adj w u → u ∉ S → x u = y u) :
    #(G.allowedColors x w) ≤ #(G.allowedColors x w ∩ G.allowedColors y w) + #S := by
  classical
  have hsub : G.allowedColors x w \ G.allowedColors y w ⊆ S.image y := by
    intro c hc
    simp only [mem_sdiff, mem_allowedColors, not_forall, not_not] at hc
    obtain ⟨hx, u, hu, rfl⟩ := hc
    exact mem_image_of_mem y (by_contra fun hn ↦ hx u hu (h u hu hn))
  rw [← card_inter_add_card_sdiff (G.allowedColors x w) (G.allowedColors y w)]
  exact Nat.add_le_add_left ((card_le_card hsub).trans card_image_le) _

/-- If two colorings agree off one vertex, then at every vertex all but at most one of the colors
allowed for the first are allowed for the second. -/
theorem card_allowedColors_le_card_inter_add_one {x y : V → α} {v : V}
    (h : ∀ u, u ≠ v → x u = y u) (w : V) :
    #(G.allowedColors x w) ≤ #(G.allowedColors x w ∩ G.allowedColors y w) + 1 := by
  classical
  simpa only [card_singleton] using
    card_allowedColors_le_card_inter_add_card (G := G) (x := x) (y := y) w {v}
      (fun u _ hu ↦ h u (by simpa using hu))

/-- Recoloring the vertex {lean}`w` of a proper coloring with the color {lean}`c` gives a proper
coloring exactly when {lean}`c` is allowed at {lean}`w`. -/
theorem mem_allowedColors_iff_forall_adj_update_ne [DecidableEq V] {x : V → α}
    (hx : ∀ ⦃u w⦄, G.Adj u w → x u ≠ x w) {w : V} {c : α} :
    c ∈ G.allowedColors x w ↔
      ∀ ⦃u u'⦄, G.Adj u u' → Function.update x w c u ≠ Function.update x w c u' := by
  rw [mem_allowedColors]
  constructor
  · intro h u u' huu'
    rcases eq_or_ne u w with rfl | hu
    · rw [Function.update_self, Function.update_of_ne huu'.ne', ne_comm]
      exact h u' huu'
    rcases eq_or_ne u' w with rfl | hu'
    · rw [Function.update_self, Function.update_of_ne hu]
      exact h u huu'.symm
    · rw [Function.update_of_ne hu, Function.update_of_ne hu']
      exact hx huu'
  · intro h u hu
    have := h hu
    rwa [Function.update_self, Function.update_of_ne hu.ne', ne_comm] at this

end SimpleGraph
