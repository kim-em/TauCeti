/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import scripts.DocRoles

set_option doc.verso true

/-!
# Constructions of colourings

Extension rules for colourings. An independent set can take one new colour: if a set $`s` of
vertices is independent and the subgraph induced on its complement is $`k`-colourable, then the
graph is $`(k + 1)`-colourable ({forward}`SimpleGraph.IsIndepSet.colorable_succ`). A vertex with
fewer than $`k` neighbours can take a colour none of them has: if the rest of the graph is
$`k`-colourable, so is the graph
({forward}`SimpleGraph.Colorable.of_induce_compl_singleton_of_degree_lt`). A $`k`-clique missing two
colours of a $`k`-colouring of $`G - w` contains $`w`, and the two colours agree
({forward}`SimpleGraph.IsNClique.eq_and_mem_of_coloring_induce_compl`).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- If a set {lean}`s` of vertices is independent and the subgraph induced on its complement can be
coloured with {lean}`k` colours, then the graph can be coloured with $`k + 1` colours: the vertices
of {lean}`s` take the new colour. -/
theorem IsIndepSet.colorable_succ {s : Set V} (hs : G.IsIndepSet s)
    (h : (G.induce sᶜ).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := h
  let f : V → Option (Fin k) := fun v ↦ if hv : v ∈ s then none else some (c ⟨v, hv⟩)
  refine (Coloring.mk f fun {u v} huv ↦ ?_).colorable.mono (by simp)
  simp only [f]
  split_ifs with hu hv hv
  · exact (hs hu hv huv.ne huv).elim
  · exact (Option.some_ne_none _).symm
  · exact Option.some_ne_none _
  · exact fun h ↦ c.valid (induce_adj.2 huv) (Option.some.inj h)

/-- If the graph obtained by deleting a vertex {lean}`v` can be coloured with {lean}`k` colours and
{lean}`v` has fewer than {lean}`k` neighbours, then the graph can be coloured with {lean}`k`
colours: some colour is not used on the neighbours of {lean}`v`, and {lean}`v` takes it. -/
theorem Colorable.of_induce_compl_singleton_of_degree_lt {v : V} [Fintype (G.neighborSet v)]
    (h : (G.induce {v}ᶜ).Colorable k) (hv : G.degree v < k) : G.Colorable k := by
  classical
  obtain ⟨c⟩ := h
  -- a colour that no neighbour of `v` has
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((G.neighborFinset v).subtype (· ∈ ({v}ᶜ : Set V))).image c) (t := Finset.univ)
    (Finset.card_image_le.trans_lt (by
      rw [Finset.card_subtype, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_filter_le _ _).trans_lt (by rwa [card_neighborFinset_eq_degree])))
  have hn (w : V) (hw : w ≠ v) (hvw : G.Adj v w) : c ⟨w, hw⟩ ≠ i := fun h ↦
    hi (Finset.mem_image.2 ⟨⟨w, hw⟩, by simpa using hvw, h⟩)
  refine ⟨Coloring.mk (fun a ↦ if ha : a = v then i else c ⟨a, ha⟩) fun {a b} hab ↦ ?_⟩
  split_ifs with ha hb hb
  · exact absurd (ha.trans hb.symm) hab.ne
  · subst ha
    exact (hn b hb hab).symm
  · subst hb
    exact hn a ha hab.symm
  · exact c.valid (induce_adj.2 hab)

/-- Let {lean}`c` colour $`G - w` with {lean}`k` colours and let {lean}`S` be a {lean}`k`-clique of
{lean}`G`. If no vertex of {lean}`S` other than {lean}`w` has colour {lean}`a`, and none has colour
{lean}`b`, then $`a = b` and $`w \in S`. -/
theorem IsNClique.eq_and_mem_of_coloring_induce_compl {w : V} {S : Finset V}
    (hS : G.IsNClique k S) (c : (G.induce {w}ᶜ).Coloring (Fin k)) {a b : Fin k}
    (ha : ∀ x (hx : x ≠ w), x ∈ S → c ⟨x, hx⟩ ≠ a) (hb : ∀ x (hx : x ≠ w), x ∈ S → c ⟨x, hx⟩ ≠ b) :
    a = b ∧ w ∈ S := by
  classical
  -- colour `w` with `b`: this colouring of `S` is injective, so it takes the colour `a`
  let g (x : V) : Fin k := if hx : x = w then b else c ⟨x, hx⟩
  have hinj : Set.InjOn g S := fun x hx y hy hxy ↦ by
    by_contra hne
    unfold g at hxy
    split_ifs at hxy with hxw hyw hyw
    · exact hne (hxw.trans hyw.symm)
    · exact hb y hyw hy hxy.symm
    · exact hb x hxw hx hxy
    · have hadj : (G.induce {w}ᶜ).Adj ⟨x, hxw⟩ ⟨y, hyw⟩ := induce_adj.2 (hS.isClique hx hy hne)
      exact c.valid hadj hxy
  obtain ⟨x, hx, hxa⟩ := Finset.surjOn_of_injOn_of_card_le g
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) hinj (by simp [hS.card_eq])
    (Finset.mem_coe.2 (Finset.mem_univ a))
  unfold g at hxa
  split_ifs at hxa with hxw
  · exact ⟨hxa.symm, by rwa [← hxw]⟩
  · exact (ha x hxw hx hxa).elim

end SimpleGraph
