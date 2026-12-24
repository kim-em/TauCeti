/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# The join of two graphs

The join {forward_lean (ns := SimpleGraph)}`join G H` of graphs $`G` on $`V` and $`H` on $`W` is the
graph on $`V \oplus W` obtained from the disjoint union $`G \oplus g H` by joining every vertex of
$`G` to every vertex of $`H`. Its complement is the disjoint union of the complements.

## Main definitions

* {forward_lean}`SimpleGraph.join G H`: the join,
  $`(G \oplus g(H)) \sqcup \operatorname{completeBipartiteGraph}(V, W)`, with a {name}`DecidableRel`
  instance for its adjacency.

## Main results

* {forward}`SimpleGraph.join_adj_inl_inl`, {forward}`SimpleGraph.join_adj_inr_inr`,
  {forward}`SimpleGraph.join_adj_inl_inr`, {forward}`SimpleGraph.join_adj_inr_inl`: adjacency in the
  join.
* {forward}`SimpleGraph.compl_join`: {forward_lean (ns := SimpleGraph)}`(join G H)ᶜ = Gᶜ ⊕g Hᶜ`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, _An Introduction to the Theory of Graph Spectra_,
  LMS Student Texts 75, Cambridge University Press, 2010, §7.1, p. 188.

The definition is adapted from B. Braams, lean-ASGT
({url}`https://github.com/bjbraams/lean-ASGT`), file ASGT/GraphSpectra/Families.lean
({forward (full := SimpleGraph.join)}`join`).
-/

public section

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- The join of {lean}`G` and {lean}`H`: the disjoint union $`G \oplus g H` with every vertex of
{lean}`G` adjacent to every vertex of {lean}`H`. -/
def join : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ completeBipartiteGraph V W

/-- The defining formula of {name}`SimpleGraph.join`. -/
theorem join_def : join G H = (G ⊕g H) ⊔ completeBipartiteGraph V W := (rfl)

variable {G H}

/-- Two vertices of {lean}`G` are adjacent in the join exactly when they are adjacent in {lean}`G`.
-/
@[simp]
theorem join_adj_inl_inl {v v' : V} : (join G H).Adj (.inl v) (.inl v') ↔ G.Adj v v' := by
  simp [join_def]

/-- Two vertices of {lean}`H` are adjacent in the join exactly when they are adjacent in {lean}`H`.
-/
@[simp]
theorem join_adj_inr_inr {w w' : W} : (join G H).Adj (.inr w) (.inr w') ↔ H.Adj w w' := by
  simp [join_def]

/-- Every vertex of {lean}`G` is adjacent in the join to every vertex of {lean}`H`. -/
@[simp]
theorem join_adj_inl_inr {v : V} {w : W} : (join G H).Adj (.inl v) (.inr w) := by
  simp [join_def]

/-- Every vertex of {lean}`H` is adjacent in the join to every vertex of {lean}`G`. -/
@[simp]
theorem join_adj_inr_inl {w : W} {v : V} : (join G H).Adj (.inr w) (.inl v) := by
  simp [join_def]

variable (G H) in
/-- Adjacency in the join of graphs with decidable adjacency is decidable, as adjacency in the
supremum of a disjoint union and a complete bipartite graph. -/
instance [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (join G H).Adj :=
  inferInstanceAs (DecidableRel ((G ⊕g H) ⊔ completeBipartiteGraph V W).Adj)

variable (G H)

/-- The complement of the join is the disjoint union of the complements. -/
theorem compl_join : (join G H)ᶜ = Gᶜ ⊕g Hᶜ := by
  ext (v | w) (v' | w') <;> simp [compl_adj]

end SimpleGraph
