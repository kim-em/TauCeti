/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.WalkFrom
import scripts.DocRoles

set_option doc.verso true

/-!
# Homomorphisms of cycles and powers of the adjacency matrix

A homomorphism from the cycle {forward_lean (ns := SimpleGraph)}`cycleGraph k` to a graph $`G` is a
closed walk of length $`k` in $`G`, recorded by its sequence of vertices. For $`k \ge 2` the closed
walks of length $`k` are counted by the trace of the $`k`-th power of the adjacency matrix, and
hence by the sum of the $`k`-th powers of the adjacency eigenvalues.

## Main results

* {forward}`SimpleGraph.card_hom_cycleGraph_eq_trace_adjMatrix_pow`: for $`k \ge 2`, the number of
  homomorphisms {forward_lean (ns := SimpleGraph)}`cycleGraph k →g G` is the trace of $`A^k`.
* {forward}`SimpleGraph.card_hom_cycleGraph_eq_sum_pow`: for $`k \ge 2`, it is
  $`\sum_i \lambda_i^k`, the sum of the $`k`-th powers of the adjacency eigenvalues.

The bound $`k \ge 2` is needed: {forward_lean (ns := SimpleGraph)}`cycleGraph 1` is one vertex
without edges, with $`n` homomorphisms into a graph on $`n` vertices, while the trace of $`A` is
$`0`.

## References

* Y. Zhao, _Graph Theory and Additive Combinatorics: Exploring Structure and Randomness_,
  Cambridge University Press, 2023, Remark 3.1.18, p. 98.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For $`k \ge 2`, the number of homomorphisms from the {lean}`k`-cycle to {lean}`G`, that is of
closed walks of length {lean}`k` in {lean}`G`, is the trace of the {lean}`k`-th power of the
adjacency matrix, over any semiring. -/
theorem card_hom_cycleGraph_eq_trace_adjMatrix_pow {k : ℕ} (hk : 2 ≤ k) (α : Type*)
    [Semiring α] : (Nat.card (cycleGraph k →g G) : α) = (G.adjMatrix α ^ k).trace := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hcast (v : V) : (G.adjMatrix α ^ (n + 2)) v v = ((G.adjMatrix ℕ ^ (n + 2)) v v : α) := by
    rw [adjMatrix_pow_apply_eq_card_walk, adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  simp only [Matrix.trace, Matrix.diag_apply, hcast]
  rw [← Nat.cast_sum]
  congr 1
  rw [card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeEquivRight fun ψ ↦ forall_cycleGraph_adj_imp_iff)]
  exact G.card_closedWalk_eq_trace_adjMatrix_pow (n + 1)

/-- *The trace formula.* For $`k \ge 2`, the number of homomorphisms from the {lean}`k`-cycle to
{lean}`G`, that is of closed walks of length {lean}`k` in {lean}`G`, is the sum
$`\sum_i \lambda_i^k` of the {lean}`k`-th powers of the adjacency eigenvalues. -/
theorem card_hom_cycleGraph_eq_sum_pow {k : ℕ} (hk : 2 ≤ k) :
    (Nat.card (cycleGraph k →g G) : ℝ) = ∑ i, G.adjEigenvalues i ^ k := by
  rw [card_hom_cycleGraph_eq_trace_adjMatrix_pow G hk ℝ, adjEigenvalues_def,
    (G.isHermitian_adjMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow, RCLike.re_to_real]

end SimpleGraph
