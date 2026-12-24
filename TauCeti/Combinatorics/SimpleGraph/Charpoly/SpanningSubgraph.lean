/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Charpoly
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Copy
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic polynomials of a graph and a spanning subgraph beyond the index

Write $`\chi_G(x) = \det(x I - A)` for the real characteristic polynomial of the adjacency matrix of
a finite simple graph $`G`, and $`\theta_1(G)` for its index, the largest adjacency eigenvalue.
Since $`\chi_G = \prod_{\theta} (X - \theta)` over the adjacency spectrum, $`\chi_G` vanishes at
$`\theta_1(G)` and is nonnegative, indeed positive, beyond it
({name}`SimpleGraph.eval_charpoly_adjMatrix_nonneg`,
{name}`SimpleGraph.eval_charpoly_adjMatrix_pos`).

If $`H \le G` is a spanning subgraph on the same vertex type, then $`\chi_H(x) \ge \chi_G(x)` for
every $`x \ge \theta_1(G)`, and the difference $`\chi_H - \chi_G` is nondecreasing on
$`[\theta_1(G), \infty)`. If moreover $`G` is connected and $`H < G`, the inequality is strict.
These comparisons are what the grafting of pendant paths rests on: there the difference of two
characteristic polynomials reduces, through the pendant-vertex recursion, to $`\chi_H - \chi_G` for
a proper spanning subgraph $`H` of a connected graph $`G`.

## Main results

* {forward}`SimpleGraph.monotoneOn_eval_charpoly_adjMatrix_sub`: for $`H \le G`,
  $`x \mapsto \chi_H(x) - \chi_G(x)` is monotone on $`[\theta_1(G), \infty)`.
* {forward}`SimpleGraph.eval_charpoly_adjMatrix_le`: for $`H \le G` and $`x \ge \theta_1(G)`,
  $`\chi_G(x) \le \chi_H(x)`.
* {forward}`SimpleGraph.Connected.eval_charpoly_adjMatrix_lt`: for connected $`G`, $`H < G` and
  $`x \ge \theta_1(G)`, $`\chi_G(x) < \chi_H(x)`.

## Implementation notes

The weak inequality is proved by strong induction on the number of vertices, for all graphs at once.
By {name}`SimpleGraph.derivative_charpoly_adjMatrix`, the derivative of $`\chi_H - \chi_G` is
$`\sum_v (\chi_{H - v} - \chi_{G - v})`, where $`G - v` is the graph induced on
{forward_lean (ns := SimpleGraph)}`({v}ᶜ : Set V)`. Every adjacency eigenvalue of $`G - v` is at
most $`\theta_1(G)` by interlacing
({name}`SimpleGraph.Embedding.le_largestEigenvalue_of_mem_adjSpectrum`), and $`H - v \le G - v`, so
by induction each summand is nonnegative on $`[\theta_1(G), \infty)` and the difference is monotone
there. At $`\theta_1(G)` it equals $`\chi_H(\theta_1(G)) \ge 0`, since
$`\theta_1(H) \le \theta_1(G)`. The induction runs under the hypothesis that $`x` bounds every
adjacency eigenvalue of $`G`, which also covers the empty vertex type of $`G - v` for a single
vertex $`v`. In the strict case, $`\theta_1(H) < \theta_1(G)` by strict monotonicity of the index
({name}`SimpleGraph.Copy.largestEigenvalue_le`), so $`\chi_H(\theta_1(G)) > 0`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, _An Introduction to the Theory of Graph Spectra_,
  LMS Student Texts 75, Cambridge University Press (2010), Lemma 8.1.19, pp. 237–238.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- If every vertex-deleted pair $`H - v \le G - v` satisfies the spanning-subgraph inequality on
$`[\theta_1(G), \infty)`, then $`\chi_H - \chi_G` is monotone there: its derivative is the sum of
the differences for the vertex-deleted graphs. -/
private theorem monotoneOn_eval_charpoly_adjMatrix_sub_of_induce [Nonempty V]
    (h : ∀ v t, G.largestEigenvalue ≤ t →
      ((G.induce ({v}ᶜ : Set V)).adjMatrix ℝ).charpoly.eval t ≤
        ((H.induce ({v}ᶜ : Set V)).adjMatrix ℝ).charpoly.eval t) :
    MonotoneOn (fun t ↦ (H.adjMatrix ℝ).charpoly.eval t - (G.adjMatrix ℝ).charpoly.eval t)
      (Set.Ici G.largestEigenvalue) := by
  set p : ℝ[X] := (H.adjMatrix ℝ).charpoly - (G.adjMatrix ℝ).charpoly
  have hp : (fun t ↦ (H.adjMatrix ℝ).charpoly.eval t - (G.adjMatrix ℝ).charpoly.eval t) =
      fun t ↦ p.eval t :=
    funext fun t ↦ (eval_sub _ _ t).symm
  rw [hp]
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (Polynomial.differentiableOn p).continuousOn
    (Polynomial.differentiableOn p) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [Polynomial.deriv, derivative_sub, derivative_charpoly_adjMatrix,
    derivative_charpoly_adjMatrix, ← sum_sub_distrib, eval_finsetSum]
  exact sum_nonneg fun v _ ↦ by simpa [sub_nonneg] using h v t (le_of_lt ht)

/-- The spanning-subgraph inequality at every point bounding the adjacency spectrum of {lean}`G`,
including on the empty vertex type, by strong induction on the number of vertices. -/
private theorem eval_charpoly_adjMatrix_le_of_forall_le (hHG : H ≤ G) {x : ℝ}
    (hx : ∀ θ ∈ G.adjSpectrum, θ ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x ≤ (H.adjMatrix ℝ).charpoly.eval x := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V G H x with
  | _ n ih =>
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [charpoly_isEmpty]
  have ha : G.largestEigenvalue ≤ x := hx _ G.largestEigenvalue_mem_adjSpectrum
  -- The vertex-deleted graphs satisfy the inequality on `[θ₁(G), ∞)` by induction.
  have hmono := monotoneOn_eval_charpoly_adjMatrix_sub_of_induce (H := H) fun v t ht ↦ by
    refine ih _ ?_ (comap_monotone _ hHG) ?_ rfl
    · rw [← hn, Fintype.card_compl_set, Set.card_singleton]
      exact Nat.sub_one_lt Fintype.card_ne_zero
    · exact fun θ hθ ↦ ((Embedding.induce _).le_largestEigenvalue_of_mem_adjSpectrum hθ).trans ht
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha
  have hH := H.eval_charpoly_adjMatrix_nonneg (largestEigenvalue_mono hHG)
  simp only [eval_charpoly_adjMatrix_largestEigenvalue, sub_zero] at h
  linarith

/-- *Spanning subgraphs, weak form.* If $`H \le G` on a nonempty vertex type, then
$`\chi_G(x) \le \chi_H(x)` for every real $`x \ge \theta_1(G)` (Cvetković–Rowlinson–Simić, Lemma
8.1.19). -/
theorem eval_charpoly_adjMatrix_le [Nonempty V] (hHG : H ≤ G) {x : ℝ}
    (hx : G.largestEigenvalue ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x ≤ (H.adjMatrix ℝ).charpoly.eval x :=
  eval_charpoly_adjMatrix_le_of_forall_le hHG fun _ hθ ↦
    (G.le_largestEigenvalue_of_mem_adjSpectrum hθ).trans hx

/-- For a spanning subgraph $`H \le G` on a nonempty vertex type, the difference
$`x \mapsto \chi_H(x) - \chi_G(x)` of characteristic polynomials is monotone on
$`[\theta_1(G), \infty)`. -/
theorem monotoneOn_eval_charpoly_adjMatrix_sub [Nonempty V] (hHG : H ≤ G) :
    MonotoneOn (fun t ↦ (H.adjMatrix ℝ).charpoly.eval t - (G.adjMatrix ℝ).charpoly.eval t)
      (Set.Ici G.largestEigenvalue) :=
  monotoneOn_eval_charpoly_adjMatrix_sub_of_induce fun _ _ ht ↦
    eval_charpoly_adjMatrix_le_of_forall_le (G := G.induce _) (H := H.induce _)
      (comap_monotone _ hHG) fun _ hθ ↦
      ((Embedding.induce _).le_largestEigenvalue_of_mem_adjSpectrum hθ).trans ht

/-- *Spanning subgraphs, strict form.* If {lean}`G` is connected and $`H < G` is a proper spanning
subgraph, then $`\chi_G(x) < \chi_H(x)` for every real $`x \ge \theta_1(G)`
(Cvetković–Rowlinson–Simić, Lemma 8.1.19). -/
theorem Connected.eval_charpoly_adjMatrix_lt [Nonempty V] (hG : G.Connected) (hHG : H < G)
    {x : ℝ} (hx : G.largestEigenvalue ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x < (H.adjMatrix ℝ).charpoly.eval x := by
  have hlt : H.largestEigenvalue < G.largestEigenvalue :=
    (Copy.ofLE H G hHG.le).largestEigenvalue_le.2 hG
      (Or.inr (card_lt_card (edgeFinset_ssubset_edgeFinset.2 hHG)))
  have h := monotoneOn_eval_charpoly_adjMatrix_sub hHG.le (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 hx) hx
  have hH := H.eval_charpoly_adjMatrix_pos hlt
  simp only [eval_charpoly_adjMatrix_largestEigenvalue, sub_zero] at h
  linarith

end SimpleGraph
