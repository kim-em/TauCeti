/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Energy minimization for the Laplacian of a graph

Let $`G` be a finite simple graph on $`n` vertices with Laplacian $`L` and Laplacian eigenvalues
$`\nu_1 \ge \cdots \ge \nu_n = 0` ({name}`SimpleGraph.lapEigenvalues`, at the indices
$`0, \ldots, n - 1`). For $`k + 1 \le n`, the least value of the energy $`\sum_i x_i^\top L x_i`
over orthonormal families $`x_1, \ldots, x_k` orthogonal to the all-ones vector $`𝟙` is
$`\nu_{n-1} + \cdots + \nu_{n-k}`, the sum of the $`k` smallest eigenvalues after $`\nu_n` (at the
indices $`n - 2, \ldots, n - 1 - k`). This holds for every graph, connected or not, since $`𝟙`
always spans part of the kernel of $`L`.

The proof applies {name}`Matrix.PosSemidef.isLeast_sum_dotProduct_mulVec_of_mulVec_eq_zero` to
$`L` and the all-ones kernel vector, using {name}`SimpleGraph.posSemidef_lapMatrix` and
{name}`SimpleGraph.lapMatrix_mulVec_one_eq_zero`.
This matrix lemma rests on Ky Fan's minimum principle orthogonal to a bottom eigenvector.

## Main results

* {forward}`SimpleGraph.isLeast_sum_quadForm_lapMatrix`: the least energy of $`k` orthonormal
  vectors orthogonal to $`𝟙` is $`\nu_{n-1} + \cdots + \nu_{n-k}`.

## References

* D. A. Spielman, _Spectral and Algebraic Graph Theory_, 2019, Theorem 3.2.1, p. 32.
* C. Godsil and G. Royle, _Algebraic Graph Theory_, Springer GTM 207, 2001, Theorem 13.4.1,
  p. 287.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- *Energy minimization*: for $`k + 1 \le n`, the least value of $`\sum_i x_i^\top L x_i` over
orthonormal families $`x_1, \ldots, x_k` of real vectors orthogonal to the all-ones vector is
$`\nu_{n-1} + \cdots + \nu_{n-k}`, the Laplacian eigenvalues at the indices
$`n - 2, \ldots, n - 1 - k`. -/
theorem isLeast_sum_quadForm_lapMatrix {k : ℕ} (hk : k + 1 ≤ Fintype.card V) :
    IsLeast {t | ∃ x : Fin k → V → ℝ, (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧
        (∀ i, x i ⬝ᵥ (fun _ ↦ 1) = 0) ∧ t = ∑ i, x i ⬝ᵥ (G.lapMatrix ℝ *ᵥ x i)}
      (∑ i : Fin k, lapEigenvalues G ⟨Fintype.card V - 2 - i.val, by omega⟩) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  simpa only [lapEigenvalues_def, Pi.one_def] using
    (posSemidef_lapMatrix ℝ G).isLeast_sum_dotProduct_mulVec_of_mulVec_eq_zero
      (one_ne_zero : (1 : V → ℝ) ≠ 0) (G.lapMatrix_mulVec_one_eq_zero (R := ℝ)) hk

end SimpleGraph
