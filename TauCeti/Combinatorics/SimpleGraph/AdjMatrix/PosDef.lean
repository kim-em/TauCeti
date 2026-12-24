/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdditiveFunction
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a graph and the generalized Cartan matrix

For a finite simple graph with at least one vertex, real adjacency matrix $`A` and largest
eigenvalue (index) $`\theta_1`, the generalized Cartan matrix $`2I - A`
({name}`SimpleGraph.graphCartanMatrix`) is positive definite exactly when $`\theta_1 < 2`, and
positive semidefinite exactly when $`\theta_1 \le 2`. These are the case $`c = 2` of
{name}`SimpleGraph.largestEigenvalue_lt_iff_posDef` and
{name}`SimpleGraph.largestEigenvalue_le_iff_posSemidef`, which rest on the sorted spectrum of the
shift $`c \cdot 1 - A`
({name (scope := "TauCeti.Analysis.Matrix.Eigenvalues.Basic")}`Matrix.IsHermitian.posDef_smul_one_sub_iff`,
{name (scope := "TauCeti.Analysis.Matrix.Eigenvalues.Basic")}`Matrix.IsHermitian.posSemidef_smul_one_sub_iff`,
through
{name (scope := "TauCeti.Analysis.Matrix.Eigenvalues.Basic")}`Matrix.IsHermitian.eigenvalues₀_neg`
and
{name (scope := "TauCeti.Analysis.Matrix.Eigenvalues.Basic")}`Matrix.IsHermitian.eigenvalues₀_add_smul_one`).
Likewise $`\theta_1 = 2` exactly when $`2I - A` is positive semidefinite and singular, the case
$`c = 2` of {name}`SimpleGraph.largestEigenvalue_eq_iff_posSemidef_and_det_eq_zero`.

Positive definiteness of $`2I - A` does not depend on the ordered field: over $`\mathbb{R}` it is
the same condition as over $`\mathbb{Q}`, where the classification of the Dynkin diagrams
({name (scope := "TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph")}`SimpleGraph.posDef_graphCartanMatrix_iff`)
is stated. This is the case of $`2I - A` of {name}`TauCeti.Matrix.posDef_map_ratCast_iff` for
rational matrices.

## Main results

* {forward}`SimpleGraph.largestEigenvalue_lt_two_iff_posDef`,
  {forward}`SimpleGraph.largestEigenvalue_le_two_iff_posSemidef`: $`\theta_1 < 2` exactly when
  $`2I - A` is positive definite, and $`\theta_1 \le 2` exactly when it is positive semidefinite.
* {forward}`SimpleGraph.largestEigenvalue_eq_two_iff_posSemidef_and_det_eq_zero`: $`\theta_1 = 2`
  exactly when $`2I - A` is positive semidefinite and singular.
* {forward}`SimpleGraph.posDef_graphCartanMatrix_iff_posDef_rat`: $`2I - A` is positive definite
  over a linearly ordered field exactly when it is positive definite over $`\mathbb{Q}`.
* {forward}`SimpleGraph.posDef_of_abs_mul_degree_lt_one`: *Gershgorin's sufficient condition* for
  $`\operatorname{diag}(\kappa)^{-1} (I - \varphi A)` to be positive definite, for $`\kappa > 0`
  equal at adjacent vertices and $`|\varphi| \deg(i) < 1` at every vertex. The condition is
  sufficient, not necessary: on the star $`K_{1,3}` the matrix $`I - \varphi A` is positive definite
  exactly for $`|\varphi| < 1/\sqrt{3}`, while the condition asks $`|\varphi| < 1/3`.

## References

* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Springer Universitext (2012), proof of
  Theorem 3.1.3, p. 34.
* H. Rue and L. Held, _Gaussian Markov Random Fields: Theory and Applications_, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Nonempty V]

/-- *The index is less than two exactly when $`2I - A` is positive definite*, for every finite
simple graph with at least one vertex. -/
theorem largestEigenvalue_lt_two_iff_posDef :
    G.largestEigenvalue < 2 ↔ (G.graphCartanMatrix ℝ).PosDef := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, largestEigenvalue_lt_iff_posDef]

/-- *The index is at most two exactly when $`2I - A` is positive semidefinite*, for every finite
simple graph with at least one vertex. -/
theorem largestEigenvalue_le_two_iff_posSemidef :
    G.largestEigenvalue ≤ 2 ↔ (G.graphCartanMatrix ℝ).PosSemidef := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix, largestEigenvalue_le_iff_posSemidef]

/-- *The index is two exactly when $`2I - A` is positive semidefinite and singular*, for every
finite simple graph with at least one vertex. -/
theorem largestEigenvalue_eq_two_iff_posSemidef_and_det_eq_zero :
    G.largestEigenvalue = 2 ↔
      (G.graphCartanMatrix ℝ).PosSemidef ∧ (G.graphCartanMatrix ℝ).det = 0 := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix,
    largestEigenvalue_eq_iff_posSemidef_and_det_eq_zero]

omit [Fintype V] [Nonempty V] in
/-- *Positive definiteness of $`2I - A` does not depend on the ordered field*: over every linearly
ordered field whose order is the star order, in particular over $`\mathbb{R}`, the matrix $`2I - A`
is positive definite exactly when it is positive definite over $`\mathbb{Q}`. -/
theorem posDef_graphCartanMatrix_iff_posDef_rat [Finite V] {K : Type*} [Field K] [LinearOrder K]
    [StarRing K] [StarOrderedRing K] :
    (G.graphCartanMatrix K).PosDef ↔ (G.graphCartanMatrix ℚ).PosDef := by
  rw [← G.graphCartanMatrix_map (Rat.castHom K), Rat.coe_castHom]
  exact TauCeti.Matrix.posDef_map_ratCast_iff

open Matrix Finset in
/-- *Gershgorin's sufficient condition for conditional autoregressions.* Let $`N` be the adjacency
matrix of a simple graph {lean}`G`, let $`\kappa > 0` be equal at adjacent sites, and let
$`|\varphi| \deg(i) < 1` at every site $`i`. Then
$`\operatorname{diag}(\kappa)^{-1} (I - \varphi N)` is positive definite. -/
theorem posDef_of_abs_mul_degree_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {φ : ℝ} {κ : V → ℝ} (hκ : ∀ i, 0 < κ i)
    (hκG : ∀ i j, G.Adj i j → κ i = κ j) (hdeg : ∀ i, |φ| * G.degree i < 1) :
    ((diagonal κ)⁻¹ * (1 - φ • G.adjMatrix ℝ)).PosDef := by
  have hH : ((diagonal κ)⁻¹ * (1 - φ • G.adjMatrix ℝ)).IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rw [inv_diagonal_of_ne_zero fun i ↦ (hκ i).ne', diagonal_mul, diagonal_mul, star_trivial]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    by_cases hadj : G.Adj i j
    · simp [one_apply_ne hij, one_apply_ne hij.symm, adjMatrix_apply, hadj, hadj.symm,
        hκG i j hadj]
    · simp [one_apply_ne hij, one_apply_ne hij.symm, adjMatrix_apply, hadj, G.adj_comm j i]
  have hrow : ∀ k, ∑ j ∈ univ.erase k, ‖(1 - φ • G.adjMatrix ℝ) k j‖ = |φ| * G.degree k := by
    intro k
    have hentry : ∀ j ∈ univ.erase k,
        ‖(1 - φ • G.adjMatrix ℝ) k j‖ = |φ| * G.adjMatrix ℝ k j := by
      intro j hj
      rw [Matrix.sub_apply, one_apply_ne (ne_of_mem_erase hj).symm, zero_sub, norm_neg,
        Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (adjMatrix_apply_nonneg k j)]
    rw [sum_congr rfl hentry, ← mul_sum, sum_erase _ (by simp)]
    simp [adjMatrix_apply, sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  refine (posDef_diagonal_inv_mul_iff_forall_mem_spectrum_pos hκ hH).2 fun r hr ↦ ?_
  rw [← spectrum_mulVecLin, ← toLin'_apply', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hr
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hr
  rw [Metric.mem_closedBall, hrow, Matrix.sub_apply, one_apply_eq, Matrix.smul_apply] at hk
  simp only [adjMatrix_apply, G.irrefl, ↓reduceIte, smul_zero, sub_zero, Real.dist_eq] at hk
  linarith [neg_abs_le (r - 1), hdeg k]

end SimpleGraph
