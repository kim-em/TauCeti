/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Matrix.Basic
public import TauCeti.Examples.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.Examples.Analysis.CStarAlgebra.TracePairing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the matrix amplification of a trace

For $`x = [[a, b], [0, 0]]` over a C⋆-algebra $`B` with a trace $`\tau`, $`x^{\star} x` has diagonal
entries $`a^{\star} a` and $`b^{\star} b`, so $`x \in \mathfrak{n}_{\tau_2}` iff
$`a, b \in \mathfrak{n}_{\tau}`
({forward}`TauCeti.TraceExamples.mem_sqIntegrable_matrixTrace_topRow_iff`), while $`x x^{\star}` has
the single nonzero entry $`a a^{\star} + b b^{\star}`
({forward}`TauCeti.TraceExamples.topRow_mul_star_topRow`).

For $`B = \mathbb{C}` and $`\tau = id` ({forward}`TauCeti.TraceExamples.complexTrace`,
$`z \mapsto \operatorname{Re} z` on $`\mathbb{C}_+`), $`\tau_n` is the matrix trace on
$`M_n(\mathbb{C})_+` ({forward}`TauCeti.TraceExamples.matrixTrace_complexTrace_of_nonneg`):

* the projection $`[[1/2, 1/2], [1/2, 1/2]]`
  ({name}`TauCeti.MatrixOrderExample.averagingProjection`) has $`\tau_2 = 1` although neither
  diagonal entry is $`1` ({forward}`TauCeti.TraceExamples.matrixTrace_averagingProjection`);
* $`x = [[1, 1], [1, 1]] \ge 0` ({forward}`TauCeti.TraceExamples.allOnes_nonneg`) has
  $`\tau_2(x) = 2` ({forward}`TauCeti.TraceExamples.matrixTrace_allOnes`), while the sum of all its
  entries is $`4` ({forward}`TauCeti.TraceExamples.sum_sum_allOnes`); the unitary
  $`U = 2^{-1/2} [[1, 1], [-1, 1]]` ({forward}`TauCeti.TraceExamples.rotation_mem_unitary`) carries
  $`x` to $`\operatorname{diag}(2, 0)`
  ({forward}`TauCeti.TraceExamples.rotation_mul_allOnes_mul_star_rotation`;
  $`\operatorname{diag}(2, 0)` is {lean}`TauCeti.MatrixOrderExample.diagonal 2 0`), which has
  $`\tau_2 = 2` ({forward}`TauCeti.TraceExamples.matrixTrace_diagonal_two_zero`) but whose entries
  sum to $`2` ({forward}`TauCeti.TraceExamples.sum_sum_diagonal_two_zero`), so the sum of all
  entries is not unitarily invariant.
-/

public section

open scoped ENNReal

namespace TauCeti.TraceExamples

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- The matrix $`[[a, b], [0, 0]]` of $`M_2(B)`. -/
def topRow (a b : B) : CStarMatrix (Fin 2) (Fin 2) B :=
  CStarMatrix.ofMatrix !![a, b; 0, 0]

omit [PartialOrder B] [StarOrderedRing B] in
/-- $`[[a, b], [0, 0]]\,[[a, b], [0, 0]]^{\star} = [[a a^{\star} + b b^{\star}, 0], [0, 0]]`. -/
theorem topRow_mul_star_topRow (a b : B) :
    topRow a b * star (topRow a b) =
      CStarMatrix.ofMatrix !![a * star a + b * star b, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topRow, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]

/-- $`[[a, b], [0, 0]] \in \mathfrak{n}_{\tau_2}` iff $`a, b \in \mathfrak{n}_{\tau}`. -/
theorem mem_sqIntegrable_matrixTrace_topRow_iff (hτ : IsTrace τ) (a b : B) :
    topRow a b ∈ sqIntegrable (matrixTrace τ (Fin 2)) ↔
      a ∈ sqIntegrable τ ∧ b ∈ sqIntegrable τ := by
  rw [hτ.mem_sqIntegrable_matrixTrace_iff]
  simp [topRow, Fin.forall_fin_two, hτ.map_zero]

/-! ## The amplification of the identity trace of $`\mathbb{C}` -/

section Complex

open scoped ComplexOrder

/-- The identity trace of $`\mathbb{C}`, $`z \mapsto \operatorname{Re} z` on
$`\mathbb{C}_+ = [0, \infty)`: the trace of the identity of $`\mathbb{C}` as a positive tracial
functional ({name}`TauCeti.TracePairingExample.idTrace`). -/
noncomputable def complexTrace : ℂ → ℝ≥0∞ :=
  TracePairingExample.idTrace.toTrace

/-- The value of the identity trace of $`\mathbb{C}`. -/
@[simp]
theorem complexTrace_apply (z : ℂ) : complexTrace z = ENNReal.ofReal z.re := by
  simp [complexTrace, TracePairingExample.idTrace_apply]

/-- For $`\tau = id` on $`\mathbb{C}`, $`\tau_n` is the matrix trace on $`M_n(\mathbb{C})_+`. -/
theorem matrixTrace_complexTrace_of_nonneg {n : Type*} [Fintype n] {x : CStarMatrix n n ℂ}
    (hx : 0 ≤ x) :
    matrixTrace complexTrace n x = ENNReal.ofReal (CStarMatrix.ofMatrix.symm x).trace.re := by
  simp only [matrixTrace_apply, complexTrace_apply, Matrix.trace, Matrix.diag,
    CStarMatrix.ofMatrix_symm_apply, Complex.re_sum]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    (Complex.nonneg_iff.1 (CStarMatrix.diag_nonneg_of_nonneg hx i)).1).symm

/-- The amplified trace of the projection $`[[1/2, 1/2], [1/2, 1/2]]` is $`1`, although neither
diagonal entry is $`1`. -/
theorem matrixTrace_averagingProjection :
    matrixTrace complexTrace (Fin 2) MatrixOrderExample.averagingProjection = 1 := by
  rw [matrixTrace_complexTrace_of_nonneg
    MatrixOrderExample.isStarProjection_averagingProjection.nonneg]
  norm_num [Matrix.trace_fin_two]

/-- The matrix $`[[1, 1], [1, 1]]` of $`M_2(\mathbb{C})`. -/
def allOnes : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![1, 1; 1, 1]

/-- All entries of $`[[1, 1], [1, 1]]` are $`1`. -/
@[simp]
theorem allOnes_apply (i j : Fin 2) : allOnes i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [allOnes]

/-- $`[[1, 1], [1, 1]] = [[1, 1], [0, 0]]^{\star}\,[[1, 1], [0, 0]]`. -/
theorem allOnes_eq_star_topRow_mul_topRow : allOnes = star (topRow 1 1) * topRow 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topRow, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]

/-- $`[[1, 1], [1, 1]] \ge 0`. -/
theorem allOnes_nonneg : 0 ≤ allOnes := by
  rw [allOnes_eq_star_topRow_mul_topRow]
  exact star_mul_self_nonneg _

/-- The unitary $`2^{-1/2} [[1, 1], [-1, 1]]` of $`M_2(\mathbb{C})`. -/
noncomputable def rotation : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹; -(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹]

/-- Entries of $`2^{-1/2} [[1, 1], [-1, 1]]`. -/
@[simp]
theorem rotation_apply (i j : Fin 2) :
    rotation i j = if i = 1 ∧ j = 0 then -(√2 : ℂ)⁻¹ else (√2 : ℂ)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp [rotation]

/-- $`(\sqrt{2})^{-1} (\sqrt{2})^{-1} = 1/2` in $`\mathbb{C}`. -/
private theorem inv_sqrt_two_mul_self : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- $`2^{-1/2} [[1, 1], [-1, 1]]` is unitary. -/
theorem rotation_mem_unitary : rotation ∈ unitary (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two,
        inv_sqrt_two_mul_self]

/-- The unitary $`U = 2^{-1/2} [[1, 1], [-1, 1]]` carries $`[[1, 1], [1, 1]]` to
$`\operatorname{diag}(2, 0)`. -/
theorem rotation_mul_allOnes_mul_star_rotation :
    rotation * allOnes * star rotation = MatrixOrderExample.diagonal 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CStarMatrix.mul_apply, CStarMatrix.star_apply,
      Fin.sum_univ_two, add_mul, mul_assoc, inv_sqrt_two_mul_self]

/-- The amplified trace of $`[[1, 1], [1, 1]]` is $`2`. -/
theorem matrixTrace_allOnes : matrixTrace complexTrace (Fin 2) allOnes = 2 := by
  rw [matrixTrace_complexTrace_of_nonneg allOnes_nonneg]
  norm_num [Matrix.trace_fin_two]

/-- The amplified trace of $`\operatorname{diag}(2, 0)` is $`2`. -/
theorem matrixTrace_diagonal_two_zero :
    matrixTrace complexTrace (Fin 2) (MatrixOrderExample.diagonal 2 0) = 2 := by
  rw [matrixTrace_complexTrace_of_nonneg
    ((MatrixOrderExample.diagonal_nonneg_iff 2 0).2 ⟨by norm_num, le_rfl⟩)]
  norm_num [Matrix.trace_fin_two]

/-- The entries of $`[[1, 1], [1, 1]]` sum to $`4`. -/
theorem sum_sum_allOnes : ∑ i, ∑ j, allOnes i j = 4 := by
  norm_num [Fin.sum_univ_two]

/-- The entries of $`\operatorname{diag}(2, 0)` sum to $`2`, so the sum of all entries is not
unitarily invariant. -/
theorem sum_sum_diagonal_two_zero : ∑ i, ∑ j, MatrixOrderExample.diagonal 2 0 i j = 2 := by
  simp [Fin.sum_univ_two]

end Complex

end TauCeti.TraceExamples
