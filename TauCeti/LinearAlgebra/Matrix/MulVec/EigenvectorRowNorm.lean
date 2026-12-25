/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Row-norm estimates for eigenvectors of a matrix

Let $`A` be a square matrix over a seminormed ring $`K` with multiplicative norm, and let
$`A \mathbin{*_v} x = \mu \cdot x`. Row $`p` of this equation gives
$`(\mu - A(p, p)) \cdot x(p) = \sum_{k \ne p} A(p, k) \cdot x(k)`, so
$`\|\mu - A(p, p)\| \cdot \|x(p)\| \le \sum_{k \ne p} \|A(p, k)\| \cdot \|x(k)\|`. These estimates
are the common step of the Geršgorin, Brauer and Brualdi eigenvalue inclusion theorems.

## Main statements

* {forward}`Matrix.norm_sub_diag_mul_le_of_mulVec_eq_smul`: Geršgorin-type row-norm estimate for an
  eigenvector $`A \mathbin{*_v} x = \mu \cdot x`.
* {forward}`Matrix.norm_sub_diag_mul_le_mul_of_mulVec_eq_smul`: the same estimate with the entries
  of $`x` at the nonzero off-diagonal entries of the row bounded by $`M`.

## References

* R. S. Varga, _Geršgorin-type eigenvalue inclusion theorems and their sharpness_,
  Electron. Trans. Numer. Anal. 12 (2001), 113–133.
-/

public section

open Finset

namespace Matrix

section SeminormedRing

variable {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedRing K] [NormMulClass K]

/-- Row-norm estimate for an eigenvector {lean}`A *ᵥ x = μ • x`: in every row {lean}`p`,
{lean}`‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖`. -/
theorem norm_sub_diag_mul_le_of_mulVec_eq_smul {A : Matrix n n K} {μ : K} {x : n → K}
    (hx : A *ᵥ x = μ • x) (p : n) :
    ‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖ := by
  have hrow : (μ - A p p) * x p = ∑ k ∈ univ.erase p, A p k * x k := by
    rw [sum_erase_eq_sub (mem_univ p), sub_mul]
    have hp : ∑ k, A p k * x k = μ * x p := by
      simpa only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] using congrFun hx p
    rw [hp]
  calc
    ‖μ - A p p‖ * ‖x p‖ = ‖∑ k ∈ univ.erase p, A p k * x k‖ := by rw [← norm_mul, hrow]
    _ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖ := by
      simpa only [norm_mul] using norm_sum_le (univ.erase p) fun k ↦ A p k * x k

/-- Row-norm estimate for an eigenvector {lean}`A *ᵥ x = μ • x`: if $`\|x k\| \le M` for every
$`k \ne p` with $`A p k \ne 0`, then $`\|\mu - A(p, p)\| \cdot \|x(p)\| \le r(p) \cdot M`, where
$`r(p) = \sum_{k \ne p} \|A(p, k)\|` is the deleted row sum of row {lean}`p`. -/
theorem norm_sub_diag_mul_le_mul_of_mulVec_eq_smul {A : Matrix n n K} {μ : K} {x : n → K}
    (hx : A *ᵥ x = μ • x) (p : n) {M : ℝ} (hM : ∀ k ≠ p, A p k ≠ 0 → ‖x k‖ ≤ M) :
    ‖μ - A p p‖ * ‖x p‖ ≤ (∑ k ∈ univ.erase p, ‖A p k‖) * M := by
  rw [sum_mul]
  refine (norm_sub_diag_mul_le_of_mulVec_eq_smul hx p).trans (sum_le_sum fun k hk ↦ ?_)
  by_cases hA : A p k = 0
  · simp [hA]
  · exact mul_le_mul_of_nonneg_left (hM k (ne_of_mem_erase hk) hA) (norm_nonneg _)

end SeminormedRing

end Matrix
