/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Permutation
import Mathlib.MeasureTheory.Integral.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# De Bruijn's integration formula for paired columns

Let $`\varphi i`, $`\psi i`, for $`i < 2 N`, be functions on a sigma-finite measure space. For
points $`x 0, \ldots, x (N - 1)`, consider the determinant of size $`2 N` whose row $`i` is

$`\varphi i (x 0), \psi i (x 0), \varphi i (x 1), \psi i (x 1), \ldots, \varphi i (x (N - 1)), \psi i (x (N - 1))`.

Its integral over all $`N` points is $`N!` times the Pfaffian of the $`2 N \times 2 N` alternating
matrix of the integrals
$`\int (\varphi(i)(x) \cdot \psi(k)(x) - \varphi(k)(x) \cdot \psi(i)(x)) \, d\mu(x)`. Only the
integrability of these skew products is needed, not that of the single products
$`\varphi(i) \cdot \psi(k)`. With $`\psi i` the derivative of $`\varphi i` this is the integral that
turns the partition function of a symplectic random matrix ensemble into a Pfaffian, as Andréief's
identity turns that of a unitary ensemble into a determinant.

## Main results

* {forward}`MeasureTheory.integrable_det_fromCols_interleave`: the determinant is integrable.
* {forward}`MeasureTheory.integral_det_fromCols_interleave`: de Bruijn's formula.

## References

* N. G. de Bruijn, _On some multiple integrals involving determinants_, J. Indian Math. Soc. 19
  (1955), 133–151.
-/

public section

open Finset Matrix TauCeti

namespace MeasureTheory

variable {N : ℕ} {E 𝕜 : Type*} [RCLike 𝕜] {φ ψ : Fin (2 * N) → E → 𝕜}

/-- The determinant with columns $`\varphi(x(j)), \psi(x(j))` is, up to the factor $`2^N`, a signed
sum of products of functions of one variable. -/
private theorem det_eq_inv_two_pow_mul_sum (x : Fin N → E) :
    ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det =
      (2 ^ N)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * N)), ((σ.sign : ℤ) : 𝕜) *
        ∏ j, (φ (σ (finSumFinInterleaveEquiv N (.inl j))) (x j) *
            ψ (σ (finSumFinInterleaveEquiv N (.inr j))) (x j) -
          φ (σ (finSumFinInterleaveEquiv N (.inr j))) (x j) *
            ψ (σ (finSumFinInterleaveEquiv N (.inl j))) (x j)) := by
  rw [eq_inv_mul_iff_mul_eq₀ (by positivity),
    two_pow_mul_det_fromCols_submatrix_finSumFinInterleaveEquiv]
  simp only [of_apply]

variable [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]

/-- If the skew products $`\varphi(i) \cdot \psi(k) - \varphi(k) \cdot \psi(i)` are integrable, then
the determinant of size $`2 N` with columns
$`\varphi \cdot (x 0), \psi \cdot (x 0), \ldots, \varphi \cdot (x (N - 1)), \psi \cdot (x (N - 1))`
is integrable in $`x` of type {lean}`Fin N → E`. -/
theorem integrable_det_fromCols_interleave
    (h : ∀ i k, Integrable (fun x ↦ φ i x * ψ k x - φ k x * ψ i x) μ) :
    Integrable (fun x : Fin N → E ↦
      ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det) (Measure.pi fun _ ↦ μ) := by
  simp only [det_eq_inv_two_pow_mul_sum]
  exact (integrable_finsetSum _ fun σ _ ↦
    (Integrable.fintype_prod fun j ↦ h (σ (finSumFinInterleaveEquiv N (.inl j)))
      (σ (finSumFinInterleaveEquiv N (.inr j)))).const_mul _).const_mul _

/-- *De Bruijn's formula.* If the skew products
$`\varphi(i) \cdot \psi(k) - \varphi(k) \cdot \psi(i)` are integrable, then the integral over
$`x \colon \operatorname{Fin}(N) \to E` of the determinant of size $`2 N` with columns
$`\varphi \cdot (x 0), \psi \cdot (x 0), \ldots, \varphi \cdot (x (N - 1)), \psi \cdot (x (N - 1))`
is $`N!` times the Pfaffian of the matrix of the integrals
$`\int (\varphi(i)(x) \cdot \psi(k)(x) - \varphi(k)(x) \cdot \psi(i)(x)) \, d\mu(x)`.
-/
theorem integral_det_fromCols_interleave
    (h : ∀ i k, Integrable (fun x ↦ φ i x * ψ k x - φ k x * ψ i x) μ) :
    ∫ x : Fin N → E, ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det ∂Measure.pi (fun _ ↦ μ) =
      N.factorial * (of fun i k ↦ ∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ).pfaffian := by
  set A : Matrix (Fin (2 * N)) (Fin (2 * N)) 𝕜 :=
    of fun i k ↦ ∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ with hA
  have hAt : Aᵀ = -A := by
    ext i k
    simp only [hA, transpose_apply, Matrix.neg_apply, of_apply, ← integral_neg, neg_sub]
  simp only [det_eq_inv_two_pow_mul_sum]
  rw [integral_const_mul, inv_mul_eq_iff_eq_mul₀ (by positivity), ← mul_assoc,
    ← sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian hAt,
    integral_finsetSum _ fun σ _ ↦ (Integrable.fintype_prod fun j ↦
      h (σ (finSumFinInterleaveEquiv N (.inl j)))
        (σ (finSumFinInterleaveEquiv N (.inr j)))).const_mul _]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun j y ↦
    φ (σ (finSumFinInterleaveEquiv N (.inl j))) y * ψ (σ (finSumFinInterleaveEquiv N (.inr j))) y -
      φ (σ (finSumFinInterleaveEquiv N (.inr j))) y * ψ (σ (finSumFinInterleaveEquiv N (.inl j))) y]
  simp only [hA, of_apply]

end MeasureTheory
