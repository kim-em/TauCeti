/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices with orthogonal rows of common squared length

A matrix $`S` satisfies $`S S^{H} = c \cdot 1` exactly when its rows are pairwise orthogonal for the
sesquilinear pairing $`(u, v) \mapsto \sum_k u(k) \operatorname{star}(v(k))` and each row pairs with
itself to $`c`. This file records the entrywise form of this condition and its first consequences.

## Main results

* {forward}`Matrix.sum_mul_star_eq_of_mul_conjTranspose_eq_smul_one`: the $`(m, l)` entry of
  $`S S^{H} = c \cdot 1`,
  $`\sum_k S(m, k) \operatorname{star}(S(l, k)) = \begin{cases} c & m = l \\ 0 & m \ne l \end{cases}`.
* {forward}`Matrix.dotProduct_self_star_eq_of_mul_conjTranspose_eq_smul_one`: every row pairs with
  itself to $`c`.
* {forward}`Matrix.sum_star_mul_eq_of_conjTranspose_mul_eq_smul_one`: the $`(i, j)` entry of
  $`S^{H} S = c \cdot 1`,
  $`\sum_k \operatorname{star}(S(k, i)) S(k, j) = \begin{cases} c & i = j \\ 0 & i \ne j \end{cases}`.
* {forward}`Matrix.conjTranspose_mul_eq_smul_one_of_mul_conjTranspose_eq_smul_one`: over a
  commutative semiring, for a unit $`c`, row orthogonality of a square matrix implies column
  orthogonality.
* {forward}`Matrix.ofReal_sum_norm_sq_eq_of_mul_conjTranspose_eq_smul_one`: over $`\mathbb{R}` or
  $`\mathbb{C}`, every row has squared Euclidean length $`c`.
* {forward}`Matrix.norm_apply_le_sqrt_of_mul_conjTranspose_eq_smul_one`: over $`\mathbb{R}` or
  $`\mathbb{C}`, every entry has norm at most the Euclidean length of any fixed row.
-/

public section

namespace Matrix

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι α} {c : α}

section Semiring

variable [NonAssocSemiring α] [Star α]

/-- Row orthogonality: the $`(m, l)` entry of {lean}`S * Sᴴ = c • 1`. -/
theorem sum_mul_star_eq_of_mul_conjTranspose_eq_smul_one (hS : S * Sᴴ = c • 1) (m l : ι) :
    ∑ k, S m k * star (S l k) = if m = l then c else 0 := by
  have h : (S * Sᴴ) m l = (c • (1 : Matrix ι ι α)) m l := by rw [hS]
  rw [Matrix.mul_apply] at h
  simpa only [conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero] using h

/-- If {lean}`S * Sᴴ = c • 1`, every row {lean}`S o` pairs with itself to {lean}`c`. -/
theorem dotProduct_self_star_eq_of_mul_conjTranspose_eq_smul_one (hS : S * Sᴴ = c • 1) (o : ι) :
    S o ⬝ᵥ star (S o) = c := by
  simpa [dotProduct] using sum_mul_star_eq_of_mul_conjTranspose_eq_smul_one hS o o

/-- Column orthogonality: the $`(i, j)` entry of {lean}`Sᴴ * S = c • 1`. -/
theorem sum_star_mul_eq_of_conjTranspose_mul_eq_smul_one (hS : Sᴴ * S = c • 1) (i j : ι) :
    ∑ k, star (S k i) * S k j = if i = j then c else 0 := by
  have h : (Sᴴ * S) i j = (c • (1 : Matrix ι ι α)) i j := by rw [hS]
  rw [Matrix.mul_apply] at h
  simpa only [conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero] using h

end Semiring

/-- Over a commutative semiring, if the square matrix {lean}`S` satisfies {lean}`S * Sᴴ = c • 1` for
a unit {lean}`c`, then also {lean}`Sᴴ * S = c • 1`: row orthogonality implies column orthogonality.
-/
theorem conjTranspose_mul_eq_smul_one_of_mul_conjTranspose_eq_smul_one [CommSemiring α] [Star α]
    (hS : S * Sᴴ = c • 1) (hc : IsUnit c) : Sᴴ * S = c • 1 := by
  obtain ⟨u, rfl⟩ := hc
  have h : S * ((↑u⁻¹ : α) • Sᴴ) = 1 := by
    rw [mul_smul_comm, hS, smul_smul, Units.inv_mul, one_smul]
  rw [mul_eq_one_comm, smul_mul_assoc] at h
  rw [← h, smul_smul, Units.mul_inv, one_smul]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {S : Matrix ι ι 𝕜} {c : 𝕜}

/-- If {lean}`S * Sᴴ = c • 1` over $`\mathbb{R}` or $`\mathbb{C}`, every row {lean}`S m` has squared
length {lean}`c = ∑ k, ‖S m k‖ ^ 2`. -/
theorem ofReal_sum_norm_sq_eq_of_mul_conjTranspose_eq_smul_one (hS : S * Sᴴ = c • 1) (m : ι) :
    ((∑ k, ‖S m k‖ ^ 2 : ℝ) : 𝕜) = c := by
  simpa [RCLike.star_def, RCLike.mul_conj] using
    sum_mul_star_eq_of_mul_conjTranspose_eq_smul_one hS m m

/-- If {lean}`S * Sᴴ = c • 1` over $`\mathbb{R}` or $`\mathbb{C}`, every entry of {lean}`S` has norm
at most the Euclidean length {lean}`√(∑ l, ‖S o l‖ ^ 2)` of any fixed row {lean}`S o`. -/
theorem norm_apply_le_sqrt_of_mul_conjTranspose_eq_smul_one (hS : S * Sᴴ = c • 1) (o m n : ι) :
    ‖S m n‖ ≤ √(∑ l, ‖S o l‖ ^ 2) := by
  have hrow : ∑ k, ‖S m k‖ ^ 2 = ∑ l, ‖S o l‖ ^ 2 :=
    RCLike.ofReal_injective (K := 𝕜) ((ofReal_sum_norm_sq_eq_of_mul_conjTranspose_eq_smul_one hS
      m).trans (ofReal_sum_norm_sq_eq_of_mul_conjTranspose_eq_smul_one hS o).symm)
  refine Real.le_sqrt_of_sq_le ?_
  rw [← hrow]
  exact Finset.single_le_sum (f := fun k => ‖S m k‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ n)

end RCLike

end Matrix
