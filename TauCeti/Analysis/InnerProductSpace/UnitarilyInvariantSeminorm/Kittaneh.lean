/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Lp.Matrix
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.HermitianPart
import TauCeti.LinearAlgebra.Charpoly.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Kittaneh's lemma

Let $`N` be a unitarily invariant seminorm on the endomorphisms of a finite-dimensional inner
product space $`E` over $`\mathbb{k} = \mathbb{R}, \mathbb{C}`. If $`AB` is self-adjoint, then
$`N(AB) \le N(\operatorname{Re}(BA))`, where $`\operatorname{Re} T = 2^{-1} \cdot (T + T^\dagger)`
is the Hermitian part
({forward}`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_map_two_inv_smul_add_adjoint`); the same
holds for square matrices acting on Euclidean space, with
$`\operatorname{Re}(BA) = 2^{-1} \cdot (B \cdot A + (B \cdot A)^{\mathsf{H}})`
({forward}`TauCeti.UnitarilyInvariantSeminorm.mat_mul_le_re`).

The comparison goes through the eigenvalues. If the eigenvalues $`\mu` of a self-adjoint $`P` lie in
the convex hull of the rearrangements of the eigenvalues $`\lambda` of a self-adjoint $`H`, say
$`\mu = \sum_k w_k (\lambda \circ \tau_k)`, then $`P = \sum_k w_k U_k H U_k^{-1}`, where the unitary
$`U_k` maps the eigenvector of $`H` for $`\lambda(\tau_k(j))` to the eigenvector of $`P` for
$`\mu j`; hence $`N P \le N H`
({name}`TauCeti.UnitarilyInvariantSeminorm.map_le_of_eigenvalues_mem_convexHull`). For Kittaneh's
lemma take $`P = AB`: its eigenvalues are real and are the characteristic roots of $`BA`, and Ky
Fan's majorization of real parts places them in the convex hull of the rearrangements of the
eigenvalues of $`\operatorname{Re}(B(A))`.

## Main results

* {forward}`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_map_two_inv_smul_add_adjoint`:
  *Kittaneh's lemma* for operators.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.mat_mul_le_re`: *Kittaneh's lemma* for matrices.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997),
  Proposition IX.1.2 (p. 254).
* X. Zhan, _Matrix Inequalities_, Lecture Notes in Mathematics 1790, Springer (2002),
  Lemma 4.21 (p. 72).
* F. Kittaneh, _A note on the arithmetic-geometric mean inequality for matrices_, Linear
  Algebra Appl. *171* (1992), 1–8.
-/

public section

open Matrix Module Polynomial

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- *Kittaneh's lemma.* If $`AB` is self-adjoint, then $`N(AB) \le N(\operatorname{Re}(BA))` for
every unitarily invariant seminorm {lean}`N`, where
$`\operatorname{Re} T = 2^{-1} \cdot (T + T^\dagger)` is the Hermitian part. -/
theorem map_comp_le_map_two_inv_smul_add_adjoint (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {A B : E →ₗ[𝕜] E} (h : (A ∘ₗ B).IsSymmetric) :
    N (A ∘ₗ B) ≤ N ((2⁻¹ : 𝕜) • (B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A))) := by
  set H := (2⁻¹ : 𝕜) • (B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A))
  have hHT : (2 : 𝕜) • H = B ∘ₗ A + LinearMap.adjoint (B ∘ₗ A) := by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have := FiniteDimensional.completeSpace 𝕜 E
  have hH : H.IsSymmetric := by
    simpa [H, ← LinearMap.adjoint_toContinuousLinearMap] using
      (B ∘ₗ A).toContinuousLinearMap.isSymmetric_two_inv_smul_add_adjoint
  -- The characteristic roots of `B A` are those of `A B`, which are its real eigenvalues.
  have hα : (B ∘ₗ A).charpoly = ∏ j, (X - C ((h.eigenvalues rfl j : ℝ) : 𝕜)) := by
    rw [LinearMap.charpoly_comp_comm A B rfl, h.charpoly_eq rfl]
  refine N.map_le_of_eigenvalues_mem_convexHull h hH rfl ?_
  simpa using hH.re_eigenvalues_mem_convexHull_of_charpoly_eq_prod hHT rfl hα

/-- *Kittaneh's lemma for matrices.* If $`A \cdot B` is Hermitian, then
$`N(A \cdot B) \le N(2^{-1} \cdot (B \cdot A + (B \cdot A)^{\mathsf{H}}))` for every unitarily
invariant seminorm {lean}`N`, the matrices acting on Euclidean space. -/
theorem mat_mul_le_re {n : Type*} [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {A B : Matrix n n 𝕜} (h : (A * B).IsHermitian) :
    N (A * B).toEuclideanLin ≤ N ((2⁻¹ : 𝕜) • (B * A + (B * A)ᴴ)).toEuclideanLin := by
  have hmul (X Y : Matrix n n 𝕜) :
      (X * Y).toEuclideanLin = X.toEuclideanLin ∘ₗ Y.toEuclideanLin :=
    Matrix.toLpLin_mul_same 2 X Y
  rw [map_smul, map_add, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul, hmul]
  rw [← isSymmetric_toEuclideanLin_iff, hmul] at h
  exact N.map_comp_le_map_two_inv_smul_add_adjoint h

end TauCeti.UnitarilyInvariantSeminorm
