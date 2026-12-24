/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Variational
import TauCeti.Combinatorics.WeightedGraph.SpectralGap
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplacian eigenmaps of a weighted graph

Let $`W` be a symmetric weight matrix, for instance a weighted graph, with positive degrees $`d_i`,
Laplacian $`L = D - W` and normalized Laplacian $`\mathcal{L} = D^{-1/2} L D^{-1/2}`. A Laplacian
eigenmap in dimension $`k` places the vertex $`i` at the point $`(Y_0 i, \ldots, Y_{k-1} i)` of
$`\mathbb{R}^k`, for a family $`Y_0, \ldots, Y_{k-1}` of functions on the vertices that is
orthonormal for the degree-weighted inner product $`\sum_i d_i u_i v_i` and minimizes the energy
$`\sum_a Y_a^\top L Y_a = \frac{1}{2} \sum_a \sum_i \sum_j W_{ij} (Y_a(i) - Y_a(j))^2`, so that
heavily weighted edges join nearby points.

The substitution $`Y = D^{-1/2} u` turns the degree-weighted orthonormality of $`Y` into the
orthonormality of $`u` and the energy into $`\sum_a u_a^\top \mathcal{L} u_a`. By Ky Fan's minimum
principle ({name}`Matrix.IsHermitian.isLeast_sum_re_star_dotProduct_mulVec`), the least energy is
the sum of the $`k` smallest eigenvalues of $`\mathcal{L}`, attained by $`Y_a = D^{-1/2} u_a` for
orthonormal eigenvectors $`u_a` of $`\mathcal{L}` for these eigenvalues. For a weighted graph, whose
weights are nonnegative, $`\sqrt{d}` is an eigenvector of $`\mathcal{L}` for its smallest eigenvalue
$`0`, so one of the coordinates of an optimal eigenmap can be taken constant.

## Main results

* {forward}`TauCeti.WeightedGraph.isLeast_laplacianEigenmap`: the least energy of a
  degree-orthonormal family of $`k \le \operatorname{card} V` functions is the sum of the $`k`
  smallest eigenvalues of $`\mathcal{L}`.
* {forward}`TauCeti.WeightedGraph.dotProduct_laplacian_mulVec_inv_sqrt_mul_eq`: for an eigenvector
  $`u` of $`\mathcal{L}` with eigenvalue $`\mu`, the function $`D^{-1/2} u` has energy
  $`\mu (u \cdot u)`, which is $`\mu` for a unit eigenvector.

The substitution $`u = D^{1/2} Y` carries the degree-weighted inner product to the dot product
({name}`TauCeti.WeightedGraph.sqrt_mul_dotProduct_sqrt_mul`).

## References

* M. Belkin and P. Niyogi, *Laplacian eigenmaps for dimensionality reduction and data
  representation*, Neural Computation *15* (2003), 1373–1396.
* J. Wang, _Geometric Structure of High-Dimensional Data and Dimensionality Reduction_,
  Springer, 2012, Chapter 12, p. 235.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}

/-- *Laplacian eigenmaps.* For a symmetric weight matrix with positive degrees and
$`k \le \operatorname{card} V`, the least value of the energy $`\sum_a Y_a^\top L Y_a` over families
$`Y_0, \ldots, Y_{k-1}` of functions on the vertices that are orthonormal for the degree-weighted
inner product $`\sum_i d_i u_i v_i` is the sum $`\lambda_{n-1} + \cdots + \lambda_{n-k}` of the
{lean}`k` smallest eigenvalues of the normalized Laplacian. -/
theorem isLeast_laplacianEigenmap (hW : W.IsSymm) (hdeg : ∀ i, 0 < degree W i)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    IsLeast {t | ∃ Y : Fin k → V → ℝ,
        (∀ a b, ∑ i, degree W i * Y a i * Y b i = if a = b then 1 else 0) ∧
        t = ∑ a, Y a ⬝ᵥ (laplacian W *ᵥ Y a)}
      (∑ j : Fin k, (isHermitian_normalizedLaplacian hW).eigenvalues₀
        (Fin.rev (Fin.castLE hk j))) := by
  convert (isHermitian_normalizedLaplacian hW).isLeast_sum_re_star_dotProduct_mulVec hk using 1
  -- The substitution `u = D^{1/2} Y` is a bijection, with inverse `Y = D^{-1/2} u`.
  have hd (i : V) : 0 ≤ degree W i := (hdeg i).le
  ext t
  simp only [Set.mem_ofPred_eq, star_trivial, RCLike.re_to_real]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨fun a i ↦ √(degree W i) * Y a i, fun a b ↦ ?_, ?_⟩
    · rw [sqrt_mul_dotProduct_sqrt_mul hd]
      exact hY a b
    · simp only [dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun a i ↦ (√(degree W i))⁻¹ * u a i, fun a b ↦ ?_, ?_⟩
    · rw [← sqrt_mul_dotProduct_sqrt_mul hd]
      simpa only [mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg _)).ne'] using hu a b
    · simp only [← dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg,
        mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg _)).ne']

/-- *The energy of an eigenvector coordinate.* With positive degrees, if {lean}`u` is an eigenvector
of the normalized Laplacian with eigenvalue {lean}`μ`, then $`Y = D^{-1/2} u` has energy
$`Y^T L Y = \mu (u \cdot u)`, which is {lean}`μ` for a unit eigenvector. Since $`D^{1/2} Y = u`,
{name}`sqrt_mul_dotProduct_sqrt_mul` turns orthonormality of eigenvectors $`u_0, \ldots, u_{k-1}`
into degree-weighted orthonormality of the $`Y_a`; for eigenvectors of the $`k` smallest eigenvalues
the family $`(Y_a)` therefore attains the least energy of {name}`isLeast_laplacianEigenmap`. -/
theorem dotProduct_laplacian_mulVec_inv_sqrt_mul_eq (hdeg : ∀ i, 0 < degree W i)
    {u : V → ℝ} {μ : ℝ} (hμ : normalizedLaplacian W *ᵥ u = μ • u) :
    (fun i ↦ (√(degree W i))⁻¹ * u i) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ (√(degree W i))⁻¹ * u i) = μ * (u ⬝ᵥ u) := by
  rw [← dotProduct_normalizedLaplacian_mulVec_sqrt_mul hdeg]
  simp only [mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg _)).ne']
  rw [hμ, dotProduct_smul, smul_eq_mul]

end TauCeti.WeightedGraph
