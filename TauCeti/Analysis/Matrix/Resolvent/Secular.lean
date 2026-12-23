/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Ring.Finset
public import TauCeti.Analysis.Matrix.DotProduct
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.LinearAlgebra.Matrix.SecularEquation
import scripts.DocRoles

set_option doc.verso true

/-!
# Outliers of rank-one perturbations of Hermitian matrices

Let $`A` be a Hermitian matrix with eigenvalues $`\lambda(j)` and eigenvector unitary $`U`, let $`c`
be real and $`u` a vector, and write $`b = U^{\mathsf{H}} u` for the coordinates of $`u` in the
eigenbasis of $`A`. This file puts the secular equation of
{name}`Matrix.mem_spectrum_add_vecMulVec_iff` for the Hermitian rank-one perturbation
$`A + c \cdot u u^{\mathsf{H}}` into its classical spectral form: a real $`\mu` that is not an
eigenvalue of $`A` is an eigenvalue of $`A + c \cdot u u^{\mathsf{H}}` exactly when

$`1 + c \sum_j \frac{\|b(j)\|^2}{\lambda(j) - \mu} = 0`.

For a unit eigenvector $`x` of $`A + c \cdot u u^{\mathsf{H}}` at such a $`\mu`, the squared overlap
with $`u` is

$`\|u^{\mathsf{H}} x\|^2 = \left(c^2 \sum_j \frac{\|b(j)\|^2}{(\lambda(j) - \mu)^2}\right)^{-1}`.

Above the spectrum of $`A` the secular sum is strictly increasing
({name}`Finset.sum_div_sub_lt_sum_div_sub`), so $`A + c \cdot u u^{\mathsf{H}}` has at most one
eigenvalue exceeding every eigenvalue of $`A`, and none when $`c \le 0`.

These are the finite-dimensional identities behind the location of the outlier eigenvalues of
spiked random matrices and the limit of the overlap of their eigenvectors with the spike: the
sums are the Stieltjes transform of the spectral measure of $`A` in the state $`u` and the
derivative of that transform.

## Main results

* {forward}`Matrix.IsHermitian.star_dotProduct_inv_sub_smul_one_mulVec` — the spectral expansion
  $`u^{\mathsf{H}} (A - z \cdot 1)^{-1} u = \sum_j \frac{\|b(j)\|^2}{\lambda(j) - z}`;
* {forward}`Matrix.IsHermitian.star_inv_sub_smul_one_mulVec_dotProduct` — the spectral expansion
  $`\|(A - z \cdot 1)^{-1} u\|^2 = \sum_j \frac{\|b(j)\|^2}{\|\lambda(j) - z\|^2}`;
* {forward}`Matrix.IsHermitian.mem_spectrum_add_smul_vecMulVec_iff` — the secular equation in
  spectral form;
* {forward}`Matrix.IsHermitian.norm_star_dotProduct_sq_eq_inv` — the squared overlap of a unit
  eigenvector with the perturbation direction;
* {forward}`Matrix.IsHermitian.notMem_spectrum_add_smul_vecMulVec_of_nonpos` — for $`c \le 0` no
  eigenvalue of $`A + c \cdot u u^{\mathsf{H}}` lies above the spectrum of $`A`;
* {forward}`Matrix.IsHermitian.eq_of_mem_spectrum_add_smul_vecMulVec` — at most one eigenvalue of
  $`A + c \cdot u u^{\mathsf{H}}` lies above the spectrum of $`A`.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Lemmas 4.1 and 5.1.
* G. H. Golub, _Some modified matrix eigenvalue problems_, SIAM Review 15 (1973), 318–334, §5.
-/

public section

noncomputable section

open Unitary

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
  (hA : A.IsHermitian)

include hA

/-- The quadratic form of the resolvent of a Hermitian matrix, expanded over the eigenbasis:
$`u^{\mathsf{H}} (A - z \cdot 1)^{-1} u = \sum_j \frac{\|(U^{\mathsf{H}} u)(j)\|^2}{\lambda(j) - z}`.
-/
theorem star_dotProduct_inv_sub_smul_one_mulVec {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) (u : n → 𝕜) :
    star u ⬝ᵥ (A - z • 1)⁻¹ *ᵥ u =
      ∑ j, ((‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 : ℝ) : 𝕜) /
        ((hA.eigenvalues j : 𝕜) - z) := by
  rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, conjStarAlgAut_apply,
    star_eq_conjTranspose, star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec]
  simp_rw [inv_mul_eq_div]

/-- The squared norm of the resolvent of a Hermitian matrix applied to {lean}`u`, expanded over the
eigenbasis:
$`\|(A - z \cdot 1)^{-1} u\|^2 = \sum_j \frac{\|(U^{\mathsf{H}} u)(j)\|^2}{\|\lambda(j) - z\|^2}`.
-/
theorem star_inv_sub_smul_one_mulVec_dotProduct {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) (u : n → 𝕜) :
    star ((A - z • 1)⁻¹ *ᵥ u) ⬝ᵥ (A - z • 1)⁻¹ *ᵥ u =
      ∑ j, ((‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        ‖(hA.eigenvalues j : 𝕜) - z‖ ^ 2 : ℝ) : 𝕜) := by
  -- `Rᴴ R = U diag(‖λ j - z‖⁻²) Uᴴ` for the resolvent `R = (A - z • 1)⁻¹`.
  have hRR : (A - z • 1)⁻¹ᴴ * (A - z • 1)⁻¹ = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal fun j ↦ (((‖(hA.eigenvalues j : 𝕜) - z‖ ^ 2)⁻¹ : ℝ) : 𝕜)) := by
    rw [← star_eq_conjTranspose, hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, ← map_star,
      ← map_mul, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 2
    ext j
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, norm_inv, RCLike.ofReal_inv,
      RCLike.ofReal_pow, inv_pow]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hRR, conjStarAlgAut_apply,
    star_eq_conjTranspose, star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec]
  push_cast
  simp_rw [inv_mul_eq_div]

/-- *The secular equation in spectral form.* For a Hermitian {lean}`A`, real {lean}`c`, and a real
{lean}`μ` that is not an eigenvalue of {lean}`A`, {lean}`μ` is an eigenvalue of
$`A + c \cdot u u^{\mathsf{H}}` exactly when
$`1 + c \sum_j \frac{\|(U^{\mathsf{H}} u)(j)\|^2}{\lambda(j) - \mu} = 0`. -/
theorem mem_spectrum_add_smul_vecMulVec_iff (c : ℝ) (u : n → 𝕜) {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) :
    μ ∈ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)) ↔
      1 + c * ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        (hA.eigenvalues j - μ) = 0 := by
  rw [← spectrum.algebraMap_mem_iff 𝕜] at hμ ⊢
  rw [← vecMulVec_smul, mem_spectrum_add_vecMulVec_iff hμ, smul_dotProduct,
    hA.star_dotProduct_inv_sub_smul_one_mulVec hμ, ← RCLike.ofReal_eq_zero (K := 𝕜)]
  simp [RCLike.algebraMap_eq_ofReal]

/-- *Overlap of an outlier eigenvector.* Let {lean}`A` be Hermitian, {lean}`c` real, and {lean}`μ` a
real number that is not an eigenvalue of {lean}`A`. A unit eigenvector {lean}`x` of
$`A + c \cdot u u^{\mathsf{H}}` for {lean}`μ` has squared overlap
$`\|u^{\mathsf{H}} x\|^2 = \left(c^2 \sum_j \frac{\|(U^{\mathsf{H}} u)(j)\|^2}{(\lambda(j) - \mu)^2}\right)^{-1}`
with {lean}`u`. -/
theorem norm_star_dotProduct_sq_eq_inv (c : ℝ) {u x : n → 𝕜} {μ : ℝ} (hμ : μ ∉ spectrum ℝ A)
    (hx : (A + (c : 𝕜) • vecMulVec u (star u)) *ᵥ x = (μ : 𝕜) • x) (hx₁ : star x ⬝ᵥ x = 1) :
    ‖star u ⬝ᵥ x‖ ^ 2 =
      (c ^ 2 * ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        (hA.eigenvalues j - μ) ^ 2)⁻¹ := by
  rw [← spectrum.algebraMap_mem_iff 𝕜, RCLike.algebraMap_eq_ofReal] at hμ
  rw [← vecMulVec_smul] at hx
  have hxw := eq_neg_dotProduct_smul_inv_sub_smul_one_mulVec hμ hx
  rw [smul_dotProduct, smul_eq_mul] at hxw
  have hnorm : star x ⬝ᵥ x = ((‖star u ⬝ᵥ x‖ ^ 2 * (c ^ 2 *
      ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        (hA.eigenvalues j - μ) ^ 2) : ℝ) : 𝕜) := by
    conv_lhs => rw [hxw]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      RCLike.star_def, RCLike.mul_conj]
    rw [hA.star_inv_sub_smul_one_mulVec_dotProduct hμ]
    have hsub (j : n) : ‖(hA.eigenvalues j : 𝕜) - μ‖ ^ 2 = (hA.eigenvalues j - μ) ^ 2 := by
      rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs]
    simp only [hsub, norm_neg, norm_mul, RCLike.norm_ofReal, ← RCLike.ofReal_pow, mul_pow, sq_abs]
    push_cast
    ring
  rw [hx₁, eq_comm, ← RCLike.ofReal_one, RCLike.ofReal_inj] at hnorm
  exact eq_inv_of_mul_eq_one_left hnorm

/-- *No outlier above the spectrum for a nonpositive perturbation.* For $`c \le 0`, no eigenvalue
of $`A + c \cdot u u^{\mathsf{H}}` exceeds every eigenvalue of the Hermitian matrix {lean}`A`. -/
theorem notMem_spectrum_add_smul_vecMulVec_of_nonpos {c : ℝ} (hc : c ≤ 0) (u : n → 𝕜) {μ : ℝ}
    (hμA : ∀ j, hA.eigenvalues j < μ) :
    μ ∉ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)) := by
  rw [hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hμA)]
  -- Above the spectrum every term of the secular sum is nonpositive.
  have hsum : ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
      (hA.eigenvalues j - μ) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ div_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.2 (hμA j).le)
  intro h
  nlinarith

/-- *At most one outlier above the spectrum.* A real rank-one perturbation
$`A + c \cdot u u^{\mathsf{H}}` of a Hermitian matrix {lean}`A` has at most one eigenvalue that
exceeds every eigenvalue of {lean}`A`; for $`c \le 0` it has none, by
{name}`Matrix.IsHermitian.notMem_spectrum_add_smul_vecMulVec_of_nonpos`. -/
theorem eq_of_mem_spectrum_add_smul_vecMulVec (c : ℝ) (u : n → 𝕜) {μ ν : ℝ}
    (hμ : μ ∈ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)))
    (hν : ν ∈ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)))
    (hμA : ∀ j, hA.eigenvalues j < μ) (hνA : ∀ j, hA.eigenvalues j < ν) : μ = ν := by
  rcases le_or_gt c 0 with hc | hc
  · exact absurd hμ (hA.notMem_spectrum_add_smul_vecMulVec_of_nonpos hc u hμA)
  rw [hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hμA)] at hμ
  rw [hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hνA)] at hν
  have hw (j : n) : 0 ≤ ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 := by positivity
  -- Some weight is positive, since otherwise the secular equation reads `1 = 0`.
  have hw₀ : ∃ j ∈ Finset.univ, 0 < ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 := by
    by_contra! h
    have h0 (j : n) : ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 = 0 :=
      le_antisymm (h j (Finset.mem_univ j)) (hw j)
    simp [h0] at hμ
  rcases lt_trichotomy μ ν with h | h | h
  · have := Finset.sum_div_sub_lt_sum_div_sub (fun j _ ↦ hw j) hw₀ (fun j _ ↦ hμA j) h
    nlinarith
  · exact h
  · have := Finset.sum_div_sub_lt_sum_div_sub (fun j _ ↦ hw j) hw₀ (fun j _ ↦ hνA j) h
    nlinarith

end Matrix.IsHermitian
