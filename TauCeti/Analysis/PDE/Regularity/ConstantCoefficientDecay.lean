/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.PDE.Ellipticity.ConstantCoefficient
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import scripts.DocRoles

set_option doc.verso true

/-!
# Decay estimates for elliptic equations with constant coefficients

Let $`A` be a constant $`n \times n` coefficient matrix whose quadratic form satisfies
$`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` with $`0 < \lambda`, and let $`u` be a
$`C^2` solution of

$`\sum_{i,j} A_{ij} \partial_i \partial_j u = 0`

on a ball $`B_R = \operatorname{ball}(x_0, R) \subseteq \mathbb{R}^n`, with values in a Banach
space. This file proves the two decay estimates on concentric balls $`B_{\rho} \subseteq B_R` that
harmonic functions satisfy ({name}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sq_le` and
{name}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_sq_le`), now with
constants depending only on $`n` and the ellipticity ratio $`\Lambda / \lambda`:

$`\int_{B_{\rho}} \|u\|^2 \le C (\rho / R)^n \int_{B_R} \|u\|^2`,

$`\int_{B_{\rho}} \|u - u_{\rho}\|^2 \le C (\rho / R)^{n + 2} \int_{B_R} \|u - c\|^2`

for every constant $`c`, where $`u_{\rho}` is the average of $`u` over $`B_{\rho}`. For a scalar
solution the gradient $`\nabla u` satisfies the same two estimates, and so does the weak gradient of
a weak solution $`u \in H^1(\Omega)` of $`-\operatorname{div}(A \nabla u) = 0` on every ball
$`B_R \subseteq \Omega`.

These are the decay estimates of the frozen problem in the Campanato approach to Schauder
estimates for equations with variable coefficients: on each ball the coefficients are frozen at
the centre, and the solution is compared with a solution of the resulting constant-coefficient
equation. The Laplacian, the case $`A = 1`, is not enough there, since the frozen coefficient
matrix is an arbitrary elliptic matrix.

The comparison itself is carried out here for a weak solution in $`H^1(\Omega)` of
$`-\operatorname{div}(A \nabla u) = -\operatorname{div}(G)` with $`G` merely square integrable: the
$`A`-harmonic replacement $`w` of $`u` on $`B_r` has the decay above, and the energy estimate
$`\lambda \|\nabla(u - w)\|_{L^2(B_r)} \le \|G - c\|_{L^2(B_r)}` measures the distance between them.
For $`0 < \rho \le r` this gives

$`\psi(\rho) \le 4 D (\rho / r)^{n + 2} \psi(r) + ((4 D + 2) / \lambda^2) \int_{B_r} \|G - c\|^2`

in dimension $`n`, where $`\psi(t) = \int_{B_t} \|\nabla u - (\nabla u)_t\|^2` and $`D` is the
constant of the decay estimate for the gradient.

## The argument

Only the symmetric part $`S` of $`A` enters the operator, because the second derivative of $`u` is
symmetric. Let $`T = \sqrt{S}`, the positive square root of the positive definite matrix $`S`. By
the chain rule
$`\Delta (u \circ T) = \left(\sum_{i,j} (T T^T)_{ij} \partial_i \partial_j u\right) \circ T`
({name}`TauCeti.laplacian_comp_toEuclideanCLE_apply`), and $`T T^T = S`, so $`u` solves the equation
exactly when $`u \circ T` is harmonic
({name}`TauCeti.PDE.exists_continuousLinearEquiv_laplacian_comp_eq` and
{name}`TauCeti.PDE.harmonicOnNhd_comp_of_sum_smul_fderiv_fderiv_eq_zero`, in
{module}`TauCeti.Analysis.PDE.Ellipticity.ConstantCoefficient`). Since $`\|T y\|^2 = y^T A y`, the
map $`T` stretches lengths by at most $`\sqrt{\Lambda}` and its inverse by at most
$`1 / \sqrt{\lambda}`, and the decay estimates for harmonic functions after a linear change of
variables ({name}`TauCeti.setIntegral_ball_norm_sq_le_of_harmonicOnNhd_comp`) give the result with
the bound $`\sqrt{\Lambda / \lambda}` on the condition number of $`T` in the constant. The
coordinates of $`\nabla u \circ T` are directional derivatives of the harmonic $`u \circ T`, so
$`\nabla u \circ T` is harmonic too
({name}`TauCeti.PDE.harmonicOnNhd_gradient_comp_of_sum_smul_fderiv_fderiv_eq_zero`), and the same
estimates apply to $`\nabla u`. A weak solution has a smooth representative solving the equation
classically, whose gradient is the weak gradient almost everywhere
({name}`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero`).

## Main declarations

* {forward}`TauCeti.PDE.setIntegral_ball_norm_sq_le_of_sum_smul_fderiv_fderiv_eq_zero`: decay of the
  $`L^2` mass with exponent $`n`.
* {forward}`TauCeti.PDE.setIntegral_ball_norm_sub_setAverage_sq_le_of_sum_smul_fderiv_fderiv_eq_zero`:
  decay of the $`L^2` mean oscillation with exponent $`n + 2`.
* {forward}`TauCeti.PDE.setIntegral_ball_norm_gradient_sq_le_of_sum_smul_fderiv_fderiv_eq_zero`:
  decay of the $`L^2` mass of the gradient of a scalar classical solution, with exponent $`n`.
* {forward (full := TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_sum_smul_fderiv_fderiv_eq_zero)}`PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_sum_smul_fderiv_fderiv_eq_zero`:
  decay of the $`L^2` mean oscillation of the gradient of a scalar classical solution, with exponent
  $`n + 2`.
* {forward}`TauCeti.PDE.setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero`: decay
  of the $`L^2` mass of the weak gradient of a weak solution in $`H^1(\Omega)`, with exponent $`n`.
* {forward}`TauCeti.PDE.setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero`: the
  same decay of the $`L^2` mass in averaged form,
  $`\frac{1}{|B_{\rho}|} \int_{B_{\rho}} \|\nabla u\|^2 \le C \frac{1}{|B_R|} \int_{B_R} \|\nabla u\|^2`
  for $`\rho \le R`.
* {forward}`TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_forall_energyFormH1_eq_zero`:
  decay of the $`L^2` mean oscillation of the weak gradient of a weak solution in $`H^1(\Omega)`,
  with exponent $`n + 2`.
* {forward}`TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq`
  and {forward}`TauCeti.PDE.setIntegral_ball_norm_gradient_sq_le_add_of_forall_energyFormH1_eq`: the
  comparison with the frozen problem for $`-\operatorname{div}(A \nabla u) = -\operatorname{div}(G)`
  with $`G \in L^2`, for the mean oscillation and for the $`L^2` mass of the gradient.
* {forward}`TauCeti.PDE.setIntegral_norm_gradient_sq_le_add_of_frozen` and
  {forward}`TauCeti.PDE.setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen`: decay of the
  $`L^2` mass and of the $`L^2` mean oscillation of the weak gradient of any $`u \in H^1(\Omega)`,
  up to its energy distance from a weak solution $`w` of the constant-coefficient problem on $`B_r`.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Chapter 5 (decay estimates for constant coefficients and
  Schauder estimates by Campanato's method).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.1 (reduction of a constant-coefficient operator to the Laplacian by a linear change
  of variables).
-/

public section

open InnerProductSpace MeasureTheory Metric TopologicalSpace
open scoped Gradient Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Matrix ι ι ℝ}

variable [CompleteSpace F] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {lam Lam : ℝ}
  {u : EuclideanSpace ℝ ι → F} {x₀ : EuclideanSpace ℝ ι} {ρ R : ℝ}

omit [CompleteSpace F] in
/-- *Decay of the $`L^2` mass for constant coefficients.* Let {lean}`A` be a square matrix with
$`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`0 < \lambda`, and let {lean}`u` be
a $`C^2` solution of $`\sum_{i,j} A_{ij} \partial_i \partial_j u = 0` on the ball
$`\operatorname{ball}(x_0, R) \subseteq \mathbb{R}^n`, with $`\|u\|^2` integrable there. Then for
every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u\|^2 \le 2^n (\Lambda / \lambda)^{n / 2} (\rho / R)^n \int_{\operatorname{ball}(x_0, R)} \|u\|^2`.

The constant depends only on $`n` and the ellipticity ratio $`\Lambda / \lambda`. -/
theorem setIntegral_ball_norm_sq_le_of_sum_smul_fderiv_fderiv_eq_zero (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (hLu : ∀ x ∈ ball x₀ R, ∑ i, ∑ j, A i j •
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0)
    (hint : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (ball x₀ R) μ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x‖ ^ 2 ∂μ ≤
      2 ^ Fintype.card ι * √(Lam / lam) ^ Fintype.card ι * (ρ / R) ^ Fintype.card ι *
        ∫ x in ball x₀ R, ‖u x‖ ^ 2 ∂μ := by
  -- `u ∘ e` is harmonic for a linear change of variables `e`, and so is its image `L ∘ u ∘ e` in
  -- the completion `F̂`, where the mean-value property is available; `L` preserves norms.
  set L : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hL (y : F) : ‖L y‖ = ‖y‖ := UniformSpace.Completion.norm_coe y
  obtain ⟨e, -, hae, hbe, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := F) hlam hA hA'
  have h := setIntegral_ball_norm_sq_le_of_harmonicOnNhd_comp (u := L ∘ u) e hae hbe
    ((harmonicOnNhd_comp_of_sum_smul_fderiv_fderiv_eq_zero he isOpen_ball hu hLu).comp_CLM L)
    (by simpa only [Function.comp_apply, hL] using hint) hρ hρR
  simp only [Function.comp_apply, hL] at h
  rwa [finrank_euclideanSpace, inv_mul_eq_div, ← Real.sqrt_div' _ hlam.le] at h

/-- *Decay of the $`L^2` mean oscillation for constant coefficients.* Let {lean}`A` be a square
matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`0 < \lambda`, and let
{lean}`u` be a $`C^2` solution of $`\sum_{i,j} A_{ij} \partial_i \partial_j u = 0` on the ball
$`\operatorname{ball}(x_0, R) \subseteq \mathbb{R}^n`, with $`\|u - c\|^2` integrable there for some
constant {lean}`c`. Then for every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u - u_{\rho}\|^2 \le C (\Lambda / \lambda)^{(n + 2) / 2} (\rho / R)^{n + 2} \int_{\operatorname{ball}(x_0, R)} \|u - c\|^2`
with $`C = 2^{3n + 10} (n + 1)^2`,

where $`u_{\rho}` is the average of {lean}`u` over {lean}`ball x₀ ρ`. The constant depends only on
$`n` and the ellipticity ratio $`\Lambda / \lambda`. This is the decay estimate of the frozen
problem in the Campanato approach to Schauder estimates for equations with variable coefficients. -/
theorem setIntegral_ball_norm_sub_setAverage_sq_le_of_sum_smul_fderiv_fderiv_eq_zero
    (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (hLu : ∀ x ∈ ball x₀ R, ∑ i, ∑ j, A i j •
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0)
    {c : F} (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ 2) (ball x₀ R) μ) (hρ : 0 ≤ ρ)
    (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ ≤
      2 ^ (3 * Fintype.card ι + 10) * (Fintype.card ι + 1) ^ 2 *
        √(Lam / lam) ^ (Fintype.card ι + 2) * (ρ / R) ^ (Fintype.card ι + 2) *
          ∫ x in ball x₀ R, ‖u x - c‖ ^ 2 ∂μ := by
  obtain ⟨e, -, hae, hbe, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := F) hlam hA hA'
  have h := setIntegral_ball_norm_sub_setAverage_sq_le_of_harmonicOnNhd_comp e hae hbe
    (harmonicOnNhd_comp_of_sum_smul_fderiv_fderiv_eq_zero he isOpen_ball hu hLu) hint hρ hρR
  rwa [finrank_euclideanSpace, inv_mul_eq_div, ← Real.sqrt_div' _ hlam.le] at h

section Gradient

variable {g : EuclideanSpace ℝ ι → ℝ}

/-- *Decay of the gradient's $`L^2` mass for constant coefficients.* Let {lean}`A` be a square
matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`0 < \lambda`, and let
{lean}`g` be a scalar $`C^2` solution of $`\sum_{i,j} A_{ij} \partial_i \partial_j g = 0` on the
ball $`\operatorname{ball}(x_0, R) \subseteq \mathbb{R}^n`, with $`\|\nabla g\|^2` integrable there.
Then for every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|\nabla g\|^2 \le 2^n (\Lambda / \lambda)^{n / 2} (\rho / R)^n \int_{\operatorname{ball}(x_0, R)} \|\nabla g\|^2`.
-/
theorem setIntegral_ball_norm_gradient_sq_le_of_sum_smul_fderiv_fderiv_eq_zero (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hg : ContDiffOn ℝ 2 g (ball x₀ R))
    (hLg : ∀ x ∈ ball x₀ R, ∑ i, ∑ j, A i j •
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0)
    (hint : IntegrableOn (fun x ↦ ‖∇ g x‖ ^ 2) (ball x₀ R) μ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖∇ g x‖ ^ 2 ∂μ ≤
      2 ^ Fintype.card ι * √(Lam / lam) ^ Fintype.card ι * (ρ / R) ^ Fintype.card ι *
        ∫ x in ball x₀ R, ‖∇ g x‖ ^ 2 ∂μ := by
  obtain ⟨e, -, hae, hbe, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hA hA'
  have h := setIntegral_ball_norm_sq_le_of_harmonicOnNhd_comp e hae hbe
    (harmonicOnNhd_gradient_comp_of_sum_smul_fderiv_fderiv_eq_zero he isOpen_ball hg hLg) hint hρ
    hρR
  rwa [finrank_euclideanSpace, inv_mul_eq_div, ← Real.sqrt_div' _ hlam.le] at h

/-- *Decay of the gradient's $`L^2` mean oscillation for constant coefficients.* Let {lean}`A` be a
square matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`0 < \lambda`,
and let {lean}`g` be a scalar $`C^2` solution of $`\sum_{i,j} A_{ij} \partial_i \partial_j g = 0` on
the ball $`\operatorname{ball}(x_0, R) \subseteq \mathbb{R}^n`, with $`\|\nabla g - c\|^2`
integrable there for some constant vector {lean}`c`. Then for every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|\nabla g - (\nabla g)_{\rho}\|^2 \le C (\Lambda / \lambda)^{(n + 2) / 2} (\rho / R)^{n + 2} \int_{\operatorname{ball}(x_0, R)} \|\nabla g - c\|^2`
with $`C = 2^{3n + 10} (n + 1)^2`,

where $`(\nabla g)_{\rho}` is the average of $`\nabla g` over {lean}`ball x₀ ρ`. -/
theorem setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_sum_smul_fderiv_fderiv_eq_zero
    (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hg : ContDiffOn ℝ 2 g (ball x₀ R))
    (hLg : ∀ x ∈ ball x₀ R, ∑ i, ∑ j, A i j •
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0)
    {c : EuclideanSpace ℝ ι} (hint : IntegrableOn (fun x ↦ ‖∇ g x - c‖ ^ 2) (ball x₀ R) μ)
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖∇ g x - ⨍ y in ball x₀ ρ, ∇ g y ∂μ‖ ^ 2 ∂μ ≤
      2 ^ (3 * Fintype.card ι + 10) * (Fintype.card ι + 1) ^ 2 *
        √(Lam / lam) ^ (Fintype.card ι + 2) * (ρ / R) ^ (Fintype.card ι + 2) *
          ∫ x in ball x₀ R, ‖∇ g x - c‖ ^ 2 ∂μ := by
  obtain ⟨e, -, hae, hbe, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hA hA'
  have h := setIntegral_ball_norm_sub_setAverage_sq_le_of_harmonicOnNhd_comp e hae hbe
    (harmonicOnNhd_gradient_comp_of_sum_smul_fderiv_fderiv_eq_zero he isOpen_ball hg hLg) hint hρ
    hρR
  rwa [finrank_euclideanSpace, inv_mul_eq_div, ← Real.sqrt_div' _ hlam.le] at h

end Gradient

section Weak

variable {Omega : Opens (EuclideanSpace ℝ ι)}

/-- A weak solution of $`-\operatorname{div}(A \nabla u) = 0` with constant elliptic {lean}`A` has a
smooth representative $`g` on a ball $`B \subseteq \Omega` that solves
$`\sum_{i,j} A_{ij} \partial_i \partial_j g = 0` there classically, and whose gradient is the weak
gradient of {lean}`u` almost everywhere on $`B`. -/
private theorem exists_contDiffOn_ball_and_gradient_ae_eq (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => A) 0 0 u (v : W1p volume Omega 2) = 0)
    (hball : ball x₀ R ⊆ Omega) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ 2 g (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) ∧
      (W1p.gradient u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (ball x₀ R)]
        ∇ g := by
  obtain ⟨g, hg, -, hgrad, hdiv⟩ :=
    UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero hlam
      (fun ξ => by simpa [Matrix.toQuadraticForm'_apply] using hA ξ) hu
  have hg2 : ContDiffOn ℝ 2 g Omega := hg.of_le (by simp)
  refine ⟨g, hg2.mono hball, fun x hx => ?_, ae_restrict_of_ae_restrict_of_subset hball hgrad⟩
  -- The classical operator `div(A ∇g)` is the contraction of `A` against the Hessian of `g`.
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) Omega := hg2.fderiv_of_isOpen Omega.isOpen (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg1.differentiableOn one_ne_zero).differentiableAt (Omega.isOpen.mem_nhds (hball hx))
  rw [← hdiv x (hball hx), divMatrixGradient_eq_sum_fderiv_fderiv_apply hg2 (hball hx)]
  simp only [fderiv_clm_apply_const_apply hd, EuclideanSpace.basisFun_apply, smul_eq_mul]

/-- *Decay of the weak gradient's $`L^2` mass for constant coefficients.* Let {lean}`A` be a square
matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`0 < \lambda`, and let
$`u \in H^1(\Omega)` be a weak solution of $`-\operatorname{div}(A \nabla u) = 0` on an open set
$`\Omega \subseteq \mathbb{R}^n`, that is $`\int_{\Omega} \langle A \nabla u, \nabla v\rangle = 0`
for every $`v \in H^1_0(\Omega)`. If $`\operatorname{ball}(x_0, R) \subseteq \Omega`, then for every
$`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|\nabla u\|^2 \le 2^n (\Lambda / \lambda)^{n / 2} (\rho / R)^n \int_{\operatorname{ball}(x_0, R)} \|\nabla u\|^2`.

No boundary condition on {lean}`u` is assumed. -/
theorem setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => A) 0 0 u (v : W1p volume Omega 2) = 0)
    (hball : ball x₀ R ⊆ Omega) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 ≤
      2 ^ Fintype.card ι * √(Lam / lam) ^ Fintype.card ι * (ρ / R) ^ Fintype.card ι *
        ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨g, hg, hLg, hgrad⟩ := exists_contDiffOn_ball_and_gradient_ae_eq hlam hA hu hball
  have hgradρ := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR) hgrad
  have hint : IntegrableOn (fun x ↦ ‖∇ g x‖ ^ 2) (ball x₀ R) :=
    (((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)).ae_eq
      hgrad).integrable_norm_pow two_ne_zero
  rw [integral_congr_ae (hgradρ.mono fun x hx => by rw [hx]),
    integral_congr_ae (hgrad.mono fun x hx => by rw [hx])]
  exact setIntegral_ball_norm_gradient_sq_le_of_sum_smul_fderiv_fderiv_eq_zero hlam hA hA' hg hLg
    hint hρ hρR

/-- *The weak gradient's $`L^2` averages for constant coefficients.* Let {lean}`A` be a square
matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`0 < \lambda`, and let
$`u \in H^1(\Omega)` be a weak solution of $`-\operatorname{div}(A \nabla u) = 0` on an open set
$`\Omega \subseteq \mathbb{R}^n`. If $`\operatorname{ball}(x_0, R) \subseteq \Omega`, then for every
$`0 < \rho \le R`,

$`\frac{1}{|\operatorname{ball}(x_0, \rho)|} \int_{\operatorname{ball}(x_0, \rho)} \|\nabla u\|^2 \le 2^n (\Lambda / \lambda)^{n / 2} \frac{1}{|\operatorname{ball}(x_0, R)|} \int_{\operatorname{ball}(x_0, R)} \|\nabla u\|^2`.

So the averages of $`\|\nabla u\|^2` over the balls about a point are bounded by a fixed multiple of
the average over the largest one, with a constant depending only on $`n` and $`\Lambda / \lambda`.
-/
theorem setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => A) 0 0 u (v : W1p volume Omega 2) = 0)
    (hball : ball x₀ R ⊆ Omega) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    ⨍ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 ≤
      2 ^ Fintype.card ι * √(Lam / lam) ^ Fintype.card ι *
        ⨍ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
  have hR : 0 < R := hρ.trans_le hρR
  have h := setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero hlam hA hA' hu
    hball hρ.le hρR
  have hvol := volume.addHaar_real_ball_div_addHaar_real_ball x₀ x₀ hR hρ
  rw [finrank_euclideanSpace] at hvol
  have hmρ : 0 < volume.real (ball x₀ ρ) := measureReal_ball_pos volume x₀ hρ
  have hmR : 0 < volume.real (ball x₀ R) := measureReal_ball_pos volume x₀ hR
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real (ball x₀ ρ))⁻¹ * ∫ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2
      ≤ (volume.real (ball x₀ ρ))⁻¹ * (2 ^ Fintype.card ι * √(Lam / lam) ^ Fintype.card ι *
          (ρ / R) ^ Fintype.card ι * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2) := by gcongr
    _ = 2 ^ Fintype.card ι * √(Lam / lam) ^ Fintype.card ι *
          ((volume.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2) := by
        rw [← hvol]
        field_simp

/-- *Decay of the weak gradient's $`L^2` mean oscillation for constant coefficients.* Let {lean}`A`
be a square matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and
$`0 < \lambda`, and let $`u \in H^1(\Omega)` be a weak solution of
$`-\operatorname{div}(A \nabla u) = 0` on an open set $`\Omega \subseteq \mathbb{R}^n`, that is
$`\int_{\Omega} \langle A \nabla u, \nabla v\rangle = 0` for every $`v \in H^1_0(\Omega)`. If
$`\operatorname{ball}(x_0, R) \subseteq \Omega`, then for every $`0 \le \rho \le R` and every
constant vector {lean}`c`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|\nabla u - (\nabla u)_{\rho}\|^2 \le C (\Lambda / \lambda)^{(n + 2) / 2} (\rho / R)^{n + 2} \int_{\operatorname{ball}(x_0, R)} \|\nabla u - c\|^2`
with $`C = 2^{3n + 10} (n + 1)^2`,

where $`(\nabla u)_{\rho}` is the average of $`\nabla u` over {lean}`ball x₀ ρ`. No boundary
condition on {lean}`u` is assumed. This is the decay estimate of the frozen problem in Campanato's
proof of the Schauder estimates for divergence-form equations with Hölder continuous coefficients.
-/
theorem setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_forall_energyFormH1_eq_zero
    (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => A) 0 0 u (v : W1p volume Omega 2) = 0)
    (hball : ball x₀ R ⊆ Omega) (c : EuclideanSpace ℝ ι) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ y in ball x₀ ρ, W1p.gradient u y‖ ^ 2 ≤
      2 ^ (3 * Fintype.card ι + 10) * (Fintype.card ι + 1) ^ 2 *
        √(Lam / lam) ^ (Fintype.card ι + 2) * (ρ / R) ^ (Fintype.card ι + 2) *
          ∫ x in ball x₀ R, ‖W1p.gradient u x - c‖ ^ 2 := by
  obtain ⟨g, hg, hLg, hgrad⟩ := exists_contDiffOn_ball_and_gradient_ae_eq hlam hA hu hball
  have hgradρ := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR) hgrad
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (fun x ↦ ‖∇ g x - c‖ ^ 2) (ball x₀ R) :=
    ((((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)).ae_eq
      hgrad).sub (memLp_const c)).integrable_norm_pow two_ne_zero
  rw [average_congr hgradρ, integral_congr_ae (hgradρ.mono fun x hx => by rw [hx]),
    integral_congr_ae (hgrad.mono fun x hx => by rw [hx])]
  exact setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_sum_smul_fderiv_fderiv_eq_zero
    hlam hA hA' hg hLg hint hρ hρR

end Weak

section Comparison

open scoped Distributions InnerProductSpace

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ r : ℝ}

/-- *Comparison with the frozen problem for constant coefficients.* Let {lean}`A` be a constant
coefficient matrix, uniformly elliptic with constants $`0 < \lambda \le \Lambda`, and let
$`u \in H^1(\Omega)` solve $`-\operatorname{div}(A \nabla u) = -\operatorname{div}(G)` weakly on an
open set $`\Omega \subseteq \mathbb{R}^{n+1}`, that is
$`\int_{\Omega} \langle A \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`. Let $`\operatorname{ball}(x_0, r) \subseteq \Omega` and let
{lean}`c` be a constant vector with $`G - c` square integrable on {lean}`ball x₀ r`. Then for
$`0 < \rho \le r` the square mean oscillation
$`\psi(t) = \int_{B_t} \|\nabla u - (\nabla u)_{B_t}\|^2` of the gradient satisfies

$`\psi(\rho) \le 4 D (\rho / r)^{n + 3} \psi(r) + ((4 D + 2) / \lambda^2) \int_{B_r} \|G - c\|^2`,

with $`D = 2^{3n + 13} (n + 2)^2 (\Lambda / \lambda)^{(n + 3) / 2}`. No regularity of {lean}`G` and
no boundary condition on {lean}`u` is assumed. -/
theorem setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq
    {lam Lam : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    {u : W1p volume Omega 2}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (fun _ => A) 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hball : ball x₀ r ⊆ Omega) {c : EuclideanSpace ℝ (Fin (n + 1))}
    (hGc : MemLp (fun x => G x - c) 2 (volume.restrict (ball x₀ r))) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ y in ball x₀ ρ, W1p.gradient u y‖ ^ 2 ≤
      4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) *
          (∫ x in ball x₀ r, ‖W1p.gradient u x - ⨍ y in ball x₀ r, W1p.gradient u y‖ ^ 2) +
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
          ∫ x in ball x₀ r, ‖G x - c‖ ^ 2 := by
  have hr : 0 < r := hρ.trans_le hρr
  have hlam : 0 < lam := hA.pos
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hAu : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
    fun ξ => (le_abs_self _).trans
      (abs_toQuadraticForm'_le_of_abs_dotProduct_mulVec_le (hA.upper_bound hx₀) ξ)
  obtain ⟨w, hw0, hE'⟩ :=
    hA.exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le
      aestronglyMeasurable_const hu hball hGc
  -- The gradient of the replacement decays from `B_r` to `B_ρ`.
  have hdec := setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_forall_energyFormH1_eq_zero
    hlam (hA.lower_bound hx₀) hAu hw0 (x₀ := x₀) (R := r) subset_rfl
    (⨍ y in ball x₀ r, W1p.gradient u y) hρ.le hρr
  have hfm : MemLp
      (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (ball x₀ r)) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hHm : MemLp
      (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (ball x₀ r)) := Lp.memLp (W1p.gradient w)
  have hcomp := setIntegral_norm_sub_setAverage_sq_le_add_of_subset (ball_subset_ball hρr)
    measure_ball_lt_top.ne hfm hHm (by positivity) hdec
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (ρ / r) ^ (n + 3) := ⟨_, rfl⟩
  have hK : 2 ^ (3 * Fintype.card (Fin (n + 1)) + 10) * ((Fintype.card (Fin (n + 1)) : ℝ) + 1) ^ 2 *
      √(Lam / lam) ^ (Fintype.card (Fin (n + 1)) + 2) * (ρ / r) ^ (Fintype.card (Fin (n + 1)) + 2) =
        D * q := by
    rw [hDdef, hqdef, Fintype.card_fin]
    push_cast
    ring
  rw [hK] at hcomp
  have hq1 : q ≤ 1 := hqdef ▸ pow_le_one₀ (by positivity) ((div_le_one hr).2 hρr)
  have hD : 0 ≤ D := hDdef ▸ by positivity
  have hE0 : 0 ≤ ∫ x in ball x₀ r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have h1 : (4 * (D * q) + 2) * ∫ x in ball x₀ r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
      (4 * D + 2) / lam ^ 2 * ∫ x in ball x₀ r, ‖G x - c‖ ^ 2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul (by nlinarith) hE' hE0 (by positivity)
  rw [← hDdef, ← hqdef]
  refine hcomp.trans (add_le_add (le_of_eq ?_) h1)
  ring


/-- *Decay of the $`L^2` mass of the gradient, by comparison.* Let $`u \in H^1(\Omega)`, let
$`\operatorname{ball}(x_0, r) \subseteq \Omega`, and let $`w \in H^1(B_r)` solve
$`-\partial_i(A^{ij} \partial_j w) = 0` weakly on $`B_r` for a constant matrix {lean}`A` with
$`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2`, $`\lambda > 0`. Then for
$`0 < \rho \le r`
$`\int_{B_{\rho}} \|\nabla u\|^2 \le 4 D (\rho / r)^{n+1} \int_{B_r} \|\nabla u\|^2 + (4 D + 2) \int_{B_r} \|\nabla u - \nabla w\|^2`,
with $`D = 2^{n+1} (\Lambda / \lambda)^{(n+1)/2}`. -/
theorem setIntegral_norm_gradient_sq_le_add_of_frozen
    {u : W1p volume Omega 2} {lam Lam : ℝ} (hlam : 0 < lam)
    (hAl : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hAu : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    {w : W1p volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw0 : ∀ v : W1p0 volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0)
    (hball : ball x₀ r ⊆ Omega) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 ≤
      4 * (2 ^ (n + 1) * √(Lam / lam) ^ (n + 1)) * (ρ / r) ^ (n + 1) *
          (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2) +
        (4 * (2 ^ (n + 1) * √(Lam / lam) ^ (n + 1)) + 2) *
          ∫ x in ball x₀ r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 := by
  have hr : 0 < r := hρ.trans_le hρr
  have hfm : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict (ball x₀ r)) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hHm : MemLp (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict (ball x₀ r)) :=
    Lp.memLp (W1p.gradient w)
  have hq0 : 0 ≤ ρ / r := by positivity
  have hdec := setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero
    (Omega := ⟨ball x₀ r, isOpen_ball⟩) hlam hAl hAu hw0 (x₀ := x₀) (R := r)
    (fun _ hx => hx) hρ.le hρr
  rw [Fintype.card_fin] at hdec
  have hf2 : IntegrableOn (fun x => ‖W1p.gradient u x‖ ^ 2) (ball x₀ r) :=
    hfm.integrable_norm_pow two_ne_zero
  have hH2 : IntegrableOn (fun x => ‖W1p.gradient w x‖ ^ 2) (ball x₀ r) :=
    hHm.integrable_norm_pow two_ne_zero
  have hcomp := MeasureTheory.setIntegral_norm_sub_sq_le_add_of_le (b := 0) (k := 0) (c := 0)
    (D := 2 ^ (n + 1) * √(Lam / lam) ^ (n + 1)) (ball_subset_ball hρr) (by positivity)
    (pow_nonneg hq0 _) (pow_le_one₀ hq0 ((div_le_one hr).2 hρr))
    (by simpa only [sub_zero] using hf2)
    (by simpa only [sub_zero] using hH2.mono_set (ball_subset_ball hρr))
    ((hfm.sub hHm).integrable_norm_pow two_ne_zero) le_rfl
    (by simpa only [sub_zero] using hdec)
  simpa only [sub_zero] using hcomp

/-- *Decay of the mean oscillation of the gradient, by comparison.* Let $`u \in H^1(\Omega)`, let
$`\operatorname{ball}(x_0, r) \subseteq \Omega`, and let $`w \in H^1(B_r)` solve
$`-\partial_i(A^{ij} \partial_j w) = 0` weakly on $`B_r` for a constant matrix {lean}`A` with
$`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2`, $`\lambda > 0`. Then for
$`0 < \rho \le r` the square mean oscillation
$`\psi(t) = \int_{B_t} \|\nabla u - (\nabla u)_{B_t}\|^2` satisfies
$`\psi(\rho) \le 4 D (\rho / r)^{n+3} \psi(r) + (4 D + 2) \int_{B_r} \|\nabla u - \nabla w\|^2`,
with $`D = 2^{3n+13} (n + 2)^2 (\Lambda / \lambda)^{(n+3)/2}`. -/
theorem setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen
    {u : W1p volume Omega 2} {lam Lam : ℝ} (hlam : 0 < lam)
    (hAl : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hAu : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    {w : W1p volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw0 : ∀ v : W1p0 volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0)
    (hball : ball x₀ r ⊆ Omega) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ y in ball x₀ ρ, W1p.gradient u y‖ ^ 2 ≤
      4 * (2 ^ (3 * (n + 1) + 10) * ((n + 1 : ℕ) + 1) ^ 2 * √(Lam / lam) ^ (n + 1 + 2)) *
          (ρ / r) ^ (n + 1 + 2) *
          (∫ x in ball x₀ r, ‖W1p.gradient u x - ⨍ y in ball x₀ r, W1p.gradient u y‖ ^ 2) +
        (4 * (2 ^ (3 * (n + 1) + 10) * ((n + 1 : ℕ) + 1) ^ 2 * √(Lam / lam) ^ (n + 1 + 2)) + 2) *
          ∫ x in ball x₀ r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 := by
  have hr : 0 < r := hρ.trans_le hρr
  have hfm : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict (ball x₀ r)) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hHm : MemLp (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict (ball x₀ r)) :=
    Lp.memLp (W1p.gradient w)
  have hq0 : 0 ≤ ρ / r := by positivity
  have hρs : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball hρr
  have hdec := setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_forall_energyFormH1_eq_zero
    (Omega := ⟨ball x₀ r, isOpen_ball⟩) hlam hAl hAu hw0 (x₀ := x₀) (R := r)
    (fun _ hx => hx) (⨍ y in ball x₀ r, W1p.gradient u y) hρ.le hρr
  rw [Fintype.card_fin] at hdec
  exact MeasureTheory.setIntegral_norm_sub_sq_le_add_of_le hρs
    (D := 2 ^ (3 * (n + 1) + 10) * ((n + 1 : ℕ) + 1) ^ 2 * √(Lam / lam) ^ (n + 1 + 2))
    (by positivity) (pow_nonneg hq0 _)
    (pow_le_one₀ hq0 ((div_le_one hr).2 hρr))
    (hfm.integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne _)
    (hHm.integrableOn_norm_sub_sq_of_subset hρs measure_ball_lt_top.ne _)
    ((hfm.sub hHm).integrable_norm_pow two_ne_zero)
    (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq measure_ball_lt_top.ne
      (hfm.integrableOn_of_subset one_le_two hρs measure_ball_lt_top.ne)
      (hfm.integrableOn_norm_sub_sq_of_subset hρs measure_ball_lt_top.ne _)) hdec

/-- *Comparison with the frozen problem for constant coefficients, $`L^2` mass.* Let {lean}`A` be a
constant coefficient matrix, uniformly elliptic with constants $`0 < \lambda \le \Lambda`, and let
$`u \in H^1(\Omega)` solve $`-\operatorname{div}(A \nabla u) = -\operatorname{div}(G)` weakly on an
open set $`\Omega \subseteq \mathbb{R}^{n+1}`, that is
$`\int_{\Omega} \langle A \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`. Let $`\operatorname{ball}(x_0, r) \subseteq \Omega` and let
{lean}`c` be a constant vector with $`G - c` square integrable on {lean}`ball x₀ r`. Then for
$`0 < \rho \le r`

$`\int_{B_{\rho}} \|\nabla u\|^2 \le 4 D (\rho / r)^{n + 1} \int_{B_r} \|\nabla u\|^2 + ((4 D + 2) / \lambda^2) \int_{B_r} \|G - c\|^2`,

with $`D = 2^{n + 1} (\Lambda / \lambda)^{(n + 1) / 2}`. This is the companion of
{name}`TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq`
for the $`L^2` mass of the gradient in place of its mean oscillation. -/
theorem setIntegral_ball_norm_gradient_sq_le_add_of_forall_energyFormH1_eq
    {lam Lam : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    {u : W1p volume Omega 2}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (fun _ => A) 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hball : ball x₀ r ⊆ Omega) {c : EuclideanSpace ℝ (Fin (n + 1))}
    (hGc : MemLp (fun x => G x - c) 2 (volume.restrict (ball x₀ r))) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 ≤
      4 * (2 ^ (n + 1) * √(Lam / lam) ^ (n + 1)) * (ρ / r) ^ (n + 1) *
          (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2) +
        (4 * (2 ^ (n + 1) * √(Lam / lam) ^ (n + 1)) + 2) / lam ^ 2 *
          ∫ x in ball x₀ r, ‖G x - c‖ ^ 2 := by
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self (hρ.trans_le hρr)
  have hAu : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
    fun ξ => (le_abs_self _).trans
      (abs_toQuadraticForm'_le_of_abs_dotProduct_mulVec_le (hA.upper_bound hx₀) ξ)
  obtain ⟨w, hw0, hE⟩ :=
    hA.exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le
      aestronglyMeasurable_const hu hball hGc
  refine (setIntegral_norm_gradient_sq_le_add_of_frozen hA.pos (hA.lower_bound hx₀) hAu hw0 hball
    hρ hρr).trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

end Comparison

end PDE

end TauCeti
