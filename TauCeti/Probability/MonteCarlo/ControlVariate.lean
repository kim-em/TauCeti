/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Covariance.Observations
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Control variates: the optimal coefficients

A control variate estimate of $`E(Y)` subtracts from $`Y` a linear combination $`\sum_j \beta_j Z_j`
of controls $`Z_j` whose means are known, and adds those means back, so that its mean is still
$`E(Y)`. Its variance is $`\operatorname{Var}(Y - \sum_j \beta_j Z_j)`, which does not depend on the
known means. This file finds the coefficients $`\beta` that make this variance least.

Write $`\Sigma` $`=` {name}`TauCeti.obsCov` applied to $`P`, $`Z` and {name}`id` for the covariance
matrix $`(\operatorname{Cov}(Z_i, Z_j))_{ij}` of the controls and
$`c = (\operatorname{Cov}(Z_j, Y))_j` for their covariances with $`Y`. Then
$`\operatorname{Var}(Y - \beta^T Z) = \operatorname{Var}(Y) - 2 \beta^T c + \beta^T \Sigma \beta`
({name}`TauCeti.variance_sub_sum_mul`), a convex quadratic in $`\beta`, and completing the square
around a solution $`v` of $`\Sigma v = c` gives
$`\operatorname{Var}(Y - \beta^T Z) = (\operatorname{Var}(Y) - v^T c) + (\beta - v)^T \Sigma (\beta - v)`
({name}`TauCeti.variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq`). The system $`\Sigma \beta = c`
always has a solution, and its solutions are exactly the minimizers; for positive definite $`\Sigma`
the unique minimizer is $`\Sigma^{-1}c` and the least variance is
$`\operatorname{Var}(Y) - c^T \Sigma^{-1} c`. With one control $`Z` this reads
$`\operatorname{Var}(Y) - \operatorname{Cov}(Y, Z)^2 / \operatorname{Var}(Z) = (1 - \rho^2) \operatorname{Var}(Y)`,
attained at $`\beta = \operatorname{Cov}(Y, Z) / \operatorname{Var}(Z)`, and it holds also when
$`\operatorname{Var}(Z) = 0` through the convention $`x / 0 = 0`.

For a probability measure these are the minimizations of simple kriging
({name (scope := "TauCeti.Statistics.Spatial.Kriging.Simple")}`TauCeti.isBestAffinePredictor_iff_of_memLp`)
with the intercept removed.

## Main results

* {forward}`TauCeti.isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq`: for every solution $`v` of
  $`\Sigma v = c`, the least variance is $`\operatorname{Var}(Y) - v^T c`, attained at $`v`.
* {forward}`TauCeti.isMinOn_variance_sub_sum_mul_iff`: $`\beta` minimizes the variance if and only
  if $`\Sigma \beta = c`.
* {forward}`TauCeti.isLeast_variance_sub_controls`,
  {forward}`TauCeti.variance_sub_sum_inv_mulVec_mul`: for positive definite $`\Sigma`, the least
  variance is $`\operatorname{Var}(Y) - c^T \Sigma^{-1} c`, attained at $`\beta = \Sigma^{-1}c`.
* {forward}`TauCeti.isLeast_variance_sub_mul`,
  {forward}`TauCeti.variance_sub_covariance_div_variance_mul`: one control, with no hypothesis on
  $`\operatorname{Var}(Z)`.

## References

* Art B. Owen, _Monte Carlo theory, methods and examples_, chapter 8 (Variance reduction), §8.9
  (Control variates), (8.31) and (8.32), pp. 29–31; file
  [Ch-var-basic.pdf](https://artowen.su.domains/mc/Ch-var-basic.pdf) at artowen.su.domains/mc.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Several

variable {ι : Type*} [Fintype ι] [IsFiniteMeasure P] {Y : Ω → ℝ} {Z : ι → Ω → ℝ}

/-- *Optimal control variate coefficients, any rank*: for every solution {lean}`v` of
$`\Sigma v = c`, the least value of $`\operatorname{Var}(Y - \beta^T Z)` over $`\beta` is
$`\operatorname{Var}(Y) - v^T c`, attained at $`\beta = v`. Such a solution always exists
({name}`TauCeti.exists_obsCov_mulVec_eq_of_memLp`). -/
theorem isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq (hY : MemLp Y 2 P)
    (hZ : ∀ j, MemLp (Z j) 2 P) {v : ι → ℝ} (hv : obsCov P Z id *ᵥ v = fun j ↦ cov[Z j, Y; P]) :
    IsLeast (Set.range fun β : ι → ℝ ↦ Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P])
      (Var[Y; P] - v ⬝ᵥ fun j ↦ cov[Z j, Y; P]) := by
  refine ⟨⟨v, variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hv⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  dsimp only
  rw [variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq hY hZ hv β, le_add_iff_nonneg_right,
    dotProduct_obsCov_mulVec (isSecondOrderField_iff.2 hZ)]
  exact variance_nonneg _ _

/-- *The optimal control variate coefficients are the solutions of $`\Sigma \beta = c`*: {lean}`β`
minimizes $`\operatorname{Var}(Y - \beta^T Z)` if and only if $`\Sigma \beta = c`, whatever the rank
of $`\Sigma`. -/
theorem isMinOn_variance_sub_sum_mul_iff (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P)
    (β : ι → ℝ) :
    IsMinOn (fun β : ι → ℝ ↦ Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P]) Set.univ β ↔
      obsCov P Z id *ᵥ β = fun j ↦ cov[Z j, Y; P] := by
  rw [isMinOn_univ_iff]
  refine ⟨fun h ↦ ?_, fun hβ β' ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_of_memLp hZ hY
    -- Comparing with the minimizer `v`, the excess `(β − v)ᵀΣ(β − v) ≥ 0` must vanish.
    have hle := h v
    rw [variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq hY hZ hv β,
      variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hv, add_le_iff_nonpos_right] at hle
    have hK := posSemidef_obsCov (isSecondOrderField_iff.2 hZ) id
    have hzero := hK.dotProduct_mulVec_zero_iff.1
      (by rw [star_trivial]; exact le_antisymm hle (hK.dotProduct_mulVec_nonneg (β - v)))
    rwa [mulVec_sub, sub_eq_zero, hv] at hzero
  · exact (variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hβ).trans_le
      ((isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ hβ).2 ⟨β', rfl⟩)

variable [DecidableEq ι]

/-- At $`\beta = \Sigma^{-1}c`, for a positive definite covariance matrix $`\Sigma` of the controls,
the variance of $`Y - \beta^TZ` is $`\operatorname{Var}(Y) - c^T \Sigma^{-1} c`. -/
theorem variance_sub_sum_inv_mulVec_mul (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P)
    (hK : (obsCov P Z id).PosDef) :
    Var[fun ω ↦ Y ω - ∑ j, ((obsCov P Z id)⁻¹ *ᵥ fun j ↦ cov[Z j, Y; P]) j * Z j ω; P] =
      Var[Y; P] - (fun j ↦ cov[Z j, Y; P]) ⬝ᵥ ((obsCov P Z id)⁻¹ *ᵥ fun j ↦ cov[Z j, Y; P]) := by
  rw [variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ
    (mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det _).1 hK.isUnit) _), dotProduct_comm]

/-- *Optimal control variate coefficients* (Owen, (8.31) and (8.32)): if {lean}`Y` and the controls
$`Z_j` are square integrable and their covariance matrix $`\Sigma` is positive definite, the least
value of $`\operatorname{Var}(Y - \beta^T Z)` over $`\beta` is
$`\operatorname{Var}(Y) - c^T \Sigma^{-1} c`, attained at $`\beta = \Sigma^{-1}c`
({name}`TauCeti.variance_sub_sum_inv_mulVec_mul`). Since $`\Sigma` is invertible, $`\Sigma^{-1}c` is
the only minimizer, by {name}`TauCeti.isMinOn_variance_sub_sum_mul_iff`. -/
theorem isLeast_variance_sub_controls (hY : MemLp Y 2 P) (hZ : ∀ j, MemLp (Z j) 2 P)
    (hK : (obsCov P Z id).PosDef) :
    IsLeast (Set.range fun β : ι → ℝ ↦ Var[fun ω ↦ Y ω - ∑ j, β j * Z j ω; P])
      (Var[Y; P] - (fun j ↦ cov[Z j, Y; P]) ⬝ᵥ ((obsCov P Z id)⁻¹ *ᵥ fun j ↦ cov[Z j, Y; P])) := by
  rw [dotProduct_comm]
  exact isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq hY hZ
    (mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det _).1 hK.isUnit) _)

end Several

section One

variable [IsFiniteMeasure P] {Y Z : Ω → ℝ}

/-- With one control {lean}`Z`, the coefficient
$`\beta = \operatorname{Cov}(Y, Z) / \operatorname{Var}(Z)` solves the normal equation
$`\operatorname{Var}(Z) \cdot \beta = \operatorname{Cov}(Z, Y)`, also when
$`\operatorname{Var}(Z) = 0`, since the covariance then vanishes too. -/
private theorem obsCov_unit_mulVec_covariance_div (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    obsCov P (fun _ : Unit ↦ Z) id *ᵥ (fun _ ↦ cov[Y, Z; P] / Var[Z; P]) =
      fun _ ↦ cov[Z, Y; P] := by
  obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_of_memLp (fun _ : Unit ↦ hZ) hY
  have hv' := congrFun hv ()
  simp only [mulVec, dotProduct, obsCov_apply, Finset.univ_unique, Finset.sum_singleton,
    covariance_self hZ.aemeasurable] at hv'
  funext
  simp only [mulVec, dotProduct, obsCov_apply, Finset.univ_unique, Finset.sum_singleton,
    covariance_self hZ.aemeasurable, covariance_comm Y]
  rcases eq_or_ne Var[Z; P] 0 with h | h
  · rw [h, zero_mul] at hv'
    rw [← hv', h, zero_mul]
  · field_simp

/-- At $`\beta = \operatorname{Cov}(Y, Z) / \operatorname{Var}(Z)` the variance of $`Y - \beta Z` is
$`\operatorname{Var}(Y) - \operatorname{Cov}(Y, Z)^2 / \operatorname{Var}(Z)`, for every
square-integrable control {lean}`Z`; when $`\operatorname{Var}(Z) = 0` both the coefficient and the
correction are $`0`. -/
theorem variance_sub_covariance_div_variance_mul (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    Var[fun ω ↦ Y ω - cov[Y, Z; P] / Var[Z; P] * Z ω; P] =
      Var[Y; P] - cov[Y, Z; P] ^ 2 / Var[Z; P] := by
  have h := variance_sub_sum_mul_of_obsCov_mulVec_eq hY (fun _ : Unit ↦ hZ)
    (obsCov_unit_mulVec_covariance_div hY hZ)
  simp only [Finset.univ_unique, Finset.sum_singleton, dotProduct] at h
  rw [h, covariance_comm Z]
  ring

/-- *The optimal single control variate*: the least value of $`\operatorname{Var}(Y - \beta Z)` over
$`\beta \in \mathbb{R}` is
$`\operatorname{Var}(Y) - \operatorname{Cov}(Y, Z)^2 / \operatorname{Var}(Z)`, the fraction
$`1 - \rho^2` of $`\operatorname{Var}(Y)`, attained at
$`\beta = \operatorname{Cov}(Y, Z) / \operatorname{Var}(Z)`
({name}`TauCeti.variance_sub_covariance_div_variance_mul`). No hypothesis on
$`\operatorname{Var}(Z)` is needed: when it vanishes, the least variance is
$`\operatorname{Var}(Y)`. -/
theorem isLeast_variance_sub_mul (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    IsLeast (Set.range fun β : ℝ ↦ Var[fun ω ↦ Y ω - β * Z ω; P])
      (Var[Y; P] - cov[Y, Z; P] ^ 2 / Var[Z; P]) := by
  refine ⟨⟨_, variance_sub_covariance_div_variance_mul hY hZ⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  have h := (isLeast_variance_sub_sum_mul_of_obsCov_mulVec_eq hY (fun _ : Unit ↦ hZ)
    (obsCov_unit_mulVec_covariance_div hY hZ)).2 ⟨fun _ ↦ β, rfl⟩
  simp only [Finset.univ_unique, Finset.sum_singleton, dotProduct] at h
  rw [covariance_comm Z] at h
  convert h using 1
  ring

end One

end TauCeti
