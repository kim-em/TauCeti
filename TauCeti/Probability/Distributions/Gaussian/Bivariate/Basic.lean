/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OwensT
public import TauCeti.Probability.Distributions.Gaussian.Sheppard

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Probability.Distributions.Affine
import TauCeti.Data.Fin.VecNotation
import TauCeti.Probability.Concentration.WeightedEventCount
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PDF
import scripts.DocRoles

set_option doc.verso true

/-!
# Standard bivariate normal laws: Sheppard's quadrant and Owen's formulas

A centred normal pair with unit variances and correlation $`\rho` has the law
$`\operatorname{multivariateGaussian}(0, \operatorname{corrMatrix2}(\rho))` on
{lean}`EuclideanSpace ℝ (Fin 2)`, where
{forward_lean (ns := TauCeti.Probability)}`corrMatrix2 ρ = !![1, ρ; ρ, 1]` is the $`2 \times 2`
correlation matrix. This matrix is positive semidefinite exactly when $`|\rho| \le 1`; otherwise
Mathlib's {name}`ProbabilityTheory.multivariateGaussian` is the point mass at the mean, so every
statement about the law assumes $`|\rho| \le 1`.

For $`|\rho| \le 1` and $`s = \sqrt{1 - \rho^2}`, the law is the image of the standard Gaussian of
the plane under $`(x, z) \mapsto (x, \rho x + s z)`, because {forward_lean}`!![1, 0; ρ, s]` times
its transpose is {forward_lean (ns := TauCeti.Probability)}`corrMatrix2 ρ`. Under this
representation the two coordinates are the inner products of a standard Gaussian vector with two
unit vectors at inner product $`\rho`. Tau Ceti's random-hyperplane formula
({name}`TauCeti.Probability.measureReal_stdGaussian_inner_neg_and_inner_nonneg`) then evaluates the
probability of each quadrant. This gives Sheppard's quadrant formula: both coordinates are positive
with probability $`1/4 + \operatorname{arcsin}(\rho) / (2\pi)`.

The bivariate normal distribution function $`\Phi_2(h, k; \rho) = P(X_0 \le h, X_1 \le k)` is
{forward_lean (ns := TauCeti.Probability)}`bivariateNormalCdf ρ h k`. Write $`\varphi` and $`\Phi`
for the standard normal density and distribution function. For $`|\rho| < 1` the same
representation, with independent coordinates $`X` and $`Z`, conditions on $`X = x`: the event
$`\rho x + s Z \le k` has probability $`\Phi((k - \rho x) / s)`, and Fubini's theorem gives
$`\Phi_2(h, k; \rho) = \int_{-\infty}^h \varphi(x) \Phi((k - \rho x) / s) \, dx`. At $`k = 0` the
integrand is a multiple of the standard skew-normal density with shape $`-\rho / s`, whose
distribution function is given by Owen's $`T` function
({name}`TauCeti.Probability.integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal`). This gives
Owen's formula $`\Phi_2(h, 0; \rho) = \Phi(h) / 2 - T(h, -\rho / s)`.

## Main definitions

* {forward}`TauCeti.Probability.corrMatrix2`: the correlation matrix {forward_lean}`!![1, ρ; ρ, 1]`.
* {forward}`TauCeti.Probability.bivariateNormalCdf`: the bivariate normal distribution function
  $`\Phi_2(h, k; \rho)`.

## Main results

* {forward}`TauCeti.Probability.posSemidef_corrMatrix2_iff`:
  {forward_lean (ns := TauCeti.Probability)}`corrMatrix2 ρ` is positive semidefinite if and only if
  $`|\rho| \le 1`.
* {forward}`TauCeti.Probability.map_stdGaussian_eq_multivariateGaussian_corrMatrix2`: the standard
  bivariate normal law with correlation $`\rho` is the image of the standard Gaussian of the plane
  under $`(x, z) \mapsto (x, \rho x + \sqrt{1 - \rho^2} z)`.
* {forward}`TauCeti.Probability.map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2`: the same
  representation with $`(x, z)` distributed as the product of two standard normal laws on
  $`\mathbb{R} \times \mathbb{R}`.
* {forward}`TauCeti.Probability.map_pair_multivariateGaussian`: for a positive semidefinite $`C`
  with $`C(i, i) = C(j, j) = 1`, the coordinates $`(x_i, x_j)` of
  $`\operatorname{multivariateGaussian}(0, C)` form a standard bivariate normal pair with
  correlation $`C(i, j)`.
* {forward}`TauCeti.Probability.measureReal_neg_pos_multivariateGaussian`: for such $`C`,
  $`P(x_i < 0 < x_j) = 1/4 - \operatorname{arcsin}(C(i, j)) / (2\pi)`.
* {forward}`TauCeti.Probability.integral_sum_indicator_neg_pos_multivariateGaussian`: for a positive
  semidefinite $`C` with unit diagonal, the expected number of ordered pairs $`(i, j)` with
  $`x_i < 0 < x_j` is $`\sum_i \sum_j (1/4 - \operatorname{arcsin}(C(i, j)) / (2\pi))`.
* {forward}`TauCeti.Probability.measureReal_quadrant_multivariateGaussian`: Sheppard's quadrant
  formula $`P(X_0 > 0, X_1 > 0) = 1/4 + \operatorname{arcsin}(\rho) / (2\pi)`.
* {forward}`TauCeti.Probability.measureReal_neg_pos_quadrant_multivariateGaussian`: the mixed
  quadrant $`P(X_0 < 0 < X_1) = 1/4 - \operatorname{arcsin}(\rho) / (2\pi)`.
* {forward}`TauCeti.Probability.bivariateNormalCdf_eq_integral`: for $`|\rho| < 1`,
  $`\Phi_2(h, k; \rho) = \int_{-\infty}^h \varphi(x) \Phi((k - \rho x) / \sqrt{1 - \rho^2}) \, dx`.
* {forward}`TauCeti.Probability.bivariateNormalCdf_zero_right_eq_owensT`: Owen's formula
  $`\Phi_2(h, 0; \rho) = \Phi(h) / 2 - T(h, -\rho / \sqrt{1 - \rho^2})` for $`|\rho| < 1`.
* {forward}`TauCeti.Probability.bivariateNormalCdf_zero`: at correlation $`0`,
  $`\Phi_2(h, k; 0) = \Phi(h) \Phi(k)`.

## References

* W. F. Sheppard, _On the calculation of the double integral expressing normal correlation_,
  Trans. Cambridge Philos. Soc. *19* (1900), 23–66.
* T. Koch and A. Lapidoth, _Increased capacity per unit-cost by oversampling_,
  arXiv:1008.5393v2, 2010, Proposition 2, eq. (11).
* C. Meyer, _The bivariate normal copula_, arXiv:0912.2816v1, 2009, eq. (2.10), and eq. (3.14)
  for Owen's formula.
* D. B. Owen, _Tables for computing bivariate normal probabilities_, Ann. Math. Statist. *27*
  (1956), 1075–1090.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The $`2 \times 2` correlation matrix {lean}`!![1, ρ; ρ, 1]` with off-diagonal entry {lean}`ρ`.
It is positive semidefinite exactly when $`|\rho| \le 1`
({forward}`TauCeti.Probability.posSemidef_corrMatrix2_iff`). -/
def corrMatrix2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, ρ; ρ, 1]

/-- {lean}`corrMatrix2 ρ` as a matrix literal. -/
theorem corrMatrix2_def (ρ : ℝ) : corrMatrix2 ρ = !![1, ρ; ρ, 1] := (rfl)

/-- The diagonal entries of {lean}`corrMatrix2 ρ` are $`1`. -/
@[simp]
theorem corrMatrix2_apply_self (ρ : ℝ) (i : Fin 2) : corrMatrix2 ρ i i = 1 := by
  fin_cases i <;> simp [corrMatrix2_def]

/-- The off-diagonal entries of {lean}`corrMatrix2 ρ` are {lean}`ρ`. -/
@[simp]
theorem corrMatrix2_apply_of_ne (ρ : ℝ) {i j : Fin 2} (hij : i ≠ j) : corrMatrix2 ρ i j = ρ := by
  fin_cases i <;> fin_cases j <;> simp_all [corrMatrix2_def]

/-- For $`|\rho| \le 1`, the lower-triangular matrix {lean}`!![1, 0; ρ, √(1 - ρ ^ 2)]` is a square
root factor of {lean}`corrMatrix2 ρ`. -/
private theorem corrFactor_mul_transpose {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    !![1, 0; ρ, √(1 - ρ ^ 2)] * (!![1, 0; ρ, √(1 - ρ ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      corrMatrix2 ρ := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    sq_sqrt (by nlinarith [abs_le.1 hρ])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, hs]

/-- The correlation matrix {lean}`corrMatrix2 ρ` is positive semidefinite if and only if
$`|\rho| \le 1`. -/
theorem posSemidef_corrMatrix2_iff {ρ : ℝ} : (corrMatrix2 ρ).PosSemidef ↔ |ρ| ≤ 1 := by
  have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) 1 ρ 1
  simp only [RCLike.ofReal_real_eq_id, id_eq, zero_le_one, mul_one, true_and] at h
  rw [corrMatrix2_def, h, sq_le_one_iff_abs_le_one]

/-- *The standard bivariate normal law as an image of the standard Gaussian.* For $`|\rho| \le 1`,
if $`(X, Z)` is a standard Gaussian vector of the plane, then $`(X, \rho X + \sqrt{1 - \rho^2} Z)`
has the law {lean}`multivariateGaussian 0 (corrMatrix2 ρ)`. -/
theorem map_stdGaussian_eq_multivariateGaussian_corrMatrix2 {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun x ↦ !₂[x 0, ρ * x 0 + √(1 - ρ ^ 2) * x 1]) =
      multivariateGaussian 0 (corrMatrix2 ρ) := by
  have h := map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
    !![1, 0; ρ, √(1 - ρ ^ 2)] 0
  rw [multivariateGaussian_zero_one, Matrix.mul_one, corrFactor_mul_transpose hρ] at h
  convert h using 2
  · ext x i
    fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · simp

/-- The principal $`2 \times 2` submatrix on the indices $`i, j` of a positive semidefinite matrix
with $`C(i, i) = C(j, j) = 1` is {lean}`corrMatrix2 (C i j)`. -/
private theorem submatrix_pair_eq_corrMatrix2 {ι : Type*} {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {i j : ι} (hi : C i i = 1) (hj : C j j = 1) :
    C.submatrix ![i, j] ![i, j] = corrMatrix2 (C i j) := by
  have hji : C j i = C i j := hC.isHermitian.isSymm.apply i j
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hi, hj, hji]

/-- *Pairs of coordinates of a Gaussian vector with unit variances.* If {lean}`C` is positive
semidefinite with $`C(i, i) = C(j, j) = 1`, then under {lean}`multivariateGaussian 0 C` the pair of
coordinates $`(x(i), x(j))` is a centred normal pair with unit variances and correlation
{lean}`C i j`. The indices may coincide: the pair $`(x(i), x(i))` has correlation $`1`. -/
theorem map_pair_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {i j : ι} (hi : C i i = 1) (hj : C j j = 1) :
    (multivariateGaussian 0 C).map (fun x ↦ !₂[x i, x j]) =
      multivariateGaussian 0 (corrMatrix2 (C i j)) := by
  have h := map_comp_multivariateGaussian 0 hC ![i, j]
  rw [submatrix_pair_eq_corrMatrix2 hC hi hj] at h
  convert h using 2
  · funext x
    exact congrArg (WithLp.toLp 2) (Matrix.comp_vec2 x.ofLp i j).symm
  · ext
    simp

/-- Under the standard bivariate normal law with correlation {lean}`ρ`, $`|\rho| \le 1`, the line
$`\{x_1 = 0\}` is null, so the events $`p x \land 0 < x_1` and $`p x \land 0 \le x_1` have the same
probability. -/
private theorem measureReal_and_pos_eq_and_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2) → Prop) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | p x ∧ 0 < x 1} =
      (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | p x ∧ 0 ≤ x 1} := by
  have hae := ae_eval_ne_multivariateGaussian (posSemidef_corrMatrix2_iff.2 hρ) 0
    (i := 1) (by simp) 0
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hae.mono fun x hx ↦ ?_))
  simp only [mem_ofPred_eq]
  exact and_congr_right fun _ ↦ hx.symm.le_iff_lt.symm

/-- For $`|\rho| \le 1` and $`c = \pm1`, the standard bivariate normal law with correlation
{lean}`ρ` gives the event $`c X_0 < 0 \le X_1` the probability
$`\operatorname{arccos}(c(\rho)) / (2\pi)`. This is the random-hyperplane formula for the unit
vectors $`c e_0` and $`\rho e_0 + \sqrt{1 - \rho^2} e_1`. -/
private theorem measureReal_mul_neg_and_nonneg_multivariateGaussian {ρ c : ℝ} (hρ : |ρ| ≤ 1)
    (hc : |c| = 1) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | c * x 0 < 0 ∧ 0 ≤ x 1} =
      arccos (c * ρ) / (2 * π) := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith [abs_le.1 hρ])
  have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  have hu : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [Fin.sum_univ_two, hc2]
  have hv : ‖(!₂[ρ, √(1 - ρ ^ 2)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [hs]
  have h := measureReal_stdGaussian_inner_neg_and_inner_nonneg hu hv
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | c * x 0 < 0 ∧ 0 ≤ x 1} :=
    (measurableSet_lt (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 0)
      measurable_const).inter
      (measurableSet_le measurable_const
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1))
  rw [← map_stdGaussian_eq_multivariateGaussian_corrMatrix2 hρ,
    map_measureReal_apply (by fun_prop) hmeas]
  convert h using 2
  · ext x
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  · simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- *The mixed quadrant of a standard bivariate normal law.* For $`|\rho| \le 1`, a centred normal
pair $`(X_0, X_1)` with unit variances and correlation {lean}`ρ` satisfies
$`P(X_0 < 0 < X_1) = 1/4 - \operatorname{arcsin}(\rho) / (2\pi)`. -/
theorem measureReal_neg_pos_quadrant_multivariateGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | x 0 < 0 ∧ 0 < x 1} =
      1 / 4 - arcsin ρ / (2 * π) := by
  have h := measureReal_mul_neg_and_nonneg_multivariateGaussian hρ (c := 1) abs_one
  simp only [one_mul] at h
  rw [measureReal_and_pos_eq_and_nonneg hρ, h, arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-- *The mixed quadrant for a pair of coordinates.* If {lean}`C` is positive semidefinite with
$`C(i, i) = C(j, j) = 1`, then under {lean}`multivariateGaussian 0 C` the coordinates {lean}`i` and
{lean}`j` satisfy $`P(x_i < 0 < x_j) = 1/4 - \operatorname{arcsin}(C(i, j)) / (2\pi)`. For $`i = j`
both sides vanish. -/
theorem measureReal_neg_pos_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {i j : ι} (hi : C i i = 1) (hj : C j j = 1) :
    (multivariateGaussian 0 C).real {x | x i < 0 ∧ 0 < x j} =
      1 / 4 - arcsin (C i j) / (2 * π) := by
  have hρ : |C i j| ≤ 1 := by simpa using hC.norm_le_one_of_apply_self_eq_one hi hj
  rw [← measureReal_neg_pos_quadrant_multivariateGaussian hρ,
    ← map_pair_multivariateGaussian hC hi hj,
    map_measureReal_apply (by fun_prop) (EuclideanSpace.measurableSet_setOf_neg_and_pos 0 1)]
  simp

/-- *The expected number of mixed-sign pairs.* If {lean}`C` is positive semidefinite with unit
diagonal, then under {lean}`multivariateGaussian 0 C` the expected number of ordered pairs $`(i, j)`
of coordinates with $`x_i < 0 < x_j` is given by the mixed quadrant formula for each pair,
$`\sum_i \sum_j (1/4 - \operatorname{arcsin}(C(i, j)) / (2\pi))`. -/
theorem integral_sum_indicator_neg_pos_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hdiag : ∀ i, C i i = 1) :
    ∫ x, ∑ i, ∑ j, {y : EuclideanSpace ℝ ι | y i < 0 ∧ 0 < y j}.indicator 1 x
      ∂multivariateGaussian 0 C = ∑ i, ∑ j, (1 / 4 - arcsin (C i j) / (2 * π)) := by
  have h := Finset.univ.integral_weightedEventCount Finset.univ (fun _ ↦ (1 : ℝ))
    (μ := multivariateGaussian 0 C) (E := fun i j ↦ {y : EuclideanSpace ℝ ι | y i < 0 ∧ 0 < y j})
    fun i _ j _ ↦ (EuclideanSpace.measurableSet_setOf_neg_and_pos i j).nullMeasurableSet
  simp only [Finset.weightedEventCount_eq_sum_indicator, one_mul] at h
  rw [Pi.one_def, h]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    measureReal_neg_pos_multivariateGaussian hC (hdiag i) (hdiag j)

/-- *Sheppard's quadrant formula.* For $`|\rho| \le 1`, a centred normal pair $`(X_0, X_1)` with
unit variances and correlation {lean}`ρ` has both coordinates positive with probability
$`1/4 + \operatorname{arcsin}(\rho) / (2\pi)`. -/
theorem measureReal_quadrant_multivariateGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | 0 < x 0 ∧ 0 < x 1} =
      1 / 4 + arcsin ρ / (2 * π) := by
  have h := measureReal_mul_neg_and_nonneg_multivariateGaussian hρ (c := -1) (by simp)
  simp only [neg_mul, one_mul, neg_lt_zero] at h
  rw [measureReal_and_pos_eq_and_nonneg hρ, h, arccos_neg, arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-! ### The bivariate normal distribution function -/

/-- The *bivariate normal distribution function* $`\Phi_2(h, k; \rho) = P(X_0 \le h, X_1 \le k)` for
a centred normal pair $`(X_0, X_1)` with unit variances and correlation {lean}`ρ`, that is, under
{lean}`multivariateGaussian 0 (corrMatrix2 ρ)`. It is meaningful for $`|\rho| \le 1`; for
$`|\rho| > 1`, Mathlib's convention makes the law the point mass at $`0`. -/
def bivariateNormalCdf (ρ h k : ℝ) : ℝ :=
  (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | x 0 ≤ h ∧ x 1 ≤ k}

/-- {lean}`bivariateNormalCdf ρ h k` as a probability under
{lean}`multivariateGaussian 0 (corrMatrix2 ρ)`. -/
theorem bivariateNormalCdf_def (ρ h k : ℝ) :
    bivariateNormalCdf ρ h k =
      (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | x 0 ≤ h ∧ x 1 ≤ k} := (rfl)

/-- *The standard bivariate normal law from two independent standard normals.* For $`|\rho| \le 1`,
if $`X` and $`Z` are independent standard normal variables, then
$`(X, \rho X + \sqrt{1 - \rho^2} Z)` has the law {lean}`multivariateGaussian 0 (corrMatrix2 ρ)`. -/
theorem map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2 {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ !₂[p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2]) =
      multivariateGaussian 0 (corrMatrix2 ρ) := by
  rw [← map_stdGaussian_eq_multivariateGaussian_corrMatrix2 hρ, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ Measure.map f _) (funext fun p ↦ ?_)
  ext i
  fin_cases i <;> simp

/-- *The bivariate normal distribution function as a one-dimensional integral.* For $`|\rho| < 1`,
$`\Phi_2(h, k; \rho) = \int_{-\infty}^h \varphi(x) \Phi((k - \rho x) / \sqrt{1 - \rho^2}) \, dx`,
where $`\varphi` and $`\Phi` are the standard normal density and distribution function. -/
theorem bivariateNormalCdf_eq_integral {ρ : ℝ} (hρ : |ρ| < 1) (h k : ℝ) :
    bivariateNormalCdf ρ h k =
      ∫ x in Iic h, gaussianPDFReal 0 1 x *
        cdf (gaussianReal 0 1) ((k - ρ * x) / √(1 - ρ ^ 2)) := by
  set s := √(1 - ρ ^ 2) with hs_def
  have hs : 0 < s := sqrt_pos.2 (by nlinarith [abs_lt.1 hρ])
  have hA : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ h ∧ x 1 ≤ k} :=
    (measurableSet_le (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        measurable_const)
  -- In the coordinates `(x, z)` of two independent standard normals, the event becomes
  -- `B = {x ≤ h, ρ x + s z ≤ k}`.
  set B : Set (ℝ × ℝ) := {p | p.1 ≤ h ∧ ρ * p.1 + s * p.2 ≤ k}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ρ * p.1 + s * p.2)
        measurable_const)
  have hpre : (fun p : ℝ × ℝ ↦ !₂[p.1, ρ * p.1 + s * p.2]) ⁻¹'
      {x | x 0 ≤ h ∧ x 1 ≤ k} = B := by
    ext p
    simp [B]
  -- The section of `B` over `x` is `{z ≤ (k - ρ x) / s}` when `x ≤ h`, and empty otherwise.
  set g : ℝ → ℝ := (Iic h).indicator fun x ↦ cdf (gaussianReal 0 1) ((k - ρ * x) / s)
  have hslice (x : ℝ) : (gaussianReal 0 1).real (Prod.mk x ⁻¹' B) = g x := by
    by_cases hx : x ≤ h
    · have hBx : Prod.mk x ⁻¹' B = (fun z ↦ ρ * x + s * z) ⁻¹' Iic k := by
        ext z
        simp [B, hx]
      rw [hBx, ← Measure.cdf_map _ _ (by fun_prop), cdf_map_affine_of_pos hs]
      simp [g, hx]
    · have hBx : Prod.mk x ⁻¹' B = ∅ := by
        ext z
        simp [B, hx]
      simp [g, hx, hBx]
  rw [bivariateNormalCdf_def, ← map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2 hρ.le,
    map_measureReal_apply (by fun_prop) hA, ← hs_def, hpre, measureReal_def,
    Measure.prod_apply hB, ← integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  simp_rw [← measureReal_def, hslice, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Iic]
  simp [g, indicator_mul_right]

/-- *Owen's formula on the line $`k = 0`.* For $`|\rho| < 1` and real {lean}`h`,
$`\Phi_2(h, 0; \rho) = \Phi(h) / 2 - T(h, -\rho / \sqrt{1 - \rho^2})`, where $`T` is Owen's $`T`
function. -/
theorem bivariateNormalCdf_zero_right_eq_owensT {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCdf ρ h 0 =
      cdf (gaussianReal 0 1) h / 2 - Real.owensT h (-ρ / √(1 - ρ ^ 2)) := by
  have hint : (fun x ↦ gaussianPDFReal 0 1 x *
      cdf (gaussianReal 0 1) ((0 - ρ * x) / √(1 - ρ ^ 2))) = fun x ↦
      2⁻¹ * (2 * gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) (-ρ / √(1 - ρ ^ 2) * x)) := by
    funext x
    have harg : (0 - ρ * x) / √(1 - ρ ^ 2) = -ρ / √(1 - ρ ^ 2) * x := by ring
    rw [harg]
    ring
  rw [bivariateNormalCdf_eq_integral hρ, hint, integral_const_mul,
    integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal]
  ring

/-- *Independence at correlation zero.* $`\Phi_2(h, k; 0) = \Phi(h) \Phi(k)`. -/
@[simp]
theorem bivariateNormalCdf_zero (h k : ℝ) :
    bivariateNormalCdf 0 h k = cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) k := by
  rw [bivariateNormalCdf_eq_integral (by simp), cdf_eq_real (gaussianReal 0 1) h,
    measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero, ← integral_mul_const]
  simp

end TauCeti.Probability
