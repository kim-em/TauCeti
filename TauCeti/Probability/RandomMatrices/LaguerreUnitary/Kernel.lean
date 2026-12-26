/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Count
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Determinantal.PolynomialEnsemble
public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
public import TauCeti.Analysis.SpecialFunctions.Laguerre.Measure
import TauCeti.Analysis.OrthogonalPolynomials.Laguerre
import TauCeti.Analysis.SpecialFunctions.Laguerre.HilbertBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the Laguerre unitary ensemble

The Laguerre unitary ensemble of size $`n` with parameter $`\alpha > -1` is the law on
$`(0, \infty)^n` with density proportional to
$`\prod_i x_i^{\alpha} e^{-x_i} \prod_{i<j} (x_i - x_j)^2` (Forrester, Chapter 3). Its correlation
kernel is built from the orthonormal Laguerre functions

$`\varphi_k(x) = L_k^{(\alpha)}(x) x^{\alpha / 2} e^{-x / 2} / \sqrt{\Gamma(k + \alpha + 1) / k!}`,

which are orthonormal in $`L^2((0, \infty))` for Lebesgue measure by the Laguerre orthogonality
relation (DLMF 18.2.1 with Table 18.3.1). The kernel
$`K_n(x, y) = \sum_{k<n} \varphi_k(x) \varphi_k(y)` reproduces itself and has trace $`n`. Since
$`L_k^{(\alpha)}` has leading coefficient $`(-1)^k / k!`, row operations turn the evaluation matrix
$`[\varphi_i(x_j)]` into a Vandermonde matrix; squaring identifies the determinantal density
$`\det [\varphi_i(x_j)]^2 / n!` with the normalized Laguerre weight, and the normalization
$`\int \det [\varphi_i(x_j)]^2 = n!` of a finite determinantal ensemble evaluates the
Laguerre–Selberg integral at $`\beta = 2`:

$`\int_{(0, \infty)^n} \prod_i x_i^{\alpha} e^{-x_i} \prod_{i<j} (x_i - x_j)^2 dx = n! \prod_{k<n} k! \Gamma(k + \alpha + 1)`.

So the Laguerre unitary ensemble is the finite determinantal ensemble of the $`\varphi_k` with
reference measure Lebesgue measure on $`(0, \infty)`, its kernel determinants are the normalized
weight, and its gap probabilities are finite determinants. The development parallels the Hermite
kernel
{name (scope := "TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal")}`TauCeti.Probability.hermiteKernel`
of the Gaussian unitary ensemble in
{module -checked}`TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal`.

## Main definitions

* {forward_lean}`TauCeti.Probability.laguerreEnsembleFunction α k`: the orthonormal Laguerre
  function $`\varphi_k`.
* {forward_lean}`TauCeti.Probability.laguerreKernel α n`: the Laguerre kernel
  $`\sum_{k<n} \varphi_k(x) \varphi_k(y)`.

## Main results

* {forward}`TauCeti.Probability.integral_laguerreEnsembleFunction_mul_laguerreEnsembleFunction`: for
  $`-1 < \alpha` the functions $`\varphi_k` are orthonormal in $`L^2((0, \infty))`.
* {forward}`TauCeti.Probability.integral_laguerreKernel_mul_laguerreKernel` and
  {forward}`TauCeti.Probability.integral_laguerreKernel_mul_laguerreEnsembleFunction`: the kernel
  reproduces itself and fixes each $`\varphi_k`, $`k < n`.
* {forward}`TauCeti.Probability.integral_laguerreKernel_self`:
  $`\int_{(0, \infty)} K_n(x, x) dx = n`.
* {forward}`TauCeti.Probability.laguerreKernel_succ_eq_mul_cdKernel` and
  {forward}`TauCeti.Probability.laguerreKernel_succ_of_ne`: the kernel is the Christoffel–Darboux
  kernel of the Laguerre polynomials between square roots of the weight, and its closed form for
  $`x \ne y`.
* {forward}`TauCeti.Probability.laguerreKernel_one`: at $`n = 1`,
  $`K_1(x, y) = x^{\alpha / 2} e^{-x / 2} y^{\alpha / 2} e^{-y / 2} / \Gamma(\alpha + 1)`.
* {forward}`TauCeti.Probability.laguerreKernel_one_eq_sqrt`: on $`[0, \infty)`,
  $`K_1(x, y) = \sqrt{w}(x) \sqrt{w}(y) / \Gamma(\alpha + 1)` for the Laguerre weight
  $`w(x) = x^{\alpha} e^{-x}`.
* {forward}`TauCeti.Probability.determinantalDensity_laguerreEnsembleFunction` and
  {forward}`TauCeti.Probability.det_laguerreKernel`: on $`[0, \infty)^n` the determinantal density
  is $`\prod_j w(x_j) \prod_{i<j} (x_i - x_j)^2 / (n! \prod_{k<n} k! \Gamma(k + \alpha + 1))`, and
  the kernel determinant $`\det [K_n(x_i, x_j)]` is $`n!` times it.
* {forward}`TauCeti.Probability.integral_laguerreWeight_mul_det_vandermonde_sq`: the
  Laguerre–Selberg integral at $`\beta = 2`.
* {forward}`TauCeti.Probability.determinantalEnsemble_laguerreEnsembleFunction`: the determinantal
  ensemble of the $`\varphi_k` is Lebesgue measure on $`(0, \infty)^n` weighted by the normalized
  density.
* {forward (full := TauCeti.Probability.measureReal_determinantalEnsemble_laguerreEnsembleFunction_particleCount_eq_zero)}`measureReal_determinantalEnsemble_laguerreEnsembleFunction_particleCount_eq_zero`:
  the probability that no particle lies in $`B` is
  $`\det (I - [\int_{B \cap (0, \infty)} \varphi_i \varphi_j])`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_,
  Cambridge University Press (2010), §3.2.1.
* P. J. Forrester, _Log-Gases and Random Matrices_, Princeton University Press (2010),
  Chapters 3–5.
* M. L. Mehta, _Random Matrices_, 3rd ed., Elsevier (2004), Chapter 17 (Selberg's integral).
* _NIST Digital Library of Mathematical Functions_, 18.2.1 and Table 18.3.1.
-/

public section

noncomputable section

open MeasureTheory Matrix Polynomial Real Set
open scoped Nat

namespace TauCeti.Probability

variable {α : ℝ} {n : ℕ}

/-! ### The orthonormal Laguerre functions -/

/-- The {lean}`k`th *orthonormal Laguerre function* with parameter {lean}`α`,
$`\varphi_k(x) = L_k^{(\alpha)}(x) x^{\alpha / 2} e^{-x / 2} / \sqrt{\Gamma(k + \alpha + 1) / k!}`.
For $`-1 < \alpha` these functions are orthonormal in $`L^2((0, \infty))` for Lebesgue measure
({forward}`TauCeti.Probability.integral_laguerreEnsembleFunction_mul_laguerreEnsembleFunction`);
only their values on $`(0, \infty)` matter for the ensemble. -/
def laguerreEnsembleFunction (α : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (laguerre α k).eval x * x ^ (α / 2) * exp (-x / 2) / √(Gamma (k + α + 1) / k !)

/-- Defining formula for {name}`TauCeti.Probability.laguerreEnsembleFunction`. -/
theorem laguerreEnsembleFunction_def (α : ℝ) (k : ℕ) (x : ℝ) :
    laguerreEnsembleFunction α k x =
      (laguerre α k).eval x * x ^ (α / 2) * exp (-x / 2) / √(Gamma (k + α + 1) / k !) :=
  (rfl)

/-- The orthonormal Laguerre functions are square integrable on $`(0, \infty)`. -/
theorem memLp_two_laguerreEnsembleFunction (hα : -1 < α) (k : ℕ) :
    MemLp (laguerreEnsembleFunction α k) 2 (volume.restrict (Ioi 0)) := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_laguerreFunction (𝕜 := ℝ) hα
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← laguerreEnsembleFunction_def] at hb
  exact (Lp.memLp (b k)).ae_eq (hb k)

/-- *Orthonormality* of the Laguerre functions: for $`-1 < \alpha`,
$`\int_{(0, \infty)} \varphi_i \varphi_j = \begin{cases} 1 & i = j \\ 0 & i \ne j \end{cases}`. -/
theorem integral_laguerreEnsembleFunction_mul_laguerreEnsembleFunction (hα : -1 < α) (i j : ℕ) :
    ∫ x in Ioi 0, laguerreEnsembleFunction α i x * laguerreEnsembleFunction α j x =
      if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_laguerreFunction (𝕜 := ℝ) hα
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← laguerreEnsembleFunction_def] at hb
  rw [← orthonormal_iff_ite.mp b.orthonormal i j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hb i, hb j] with x hi hj
  simp [hi, hj, mul_comm]

/-- Orthonormality of the first {lean}`n` Laguerre functions, in the form taken by the determinantal
ensemble API. -/
private theorem integral_laguerreEnsembleFunction_mul_star_laguerreEnsembleFunction
    (hα : -1 < α) (i j : Fin n) :
    ∫ x in Ioi 0, laguerreEnsembleFunction α i x * star (laguerreEnsembleFunction α j x) =
      if i = j then 1 else 0 := by
  simp [integral_laguerreEnsembleFunction_mul_laguerreEnsembleFunction hα, Fin.val_inj]

/-! ### The Laguerre kernel -/

/-- The *Laguerre kernel* of size {lean}`n` with parameter {lean}`α`,
$`K_n(x, y) = \sum_{k<n} \varphi_k(x) \varphi_k(y)` for the orthonormal Laguerre functions
{forward_lean}`φₖ = TauCeti.Probability.laguerreEnsembleFunction α k`. For $`-1 < \alpha` it
reproduces itself in $`L^2((0, \infty))`, and it is the correlation kernel of the Laguerre unitary
ensemble with reference measure Lebesgue measure on $`(0, \infty)`. -/
def laguerreKernel (α : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  finiteRankKernel (fun k : Fin n ↦ laguerreEnsembleFunction α k) x y

/-- Defining formula for {name}`TauCeti.Probability.laguerreKernel`. -/
theorem laguerreKernel_def (α : ℝ) (n : ℕ) (x y : ℝ) :
    laguerreKernel α n x y = finiteRankKernel (fun k : Fin n ↦ laguerreEnsembleFunction α k) x y :=
  (rfl)

/-- The Laguerre kernel as a sum over $`k < n`. -/
theorem laguerreKernel_eq_sum (α : ℝ) (n : ℕ) (x y : ℝ) :
    laguerreKernel α n x y =
      ∑ k ∈ Finset.range n, laguerreEnsembleFunction α k x * laguerreEnsembleFunction α k y := by
  rw [laguerreKernel_def, finiteRankKernel_def]
  simp only [star_trivial]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ laguerreEnsembleFunction α k x *
    laguerreEnsembleFunction α k y) n

/-- The Laguerre kernel is symmetric. -/
theorem laguerreKernel_comm (α : ℝ) (n : ℕ) (x y : ℝ) :
    laguerreKernel α n x y = laguerreKernel α n y x := by
  simpa [laguerreKernel_def] using
    star_finiteRankKernel (fun k : Fin n ↦ laguerreEnsembleFunction α k) x y

/-- *The reproducing identity* of the Laguerre kernel:
$`\int_{(0, \infty)} K_n(x, z) K_n(z, y) dz = K_n(x, y)`. -/
theorem integral_laguerreKernel_mul_laguerreKernel (hα : -1 < α) (n : ℕ) (x y : ℝ) :
    ∫ z in Ioi 0, laguerreKernel α n x z * laguerreKernel α n z y = laguerreKernel α n x y := by
  simp_rw [laguerreKernel_def]
  exact integral_finiteRankKernel_mul_finiteRankKernel
    (fun k : Fin n ↦ memLp_two_laguerreEnsembleFunction hα k)
    (integral_laguerreEnsembleFunction_mul_star_laguerreEnsembleFunction hα) x y

/-- The Laguerre kernel fixes the Laguerre functions it is built from:
$`\int_{(0, \infty)} K_n(x, y) \varphi_k(y) dy = \varphi_k(x)` for $`k < n`. -/
theorem integral_laguerreKernel_mul_laguerreEnsembleFunction (hα : -1 < α) {k : ℕ} (hk : k < n)
    (x : ℝ) :
    ∫ y in Ioi 0, laguerreKernel α n x y * laguerreEnsembleFunction α k y =
      laguerreEnsembleFunction α k x := by
  simp_rw [laguerreKernel_def]
  exact integral_finiteRankKernel_mul_generator
    (fun k : Fin n ↦ memLp_two_laguerreEnsembleFunction hα k)
    (integral_laguerreEnsembleFunction_mul_star_laguerreEnsembleFunction hα) x ⟨k, hk⟩

/-- The diagonal of the Laguerre kernel integrates to the number of particles:
$`\int_{(0, \infty)} K_n(x, x) dx = n`. -/
theorem integral_laguerreKernel_self (hα : -1 < α) (n : ℕ) :
    ∫ x in Ioi 0, laguerreKernel α n x x = n := by
  simp_rw [laguerreKernel_def]
  simpa using integral_finiteRankKernel_self (ι := Fin n) fun i ↦ by
    simpa using integral_laguerreEnsembleFunction_mul_star_laguerreEnsembleFunction hα i i

/-- The Laguerre kernel of size $`n + 1` is the Christoffel–Darboux kernel of the Laguerre
polynomials for the Laguerre measure, times the square roots $`x^{\alpha / 2} e^{-x / 2}` of the
weight at both points. -/
theorem laguerreKernel_succ_eq_mul_cdKernel (hα : -1 < α) (n : ℕ) (x y : ℝ) :
    laguerreKernel α (n + 1) x y = x ^ (α / 2) * exp (-x / 2) * (y ^ (α / 2) * exp (-y / 2)) *
      OrthogonalPolynomials.cdKernel (laguerreMeasure α) (laguerre α) n x y := by
  rw [laguerreKernel_def]
  refine finiteRankKernel_eq_mul_cdKernel (g := fun z ↦ z ^ (α / 2) * exp (-z / 2))
    (fun k z ↦ ?_) x y
  rw [laguerreEnsembleFunction_def, OrthogonalPolynomials.normSq_laguerre hα, mul_assoc]

/-- *The Laguerre kernel of size one* is the rank-one kernel of the normalized weight:
$`K_1(x, y) = x^{\alpha / 2} e^{-x / 2} y^{\alpha / 2} e^{-y / 2} / \Gamma(\alpha + 1)`. -/
theorem laguerreKernel_one (hα : -1 < α) (x y : ℝ) :
    laguerreKernel α 1 x y =
      x ^ (α / 2) * exp (-x / 2) * (y ^ (α / 2) * exp (-y / 2)) / Gamma (α + 1) := by
  refine (laguerreKernel_succ_eq_mul_cdKernel hα 0 x y).trans ?_
  rw [OrthogonalPolynomials.cdKernel_zero, OrthogonalPolynomials.normSq_laguerre hα]
  simp only [laguerre_zero, eval_one, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, mul_one_div]

/-- {name}`TauCeti.Probability.laguerreKernel_one` in terms of the square root of the Laguerre
weight $`w(x) = x^{\alpha} e^{-x}` on $`[0, \infty)`:
$`K_1(x, y) = \sqrt{w}(x) \sqrt{w}(y) / \Gamma(\alpha + 1)`. -/
theorem laguerreKernel_one_eq_sqrt (hα : -1 < α) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    laguerreKernel α 1 x y = √(x ^ α * exp (-x)) * √(y ^ α * exp (-y)) / Gamma (α + 1) := by
  rw [laguerreKernel_one hα, sqrt_laguerreWeight hx, sqrt_laguerreWeight hy]

/-- *The Christoffel–Darboux formula for the Laguerre kernel*: for $`x \ne y`,
$`K_{n+1}(x, y) = -\frac{(n + 1)!}{\Gamma(n + \alpha + 1)} w(x)^{1 / 2} w(y)^{1 / 2} \frac{L_{n+1}^{(\alpha)}(x) L_n^{(\alpha)}(y) - L_n^{(\alpha)}(x) L_{n+1}^{(\alpha)}(y)}{x - y}`,
where $`w(x)^{1 / 2} = x^{\alpha / 2} e^{-x / 2}`. -/
theorem laguerreKernel_succ_of_ne (hα : -1 < α) (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    laguerreKernel α (n + 1) x y =
      -((n + 1)! / Gamma (n + α + 1)) * (x ^ (α / 2) * exp (-x / 2)) *
        (y ^ (α / 2) * exp (-y / 2)) *
        (((laguerre α (n + 1)).eval x * (laguerre α n).eval y -
          (laguerre α n).eval x * (laguerre α (n + 1)).eval y) / (x - y)) := by
  have hΓ : Gamma (n + α + 1) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hconst : (laguerre α n).leadingCoeff / (OrthogonalPolynomials.normSq (laguerreMeasure α)
      (laguerre α) n * (laguerre α (n + 1)).leadingCoeff) = -((n + 1)! / Gamma (n + α + 1)) := by
    rw [OrthogonalPolynomials.normSq_laguerre hα, leadingCoeff_laguerre, leadingCoeff_laguerre]
    simp only [map_div₀, map_mul, map_add, map_pow, map_neg, map_one, map_natCast, pow_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [laguerreKernel_succ_eq_mul_cdKernel hα, OrthogonalPolynomials.cdKernel_eq
    (OrthogonalPolynomials.isOrthogonalityMeasure_laguerreMeasure hα)
    (OrthogonalPolynomials.isOrthogonal_laguerre hα) n hxy, hconst]
  ring

/-! ### The determinantal density -/

/-- The normalization $`\prod_{k<n} k! \Gamma(k + \alpha + 1)` is positive. -/
private theorem prod_factorial_mul_gamma_pos (hα : -1 < α) (n : ℕ) :
    0 < ∏ i : Fin n, ((i : ℕ)! * Gamma ((i : ℕ) + α + 1)) :=
  Finset.prod_pos fun i _ ↦
    mul_pos (by positivity) (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i]))

/-- *The Laguerre unitary density is determinantal*: on $`[0, \infty)^n` the determinantal density
$`\det [\varphi_i(x_j)]^2 / n!` of the orthonormal Laguerre functions is the Laguerre weight
$`\prod_j x_j^{\alpha} e^{-x_j} \prod_{i<j} (x_i - x_j)^2` divided by
$`n! \prod_{k<n} k! \Gamma(k + \alpha + 1)`. -/
theorem determinantalDensity_laguerreEnsembleFunction (hα : -1 < α) {x : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j) :
    determinantalDensity (fun k : Fin n ↦ laguerreEnsembleFunction α k) x =
      (∏ j, x j ^ α * exp (-x j)) * det (vandermonde x) ^ 2 /
        (n ! * ∏ i : Fin n, ((i : ℕ)! * Gamma ((i : ℕ) + α + 1))) := by
  have hc (i : ℕ) :
      √(Gamma (i + α + 1) / i !) ^ 2 / (laguerre α i).coeff i ^ 2 = i ! * Gamma (i + α + 1) := by
    have hΓ : 0 < Gamma (i + α + 1) := Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have hf : (0 : ℝ) < i ! := by positivity
    have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    rw [sq_sqrt (div_nonneg hΓ.le hf.le), coeff_laguerre_self]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast, div_pow, hsq]
    field_simp
  have hg (j : Fin n) : (x j ^ (α / 2) * exp (-x j / 2)) ^ 2 = x j ^ α * exp (-x j) := by
    rw [← sqrt_laguerreWeight (hx j), sq_sqrt (by have := hx j; positivity)]
  have hf (i : Fin n) (y : ℝ) : laguerreEnsembleFunction α i y = (laguerre α i).eval y *
      (y ^ (α / 2) * exp (-y / 2)) / √(Gamma ((i : ℕ) + α + 1) / (i : ℕ)!) := by
    rw [laguerreEnsembleFunction_def, mul_assoc]
  rw [determinantalDensity_of_eq_eval_mul_div (fun i ↦ natDegree_laguerre_le α i) hf]
  simp only [Real.norm_eq_abs, sq_abs, hg, hc]

/-- The kernel determinants of the Laguerre kernel: on $`[0, \infty)^n`,
$`\det [K_n(x_i, x_j)] = \prod_j x_j^{\alpha} e^{-x_j} \prod_{i<j} (x_i - x_j)^2 / \prod_{k<n} k! \Gamma(k + \alpha + 1)`.
-/
theorem det_laguerreKernel (hα : -1 < α) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    det (Matrix.of fun i j ↦ laguerreKernel α n (x i) (x j)) =
      (∏ j, x j ^ α * exp (-x j)) * det (vandermonde x) ^ 2 /
        ∏ i : Fin n, ((i : ℕ)! * Gamma ((i : ℕ) + α + 1)) := by
  simp only [laguerreKernel_def]
  rw [det_finiteRankKernel_eq_factorial_mul_determinantalDensity, RCLike.ofReal_real_eq_id, id,
    determinantalDensity_laguerreEnsembleFunction hα hx, Fintype.card_fin, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity)]

/-! ### The Laguerre–Selberg integral and the ensemble -/

/-- *The Laguerre–Selberg integral at $`\beta = 2`*: for $`-1 < \alpha`,
$`\int_{(0, \infty)^n} \prod_j x_j^{\alpha} e^{-x_j} \prod_{i<j} (x_i - x_j)^2 dx = n! \prod_{k<n} k! \Gamma(k + \alpha + 1)`.
-/
theorem integral_laguerreWeight_mul_det_vandermonde_sq (hα : -1 < α) (n : ℕ) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ),
        (∏ j, x j ^ α * exp (-x j)) * det (vandermonde x) ^ 2 =
      n ! * ∏ i : Fin n, ((i : ℕ)! * Gamma ((i : ℕ) + α + 1)) := by
  have h := integral_determinantalDensity (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun k : Fin n ↦ memLp_two_laguerreEnsembleFunction hα k)
    (integral_laguerreEnsembleFunction_mul_star_laguerreEnsembleFunction hα)
  rw [← Measure.restrict_pi_pi, ← volume_pi, setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    fun x hx ↦ determinantalDensity_laguerreEnsembleFunction hα fun j ↦ (hx j trivial).le,
    integral_div] at h
  have hΓ := prod_factorial_mul_gamma_pos hα n
  exact (div_eq_one_iff_eq (by positivity)).mp h

/-- *The Laguerre unitary ensemble is determinantal*: the labelled determinantal ensemble of the
orthonormal Laguerre functions $`\varphi_k`, $`k < n`, with reference measure Lebesgue measure on
$`(0, \infty)`, is the measure on $`(0, \infty)^n` with density
$`\prod_j x_j^{\alpha} e^{-x_j} \prod_{i<j} (x_i - x_j)^2 / (n! \prod_{k<n} k! \Gamma(k + \alpha + 1))`
against Lebesgue measure. -/
theorem determinantalEnsemble_laguerreEnsembleFunction (hα : -1 < α) (n : ℕ) :
    determinantalEnsemble (volume.restrict (Ioi 0))
        (fun k : Fin n ↦ laguerreEnsembleFunction α k) =
      (volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ))).withDensity fun x ↦
        ENNReal.ofReal ((∏ j, x j ^ α * exp (-x j)) * det (vandermonde x) ^ 2 /
          (n ! * ∏ i : Fin n, ((i : ℕ)! * Gamma ((i : ℕ) + α + 1)))) := by
  rw [determinantalEnsemble_def, ← Measure.restrict_pi_pi, ← volume_pi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
  rw [determinantalDensity_laguerreEnsembleFunction hα fun j ↦ (hx j trivial).le]

/-- *Gap probabilities of the Laguerre unitary ensemble*: no particle lies in the window {lean}`B`
with probability $`\det (I - [\int_{B \cap (0, \infty)} \varphi_i \varphi_j])`, a determinant of
size {lean}`n`. -/
theorem measureReal_determinantalEnsemble_laguerreEnsembleFunction_particleCount_eq_zero
    (hα : -1 < α) (n : ℕ) {B : Set ℝ} (hB : NullMeasurableSet B (volume.restrict (Ioi 0))) :
    (determinantalEnsemble (volume.restrict (Ioi 0))
        (fun k : Fin n ↦ laguerreEnsembleFunction α k)).real {x | particleCount x B = 0} =
      det (1 - Matrix.of fun i j : Fin n ↦ ∫ x in B ∩ Ioi 0,
        laguerreEnsembleFunction α i x * laguerreEnsembleFunction α j x) := by
  simpa [Measure.restrict_restrict' measurableSet_Ioi] using
    measureReal_determinantalEnsemble_particleCount_eq_zero
      (fun k : Fin n ↦ memLp_two_laguerreEnsembleFunction hα k)
      (integral_laguerreEnsembleFunction_mul_star_laguerreEnsembleFunction hα) hB

end TauCeti.Probability
