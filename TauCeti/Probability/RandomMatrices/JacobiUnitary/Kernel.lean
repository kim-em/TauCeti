/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Count
public import TauCeti.Probability.Determinantal.PolynomialEnsemble
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.SpecialFunctions.Jacobi.HilbertBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the Jacobi unitary ensemble

The Jacobi unitary ensemble of size $`n` with parameters $`\alpha, \beta > -1` is the law on
$`(-1, 1)^n` with density proportional to
$`\prod_i (1 - x_i)^{\alpha} (1 + x_i)^{\beta} \prod_{i<j} (x_i - x_j)^2` (Forrester, Chapter 3).
Its correlation kernel is built from the orthonormal Jacobi functions

$`\psi_k(x) = P_k^{(\alpha,\beta)}(x) \sqrt{(1 - x)^{\alpha} (1 + x)^{\beta}} / \sqrt{h_k}`,

where {forward_lean}`hₖ = Polynomial.jacobiNormSq α β k` is the squared norm of the Jacobi
polynomial $`P_k^{(\alpha,\beta)}`. These functions are orthonormal in $`L^2((-1, 1))` for Lebesgue
measure by the Jacobi orthogonality relation (DLMF 18.2.1 with Table 18.3.1). The kernel
$`K_n(x, y) = \sum_{k<n} \psi_k(x) \psi_k(y)` reproduces itself and has trace $`n`. Writing
$`\mathcal{l}_k` for the leading coefficient of $`P_k^{(\alpha,\beta)}`, the determinantal density
$`\det [\psi_i(x_j)]^2 / n!` is the Jacobi weight divided by $`n! \prod_{k<n} h_k / \mathcal{l}_k^2`
({name}`TauCeti.determinantalDensity_of_eq_eval_mul_div`), and the normalization of a finite
determinantal ensemble evaluates Selberg's integral in the unitary case (Dyson index 2), in its
Jacobi form:

$`\int_{(-1, 1)^n} \prod_i (1 - x_i)^{\alpha} (1 + x_i)^{\beta} \prod_{i<j} (x_i - x_j)^2 \, dx = n! \prod_{k<n} h_k / \ell_k^2`.

The development parallels the Hermite kernel
{name (scope := "TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal")}`TauCeti.Probability.hermiteKernel`
of the Gaussian unitary ensemble in
{module -checked}`TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal`.

## Main definitions

* {forward_lean}`TauCeti.Probability.jacobiEnsembleFunction α β k`: the orthonormal Jacobi function
  $`\psi_k`.
* {forward_lean}`TauCeti.Probability.jacobiKernel α β n`: the Jacobi kernel
  $`\sum_{k<n} \psi_k(x) \psi_k(y)`.

## Main results

* {forward}`TauCeti.Probability.integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction`: for
  $`-1 < \alpha` and $`-1 < \beta` the functions $`\psi_k` are orthonormal in $`L^2((-1, 1))`.
* {forward}`TauCeti.Probability.integral_jacobiKernel_mul_jacobiKernel` and
  {forward}`TauCeti.Probability.integral_jacobiKernel_mul_jacobiEnsembleFunction`: the kernel
  reproduces itself and fixes each $`\psi_k`, $`k < n`.
* {forward}`TauCeti.Probability.integral_jacobiKernel_self`: $`\int_{(-1, 1)} K_n(x, x) dx = n`.
* {forward}`TauCeti.Probability.jacobiKernel_succ_eq_mul_cdKernel` and
  {forward}`TauCeti.Probability.jacobiKernel_succ_of_ne`: the kernel is the Christoffel–Darboux
  kernel of the Jacobi polynomials between square roots of the weight, and its closed form for
  $`x \ne y`.
* {forward}`TauCeti.Probability.jacobiKernel_one`: at $`n = 1`,
  $`K_1(x, y) = w(x)^{1 / 2} w(y)^{1 / 2} / h_0` for the weight
  $`w(x) = (1 - x)^{\alpha} (1 + x)^{\beta}` and its total mass $`h_0`.
* {forward}`TauCeti.Probability.determinantalDensity_jacobiEnsembleFunction` and
  {forward}`TauCeti.Probability.det_jacobiKernel`: on $`[-1, 1]^n` the determinantal density is
  $`\prod_j w(x_j) \prod_{i<j} (x_i - x_j)^2 / (n! \prod_{k<n} h_k / \ell_k^2)`, and the kernel
  determinant $`\det [K_n(x_i, x_j)]` is $`n!` times it.
* {forward}`TauCeti.Probability.integral_prod_one_sub_rpow_mul_one_add_rpow_mul_det_vandermonde_sq`:
  Selberg's integral in the unitary case (Dyson index 2), in its Jacobi form.
* {forward}`TauCeti.Probability.determinantalEnsemble_jacobiEnsembleFunction`: the determinantal
  ensemble of the $`\psi_k` is Lebesgue measure on $`(-1, 1)^n` weighted by the normalized density.
* {forward (full := TauCeti.Probability.measureReal_determinantalEnsemble_jacobiEnsembleFunction_particleCount_eq_zero)}`measureReal_determinantalEnsemble_jacobiEnsembleFunction_particleCount_eq_zero`:
  the probability that no particle lies in $`B` is
  $`\det (I - [\int_{B \cap (-1, 1)} \psi_i \psi_j])`.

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

variable {α β : ℝ} {n : ℕ}

/-! ### The orthonormal Jacobi functions -/

/-- The {lean}`k`th *orthonormal Jacobi function* with parameters {lean}`α` and {lean}`β`,
$`\psi_k(x) = P_k^{(\alpha,\beta)}(x) \sqrt{(1 - x)^{\alpha} (1 + x)^{\beta}} / \sqrt{h_k}` for the
squared norm {forward_lean}`hₖ = Polynomial.jacobiNormSq α β k`. For $`-1 < \alpha` and
$`-1 < \beta` these functions are orthonormal in $`L^2((-1, 1))` for Lebesgue measure
({forward}`TauCeti.Probability.integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction`); only
their values on $`(-1, 1)` matter for the ensemble. -/
def jacobiEnsembleFunction (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (jacobi α β k).eval x * √((1 - x) ^ α * (1 + x) ^ β) / √(jacobiNormSq α β k)

/-- Defining formula for {name}`TauCeti.Probability.jacobiEnsembleFunction`. -/
theorem jacobiEnsembleFunction_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    jacobiEnsembleFunction α β k x =
      (jacobi α β k).eval x * √((1 - x) ^ α * (1 + x) ^ β) / √(jacobiNormSq α β k) :=
  (rfl)

/-- The orthonormal Jacobi functions are square integrable on $`(-1, 1)`. -/
theorem memLp_two_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    MemLp (jacobiEnsembleFunction α β k) 2 (volume.restrict (Ioo (-1) 1)) := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_jacobiFunction (𝕜 := ℝ) hα hβ
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← jacobiEnsembleFunction_def] at hb
  exact (Lp.memLp (b k)).ae_eq (hb k)

/-- *Orthonormality* of the Jacobi functions: for $`-1 < \alpha` and $`-1 < \beta`,
$`\int_{(-1, 1)} \psi_i \psi_j = \begin{cases} 1 & i = j \\ 0 & i \ne j \end{cases}`. -/
theorem integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β)
    (i j : ℕ) :
    ∫ x in Ioo (-1) 1, jacobiEnsembleFunction α β i x * jacobiEnsembleFunction α β j x =
      if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_jacobiFunction (𝕜 := ℝ) hα hβ
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← jacobiEnsembleFunction_def] at hb
  rw [← orthonormal_iff_ite.mp b.orthonormal i j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hb i, hb j] with x hi hj
  simp [hi, hj, mul_comm]

/-- Orthonormality of the first {lean}`n` Jacobi functions, in the form taken by the determinantal
ensemble API. -/
private theorem integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction (hα : -1 < α)
    (hβ : -1 < β) (i j : Fin n) :
    ∫ x in Ioo (-1) 1, jacobiEnsembleFunction α β i x * star (jacobiEnsembleFunction α β j x) =
      if i = j then 1 else 0 := by
  simp [integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction hα hβ, Fin.val_inj]

/-! ### The Jacobi kernel -/

/-- The *Jacobi kernel* of size {lean}`n` with parameters {lean}`α` and {lean}`β`,
$`K_n(x, y) = \sum_{k<n} \psi_k(x) \psi_k(y)` for the orthonormal Jacobi functions
{forward_lean}`ψₖ = TauCeti.Probability.jacobiEnsembleFunction α β k`. For $`-1 < \alpha` and
$`-1 < \beta` it reproduces itself in $`L^2((-1, 1))`, and it is the correlation kernel of the
Jacobi unitary ensemble with reference measure Lebesgue measure on $`(-1, 1)`. -/
def jacobiKernel (α β : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  finiteRankKernel (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x y

/-- Defining formula for {name}`TauCeti.Probability.jacobiKernel`. -/
theorem jacobiKernel_def (α β : ℝ) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β n x y = finiteRankKernel (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x y :=
  (rfl)

/-- The Jacobi kernel as a sum over $`k < n`. -/
theorem jacobiKernel_eq_sum (α β : ℝ) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β n x y =
      ∑ k ∈ Finset.range n, jacobiEnsembleFunction α β k x * jacobiEnsembleFunction α β k y := by
  rw [jacobiKernel_def, finiteRankKernel_def]
  simp only [star_trivial]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ jacobiEnsembleFunction α β k x *
    jacobiEnsembleFunction α β k y) n

/-- The Jacobi kernel is symmetric. -/
theorem jacobiKernel_comm (α β : ℝ) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β n x y = jacobiKernel α β n y x := by
  simpa [jacobiKernel_def] using
    star_finiteRankKernel (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x y

/-- *The reproducing identity* of the Jacobi kernel:
$`\int_{(-1, 1)} K_n(x, z) K_n(z, y) dz = K_n(x, y)`. -/
theorem integral_jacobiKernel_mul_jacobiKernel (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (x y : ℝ) :
    ∫ z in Ioo (-1) 1, jacobiKernel α β n x z * jacobiKernel α β n z y =
      jacobiKernel α β n x y := by
  simp_rw [jacobiKernel_def]
  exact integral_finiteRankKernel_mul_finiteRankKernel
    (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
    (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ) x y

/-- The Jacobi kernel fixes the Jacobi functions it is built from:
$`\int_{(-1, 1)} K_n(x, y) \psi_k(y) dy = \psi_k(x)` for $`k < n`. -/
theorem integral_jacobiKernel_mul_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β) {k : ℕ}
    (hk : k < n) (x : ℝ) :
    ∫ y in Ioo (-1) 1, jacobiKernel α β n x y * jacobiEnsembleFunction α β k y =
      jacobiEnsembleFunction α β k x := by
  simp_rw [jacobiKernel_def]
  exact integral_finiteRankKernel_mul_generator
    (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
    (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ) x ⟨k, hk⟩

/-- The diagonal of the Jacobi kernel integrates to the number of particles:
$`\int_{(-1, 1)} K_n(x, x) dx = n`. -/
theorem integral_jacobiKernel_self (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x in Ioo (-1) 1, jacobiKernel α β n x x = n := by
  simp_rw [jacobiKernel_def]
  simpa using integral_finiteRankKernel_self (ι := Fin n) fun i ↦ by
    simpa using integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ i i

/-- The Jacobi kernel of size $`n + 1` is the Christoffel–Darboux kernel of the Jacobi
polynomials for the Jacobi measure, times the square roots of the weight at both points. -/
theorem jacobiKernel_succ_eq_mul_cdKernel (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β (n + 1) x y =
      √((1 - x) ^ α * (1 + x) ^ β) * √((1 - y) ^ α * (1 + y) ^ β) *
        OrthogonalPolynomials.cdKernel (jacobiMeasure α β) (jacobi α β) n x y := by
  rw [jacobiKernel_def]
  refine finiteRankKernel_eq_mul_cdKernel (g := fun z ↦ √((1 - z) ^ α * (1 + z) ^ β))
    (fun k z ↦ ?_) x y
  rw [jacobiEnsembleFunction_def, OrthogonalPolynomials.normSq_jacobi hα hβ]

/-- *The Jacobi kernel of size one* is the rank-one kernel of the normalized weight:
$`K_1(x, y) = \sqrt{w}(x) \sqrt{w}(y) / h_0` for the Jacobi weight
$`w(x) = (1 - x)^{\alpha} (1 + x)^{\beta}` and its total mass
{forward_lean}`h₀ = Polynomial.jacobiNormSq α β 0` ({name}`Polynomial.jacobiNormSq_zero`). -/
theorem jacobiKernel_one (hα : -1 < α) (hβ : -1 < β) (x y : ℝ) :
    jacobiKernel α β 1 x y =
      √((1 - x) ^ α * (1 + x) ^ β) * √((1 - y) ^ α * (1 + y) ^ β) / jacobiNormSq α β 0 := by
  refine (jacobiKernel_succ_eq_mul_cdKernel hα hβ 0 x y).trans ?_
  rw [OrthogonalPolynomials.cdKernel_zero, OrthogonalPolynomials.normSq_jacobi hα hβ, jacobi_zero,
    eval_one, eval_one, one_mul, mul_one_div]

/-- *The Christoffel–Darboux formula for the Jacobi kernel*: for $`x \ne y`,
$`K_{n+1}(x, y) = \frac{\ell_n}{h_n \ell_{n+1}} \sqrt{w(x)} \sqrt{w(y)} \, \frac{P_{n+1}^{(\alpha,\beta)}(x) P_n^{(\alpha,\beta)}(y) - P_n^{(\alpha,\beta)}(x) P_{n+1}^{(\alpha,\beta)}(y)}{x - y}`,
where $`\mathcal{l}_k` is the leading coefficient and $`h_k` the squared norm of
$`P_k^{(\alpha,\beta)}`. -/
theorem jacobiKernel_succ_of_ne (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    jacobiKernel α β (n + 1) x y =
      (jacobi α β n).leadingCoeff / (jacobiNormSq α β n * (jacobi α β (n + 1)).leadingCoeff) *
        √((1 - x) ^ α * (1 + x) ^ β) * √((1 - y) ^ α * (1 + y) ^ β) *
        (((jacobi α β (n + 1)).eval x * (jacobi α β n).eval y -
          (jacobi α β n).eval x * (jacobi α β (n + 1)).eval y) / (x - y)) := by
  rw [jacobiKernel_succ_eq_mul_cdKernel hα hβ, OrthogonalPolynomials.cdKernel_eq
    (OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure hα hβ)
    (OrthogonalPolynomials.isOrthogonal_jacobi hα hβ) n hxy,
    OrthogonalPolynomials.normSq_jacobi hα hβ]
  ring

/-! ### The determinantal density -/

/-- For $`-1 < \alpha` and $`-1 < \beta` the normalization $`h_k / \mathcal{l}_k^2` is positive. -/
private theorem jacobiNormSq_div_leadingCoeff_sq_pos (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    0 < jacobiNormSq α β k / (jacobi α β k).leadingCoeff ^ 2 := by
  have hc : (jacobi α β k).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 ((OrthogonalPolynomials.isOrthogonal_jacobi hα hβ).ne_zero k)
  exact div_pos (jacobiNormSq_pos hα hβ k) (by positivity)

/-- The normalization $`\prod_{k<n} h_k / \mathcal{l}_k^2` is positive. -/
private theorem prod_jacobiNormSq_div_leadingCoeff_sq_pos (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2 :=
  Finset.prod_pos fun i _ ↦ jacobiNormSq_div_leadingCoeff_sq_pos hα hβ i

/-- *The Jacobi unitary density is determinantal*: on $`[-1, 1]^n` the determinantal density
$`\det [\psi_i(x_j)]^2 / n!` of the orthonormal Jacobi functions is the Jacobi weight
$`\prod_j (1 - x_j)^{\alpha} (1 + x_j)^{\beta} \prod_{i<j} (x_i - x_j)^2` divided by
$`n! \prod_{k<n} h_k / \mathcal{l}_k^2`, where $`h_k` is the squared norm and $`\mathcal{l}_k` the
leading coefficient of $`P_k^{(\alpha,\beta)}`. -/
theorem determinantalDensity_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Icc (-1) 1) :
    determinantalDensity (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x =
      (∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 /
        (n ! * ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2) := by
  have hg (j : Fin n) :
      √((1 - x j) ^ α * (1 + x j) ^ β) ^ 2 = (1 - x j) ^ α * (1 + x j) ^ β := by
    have h1 : 0 ≤ 1 - x j := by linarith [(hx j).2]
    have h2 : 0 ≤ 1 + x j := by linarith [(hx j).1]
    exact sq_sqrt (mul_nonneg (rpow_nonneg h1 α) (rpow_nonneg h2 β))
  rw [determinantalDensity_of_eq_eval_mul_div (fun i ↦ natDegree_jacobi_le α β i)
    fun i y ↦ jacobiEnsembleFunction_def α β i y]
  simp only [Real.norm_eq_abs, sq_abs, hg, sq_sqrt (jacobiNormSq_pos hα hβ _).le,
    (OrthogonalPolynomials.isOrthogonal_jacobi hα hβ).coeff_self]

/-- The kernel determinants of the Jacobi kernel: on $`[-1, 1]^n`,
$`\det [K_n(x_i, x_j)] = \prod_j (1 - x_j)^{\alpha} (1 + x_j)^{\beta} \prod_{i<j} (x_i - x_j)^2 / \prod_{k<n} h_k / \ell_k^2`.
-/
theorem det_jacobiKernel (hα : -1 < α) (hβ : -1 < β) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Icc (-1) 1) :
    det (Matrix.of fun i j ↦ jacobiKernel α β n (x i) (x j)) =
      (∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 /
        ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2 := by
  simp only [jacobiKernel_def]
  rw [det_finiteRankKernel_eq_factorial_mul_determinantalDensity, RCLike.ofReal_real_eq_id, id,
    determinantalDensity_jacobiEnsembleFunction hα hβ hx, Fintype.card_fin, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity)]

/-! ### Selberg's integral and the ensemble -/

/-- *Selberg's integral in the unitary case (Dyson index 2), Jacobi form*: for $`-1 < \alpha` and
$`-1 < \beta`,
$`\int_{(-1, 1)^n} \prod_j (1 - x_j)^{\alpha} (1 + x_j)^{\beta} \prod_{i<j} (x_i - x_j)^2 \, dx = n! \prod_{k<n} h_k / \ell_k^2`,
where $`h_k` is the squared norm and $`\mathcal{l}_k` the leading coefficient of
$`P_k^{(\alpha,\beta)}`.
-/
theorem integral_prod_one_sub_rpow_mul_one_add_rpow_mul_det_vandermonde_sq (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo (-1 : ℝ) 1,
        (∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 =
      n ! * ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2 := by
  have h := integral_determinantalDensity (μ := volume.restrict (Ioo (-1 : ℝ) 1))
    (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
    (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ)
  rw [← Measure.restrict_pi_pi, ← volume_pi, setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    fun x hx ↦ determinantalDensity_jacobiEnsembleFunction hα hβ fun j ↦
      Ioo_subset_Icc_self (hx j trivial),
    integral_div] at h
  have hZ := prod_jacobiNormSq_div_leadingCoeff_sq_pos hα hβ n
  exact (div_eq_one_iff_eq (by positivity)).mp h

/-- *The Jacobi unitary ensemble is determinantal*: the labelled determinantal ensemble of the
orthonormal Jacobi functions $`\psi_k`, $`k < n`, with reference measure Lebesgue measure on
$`(-1, 1)`, is the measure on $`(-1, 1)^n` with density
$`\prod_j (1 - x_j)^{\alpha} (1 + x_j)^{\beta} \prod_{i<j} (x_i - x_j)^2 / (n! \prod_{k<n} h_k / \ell_k^2)`
against Lebesgue measure.
-/
theorem determinantalEnsemble_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    determinantalEnsemble (volume.restrict (Ioo (-1) 1))
        (fun k : Fin n ↦ jacobiEnsembleFunction α β k) =
      (volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioo (-1 : ℝ) 1)).withDensity fun x ↦
        ENNReal.ofReal ((∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 /
          (n ! * ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2)) := by
  rw [determinantalEnsemble_def, ← Measure.restrict_pi_pi, ← volume_pi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with x hx
  rw [determinantalDensity_jacobiEnsembleFunction hα hβ fun j ↦
    Ioo_subset_Icc_self (hx j trivial)]

/-- *Gap probabilities of the Jacobi unitary ensemble*: no particle lies in the window {lean}`B`
with probability $`\det (I - [\int_{B \cap (-1, 1)} \psi_i \psi_j])`, a determinant of size
{lean}`n`. -/
theorem measureReal_determinantalEnsemble_jacobiEnsembleFunction_particleCount_eq_zero
    (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {B : Set ℝ}
    (hB : NullMeasurableSet B (volume.restrict (Ioo (-1) 1))) :
    (determinantalEnsemble (volume.restrict (Ioo (-1) 1))
        (fun k : Fin n ↦ jacobiEnsembleFunction α β k)).real {x | particleCount x B = 0} =
      det (1 - Matrix.of fun i j : Fin n ↦ ∫ x in B ∩ Ioo (-1) 1,
        jacobiEnsembleFunction α β i x * jacobiEnsembleFunction α β j x) := by
  simpa [Measure.restrict_restrict' measurableSet_Ioo] using
    measureReal_determinantalEnsemble_particleCount_eq_zero
      (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
      (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ) hB

end TauCeti.Probability
