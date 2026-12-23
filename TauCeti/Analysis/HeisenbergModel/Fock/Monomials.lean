/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Bargmann
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.EntireDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# The monomials in the Gaussian $`L^2` space of entire functions

Write $`|z|^2 = \sum_i \|z_i\|^2` on $`\iota \to \mathbb{C}`, $`\mu = \pi^{-|\iota|} dz`
({name}`TauCeti.Fock.measure`), and let $`\mathcal{B}` be the space of entire functions $`F` on
$`\iota \to \mathbb{C}` with
$`\|F\|_{\mathcal{B}}^2 = \int |F(z)|^2 \exp(-|z|^2) \, d\mu(z) < \infty`. For a multi-index
$`\alpha`, a finitely supported function $`\iota \to \mathbb{N}`, write
$`z^{\alpha} = \prod_i z_i^{\alpha_i}` and $`\alpha! = \prod_i (\alpha_i)!`. This file shows that
the monomials are an orthogonal family in $`\mathcal{B}` with
$`\|z^{\alpha}\|_{\mathcal{B}}^2 = \alpha!`, and that it is complete: the polynomials are dense in
$`\mathcal{B}`, and an entire function of $`\mathcal{B}` orthogonal to every monomial is zero. So
the normalised monomials $`(\alpha!)^{-1/2} z^{\alpha}` are orthonormal and complete.

All three statements are read off the Fock space $`\mathcal{F}(\varepsilon)` through the Bargmann
map $`\mathfrak{b}` ({name}`TauCeti.Fock.bargmann`), which sends the polynomial vector $`v_P` to
$`P`, turns the inner product of $`\mathcal{F}(\varepsilon)` into the pairing
$`\int \operatorname{conj}(F(z)) \, G(z) \exp(-|z|^2) \, d\mu(z)`, and maps
$`\mathcal{F}(\varepsilon)` onto the entire functions with
$`\|F\|_1 = \int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z) < \infty`, with
$`\|F\|_{\mathcal{B}} \le \|F\|_1`.

* _Orthogonality_ is the Fischer pairing of monomial vectors
  ({name}`TauCeti.Fock.innerSL_polyVector_monomial`).
* _Density._ An entire $`F \in \mathcal{B}` is close in $`\mathcal{B}` to an entire $`G` with
  $`\|G\|_1 < \infty` ({name}`TauCeti.exists_integrable_norm_mul_exp_and_integral_norm_sub_sq_lt`),
  and $`G = \mathfrak{b} v` is close to a polynomial for $`\|\cdot\|_1`, hence for
  $`\|\cdot\|_{\mathcal{B}}`, because the polynomial vectors are dense in
  $`\mathcal{F}(\varepsilon)` ({name}`TauCeti.Fock.denseRange_polyVector`).
* _Completeness._ If $`F \in \mathcal{B}` is orthogonal to every monomial, it is orthogonal to every
  polynomial $`P`, so
  $`\|F\|_{\mathcal{B}}^2 = \int \operatorname{conj}(F - P) \, F \exp(-|z|^2) \, d\mu \le \|F - P\|_{\mathcal{B}}^2 + \|F\|_{\mathcal{B}}^2 / 4`.
  Density makes the first term small, so $`\|F\|_{\mathcal{B}} = 0`, and $`F = 0` because it is
  continuous.

## Main results

* {forward}`MvPolynomial.integrable_norm_eval_sq_mul_exp`: the polynomials lie in $`\mathcal{B}`.
* {forward}`Finsupp.integral_conj_eval_monomial_mul_eval_monomial_mul_exp`: the monomials are
  orthogonal in $`\mathcal{B}`, with $`\|z^{\alpha}\|_{\mathcal{B}}^2 = \alpha!`.
* {forward}`TauCeti.Fock.exists_integral_norm_sub_eval_sq_mul_exp_lt`: the polynomials are dense in
  $`\mathcal{B}`.
* {forward}`TauCeti.Fock.eq_zero_of_forall_integral_conj_eval_monomial_mul_mul_exp_eq_zero`: an
  entire function of $`\mathcal{B}` orthogonal to every monomial is zero.
-/

public noncomputable section

open MeasureTheory Complex MvPolynomial
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-! ### The polynomials in the Gaussian $`L^2` space -/

namespace MvPolynomial

open TauCeti.Fock

/-- *The polynomials lie in the Gaussian $`L^2` space*: $`|P(z)|^2 \exp(-|z|^2)` is integrable for
$`\mu = \pi^{-|\iota|} dz`. -/
theorem integrable_norm_eval_sq_mul_exp (P : MvPolynomial ι ℂ) :
    Integrable (fun z ↦ ‖eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι) := by
  classical
  simpa using integrable_norm_bargmann_sq_mul_exp (polyVector (1 : ι → ℤˣ) P)

end MvPolynomial

/-! ### Orthogonality -/

namespace Finsupp

open TauCeti.Fock

/-- *The monomials are orthogonal in the Gaussian $`L^2` space*:
$`\int \operatorname{conj}(z^{\alpha}) \, z^{\beta} \exp(-|z|^2) \, d\mu(z)` is
$`\alpha! = \prod_i (\alpha_i)!` if $`\alpha = \beta` and $`0` otherwise, for
$`\mu = \pi^{-|\iota|} dz`. -/
theorem integral_conj_eval_monomial_mul_eval_monomial_mul_exp [DecidableEq ι]
    (α β : ι →₀ ℕ) :
    ∫ z, conj (eval z (monomial α 1)) * eval z (monomial β 1) *
        Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι =
      if α = β then α.prod fun _ n ↦ (n.factorial : ℂ) else 0 := by
  have h := innerSL_eq_integral_bargmann (polyVector (1 : ι → ℤˣ) (monomial α 1))
    (polyVector 1 (monomial β 1))
  simp only [bargmann_polyVector] at h
  rw [← h, innerSL_polyVector_monomial]

end Finsupp

namespace TauCeti.Fock

/-! ### Density of the polynomials -/

/-- *The polynomials are dense in the Gaussian $`L^2` space of entire functions.* Let {lean}`F` be
an entire function on $`\iota \to \mathbb{C}` with
$`\int |F(z)|^2 \exp(-|z|^2) \, d\mu(z) < \infty`, for $`\mu = \pi^{-|\iota|} dz`. For every
$`\delta > 0` there is a polynomial $`P` such that $`|F(z) - P(z)|^2 \exp(-|z|^2)` is integrable and
$`\int |F(z) - P(z)|^2 \exp(-|z|^2) \, d\mu(z) < \delta`. -/
theorem exists_integral_norm_sub_eval_sq_mul_exp_lt {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h2 : Integrable (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial ι ℂ,
      Integrable (fun z ↦ ‖F z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι) ∧
      ∫ z, ‖F z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι < δ := by
  classical
  -- An entire `G` with `‖G‖₁ < ∞` and `‖F - G‖²_ℬ < δ / 4`.
  obtain ⟨G, hG, hG1, hFG2, hFG⟩ := exists_integrable_norm_mul_exp_and_integral_norm_sub_sq_lt hF
    (integrable_measure_iff.1 h2) (by positivity : 0 < δ / 4)
  rw [← measure_def] at hFG
  -- A polynomial vector within `√(δ / 4)` of the Fock vector `v` of `G`, so `‖G - P‖²_ℬ < δ / 4`.
  set v := ofEntire (1 : ι → ℤˣ) hG (integrable_measure_iff.2 hG1)
  obtain ⟨P, hP⟩ := denseRange_polyVector.exists_dist_lt v
    (Real.sqrt_pos.2 (by positivity : 0 < δ / 4))
  have hb (z : ι → ℂ) : bargmann 1 (v - polyVector 1 P) z = G z - eval z P := by
    simp [v]
  have hGP2 := integrable_norm_bargmann_sq_mul_exp (v - polyVector 1 P)
  have hGP := (integral_norm_bargmann_sq_mul_exp_le (v - polyVector 1 P)).trans_lt
    ((Real.lt_sqrt (norm_nonneg _)).1 (by rwa [← dist_eq_norm]))
  simp only [hb] at hGP2 hGP
  -- `|F - P|² ≤ 2 |F - G|² + 2 |G - P|²`.
  have hle (z : ι → ℂ) : ‖F z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ≤
      2 * (‖F z - G z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) +
        2 * (‖G z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right (norm_sub_sq_le_two_mul (F z) (eval z P) (G z))
      (Real.exp_pos (-∑ i, ‖z i‖ ^ 2)).le
    rw [norm_sub_rev (eval z P)] at h
    linarith
  have hsum := ((integrable_measure_iff.2 hFG2).const_mul 2).add (hGP2.const_mul 2)
  have hFP : Integrable (fun z ↦ ‖F z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2))
      (measure ι) := by
    have := hF.continuous
    have := continuous_eval P
    refine hsum.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle z
  refine ⟨P, hFP, (integral_mono hFP hsum hle).trans_lt ?_⟩
  rw [integral_add' ((integrable_measure_iff.2 hFG2).const_mul 2) (hGP2.const_mul 2),
    integral_const_mul, integral_const_mul]
  linarith

/-! ### Completeness of the monomials -/

/-- For {lean}`f` and {lean}`g` with $`|f|^2 \exp(-|z|^2)` and $`|g|^2 \exp(-|z|^2)` integrable,
$`\operatorname{conj}(f(z)) \, g(z) \exp(-|z|^2)` is integrable. -/
private theorem integrable_conj_mul_mul_exp {f g : (ι → ℂ) → ℂ}
    (hf : AEStronglyMeasurable f (measure ι)) (hg : AEStronglyMeasurable g (measure ι))
    (hf2 : Integrable (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι))
    (hg2 : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι)) :
    Integrable (fun z ↦ conj (f z) * g z * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι) := by
  refine (hf2.add hg2).mono' (((Complex.continuous_conj.comp_aestronglyMeasurable hf).mul
    hg).mul (Continuous.aestronglyMeasurable (by fun_prop))) (.of_forall fun z ↦ ?_)
  have hw := (Real.exp_pos (-∑ i, ‖z i‖ ^ 2)).le
  have h := mul_le_mul_of_nonneg_right (two_mul_le_add_sq ‖f z‖ ‖g z‖) hw
  rw [Pi.add_apply, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hw]
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (f z)) (norm_nonneg (g z))) hw]

/-- An {lean}`F` with $`|F|^2 \exp(-|z|^2)` integrable that is orthogonal to every monomial is
orthogonal to every polynomial. -/
private theorem integral_conj_eval_mul_mul_exp_eq_zero {F : (ι → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F (measure ι))
    (h2 : Integrable (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι))
    (h : ∀ α : ι →₀ ℕ,
      ∫ z, conj (eval z (monomial α 1)) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι = 0)
    (P : MvPolynomial ι ℂ) :
    ∫ z, conj (eval z P) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial α a =>
    -- `conj (a z^α) = conj a conj (z^α)`, and the integral of the second factor vanishes.
    have hα (z : ι → ℂ) : conj (eval z (monomial α a)) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) =
        conj a * (conj (eval z (monomial α 1)) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2)) := by
      rw [eval_monomial, eval_monomial, one_mul, map_mul]
      ring
    simp only [hα, integral_const_mul, h α, mul_zero]
  | add P Q hP hQ =>
    have hint (R : MvPolynomial ι ℂ) :=
      integrable_conj_mul_mul_exp (continuous_eval R).aestronglyMeasurable hF
        (integrable_norm_eval_sq_mul_exp R) h2
    simp only [map_add, add_mul]
    rw [integral_add (hint P) (hint Q), hP, hQ, add_zero]

/-- *The monomials are complete in the Gaussian $`L^2` space of entire functions.* Let {lean}`F` be
an entire function on $`\iota \to \mathbb{C}` with
$`\int |F(z)|^2 \exp(-|z|^2) \, d\mu(z) < \infty`, for $`\mu = \pi^{-|\iota|} dz`. If
$`\int \operatorname{conj}(z^{\alpha}) \, F(z) \exp(-|z|^2) \, d\mu(z) = 0` for every multi-index
$`\alpha`, then $`F = 0`. -/
theorem eq_zero_of_forall_integral_conj_eval_monomial_mul_mul_exp_eq_zero {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F)
    (h2 : Integrable (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι))
    (h : ∀ α : ι →₀ ℕ,
      ∫ z, conj (eval z (monomial α 1)) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι = 0) :
    F = 0 := by
  have hnn : 0 ≤ fun z ↦ ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) := fun z ↦ by positivity
  have hc := hF.continuous
  have hFm := hc.aestronglyMeasurable (μ := measure ι)
  -- `‖F‖²_ℬ ≤ ‖F - P‖²_ℬ + ‖F‖²_ℬ / 4` with `‖F - P‖²_ℬ < ‖F‖²_ℬ / 2` forces `‖F‖²_ℬ = 0`.
  have hI : ∫ z, ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι = 0 := by
    refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (integral_nonneg hnn)
    obtain ⟨P, hP2, hP⟩ := exists_integral_norm_sub_eval_sq_mul_exp_lt hF h2 (half_pos hpos)
    -- `‖F‖²_ℬ = ∫ conj (F - P) F exp (-|z|²) dμ`, as `F` is orthogonal to `P`.
    have heq : ((∫ z, ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι : ℝ) : ℂ) =
        ∫ z, conj (F z - eval z P) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι := by
      have hsub (z : ι → ℂ) : conj (F z - eval z P) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) =
          conj (F z) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) -
            conj (eval z P) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) := by
        rw [map_sub]
        ring
      simp only [hsub]
      rw [integral_sub (integrable_conj_mul_mul_exp hFm hFm h2 h2)
        (integrable_conj_mul_mul_exp (continuous_eval P).aestronglyMeasurable hFm
          (integrable_norm_eval_sq_mul_exp P) h2),
        integral_conj_eval_mul_mul_exp_eq_zero hFm h2 h P, sub_zero]
      -- `conj (F z) F z exp (-|z|²)` is the real function `|F z|² exp (-|z|²)`.
      rw [← integral_complex_ofReal]
      simp [Complex.conj_mul']
    -- `|F - P| |F| ≤ |F - P|² + |F|² / 4`.
    have hle (z : ι → ℂ) : ‖conj (F z - eval z P) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2)‖ ≤
        ‖F z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) +
          ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) / 4 := by
      have hw := (Real.exp_pos (-∑ i, ‖z i‖ ^ 2)).le
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hw]
      nlinarith [mul_nonneg (sq_nonneg (‖F z - eval z P‖ - ‖F z‖ / 2)) hw]
    have hbound : ∫ z, ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι ≤
        ∫ z, ‖F z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι +
          (∫ z, ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι) / 4 := calc
      _ = ‖∫ z, conj (F z - eval z P) * F z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι‖ := by
        rw [← heq, Complex.norm_of_nonneg (integral_nonneg hnn)]
      _ ≤ ∫ z, (‖F z - eval z P‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) +
          ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) / 4) ∂measure ι :=
        (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (.of_forall fun _ ↦ norm_nonneg _) (hP2.add (h2.div_const 4)) (.of_forall hle))
      _ = _ := by rw [integral_add hP2 (h2.div_const 4), integral_div]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn h2).1 hI
  rw [Continuous.ae_eq_iff_eq _ (by fun_prop) continuous_zero] at hae
  ext z
  simpa [Real.exp_ne_zero] using congrFun hae z

end TauCeti.Fock
