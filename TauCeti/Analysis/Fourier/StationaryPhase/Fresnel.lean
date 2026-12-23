/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Symmetric.Signature
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import scripts.DocRoles

set_option doc.verso true

/-!
# Fresnel integrals with a quadratic phase

Let $`Q` be an invertible self-adjoint operator on a finite-dimensional real inner product space
$`E` of dimension $`d`, and $`a` a Schwartz function. For $`t > 0` the oscillatory integral with the
quadratic phase $`t \langle Q x, x \rangle / 2` is computed exactly on the Fourier side
({forward}`IsSelfAdjoint.integral_cexp_inner_mul_eq`):

$`\int \exp(i t \langle Q x, x \rangle / 2) a(x) \, dx`
$`= (2\pi / t)^{d/2} |\det Q|^{-1/2} \exp(i \pi \operatorname{sgn} Q / 4) \int \exp(-2\pi^2 i \langle Q^{-1} \xi, \xi \rangle / t) \mathcal{F} a(\xi) \, d\xi`,

with Mathlib's Fourier transform
$`\mathcal{F} a(\xi) = \int \exp(-2\pi i \langle x, \xi \rangle) a(x) \, dx`. The signature is
$`\operatorname{sgn} Q = d - 2 \operatorname{ind} Q`, where the index $`\operatorname{ind}(Q)` is
the negative index $`\operatorname{sigNeg}(q)` of any quadratic form $`q` with
$`q(x) = \langle Q x, x \rangle` (for instance a Hessian quadratic form, whose negative index is a
Morse index). Since $`|\exp (i u) - 1| \le |u|` and $`\int \mathcal{F} a = a(0)`, the identity gives
the leading term as $`t \to \infty` with an explicit remainder
({forward}`IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_le`):

$`\left|\int \exp(i t \langle Q x, x \rangle / 2) a(x) \, dx - (2\pi / t)^{d/2} |\det Q|^{-1/2} \exp(i \pi \operatorname{sgn} Q / 4) a(0)\right|`
$`\le (2\pi / t)^{d/2} |\det Q|^{-1/2} (2\pi^2 \|Q^{-1}\| / t) \int \|\xi\|^2 |\mathcal{F} a(\xi)| \, d\xi`.

This is the model case of the method of stationary phase at a nondegenerate critical point, to
which the Morse lemma reduces a general phase.

## Proof

In an orthonormal eigenbasis $`v` of $`Q`, with eigenvalues $`\mu_i`, the phase is
$`t \langle Q x, x \rangle / 2 = \sum (t \mu_i / 2) \langle v_i, x \rangle^2`. Damping it by
$`\exp(-\pi \varepsilon \|x\|^2)` gives the complex Gaussian
$`\exp(-\sum \beta_i \langle v_i, x \rangle^2)` with $`\beta_i = \pi \varepsilon - i t \mu_i / 2`,
whose Fourier transform is a product of one-dimensional Gaussians
({name}`OrthonormalBasis.fourier_cexp_neg_sum_mul_inner_sq`). The pairing identity
$`\int g a = \int \mathcal{F}^{-} g \cdot \mathcal{F} a`
({name}`MeasureTheory.Integrable.integral_mul_eq_integral_fourierInv_mul_fourier`) moves the damped
integral to the Fourier side ({name}`OrthonormalBasis.integral_cexp_neg_sum_mul_inner_sq_mul`),
where every factor $`(\pi / \beta_i)^{1/2} \exp(-\pi^2 \langle v_i, \xi \rangle^2 / \beta_i)` is
bounded by $`(2\pi / (t |\mu_i|))^{1/2}` uniformly in $`\varepsilon > 0`
({name}`TauCeti.norm_pi_div_cpow_mul_cexp_le`). Dominated convergence on both sides lets
$`\varepsilon \to 0^+`. At $`\varepsilon = 0` the principal square root of
$`\pi / \beta_i = 2\pi i / (t \mu_i)` is $`(2\pi / (t |\mu_i|))^{1/2} \exp (\pm i \pi / 4)`, with
the sign of $`\mu_i` ({name}`Complex.ofReal_mul_I_cpow_one_half`); the product of the eigenvalues is
$`\det Q`, and the number of negative ones is $`\operatorname{sigNeg}(q)` by Sylvester's law of
inertia ({name}`LinearMap.IsSymmetric.sigNeg_eq_ncard_eigenvalues_neg`).

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, Springer, 1983,
  §7.6 and Lemma 7.7.3.
* C. Muscalu, W. Schlag, _Classical and Multilinear Harmonic Analysis_, Vol. I, Cambridge
  University Press, 2013, Lemma 12.12 (for $`Q` a multiple of the identity).
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter VIII, §5.1.
-/

public section

open Complex Module MeasureTheory Filter Topology
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

section Fresnel

/-- The Gaussian damping $`\exp(-\pi \varepsilon \sum \langle v_i, x \rangle^2)` disappears as
$`\varepsilon \to 0^+`: since $`\sum \langle v_i, x \rangle^2 = \|x\|^2`, this is Mathlib's
{name}`Real.tendsto_integral_cexp_sq_smul` at $`(\pi \varepsilon)^{-1}`. -/
private theorem tendsto_integral_cexp_damped_mul {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ E)
    (c : Fin n → ℝ) (a : 𝓢(E, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x, cexp (-∑ i, (((π * ε : ℝ) : ℂ) - c i * I) * (⟪v i, x⟫ : ℂ) ^ 2) *
        a x) (𝓝[>] 0)
      (𝓝 (∫ x, cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x)) := by
  have hf : Integrable fun x ↦ cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x :=
    a.integrable.mono (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])
  have hε : Tendsto (fun ε : ℝ ↦ (π * ε)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr Real.pi_pos)
  refine ((Real.tendsto_integral_cexp_sq_smul hf).comp hε).congr fun ε ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  -- The damping `exp (-π ε ‖x‖²)` and the phase combine into one exponential.
  have hexp : -((π * ε : ℝ) : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2 +
      ((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I =
        -∑ i, (((π * ε : ℝ) : ℂ) - c i * I) * (⟪v i, x⟫ : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← v.sum_sq_inner_right x]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  beta_reduce
  rw [inv_inv, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, hexp]

/-- One factor of the transformed damped Gaussian is continuous in the damping parameter at
$`\varepsilon = 0`, where it becomes the factor of the undamped Fresnel integral. -/
private theorem tendsto_cpow_mul_cexp_damped {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    Tendsto (fun ε : ℝ ↦ (π / (((π * ε : ℝ) : ℂ) - c * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (y : ℂ) ^ 2 / (((π * ε : ℝ) : ℂ) - c * I))) (𝓝 0)
      (𝓝 ((π / -(c * I)) ^ (1 / 2 : ℂ) * cexp (-π ^ 2 * (y : ℂ) ^ 2 / -(c * I)))) := by
  have hcont : Continuous fun ε : ℝ ↦ ((π * ε : ℝ) : ℂ) - c * I := by fun_prop
  have h0 : ((π * 0 : ℝ) : ℂ) - c * I = -(c * I) := by simp
  have hne : ((π * 0 : ℝ) : ℂ) - c * I ≠ 0 := by
    rw [h0, neg_ne_zero]
    exact mul_ne_zero (ofReal_ne_zero.mpr hc) I_ne_zero
  have hslit : (π : ℂ) / -(c * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    rw [div_neg, neg_im, div_im]
    simpa [normSq_apply] using hc
  have h1 : ContinuousAt (fun ε : ℝ ↦ (π : ℂ) / (((π * ε : ℝ) : ℂ) - c * I)) 0 :=
    continuousAt_const.div hcont.continuousAt hne
  have h2 : ContinuousAt (fun ε : ℝ ↦ cexp (-π ^ 2 * (y : ℂ) ^ 2 / (((π * ε : ℝ) : ℂ) - c * I)))
      0 :=
    continuous_exp.continuousAt.comp (continuousAt_const.div hcont.continuousAt hne)
  have h := ((continuousAt_cpow_const (b := 1 / 2) hslit).comp_of_eq h1 (by rw [h0])).mul h2
  have h' := h.tendsto
  simp only [Pi.mul_def, Function.comp_def] at h'
  convert h' using 2
  rw [h0]

/-- The Fourier-side integrals converge as the damping $`\varepsilon \to 0^+`, dominated by
$`\prod_i (\pi / |c_i|)^{1/2} \|\mathcal{F} a\|`. -/
private theorem tendsto_integral_prod_cpow_mul_cexp_damped {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (a : 𝓢(E, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ, (∏ i, (π / (((π * ε : ℝ) : ℂ) - c i * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (⟪v i, ξ⟫ : ℂ) ^ 2 / (((π * ε : ℝ) : ℂ) - c i * I))) *
          𝓕 (a : E → ℂ) ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, (∏ i, (π / -(c i * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (⟪v i, ξ⟫ : ℂ) ^ 2 / -(c i * I))) * 𝓕 (a : E → ℂ) ξ)) := by
  have ha : 𝓕 (a : E → ℂ) = 𝓕 a := (SchwartzMap.fourier_coe a).symm
  rw [ha]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ (∏ i, (π / |c i|) ^ (1 / 2 : ℝ)) * ‖𝓕 a ξ‖)
  · exact Eventually.of_forall fun ε ↦ (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_prod]
    refine mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_) (norm_nonneg _)
    have h := norm_pi_div_cpow_mul_cexp_le (b := ((π * ε : ℝ) : ℂ) - c i * I)
      (by simpa using (mul_pos Real.pi_pos hε).le) (by simpa using hc i) ⟪v i, ξ⟫
    simpa using h
  · exact (𝓕 a).integrable.norm.const_mul _
  · exact Eventually.of_forall fun ξ ↦ tendsto_nhdsWithin_of_tendsto_nhds
      ((tendsto_finsetProd _ fun i _ ↦ tendsto_cpow_mul_cexp_damped (hc i) _).mul_const _)

/-- One factor of the undamped Fourier-side product, for the eigenvalue {lean}`μ` and the coordinate
{lean}`y`, written as a positive real times two unimodular factors. -/
private theorem cpow_mul_cexp_eq {t μ : ℝ} (ht : 0 < t) (hμ : μ ≠ 0) (y : ℝ) :
    (π / -(((t * μ / 2 : ℝ) : ℂ) * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (y : ℂ) ^ 2 / -(((t * μ / 2 : ℝ) : ℂ) * I)) =
      (((2 * π / t) ^ (1 / 2 : ℝ) * |μ| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * if μ < 0 then -1 else 1 : ℝ) : ℂ) * I) *
        cexp (((-(2 * π ^ 2 * (μ⁻¹ * y ^ 2) / t)) : ℝ) * I) := by
  -- `π / -(c i) = (π / c) i` for real `c`; its half-power is `Complex.ofReal_mul_I_cpow_one_half`.
  have hdiv : (π : ℂ) / -(((t * μ / 2 : ℝ) : ℂ) * I) = ((2 * π / (t * μ) : ℝ) : ℂ) * I := by
    have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp
    linear_combination -I_sq
  have hsign : Real.sign (2 * π / (t * μ)) = if μ < 0 then -1 else 1 := by
    rcases hμ.lt_or_gt with hneg | hpos
    · simp only [hneg, ↓reduceIte]
      exact Real.sign_of_neg
        (div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg ht hneg))
    · simp only [hpos.not_gt, ↓reduceIte]
      exact Real.sign_of_pos (by positivity)
  have hsqrt : √|2 * π / (t * μ)| = (2 * π / t) ^ (1 / 2 : ℝ) * |μ| ^ (-(1 / 2 : ℝ)) := by
    have habs : |2 * π / (t * μ)| = 2 * π / t * |μ|⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_mul, abs_of_pos ht]
      field_simp
    rw [Real.sqrt_eq_rpow, habs, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  rw [hdiv, ofReal_mul_I_cpow_one_half, hsign, hsqrt]
  congr 2
  · congr 1
    push_cast
    ring
  · push_cast
    field_simp
    linear_combination (y : ℂ) ^ 2 * I_sq

/-- The undamped Fourier-side product over all eigenvalues. -/
private theorem prod_cpow_mul_cexp_eq {n : ℕ} {t : ℝ} (ht : 0 < t) {μ : Fin n → ℝ}
    (hμ : ∀ i, μ i ≠ 0) (y : Fin n → ℝ) :
    ∏ i, (π / -(((t * μ i / 2 : ℝ) : ℂ) * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (y i : ℂ) ^ 2 / -(((t * μ i / 2 : ℝ) : ℂ) * I)) =
      (((2 * π / t) ^ ((n : ℝ) / 2) * |∏ i, μ i| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * ((n : ℝ) - 2 * {i | μ i < 0}.ncard) : ℝ) : ℂ) * I) *
        cexp (((-(2 * π ^ 2 * (∑ i, (μ i)⁻¹ * y i ^ 2) / t)) : ℝ) * I) := by
  simp_rw [cpow_mul_cexp_eq ht (hμ _), Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← ofReal_prod]
  congr 3
  · -- The constant factors multiply to `(2π / t)^{n/2}`, the eigenvalue factors to
    -- `|∏ᵢ μᵢ|^{-1/2}`.
    have hconst : ∏ _i : Fin n, (2 * π / t) ^ (1 / 2 : ℝ) = (2 * π / t) ^ ((n : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have habs : ∏ i, |μ i| ^ (-(1 / 2 : ℝ)) = |∏ i, μ i| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.finsetProd_rpow _ _ fun i _ ↦ abs_nonneg _, Finset.abs_prod]
    rw [Finset.prod_mul_distrib, hconst, habs]
  · rw [← Finset.sum_mul, ← ofReal_sum, ← Finset.mul_sum]
    congr 3
    have hk : ({i | μ i < 0} : Set (Fin n)).ncard = (Finset.univ.filter fun i ↦ μ i < 0).card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n ↦ μ i < 0)
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hk]
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hcard ⊢
    rw [← (by exact_mod_cast hcard : ((_ + _ : ℕ) : ℝ) = n)]
    push_cast
    ring
  · rw [← Finset.sum_mul, ← ofReal_sum]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]

/-- *Fresnel integrals with a quadratic phase.* Let {lean}`Q` be an invertible self-adjoint operator
on {lean}`E`, of dimension $`d`, and {lean}`q` a quadratic form with
$`q(x) = \langle Q x, x \rangle`, so that $`\operatorname{sgn} Q = d - 2 \operatorname{sigNeg}(q)`
is the signature of {lean}`Q`. For a Schwartz function {lean}`a` and $`t > 0`,
$`\int \exp(i t \langle Q x, x \rangle / 2) a(x) \, dx` equals
$`(2\pi / t)^{d/2} |\det Q|^{-1/2} \exp(i \pi \operatorname{sgn} Q / 4) \int \exp(-2\pi^2 i \langle Q^{-1} \xi, \xi \rangle / t) \mathcal{F} a(\xi) \, d\xi`.
-/
theorem _root_.IsSelfAdjoint.integral_cexp_inner_mul_eq {Q : E ≃L[ℝ] E}
    (hQ : IsSelfAdjoint (Q : E →L[ℝ] E))
    {q : QuadraticForm ℝ E} (hq : ∀ x, q x = ⟪Q x, x⟫) (a : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    ∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x =
      (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) *
        ∫ ξ, cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ := by
  have hS := hQ.isSymmetric
  set v := hS.eigenvectorBasis rfl
  set μ := hS.eigenvalues rfl
  have hv (i : Fin (finrank ℝ E)) : Q (v i) = μ i • v i :=
    hS.apply_eigenvectorBasis rfl i
  have hμ : ∀ i, μ i ≠ 0 :=
    hS.eigenvalues_ne_zero_of_ker_eq_bot rfl (by simp)
  set c : Fin (finrank ℝ E) → ℝ := fun i ↦ t * μ i / 2
  have hc (i : Fin (finrank ℝ E)) : c i ≠ 0 :=
    div_ne_zero (mul_ne_zero ht.ne' (hμ i)) two_ne_zero
  -- For `ε > 0` the damped integrals agree with their Fourier-side form; let `ε → 0⁺`.
  have hlim := tendsto_nhds_unique (tendsto_integral_cexp_damped_mul v c a)
    ((tendsto_integral_prod_cpow_mul_cexp_damped v hc a).congr'
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
        (v.integral_cexp_neg_sum_mul_inner_sq_mul
          (fun i ↦ by simpa using mul_pos Real.pi_pos hε) a).symm))
  have hdet : LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E) = ∏ i, μ i :=
    hS.det_eq_prod_eigenvalues rfl
  have hneg : sigNeg q = {i | μ i < 0}.ncard :=
    hS.sigNeg_eq_ncard_eigenvalues_neg rfl (by simpa using hq)
  have hQ_inner (x : E) : ⟪Q x, x⟫ = ∑ i, μ i * ⟪v i, x⟫ ^ 2 :=
    ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E).inner_apply_self_eq_sum_of_eigenbasis v hv x
  have hQ_symm_inner (ξ : E) : ⟪Q.symm ξ, ξ⟫ = ∑ i, (μ i)⁻¹ * ⟪v i, ξ⟫ ^ 2 :=
    Q.toLinearEquiv.inner_symm_apply_self_eq_sum_of_eigenbasis v hv ξ
  calc ∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x
      = ∫ x, cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x := by
        congr 1 with x
        rw [hQ_inner, Finset.mul_sum, Finset.sum_div]
        congr 4
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [c]; ring
    _ = _ := hlim
    _ = ∫ ξ, (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) *
        (cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ) := by
        congr 1 with ξ
        rw [prod_cpow_mul_cexp_eq ht hμ, hdet, hneg, hQ_symm_inner]
        ring
    _ = _ := integral_const_mul _ _

/-- *The leading term of a Fresnel integral.* With {lean}`Q`, {lean}`q` and $`t > 0` as in
{name}`IsSelfAdjoint.integral_cexp_inner_mul_eq`, the integral
$`\int \exp(i t \langle Q x, x \rangle / 2) a(x) \, dx` differs from
$`(2\pi / t)^{d/2} |\det Q|^{-1/2} \exp (i \pi \operatorname{sgn} Q / 4) a(0)` by at most
$`(2\pi / t)^{d/2} |\det Q|^{-1/2} (2\pi^2 \|Q^{-1}\| / t) \int \|\xi\|^2 |\mathcal{F} a(\xi)| \, d\xi`,
which is $`O(t^{-d/2-1})`.
-/
theorem _root_.IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_le {Q : E ≃L[ℝ] E}
    (hQ : IsSelfAdjoint (Q : E →L[ℝ] E)) {q : QuadraticForm ℝ E} (hq : ∀ x, q x = ⟪Q x, x⟫)
    (a : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    ‖(∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x) -
        (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) * a 0‖ ≤
      (2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) *
        (2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t) * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (a : E → ℂ) ξ‖ := by
  set C := (2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
      |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ))
  set e := cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I)
  have hC : 0 ≤ C := by positivity
  have ha : 𝓕 (a : E → ℂ) = 𝓕 a := (SchwartzMap.fourier_coe a).symm
  have hint : Integrable fun ξ ↦
      cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ := by
    rw [ha]
    refine (𝓕 a).integrable.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact Eventually.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  -- The remainder is the pairing of `exp (-2π² i ⟪Q⁻¹ ξ, ξ⟫ / t) - 1` with `𝓕 a`.
  have hbound : ‖∫ ξ, (cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ -
      𝓕 (a : E → ℂ) ξ)‖ ≤
        2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (a : E → ℂ) ξ‖ := by
    rw [← integral_const_mul, ha]
    refine norm_integral_le_of_norm_le ((SchwartzMap.integrable_pow_mul volume (𝓕 a) 2).const_mul _)
      (Eventually.of_forall fun ξ ↦ ?_)
    have hinner : |⟪Q.symm ξ, ξ⟫| ≤ ‖(Q.symm : E →L[ℝ] E)‖ * ‖ξ‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((Q.symm : E →L[ℝ] E).le_opNorm ξ) (norm_nonneg _)
    have hu : ‖cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) - 1‖ ≤
        2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t * ‖ξ‖ ^ 2 := by
      rw [mul_comm _ I]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos ht,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π ^ 2)]
      calc 2 * π ^ 2 * |⟪Q.symm ξ, ξ⟫| / t
          ≤ 2 * π ^ 2 * (‖(Q.symm : E →L[ℝ] E)‖ * ‖ξ‖ ^ 2) / t := by gcongr
        _ = 2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t * ‖ξ‖ ^ 2 := by ring
    rw [← sub_one_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  -- By the Fresnel formula and Fourier inversion at `0`, the difference is the leading
  -- coefficient times the remainder integral bounded in `hbound`.
  have hsub : (∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x) - (C : ℂ) * e * a 0 =
      (C : ℂ) * e * ∫ ξ, (cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) *
        𝓕 (a : E → ℂ) ξ - 𝓕 (a : E → ℂ) ξ) := by
    rw [hQ.integral_cexp_inner_mul_eq hq a ht, ← SchwartzMap.integral_fourier_eq a, ← ha,
      ← mul_sub, ← integral_sub hint (by rw [ha]; exact (𝓕 a).integrable)]
  rw [hsub, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hC, norm_exp_ofReal_mul_I, mul_one]
  exact (mul_le_mul_of_nonneg_left hbound hC).trans_eq (mul_assoc _ _ _).symm

end Fresnel

end TauCeti
