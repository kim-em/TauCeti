/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermite functions diagonalize the Fourier transform of $`L^2(\mathbb{R})`

{name}`TauCeti.fourier_twoPiHermiteFunction` computes the Fourier _integral_ of the rescaled Hermite
function $`\Phi_n(x) = \sqrt{\sqrt{2\pi}}\, \psi_n(\sqrt{2\pi}x)`, the family adapted to Mathlib's
$`e^{-2\pi i x\xi}` convention: $`\mathcal{F} \Phi_n = (-i)^n \Phi_n`. That is a statement about one
function at a time. This file turns it into a statement about the _operator_: $`\Phi_n` is a Hilbert
basis of $`L^2(\mathbb{R})`, and Mathlib's unitary Fourier transform
{name}`MeasureTheory.Lp.fourierTransformₗᵢ` is diagonal in it, with eigenvalue $`(-i)^n` on the
$`n`-th vector. Every $`L^2` function therefore has its Fourier transform given by the termwise
rescaling of its Hermite expansion, and the fourth iterate of the transform is the identity.

The basis is assembled by the family-agnostic bridge {name}`TauCeti.hilbertBasisOfOrthogonalSystem`,
exactly as {name}`TauCeti.hermiteHilbertBasis` is, but at the Fourier-adapted data: the weight
$`w(x) = e^{-2\pi x^2}`, whose envelope $`\sqrt{w(x)} = e^{-\pi x^2}` is the self-dual Gaussian of
Mathlib's convention, the exact-degree polynomials $`H_n(2\sqrt{\pi}\cdot x)`, and the normalization
$`c_n = n!\sqrt{\pi}/\sqrt{2\pi}`. Completeness is the same moment-determinacy mechanism, since a
Gaussian weight of any width has finite exponential moments.

## Main statements

* {forward}`TauCeti.twoPiHermiteHilbertBasis` — the rescaled Hermite functions as a
  {name}`HilbertBasis` indexed by ℕ over 𝕜 of $`L^2(\mathbb{R})`, for every {name}`RCLike` scalar
  field $`\mathbb{k}`, with the element-level {forward}`TauCeti.coe_twoPiHermiteHilbertBasis`.
* {forward}`TauCeti.fourier_twoPiHermiteFunctionLp` — the eigenrelation
  $`\mathcal{F} \Phi_n = (-i)^n \Phi_n` for the unitary Fourier transform of
  $`L^2(\mathbb{R}; \mathbb{C})`.
* {forward}`TauCeti.hasSum_fourier_twoPiHermiteFunctionLp` — the diagonalization: the Fourier
  transform of an arbitrary $`f \in L^2(\mathbb{R}; \mathbb{C})` is its Hermite expansion with the
  $`n`-th coefficient multiplied by $`(-i)^n`;
  {forward}`TauCeti.repr_fourier_twoPiHermiteHilbertBasis` is the same fact read on the
  coefficients.
* {forward}`TauCeti.fourier_fourier_fourier_fourier` — the fourth iterate of the Fourier transform
  of $`L^2(\mathbb{R}; \mathbb{C})` is the identity.

## References

* G. B. Folland, _Harmonic Analysis in Phase Space_, §1.
-/

public section

namespace TauCeti

open FourierTransform MeasureTheory Polynomial Real
open scoped SchwartzMap

private lemma twoPiScale_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.2 (by positivity)

private lemma twoPiScale_ne_zero : Real.sqrt (2 * Real.pi) ≠ 0 := twoPiScale_pos.ne'

private lemma twoPiScale_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
  Real.sq_sqrt (by positivity)

/-! ## The Fourier-adapted Hermite system -/

/-- The Hermite polynomial dilated to Mathlib's Fourier convention, $`H_n(2\sqrt{\pi} \cdot X)`. Its
Gaussian envelope $`e^{-\pi x^2}` is the self-dual Gaussian of the $`e^{-2\pi i x\xi}` convention,
so the resulting $`\sqrt{w}`-normalized functions are the {name}`TauCeti.twoPiHermiteFunction`. -/
noncomputable def twoPiHermiteDilated (n : ℕ) : Polynomial ℝ :=
  (hermiteDilated n).comp (Polynomial.C (Real.sqrt (2 * Real.pi)) * Polynomial.X)

/-- Evaluating {name}`TauCeti.twoPiHermiteDilated` is evaluating {name}`TauCeti.hermiteDilated` at
the rescaled argument $`\sqrt{2\pi}\cdot x`. -/
theorem eval_twoPiHermiteDilated (n : ℕ) (x : ℝ) :
    (twoPiHermiteDilated n).eval x
      = (hermiteDilated n).eval (Real.sqrt (2 * Real.pi) * x) := by
  rw [twoPiHermiteDilated, eval_comp, eval_mul, eval_C, eval_X]

/-- The Fourier dilation preserves degrees, the input the completeness argument needs. -/
theorem degree_twoPiHermiteDilated (n : ℕ) :
    (twoPiHermiteDilated n).degree = (n : WithBot ℕ) := by
  have hq : (Polynomial.C (Real.sqrt (2 * Real.pi)) * Polynomial.X).degree = 1 :=
    Polynomial.degree_C_mul_X twoPiScale_ne_zero
  rw [twoPiHermiteDilated, Polynomial.degree_comp (by rw [hq]; norm_num), hq,
    degree_hermiteDilated, mul_one]

/-- The normalization $`c_n = n!\sqrt{\pi}/\sqrt{2\pi}` of the Fourier-adapted Hermite system: it is
the Hermite normalization $`n!\sqrt{\pi}` divided by the Jacobian $`\sqrt{2\pi}` of the dilation
$`u = \sqrt{2\pi}\cdot x`. -/
noncomputable def twoPiHermiteNormalization (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * Real.sqrt Real.pi / Real.sqrt (2 * Real.pi)

/-- The Fourier-adapted normalization is positive, as the bridge requires. -/
theorem twoPiHermiteNormalization_pos (n : ℕ) : 0 < twoPiHermiteNormalization n :=
  div_pos (hermiteNormalization_pos n) twoPiScale_pos

private lemma sqrt_twoPiHermiteNormalization (n : ℕ) :
    Real.sqrt (twoPiHermiteNormalization n)
      = Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
        / Real.sqrt (Real.sqrt (2 * Real.pi)) := by
  rw [twoPiHermiteNormalization, Real.sqrt_div (hermiteNormalization_pos n).le]

/-- *The rescaled Hermite function is the $`\sqrt{w}`-envelope of $`H_n(2\sqrt{\pi}\cdot x)`.* This
is the identity that makes the general bridge produce {name}`TauCeti.twoPiHermiteFunction` rather
than some other normalization: $`\Phi_n(x) = H_n(2\sqrt{\pi}\cdot x)\cdot e^{-\pi x^2}/\sqrt{c_n}`.
-/
theorem twoPiHermiteFunction_eq_eval_mul_exp (n : ℕ) (x : ℝ) :
    twoPiHermiteFunction n x
      = (twoPiHermiteDilated n).eval x * Real.exp (-(Real.pi * x ^ 2))
        / Real.sqrt (twoPiHermiteNormalization n) := by
  have hexp : Real.exp (-((Real.sqrt (2 * Real.pi) * x) ^ 2 / 2))
      = Real.exp (-(Real.pi * x ^ 2)) := by
    congr 1
    rw [mul_pow, twoPiScale_sq]
    ring
  have hnorm : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    sqrt_factorial_mul_sqrt_pi_ne_zero n
  have hscale : Real.sqrt (Real.sqrt (2 * Real.pi)) ≠ 0 :=
    (Real.sqrt_pos.2 twoPiScale_pos).ne'
  rw [twoPiHermiteFunction_def, hermiteFunction_def, eval_twoPiHermiteDilated,
    eval_hermiteDilated, hexp, sqrt_twoPiHermiteNormalization]
  field_simp

/-- *Orthonormality of the rescaled family.* The dilation $`u = \sqrt{2\pi}\cdot x` is unitary on
$`L^2(\mathbb{R})` by construction of the outer factor $`\sqrt{\sqrt{2\pi}}`, so the rescaled
Hermite functions inherit the pointwise orthonormality of the $`\psi_n`. -/
theorem integral_twoPiHermiteFunction_mul_twoPiHermiteFunction (m n : ℕ) :
    ∫ x : ℝ, twoPiHermiteFunction m x * twoPiHermiteFunction n x = if m = n then 1 else 0 := by
  simpa only [twoPiHermiteFunction_eq_dilatedHermiteFunction] using
    integral_dilatedHermiteFunction_mul_dilatedHermiteFunction twoPiScale_pos m n

/-- *The orthogonality relation of the Fourier-adapted system.*
$`\int H_m(2\sqrt{\pi}\cdot x)H_n(2\sqrt{\pi}\cdot x)e^{-2\pi x^2} = \delta_{mn}\cdot c_n` with
$`c_n = n!\sqrt{\pi}/\sqrt{2\pi}`; this is the input the bridge
{name}`TauCeti.hilbertBasisOfOrthogonalSystem` consumes. -/
theorem integral_twoPiHermiteDilated_mul_twoPiHermiteDilated_mul_gaussianWeight (m n : ℕ) :
    (∫ x : ℝ, (twoPiHermiteDilated m).eval x * (twoPiHermiteDilated n).eval x
        * Real.exp (-(2 * Real.pi * x ^ 2)))
      = if m = n then twoPiHermiteNormalization n else 0 := by
  have hpt : ∀ x : ℝ, (twoPiHermiteDilated m).eval x * (twoPiHermiteDilated n).eval x
      * Real.exp (-(2 * Real.pi * x ^ 2))
      = (Real.sqrt (twoPiHermiteNormalization m) * Real.sqrt (twoPiHermiteNormalization n))
        * (twoPiHermiteFunction m x * twoPiHermiteFunction n x) := by
    intro x
    have he : Real.exp (-(Real.pi * x ^ 2)) * Real.exp (-(Real.pi * x ^ 2))
        = Real.exp (-(2 * Real.pi * x ^ 2)) := by
      rw [← Real.exp_add]
      ring_nf
    have hm : Real.sqrt (twoPiHermiteNormalization m) ≠ 0 :=
      (Real.sqrt_pos.2 (twoPiHermiteNormalization_pos m)).ne'
    have hn : Real.sqrt (twoPiHermiteNormalization n) ≠ 0 :=
      (Real.sqrt_pos.2 (twoPiHermiteNormalization_pos n)).ne'
    rw [twoPiHermiteFunction_eq_eval_mul_exp, twoPiHermiteFunction_eq_eval_mul_exp, ← he]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_twoPiHermiteFunction_mul_twoPiHermiteFunction]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one,
      Real.mul_self_sqrt (twoPiHermiteNormalization_pos m).le]
  · rw [ite_eq_right hmn, ite_eq_right hmn, mul_zero]

/-- The exponential-moment hypothesis of the completeness theorem, at the Gaussian weight
$`e^{-2\pi x^2}` of the Fourier-adapted system. -/
private theorem exp_moment_twoPiGaussianWeight :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(2 * Real.pi * x ^ 2)))) :=
  ⟨1, one_pos, integrable_exp_mul_abs_gaussianWeight (by positivity) 1⟩

/-! ## $`L^2` packaging -/

/-- The rescaled Hermite functions lie in $`L^2(\mathbb{R})`: they are the image of the $`\psi_n`
under a dilation, which preserves square-integrability. -/
theorem memLp_two_twoPiHermiteFunction (n : ℕ) :
    MemLp (twoPiHermiteFunction n) 2 volume := by
  simpa only [twoPiHermiteFunction_eq_dilatedHermiteFunction] using
    memLp_two_dilatedHermiteFunction _ n

section Basis

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The scalar cast of a rescaled Hermite function lies in $`L^2(\mathbb{R}; \mathbb{k})`. -/
theorem memLp_two_algebraMap_twoPiHermiteFunction (n : ℕ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜) (twoPiHermiteFunction n x)) 2 volume := by
  simpa only [RCLike.algebraMap_eq_ofReal] using
    (memLp_two_twoPiHermiteFunction n).ofReal (K := 𝕜)

/-- The {lean}`n`-th rescaled Hermite function as a vector of
$`L^2(\mathbb{R}, \operatorname{volume}; \mathbb{k})`. -/
noncomputable def twoPiHermiteFunctionLp (n : ℕ) : Lp 𝕜 2 (volume : Measure ℝ) :=
  (memLp_two_algebraMap_twoPiHermiteFunction (𝕜 := 𝕜) n).toLp _

/-- The {name}`MeasureTheory.Lp` representative of {name}`TauCeti.twoPiHermiteFunctionLp` is the
scalar cast of the pointwise rescaled Hermite function. -/
lemma coeFn_twoPiHermiteFunctionLp (n : ℕ) :
    ⇑(twoPiHermiteFunctionLp 𝕜 n) =ᵐ[volume]
      fun x : ℝ => (algebraMap ℝ 𝕜) (twoPiHermiteFunction n x) :=
  MemLp.coeFn_toLp _

/-- The {name (full := MeasureTheory.MemLp)}`MemLp` obligation of the bridge for the Fourier-adapted
family. -/
private theorem memLp_twoPiHermiteDilated_normalized (n : ℕ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜)
        ((twoPiHermiteDilated n).eval x / Real.sqrt (twoPiHermiteNormalization n))) 2
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(2 * Real.pi * x ^ 2)))) :=
  memLp_two_bareNormalized (𝕜 := 𝕜) exp_moment_twoPiGaussianWeight
    twoPiHermiteDilated twoPiHermiteNormalization n

/-- *The rescaled Hermite functions are a Hilbert basis of $`L^2(\mathbb{R})`.* This is the Hermite
basis in the normalization Mathlib's $`e^{-2\pi i x\xi}` Fourier convention forces: the same bridge
{name}`TauCeti.hilbertBasisOfOrthogonalSystem`, run at the weight $`e^{-2\pi x^2}` and the
polynomials $`H_n(2\sqrt{\pi}\cdot x)`. -/
noncomputable def twoPiHermiteHilbertBasis : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) :=
  hilbertBasisOfOrthogonalSystem (𝕜 := 𝕜) (fun n x => (twoPiHermiteDilated n).eval x)
    (fun x => Real.exp (-(2 * Real.pi * x ^ 2))) twoPiHermiteNormalization
    (Filter.Eventually.of_forall fun x => Real.exp_pos _) (by fun_prop)
    twoPiHermiteNormalization_pos
    (fun m n => by
      simpa using integral_twoPiHermiteDilated_mul_twoPiHermiteDilated_mul_gaussianWeight m n)
    (memLp_twoPiHermiteDilated_normalized 𝕜)
    (orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜) twoPiHermiteDilated
      (fun x => Real.exp (-(2 * Real.pi * x ^ 2))) twoPiHermiteNormalization
      degree_twoPiHermiteDilated twoPiHermiteNormalization_pos exp_moment_twoPiGaussianWeight
      (memLp_twoPiHermiteDilated_normalized 𝕜))

/-- *The basis vectors are the rescaled Hermite functions.* Without this the construction would only
exhibit _some_ Hilbert basis of $`L^2(\mathbb{R})`; here the $`\sqrt{w}`-envelope of
$`H_n(2\sqrt{\pi}\cdot x)/\sqrt{c}_n` is identified with $`\Phi_n`. -/
@[simp]
theorem coe_twoPiHermiteHilbertBasis :
    ⇑(twoPiHermiteHilbertBasis 𝕜) = twoPiHermiteFunctionLp 𝕜 := by
  funext n
  rw [twoPiHermiteHilbertBasis]
  refine Lp.ext ((coeFn_hilbertBasisOfOrthogonalSystem _ _ _ _ _ _ _ _ _ n).trans ?_)
  filter_upwards [coeFn_twoPiHermiteFunctionLp (𝕜 := 𝕜) n] with x hx
  -- `√w` is the self-dual Gaussian: `√(e^{-2πx²}) = e^{-πx²}`.
  have hsplit : (-(2 * Real.pi * x ^ 2) : ℝ)
      = -(Real.pi * x ^ 2) + -(Real.pi * x ^ 2) := by ring
  have hs : Real.sqrt (Real.exp (-(2 * Real.pi * x ^ 2))) = Real.exp (-(Real.pi * x ^ 2)) := by
    rw [hsplit, Real.exp_add]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [hx, twoPiHermiteFunction_eq_eval_mul_exp, hs]

/-- The rescaled Hermite functions are orthonormal in $`L^2(\mathbb{R}; \mathbb{k})`. -/
theorem orthonormal_twoPiHermiteFunctionLp : Orthonormal 𝕜 (twoPiHermiteFunctionLp 𝕜) := by
  simpa using (twoPiHermiteHilbertBasis 𝕜).orthonormal

end Basis

/-! ## Diagonalization of the Fourier transform -/

/-- The {lean}`n`-th rescaled Hermite function as a complex Schwartz function. It is built from
{name}`TauCeti.hermiteSchwartzMap` by the linear dilation $`x \mapsto \sqrt{2\pi}\cdot x` and the
inclusion $`\mathbb{R} \to \mathbb{C}`, both continuous linear operations on Schwartz space; this is
what lets Mathlib's {name}`SchwartzMap.toLp_fourier_eq` transfer the pointwise Fourier eigenrelation
to $`L^2`. -/
noncomputable def twoPiHermiteSchwartzMap (n : ℕ) : 𝓢(ℝ, ℂ) :=
  Real.sqrt (Real.sqrt (2 * Real.pi)) •
    SchwartzMap.postcompCLM Complex.ofRealCLM
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (ContinuousLinearEquiv.unitsEquivAut ℝ
          (Units.mk0 (Real.sqrt (2 * Real.pi)) twoPiScale_ne_zero))
        (hermiteSchwartzMap n))

/-- The underlying function of {name}`TauCeti.twoPiHermiteSchwartzMap` is the rescaled Hermite
function. -/
@[simp]
theorem twoPiHermiteSchwartzMap_apply (n : ℕ) (x : ℝ) :
    twoPiHermiteSchwartzMap n x = (twoPiHermiteFunction n x : ℂ) := by
  have hx : (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (ContinuousLinearEquiv.unitsEquivAut ℝ
          (Units.mk0 (Real.sqrt (2 * Real.pi)) twoPiScale_ne_zero))
        (hermiteSchwartzMap n)) x
      = hermiteFunction n (Real.sqrt (2 * Real.pi) * x) := by
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, hermiteSchwartzMap_apply,
      mul_comm]
  rw [twoPiHermiteSchwartzMap, smul_apply, SchwartzMap.postcompCLM_apply, hx,
    twoPiHermiteFunction_def]
  simp [Complex.real_smul]

/-- The coercion of {name}`TauCeti.twoPiHermiteSchwartzMap` is the complexified rescaled Hermite
function. -/
@[simp]
theorem coe_twoPiHermiteSchwartzMap (n : ℕ) :
    ⇑(twoPiHermiteSchwartzMap n) = fun x : ℝ => (twoPiHermiteFunction n x : ℂ) :=
  funext (twoPiHermiteSchwartzMap_apply n)

/-- The Schwartz function and the $`L^2` vector describe the same element of
$`L^2(\mathbb{R}; \mathbb{C})`. -/
theorem toLp_twoPiHermiteSchwartzMap (n : ℕ) :
    (twoPiHermiteSchwartzMap n).toLp 2 = twoPiHermiteFunctionLp ℂ n := by
  refine Lp.ext ?_
  filter_upwards [(twoPiHermiteSchwartzMap n).coeFn_toLp two_ne_zero volume,
    coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) n] with x hx hy
  rw [hx, hy, twoPiHermiteSchwartzMap_apply]
  simp

/-- *The Fourier eigenrelation in Schwartz space.* This is the pointwise
{name}`TauCeti.fourier_twoPiHermiteFunction` read as an identity between Schwartz functions. -/
@[simp]
theorem fourier_twoPiHermiteSchwartzMap (n : ℕ) :
    𝓕 (twoPiHermiteSchwartzMap n) = (-Complex.I) ^ n • twoPiHermiteSchwartzMap n := by
  refine SchwartzMap.ext fun x => ?_
  have h := congrFun (fourier_twoPiHermiteFunction n) x
  calc (𝓕 (twoPiHermiteSchwartzMap n)) x
      = 𝓕 (⇑(twoPiHermiteSchwartzMap n)) x := by rw [SchwartzMap.fourier_coe]
    _ = 𝓕 (fun y : ℝ => (twoPiHermiteFunction n y : ℂ)) x := by
        rw [coe_twoPiHermiteSchwartzMap]
    _ = (-Complex.I) ^ n * twoPiHermiteFunction n x := h
    _ = ((-Complex.I) ^ n • twoPiHermiteSchwartzMap n) x := by
        rw [smul_apply, twoPiHermiteSchwartzMap_apply, smul_eq_mul]

/-- *The Fourier eigenrelation for the unitary Fourier transform of $`L^2(\mathbb{R}; \mathbb{C})`.*
The {lean}`n`-th rescaled Hermite function is an eigenvector of
{name}`MeasureTheory.Lp.fourierTransformₗᵢ` with eigenvalue $`(-i)^n`. -/
@[simp]
theorem fourier_twoPiHermiteFunctionLp (n : ℕ) :
    𝓕 (twoPiHermiteFunctionLp ℂ n) = (-Complex.I) ^ n • twoPiHermiteFunctionLp ℂ n := by
  rw [← toLp_twoPiHermiteSchwartzMap, SchwartzMap.toLp_fourier_eq,
    fourier_twoPiHermiteSchwartzMap, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
    map_smul, SchwartzMap.toLpCLM_apply]

/-- The inverse Fourier transform of $`L^2(\mathbb{R}; \mathbb{C})` acts on the same eigenvectors
with the conjugate eigenvalue $`i^n`. -/
@[simp]
theorem fourierInv_twoPiHermiteFunctionLp (n : ℕ) :
    𝓕⁻ (twoPiHermiteFunctionLp ℂ n) = Complex.I ^ n • twoPiHermiteFunctionLp ℂ n := by
  have hmul : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
    rw [← mul_pow]
    simp [Complex.I_mul_I]
  have h : (𝓕⁻ (𝓕 (twoPiHermiteFunctionLp ℂ n)) : Lp ℂ 2 (volume : Measure ℝ))
      = twoPiHermiteFunctionLp ℂ n := fourierInv_fourier_eq _
  rw [fourier_twoPiHermiteFunctionLp, fourierInv_smul] at h
  calc 𝓕⁻ (twoPiHermiteFunctionLp ℂ n)
      = Complex.I ^ n • ((-Complex.I) ^ n • 𝓕⁻ (twoPiHermiteFunctionLp ℂ n)) := by
        rw [smul_smul, hmul, one_smul]
    _ = Complex.I ^ n • twoPiHermiteFunctionLp ℂ n := by rw [h]

/-- *Diagonalization.* The Fourier transform of an arbitrary $`f \in L^2(\mathbb{R}; \mathbb{C})` is
its expansion in the rescaled Hermite basis with the $`n`-th coefficient multiplied by $`(-i)^n`. -/
theorem hasSum_fourier_twoPiHermiteFunctionLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ => ((-Complex.I) ^ n * (twoPiHermiteHilbertBasis ℂ).repr f n) •
      twoPiHermiteFunctionLp ℂ n) (𝓕 f) := by
  have h := ContinuousLinearMap.hasSum (fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    ((twoPiHermiteHilbertBasis ℂ).hasSum_repr f)
  simp only [fourierCLM_apply, fourier_smul, coe_twoPiHermiteHilbertBasis,
    fourier_twoPiHermiteFunctionLp, smul_smul] at h
  have heq : (fun n : ℕ => ((-Complex.I) ^ n * (twoPiHermiteHilbertBasis ℂ).repr f n) •
      twoPiHermiteFunctionLp ℂ n)
      = fun n : ℕ => ((twoPiHermiteHilbertBasis ℂ).repr f n * (-Complex.I) ^ n) •
        twoPiHermiteFunctionLp ℂ n := by
    funext n
    rw [mul_comm]
  rw [heq]
  exact h

/-- *Diagonalization, coefficient form.* Passing to the Fourier transform multiplies the
{lean}`n`-th Hermite coefficient by $`(-i)^n`. This is the statement that the matrix of the Fourier
transform in the rescaled Hermite basis is the diagonal matrix $`\operatorname{diag}((-i)^n)`. -/
@[simp]
theorem repr_fourier_twoPiHermiteHilbertBasis (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    (twoPiHermiteHilbertBasis ℂ).repr (𝓕 f) n
      = (-Complex.I) ^ n * (twoPiHermiteHilbertBasis ℂ).repr f n := by
  have hmul : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
    rw [← mul_pow]
    simp [Complex.I_mul_I]
  -- Unitarity of the transform turns the pairing against `Φₙ` into the pairing against `𝓕 Φₙ`.
  have hinner := MeasureTheory.Lp.inner_fourier_eq (twoPiHermiteFunctionLp ℂ n) f
  rw [fourier_twoPiHermiteFunctionLp, inner_smul_left, map_pow, map_neg, Complex.conj_I,
    neg_neg] at hinner
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    coe_twoPiHermiteHilbertBasis, ← hinner, ← mul_assoc, mul_comm ((-Complex.I) ^ n),
    hmul, one_mul]

/-- *The fourth iterate of the Fourier transform of $`L^2(\mathbb{R}; \mathbb{C})` is the identity.*
Each eigenvalue $`(-i)^n` is a fourth root of unity, so the fourth iterate fixes every basis vector,
hence all of $`L^2(\mathbb{R})`. -/
@[simp]
theorem fourier_fourier_fourier_fourier (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
  have hI : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  -- Compare the coefficients in the Hermite basis: each is multiplied by `((-i)ⁿ)⁴ = 1`.
  refine (twoPiHermiteHilbertBasis ℂ).repr.injective ?_
  ext n
  have hpow : (-Complex.I) ^ n * (-Complex.I) ^ n * (-Complex.I) ^ n * (-Complex.I) ^ n = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add, show n + n + n + n = 4 * n by omega, pow_mul, hI,
      one_pow]
  simp only [repr_fourier_twoPiHermiteHilbertBasis, ← mul_assoc, hpow, one_mul]

end TauCeti
