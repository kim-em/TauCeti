/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MaassForms.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier modes at a cusp and the mode equation

Let $`f : \mathbb{H} \to \mathbb{C}`, let $`N` be a level and
$`\sigma \in \operatorname{SL}_2(\mathbb{Z})`, and let
{forward_lean (ns := TauCeti.MaassForms.IsMaassForm)}`w = cuspWidthGamma0 N σ` be the width of the
cusp $`\sigma \infty` of $`\Gamma_0(N)`. In the coordinate of that cusp put $`g(z) = f(\sigma z)`.
For a real frequency $`\nu` and a height $`y`, the *Fourier mode*

$`g_{\nu}(y) = w^{-1} \int_0^w g(x + iy) e(-\nu x/w) \, dx`, $`e(t) = \exp(2\pi i t)`,

is {forward_lean}`TauCeti.MaassForms.fourierModeAt N σ f ν y`. Suppose $`f` transforms under the
generator $`\sigma T^w \sigma^{-1} \in \Gamma_0(N)` of the stabilizer of $`\sigma \infty` by the
multiplier $`e(\nu_0)`, as an automorphic function with nebentypus $`\chi` does for
$`e(\nu_0) = \operatorname{cuspMultiplier}(\chi, \sigma)`. Then $`x \mapsto g(x + iy) e(-\nu_0x/w)`
has period $`w`, the frequencies that occur are $`\nu_0 + \mathbb{Z}`, and

* the *Fourier expansion* $`g(x + iy) = \sum_{n \in \mathbb{Z}} g_{\nu_0 + n}(y) e((\nu_0 + n)x/w)`
  holds at every point of $`\mathbb{H}` when $`f` is $`C^2`
  ({forward}`TauCeti.MaassForms.hasSum_fourierModeAt`), since the twisted horizontal slice is then a
  $`C^2` function on the circle $`\mathbb{R} / w\mathbb{Z}`;
* if moreover $`\Delta f = \lambda f` for the hyperbolic Laplacian
  $`\Delta = -y^2 (\partial_x^2 + \partial_y^2)`, then every mode solves the *mode equation*
  $`-y^2 g_{\nu}'' + (2\pi\nu/w)^2 y^2 g_{\nu} = \lambda g_{\nu}` on $`y > 0`
  ({forward}`TauCeti.MaassForms.deriv_deriv_fourierModeAt`). Indeed $`\Delta` commutes with
  $`\sigma`, so $`g` is again an eigenfunction; differentiating under the integral gives the
  $`\partial_y^2` term, and two integrations by parts over a period, whose boundary terms cancel by
  the periodicity of the twisted slice, turn the $`\partial_x^2` term into
  $`-(2\pi\nu/w)^2 g_{\nu}`.

The zeroth mode is the constant term ({forward}`TauCeti.MaassForms.fourierModeAt_eq_constantTerm`).
For a nonzero frequency the substitution $`g_{\nu}(y) = \sqrt{y} h(2\pi|\nu|y/w)` turns the mode
equation into the modified Bessel equation of order $`\sqrt{1/4 - \lambda}`; this is the route by
which the $`K`-Bessel functions enter the Fourier–Whittaker expansion of a Maass form.

## Main definitions

* {forward}`TauCeti.MaassForms.fourierModeAt`: the Fourier mode $`g_{\nu}(y)` of $`f` at the cusp
  $`\sigma \infty`.

## Main results

* {forward}`TauCeti.MaassForms.hasSum_fourierModeAt`: the Fourier expansion at the cusp
  $`\sigma \infty`.
* {forward}`TauCeti.MaassForms.contDiffOn_fourierModeAt`: the modes of a $`C^n` function are $`C^n`
  in $`y > 0`.
* {forward}`TauCeti.MaassForms.deriv_deriv_fourierModeAt`: the mode equation
  $`g_{\nu}'' = ((2\pi\nu/w)^2 - \lambda/y^2) g_{\nu}`.
* {forward}`TauCeti.MaassForms.IsMaassForm.hasSum_fourierModeAt` and
  {forward}`TauCeti.MaassForms.IsMaassForm.deriv_deriv_fourierModeAt`: the same for a Maass form, at
  the frequencies $`\nu` with $`e(\nu) = \operatorname{cuspMultiplier}(\chi, \sigma)`.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, 2nd ed., Graduate Studies in Mathematics
  *53*, AMS, 2002, Chapter 1 and §3.4 (the Fourier expansion of an eigenfunction of $`\Delta` at a
  cusp, mode by mode).
* W. Duke, Ö. Imamoglu and Á. Tóth, _Geometric invariants for real quadratic fields_, Ann. of
  Math. *184* (2016), §5 (the spectral expansion of a Maass form in the modes at a cusp).
-/

public noncomputable section

open Complex UpperHalfPlane CongruenceSubgroup MeasureTheory Set Filter Topology InnerProductSpace
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Real Laplacian

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {σ : SL(2, ℤ)} {f g : ℍ → ℂ} {ν y : ℝ}

/-! ### The modes -/

variable (N) in
/-- *The Fourier mode* $`g_{\nu}(y) = w^{-1} \int_0^w f(\sigma(x + iy)) e(-\nu x/w) \, dx` of
{lean}`f` at the cusp $`\sigma \infty`, of real frequency {lean}`ν` and at height {lean}`y`, where
$`w = \operatorname{cuspWidthGamma0}(N, \sigma)` is the width of the cusp and
$`e(t) = \exp(2\pi i t)`. The frequencies relevant to a function with multiplier $`e(\nu_0)` at the
cusp are $`\nu \in \nu_0 + \mathbb{Z}` ({forward}`TauCeti.MaassForms.hasSum_fourierModeAt`). -/
def fourierModeAt (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) : ℂ :=
  (cuspWidthGamma0 N σ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..cuspWidthGamma0 N σ,
    cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y)

variable (N) in
theorem fourierModeAt_def (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) :
    fourierModeAt N σ f ν y = (cuspWidthGamma0 N σ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..cuspWidthGamma0 N σ,
      cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y) := (rfl)

/-- The zeroth mode is the constant term. -/
@[simp]
theorem fourierModeAt_eq_constantTerm : fourierModeAt N σ f 0 = constantTerm N σ f := by
  ext y
  rw [fourierModeAt_def, constantTerm_def]
  simp

/-- At the cusp $`\infty`, of width one, the mode is $`\int_0^1 f(x + iy) e(-\nu x) \, dx`. -/
theorem fourierModeAt_one [NeZero N] (f : ℍ → ℂ) (ν y : ℝ) :
    fourierModeAt N 1 f ν y = ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * ν * x)) * f (pt x y) := by
  simp [fourierModeAt_def, cuspWidthGamma0_one]

@[simp]
theorem fourierModeAt_zero : fourierModeAt N σ 0 ν y = 0 := by
  simp [fourierModeAt_def]

theorem fourierModeAt_const_smul (c : ℂ) :
    fourierModeAt N σ (c • f) ν y = c * fourierModeAt N σ f ν y := by
  simp only [fourierModeAt_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    intervalIntegral.integral_const_mul]

theorem fourierModeAt_add (hf : Continuous f) (hg : Continuous g) :
    fourierModeAt N σ (f + g) ν y = fourierModeAt N σ f ν y + fourierModeAt N σ g ν y := by
  have hc : Continuous fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) := by
    fun_prop
  rw [fourierModeAt_def, fourierModeAt_def, fourierModeAt_def, ← mul_add]
  congr 1
  simp only [Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add
    ((intervalIntegrable_smul_pt hf σ y _ _).continuousOn_mul hc.continuousOn)
    ((intervalIntegrable_smul_pt hg σ y _ _).continuousOn_mul hc.continuousOn)

/-! ### Calculus in the coordinates $`x + iy` -/

/-- The mode of $`G : \mathbb{C} \to \mathbb{C}` along the horizontal line of height {lean}`y`, over
a period {lean}`w`. -/
private def lineMode (G : ℂ → ℂ) (w ν y : ℝ) : ℂ :=
  (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) * G (x + y * I)

private theorem contDiff_cexp_twist {n : WithTop ℕ∞} (ν w : ℝ) :
    ContDiff ℝ n fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / w)) :=
  (((contDiff_const.mul ofRealCLM.contDiff).div_const _).neg).cexp

private theorem contDiff_ofReal_add_mul_I {n : WithTop ℕ∞} (y : ℝ) :
    ContDiff ℝ n fun x : ℝ ↦ (x : ℂ) + y * I :=
  ofRealCLM.contDiff.add contDiff_const

private theorem hasDerivAt_comp_ofReal_add {H : ℂ → ℂ} {x : ℝ}
    (hH : DifferentiableAt ℝ H (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ H (t + y * I)) (fderiv ℝ H (x + y * I) 1) x := by
  have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + y * I) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  exact hH.hasFDerivAt.comp_hasDerivAt x hl

private theorem hasDerivAt_comp_add_ofReal_mul_I {H : ℂ → ℂ} {x : ℝ}
    (hH : DifferentiableAt ℝ H (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ H (x + t * I)) (fderiv ℝ H (x + y * I) I) y := by
  have hl : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + t * I) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  exact hH.hasFDerivAt.comp_hasDerivAt y hl

private theorem differentiableAt_of_contDiffOn {G : ℂ → ℂ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (x : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ G (x + y * I) :=
  (hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds
    (add_mul_I_mem_upperHalfPlaneSet x hy))).differentiableAt hn

/-- The integrand $`(t, x) \mapsto e(-\nu x/w) G(x + it)` of the modes is $`C^n` on $`t > 0`. -/
private theorem contDiffOn_cexp_mul_comp_add_mul_I {G : ℂ → ℂ} {n : WithTop ℕ∞}
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (ν w : ℝ) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ ↦ cexp (-(2 * π * I * ν * q.2 / w)) * G (q.2 + q.1 * I))
      {q | 0 < q.1} :=
  ((contDiff_cexp_twist ν w).comp contDiff_snd).contDiffOn.mul (hG.comp
    ((ofRealCLM.contDiff.comp contDiff_snd).add
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffOn
    fun q hq ↦ add_mul_I_mem_upperHalfPlaneSet q.2 hq)

/-- Differentiation in {lean}`y` under the integral over a horizontal segment. -/
private theorem hasDerivAt_integral_cexp_mul {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    (ν w a b : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ ↦ ∫ x in a..b, cexp (-(2 * π * I * ν * x / w)) * H (x + y * I))
      (∫ x in a..b, cexp (-(2 * π * I * ν * x / w)) * fderiv ℝ H (x + y * I) I) y := by
  set U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  set Φ : ℝ × ℝ → ℂ := fun q ↦ cexp (-(2 * π * I * ν * q.2 / w)) * H (q.2 + q.1 * I)
  have hΦ : ContDiffOn ℝ 1 Φ U := contDiffOn_cexp_mul_comp_add_mul_I hH ν w
  have hsub : {y} ×ˢ uIcc a b ⊆ U := fun q hq ↦ by
    simp only [mem_prod, mem_singleton_iff] at hq
    simpa [U, hq.1] using hy
  refine ((hasDerivAt_intervalIntegral_of_contDiffOn hU hΦ hsub).2).congr_deriv
    (intervalIntegral.integral_congr fun x _ ↦ ?_)
  -- the partial derivative of `Φ` in the first variable is the derivative along `I`
  have hq : (y, x) ∈ U := hy
  have h₁ : HasDerivAt (fun t ↦ Φ (t, x)) (fderiv ℝ Φ (y, x) (1, 0)) y :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) y ((hΦ.differentiableOn one_ne_zero _ hq).differentiableAt
      (hU.mem_nhds hq)).hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y x))
  have h₂ : HasDerivAt (fun t ↦ Φ (t, x))
      (cexp (-(2 * π * I * ν * x / w)) * fderiv ℝ H (x + y * I) I) y :=
    (hasDerivAt_comp_add_ofReal_mul_I
      (differentiableAt_of_contDiffOn one_ne_zero hH x hy)).const_mul
      (cexp (-(2 * π * I * ν * x / w)))
  exact h₁.unique h₂

/-- The modes of a $`C^n` function are $`C^n` in the height. -/
private theorem contDiffOn_lineMode {G : ℂ → ℂ} {n : ℕ∞}
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (w ν : ℝ) :
    ContDiffOn ℝ n (lineMode G w ν) (Ioi 0) :=
  contDiffOn_const.mul (ContDiffOn.parametric_intervalIntegral (μ := volume) isOpen_Ioi
    ((contDiffOn_cexp_mul_comp_add_mul_I hG ν w).mono fun _ hq ↦ hq.1))

/-- The {lean}`x`-derivative of a slice with multiplier $`e(\nu)` over the period {lean}`w` has the
same multiplier. -/
private theorem fderiv_ofReal_add_width_add_mul_I {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ} (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    (x : ℝ) :
    fderiv ℝ G (((x + w : ℝ) : ℂ) + y * I) 1 = cexp (2 * π * I * ν) * fderiv ℝ G (x + y * I) 1 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ G (((t + w : ℝ) : ℂ) + y * I))
      (fderiv ℝ G (((x + w : ℝ) : ℂ) + y * I) 1) x :=
    (hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn two_ne_zero hG (x + w) hy)).comp_add_const x w
  have h2 : HasDerivAt (fun t : ℝ ↦ G (((t + w : ℝ) : ℂ) + y * I))
      (cexp (2 * π * I * ν) * fderiv ℝ G (x + y * I) 1) x := by
    simp only [hper]
    exact (hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn two_ne_zero hG x hy)).const_mul _
  exact h1.unique h2

/-- Integrating the second $`x`-derivative against $`e(-\nu x/w)` over a period of the twisted slice
({name}`TauCeti.integral_cexp_mul_eq_neg_sq_mul_integral_of_hasDerivAt`). -/
private theorem integral_cexp_mul_fderiv_fderiv_one {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ} (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I)) :
    ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) *
        fderiv ℝ (fun q ↦ fderiv ℝ G q 1) (x + y * I) 1 =
      -(2 * π * ν / w) ^ 2 *
        ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) * G (x + y * I) := by
  have hper0 := hper 0
  have hper'0 := fderiv_ofReal_add_width_add_mul_I hG hy hper 0
  simp only [zero_add] at hper0 hper'0
  exact integral_cexp_mul_eq_neg_sq_mul_integral_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_comp_ofReal_add (differentiableAt_of_contDiffOn two_ne_zero hG x hy))
    (fun x _ ↦ hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn one_ne_zero
        (hG.fderiv_apply_of_isOpen isOpen_upperHalfPlaneSet (m := 1) (by norm_num) 1) x hy))
    (((hG.continuousOn_fderiv_fderiv_apply isOpen_upperHalfPlaneSet
      1).comp_ofReal_add_mul_I_upperHalfPlane hy).intervalIntegrable _ _)
    hper0 hper'0

/-- *The Fourier expansion of a twisted-periodic $`C^2` function along a horizontal line*
({name}`TauCeti.hasSum_integral_cexp_mul_mul_cexp_of_contDiff`). -/
private theorem hasSum_lineMode {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ}
    (hw : 0 < w) (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    (x : ℝ) :
    HasSum (fun n : ℤ ↦ lineMode G w (ν + n) y * cexp (2 * π * I * (ν + n) * x / w))
      (G (x + y * I)) := by
  have : Fact (0 < w) := ⟨hw⟩
  simpa only [lineMode, ofReal_add, ofReal_intCast] using
    hasSum_integral_cexp_mul_mul_cexp_of_contDiff (φ := fun t : ℝ ↦ G (t + y * I))
      (hG.comp_contDiff (contDiff_ofReal_add_mul_I y) fun t ↦
        add_mul_I_mem_upperHalfPlaneSet t hy) hper x

/-- *The mode equation along horizontal lines*, for {lean}`G` with $`-y^2 \Delta G = \lambda G` on
the line of height {lean}`y`. -/
private theorem deriv_deriv_lineMode {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet)
    {w : ℝ} (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    {lam : ℂ} (hΔ : ∀ x : ℝ, -((y : ℂ) ^ 2) * Δ G (x + y * I) = lam * G (x + y * I)) :
    deriv (deriv (lineMode G w ν)) y = ((2 * π * ν / w) ^ 2 - lam / y ^ 2) * lineMode G w ν y := by
  set E : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * ν * x / w))
  have hm1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (lineMode G w ν)
      ((w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I) t := fun t ht ↦
    (hasDerivAt_integral_cexp_mul (hG.of_le (by norm_num)) ν w 0 w ht).const_mul _
  have hm2 : HasDerivAt (fun t : ℝ ↦ (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I)
      ((w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ (fun q ↦ fderiv ℝ G q I) (x + y * I) I) y :=
    (hasDerivAt_integral_cexp_mul
      (hG.fderiv_apply_of_isOpen isOpen_upperHalfPlaneSet (m := 1) (by norm_num) I) ν w 0 w
      hy).const_mul _
  have hderiv : deriv (lineMode G w ν) =ᶠ[𝓝 y]
      fun t : ℝ ↦ (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I := by
    filter_upwards [Ioi_mem_nhds hy] with t ht using (hm1 t ht).deriv
  rw [hderiv.deriv_eq, hm2.deriv]
  -- the eigenvalue equation trades `∂ᵧ²` for `-λ/y²` and `-∂ₓ²`
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hpt (x : ℝ) : E x * fderiv ℝ (fun q ↦ fderiv ℝ G q I) (x + y * I) I =
      -(lam / y ^ 2) * (E x * G (x + y * I)) -
        E x * fderiv ℝ (fun q ↦ fderiv ℝ G q 1) (x + y * I) 1 := by
    have h := hΔ x
    have hd : DifferentiableAt ℝ (fderiv ℝ G) (x + y * I) :=
      ((hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds
        (add_mul_I_mem_upperHalfPlaneSet x hy))).fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hd] at h
    field_simp
    linear_combination -(E x) * h
  have hcE : Continuous E := by fun_prop
  have hint₁ : IntervalIntegrable (fun x ↦ E x * G (x + y * I)) volume 0 w :=
    (hcE.mul (hG.continuousOn.comp_ofReal_add_mul_I_upperHalfPlane hy)).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable
      (fun x ↦ E x * fderiv ℝ (fun q ↦ fderiv ℝ G q 1) (x + y * I) 1) volume 0 w :=
    (hcE.mul ((hG.continuousOn_fderiv_fderiv_apply isOpen_upperHalfPlaneSet
      1).comp_ofReal_add_mul_I_upperHalfPlane hy)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (μ := volume) fun x _ ↦ hpt x,
    intervalIntegral.integral_sub (hint₁.const_mul _) hint₂, intervalIntegral.integral_const_mul,
    integral_cexp_mul_fderiv_fderiv_one hG hy hper, lineMode]
  ring

/-! ### The expansion and the mode equation at a cusp -/

/-- The function {lean}`f` read in the coordinates $`x + iy` of the cusp $`\sigma \infty`, as a
function on $`\mathbb{C}`. -/
private def cuspCoord (σ : SL(2, ℤ)) (f : ℍ → ℂ) (p : ℂ) : ℂ :=
  f (σ • pt p.re p.im)

private theorem cuspCoord_ofReal_add (σ : SL(2, ℤ)) (f : ℍ → ℂ) (x y : ℝ) :
    cuspCoord σ f (x + y * I) = f (σ • pt x y) := by
  simp [cuspCoord]

private theorem fourierModeAt_eq_lineMode (σ : SL(2, ℤ)) (f : ℍ → ℂ) :
    fourierModeAt N σ f ν = lineMode (cuspCoord σ f) (cuspWidthGamma0 N σ) ν := by
  ext y
  simp [fourierModeAt_def, lineMode, cuspCoord_ofReal_add]

/-- On $`\mathbb{H}` the coordinate function of the cusp $`\sigma \infty` is
{lean}`fun τ ↦ f (σ • τ)` read through {name}`ofComplex`. -/
private theorem cuspCoord_eqOn (σ : SL(2, ℤ)) (f : ℍ → ℂ) :
    EqOn (cuspCoord σ f) ((fun τ ↦ f (σ • τ)) ∘ ofComplex) upperHalfPlaneSet := by
  intro p hp
  have h : pt p.re p.im = ofComplex p := by
    ext1
    rw [coe_pt _ hp, ofComplex_apply_of_im_pos hp, coe_mk, Complex.re_add_im]
  simp [cuspCoord, h]

private theorem contDiffOn_cuspCoord {n : WithTop ℕ∞}
    (hf : ∀ z : ℍ, ContDiffAt ℝ n (f ∘ ofComplex) z) (σ : SL(2, ℤ)) :
    ContDiffOn ℝ n (cuspCoord σ f) upperHalfPlaneSet := by
  refine ContDiffOn.congr (fun p hp ↦ ?_) (cuspCoord_eqOn σ f)
  have h := contDiffAt_comp_psl_smul (QuotientGroup.mk (Matrix.SpecialLinearGroup.map
    (Int.castRingHom ℝ) σ)) (f := f) (z := ⟨p, hp⟩) (hf _)
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards with q
  simp [pslMk_smul]

/-- The quasi-periodicity of {lean}`f` under the generator of the stabilizer of $`\sigma \infty`,
read along a horizontal line in the coordinate of the cusp. -/
private theorem cuspCoord_add_width
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    (hy : 0 < y) (x : ℝ) :
    cuspCoord σ f (((x + cuspWidthGamma0 N σ : ℝ) : ℂ) + y * I) =
      cexp (2 * π * I * ν) * cuspCoord σ f (x + y * I) := by
  rw [cuspCoord_ofReal_add, cuspCoord_ofReal_add, pt_add x _ hy, ← cuspGeneratorGamma0_smul_smul,
    hζ]

/-- *The Fourier expansion at the cusp $`\sigma \infty`.* Let {lean}`f` be $`C^2` and transform
under the generator $`\sigma T^w \sigma^{-1}` of the stabilizer of $`\sigma \infty` by the
multiplier $`e(\nu)`, where $`w = \operatorname{cuspWidthGamma0}(N, \sigma)` and {lean}`N` is
positive. Then for $`y > 0` and every real {lean}`x`,
$`f(\sigma(x + iy)) = \sum_{n \in \mathbb{Z}} g_{\nu + n}(y) e((\nu + n)x/w)` in terms of the
Fourier modes $`g_{\mu} = \operatorname{fourierModeAt}(N, \sigma, f, \mu)`. -/
theorem hasSum_fourierModeAt [NeZero N] (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ fourierModeAt N σ f (ν + n) y *
      cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) := by
  have h := hasSum_lineMode (contDiffOn_cuspCoord hf σ)
    (Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)) hy (cuspCoord_add_width hζ hy) x
  simpa only [fourierModeAt_eq_lineMode, ofReal_natCast, cuspCoord_ofReal_add] using h

/-- The Fourier modes of a $`C^n` function are $`C^n` functions of the height $`y > 0`. -/
theorem contDiffOn_fourierModeAt {n : ℕ∞} (hf : ∀ z : ℍ, ContDiffAt ℝ n (f ∘ ofComplex) z)
    (σ : SL(2, ℤ)) (ν : ℝ) : ContDiffOn ℝ n (fourierModeAt N σ f ν) (Ioi 0) := by
  rw [fourierModeAt_eq_lineMode]
  exact contDiffOn_lineMode (contDiffOn_cuspCoord hf σ) _ _

/-- *The mode equation.* Let {lean}`f` be $`C^2`, transform under the generator
$`\sigma T^w \sigma^{-1}` of the stabilizer of $`\sigma \infty` by the multiplier $`e(\nu)`, where
$`w = \operatorname{cuspWidthGamma0}(N, \sigma)`, and satisfy $`\Delta f = \lambda f` for the
hyperbolic Laplacian $`\Delta = -y^2 (\partial_x^2 + \partial_y^2)`. Then for $`y > 0` the Fourier
mode $`g_{\nu} = \operatorname{fourierModeAt}(N, \sigma, f, \nu)` satisfies
$`g_{\nu}'' = ((2\pi\nu/w)^2 - \lambda/y^2) g_{\nu}`, that is,
$`-y^2 g_{\nu}'' + (2\pi\nu/w)^2 y^2 g_{\nu} = \lambda g_{\nu}`. -/
theorem deriv_deriv_fourierModeAt (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    {lam : ℂ} (hΔ : ∀ z, hyperbolicLaplacian f z = lam * f z) (hy : 0 < y) :
    deriv (deriv (fourierModeAt N σ f ν)) y =
      ((2 * π * ν / cuspWidthGamma0 N σ) ^ 2 - lam / y ^ 2) * fourierModeAt N σ f ν y := by
  -- `Δ` commutes with `σ`, so the coordinate function is again an eigenfunction
  have hΔG (x : ℝ) : -((y : ℂ) ^ 2) * Δ (cuspCoord σ f) (x + y * I) =
      lam * cuspCoord σ f (x + y * I) := by
    have h := hyperbolicLaplacian_comp_smul (g := (σ : GL (Fin 2) ℝ)) (z := pt x y) (hf _)
    rw [hyperbolicLaplacian_apply, coe_pt x hy, im_pt x hy, hΔ] at h
    rw [cuspCoord_ofReal_add, (laplacian_congr_nhds ((cuspCoord_eqOn σ f).eventuallyEq_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds (add_mul_I_mem_upperHalfPlaneSet x hy)))).self_of_nhds]
    -- `h` is stated for the action of `σ` through `GL(2, ℝ)`; `sl_moeb` rewrites the action of
    -- `σ ∈ SL(2, ℤ)` in the goal into that form
    simpa only [ModularGroup.sl_moeb] using h
  have h := deriv_deriv_lineMode (contDiffOn_cuspCoord hf σ) hy (cuspCoord_add_width hζ hy) hΔG
  simpa only [fourierModeAt_eq_lineMode, ofReal_natCast] using h

/-! ### Maass forms -/

/-- *The Fourier expansion of a Maass form at the cusp $`\sigma \infty`*, at the frequencies
$`\nu + \mathbb{Z}` for $`e(\nu) = \operatorname{cuspMultiplier}(\chi, \sigma)`. -/
theorem IsMaassForm.hasSum_fourierModeAt [NeZero N] {lam : ℝ} (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ fourierModeAt N σ f (ν + n) y *
      cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) :=
  MaassForms.hasSum_fourierModeAt (fun z ↦ hf.isSmooth.contDiffAt 2 z)
    (fun z ↦ by rw [hν, hf.isAutomorphic.apply_cuspGeneratorGamma0_smul]) x hy

/-- *The mode equation for a Maass form* of eigenvalue $`\lambda`, at a frequency {lean}`ν` with
$`e(\nu) = \operatorname{cuspMultiplier}(\chi, \sigma)`:
$`-y^2 g_{\nu}'' + (2\pi\nu/w)^2 y^2 g_{\nu} = \lambda g_{\nu}`. -/
theorem IsMaassForm.deriv_deriv_fourierModeAt {lam : ℝ} (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (hy : 0 < y) :
    deriv (deriv (fourierModeAt N σ f ν)) y =
      ((2 * π * ν / cuspWidthGamma0 N σ) ^ 2 - lam / y ^ 2) * fourierModeAt N σ f ν y :=
  MaassForms.deriv_deriv_fourierModeAt (fun z ↦ hf.isSmooth.contDiffAt 2 z)
    (fun z ↦ by rw [hν, hf.isAutomorphic.apply_cuspGeneratorGamma0_smul])
    hf.hyperbolicLaplacian_eq hy

end TauCeti.MaassForms
