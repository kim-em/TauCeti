/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Plancherel's theorem after a substitution of the frequency variable

Let $`s \subseteq \mathbb{R}` be measurable, let $`\Psi : \mathbb{R} \to \mathbb{R}` be injective
and differentiable on $`s` with derivative $`\Psi'`, and let $`g : \mathbb{R} \to F` be integrable
and vanish almost everywhere off $`s`, with values in a complex Hilbert space. The oscillatory
integral

$`u(t) = \int \mathbf{e}(t \Psi(\xi)) g(\xi) \, d\xi`

is a Fourier integral in disguise: the substitution $`\eta = \Psi(\xi)` turns it into the Fourier
integral of $`\eta \mapsto g(\Psi^{-1} \eta) / |\Psi'(\Psi^{-1} \eta)|`, extended by zero off
$`\Psi '' s`. Plancherel's theorem in $`t` then gives

$`\int \|u(t)\|^2 \, dt = \int_s \|g(\xi)\|^2 / |\Psi'(\xi)| \, d\xi`

whenever the right-hand side is finite
({forward}`TauCeti.lintegral_eNorm_integral_fourierChar_mul_smul_sq`). Finiteness forces $`g` to
vanish almost everywhere on the critical set $`\{\Psi' = 0\}`, which the substitution does not see.
Working on a set lets one apply the identity on each interval of monotonicity of a phase that is not
globally injective.

For a dispersive group $`U(t)` on the line with symbol $`\exp(i t \varphi(2\pi\xi))`, the choice
$`\Psi(\xi) = \varphi(2\pi\xi) / (2\pi)` and $`g(\xi) = \mathbf{e}(x \xi) \mathcal{F}f(\xi)` makes
$`u(t) = U(t) f(x)`, and the identity is the sharp smoothing identity
$`\int |U(t) f(x)|^2 \, dt = \int |\mathcal{F}f(\xi)|^2 / |\varphi'(2\pi\xi)| \, d\xi` of Kenig,
Ponce and Vega, at every point $`x`. For the Airy group it gives Kato's smoothing identity for the
Korteweg–de Vries equation.

## Main statements

* {forward}`TauCeti.lintegral_eNorm_integral_fourierChar_mul_smul_sq`: Plancherel's theorem in $`t`
  for $`\int \mathbf{e}(t \Psi(\xi)) g(\xi) \, d\xi`.

## References

* C. E. Kenig, G. Ponce, L. Vega, _Oscillatory integrals and regularity of dispersive equations_,
  Indiana Univ. Math. J. 40 (1991), Theorem 4.1 and identity (4.4).
-/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform Real

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Set ℝ} {Ψ Ψ' : ℝ → ℝ} {g : ℝ → F}

/-- The function $`\eta \mapsto g(\xi) / |\Psi'(\xi)|` at $`\eta = -\Psi(\xi)` for $`\xi \in s`,
extended by zero off the image of {lean}`s` under $`-\Psi`. Its Fourier integral at $`t` is
$`\int \mathbf{e}(t \Psi(\xi)) g(\xi) \, d\xi` ({forward}`TauCeti.fourier_substitutionTransport`).
-/
private noncomputable def substitutionTransport (s : Set ℝ) (Ψ Ψ' : ℝ → ℝ) (g : ℝ → F) : ℝ → F :=
  Function.extend (fun ξ : s ↦ -Ψ ξ) (fun ξ : s ↦ |Ψ' ξ|⁻¹ • g ξ) 0

private theorem injective_neg_comp (hinj : InjOn Ψ s) :
    Function.Injective fun ξ : s ↦ -Ψ ξ :=
  fun a b h ↦ Subtype.ext (hinj a.property b.property (neg_inj.1 h))

private theorem injOn_neg_comp (hinj : InjOn Ψ s) : InjOn (fun ξ ↦ -Ψ ξ) s :=
  fun _ ha _ hb h ↦ hinj ha hb (neg_inj.1 h)

private theorem hasDerivWithinAt_neg_comp (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) :
    ∀ ξ ∈ s, HasDerivWithinAt (fun ξ ↦ -Ψ ξ) (-Ψ' ξ) s ξ :=
  fun ξ hξ ↦ (hΨ ξ hξ).neg

private theorem substitutionTransport_eq_zero {η : ℝ}
    (hη : η ∉ (fun ξ ↦ -Ψ ξ) '' s) : substitutionTransport s Ψ Ψ' g η = 0 := by
  refine (Function.extend_apply' _ _ _ ?_).trans (Pi.zero_apply η)
  rintro ⟨⟨ξ, hξ⟩, h⟩
  exact hη ⟨ξ, hξ, h⟩

private theorem substitutionTransport_neg_apply (hinj : InjOn Ψ s) {ξ : ℝ} (hξ : ξ ∈ s) :
    substitutionTransport s Ψ Ψ' g (-Ψ ξ) = |Ψ' ξ|⁻¹ • g ξ :=
  (injective_neg_comp hinj).extend_apply _ _ ⟨ξ, hξ⟩

omit [InnerProductSpace ℂ F] in
/-- If $`\int_s \|g\|^2 / |\Psi'|` is finite, then {lean}`g` vanishes almost everywhere on the
critical set $`\{\Psi' = 0\}` in {lean}`s`. -/
private theorem ae_eq_zero_of_deriv_eq_zero (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ)
    (hg : AEStronglyMeasurable g) (hfin : ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ ≠ ∞) :
    ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0 := by
  have hΨ'm : AEMeasurable Ψ' (volume.restrict s) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).measurable.comp_aemeasurable
      (aemeasurable_fderivWithin volume hs fun ξ hξ ↦ (hΨ ξ hξ).hasFDerivWithinAt)
  have hm : AEMeasurable (fun ξ ↦ ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ) (volume.restrict s) :=
    (hg.restrict.eNorm.pow_const 2).div hΨ'm.eNorm
  filter_upwards [ae_lt_top' hm hfin] with ξ hξ h0
  by_contra hne
  rw [h0, eNorm_zero, ENNReal.div_zero (pow_ne_zero 2 (eNorm_ne_zero.2 hne))] at hξ
  exact lt_irrefl _ hξ

/-- Where {lean}`g` vanishes on the critical set of {lean}`Ψ`, multiplying the transported function
back by the Jacobian $`|\Psi'|` recovers {lean}`g` on {lean}`s`. -/
private theorem abs_smul_substitutionTransport (hs : MeasurableSet s) (hinj : InjOn Ψ s)
    (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0) :
    ∀ᵐ ξ ∂volume.restrict s, |Ψ' ξ| • substitutionTransport s Ψ Ψ' g (-Ψ ξ) = g ξ := by
  filter_upwards [h0, ae_restrict_mem hs] with ξ hξ hξs
  by_cases ha : Ψ' ξ = 0
  · rw [ha, abs_zero, zero_smul, hξ ha]
  · rw [substitutionTransport_neg_apply hinj hξs, smul_inv_smul₀ (abs_ne_zero.2 ha)]

private theorem integrable_substitutionTransport (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) (hinj : InjOn Ψ s)
    (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0) (hg : Integrable g) :
    Integrable (substitutionTransport s Ψ Ψ' g) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ fun η hη ↦
    substitutionTransport_eq_zero hη
  refine (integrableOn_image_iff_integrableOn_abs_deriv_smul hs
    (hasDerivWithinAt_neg_comp hΨ) (injOn_neg_comp hinj) _).2 ?_
  refine hg.integrableOn.congr ?_
  filter_upwards [abs_smul_substitutionTransport (g := g) hs hinj h0] with ξ hξ
  rw [abs_neg, hξ]

/-- $`|a| \, \| |a|^{-1} v \|^2 = \|v\|^2 / |a|`, provided $`v = 0` when $`a = 0`. -/
private theorem ofReal_abs_mul_eNorm_inv_abs_smul_sq {a : ℝ} {v : F} (h : a = 0 → v = 0) :
    ENNReal.ofReal |a| * ‖|a|⁻¹ • v‖ₑ ^ 2 = ‖v‖ₑ ^ 2 / ‖a‖ₑ := by
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha, h ha]
  have hpos : 0 < |a| := abs_pos.2 ha
  have key : |a| * ‖|a|⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / |a| := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]
    field_simp
  simpa [← ofReal_norm, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, hpos]
    using congrArg ENNReal.ofReal key

/-- The square integral of the transported function is the weighted square integral of {lean}`g`
over {lean}`s`. -/
private theorem lintegral_eNorm_substitutionTransport_sq (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) (hinj : InjOn Ψ s)
    (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0) :
    ∫⁻ η, ‖substitutionTransport s Ψ Ψ' g η‖ₑ ^ 2 = ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ := by
  rw [← setLIntegral_eq_of_support_subset (s := (fun ξ ↦ -Ψ ξ) '' s) fun η hη ↦
      by_contra fun h ↦ hη <| by simp [substitutionTransport_eq_zero h],
    lintegral_image_eq_lintegral_abs_deriv_mul hs
      (hasDerivWithinAt_neg_comp hΨ) (injOn_neg_comp hinj)]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [(ae_restrict_iff' hs).1 h0] with ξ hξ hξs
  rw [abs_neg, substitutionTransport_neg_apply hinj hξs,
    ofReal_abs_mul_eNorm_inv_abs_smul_sq (hξ hξs)]

/-- The Fourier integral of the transported function at {lean}`t` is
$`\int \mathbf{e}(t \Psi(\xi)) g(\xi) \, d\xi`. -/
private theorem fourier_substitutionTransport (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) (hinj : InjOn Ψ s)
    (hgs : ∀ᵐ ξ, ξ ∉ s → g ξ = 0) (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0)
    (t : ℝ) :
    𝓕 (substitutionTransport s Ψ Ψ' g) t = ∫ ξ, 𝐞 (t * Ψ ξ) • g ξ := by
  rw [Real.fourier_real_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (fun ξ ↦ -Ψ ξ) '' s) fun η hη ↦ by
        rw [substitutionTransport_eq_zero hη, smul_zero],
    integral_image_eq_integral_abs_deriv_smul hs
      (hasDerivWithinAt_neg_comp hΨ) (injOn_neg_comp hinj),
    ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := s)
      (f := fun ξ ↦ 𝐞 (t * Ψ ξ) • g ξ) (hgs.mono fun ξ hξ hξs ↦ by
      rw [hξ hξs, smul_zero])]
  refine setIntegral_congr_ae₀ hs.nullMeasurableSet ?_
  filter_upwards [(ae_restrict_iff' hs).1 (abs_smul_substitutionTransport (g := g) hs hinj h0)]
    with ξ hξ hξs
  rw [abs_neg, smul_comm, hξ hξs, neg_mul, neg_neg, mul_comm]

/-- *Plancherel's theorem after a substitution of the frequency variable.* Let
$`s \subseteq \mathbb{R}` be measurable and $`\Psi : \mathbb{R} \to \mathbb{R}` injective and
differentiable on {lean}`s` with derivative {lean}`Ψ'`. If {lean}`g` is integrable, vanishes almost
everywhere off {lean}`s`, and has $`\int_s \|g\|^2 / |\Psi'| < \infty`, then

$`\int \left\| \int \mathbf{e}(t \Psi(\xi)) g(\xi) \, d\xi \right\|^2 dt = \int_s \|g(\xi)\|^2 / |\Psi'(\xi)| \, d\xi`.

For the symbol $`\exp(i t \varphi(2\pi\xi))` of a dispersive group on the line,
$`\Psi(\xi) = \varphi(2\pi\xi) / (2\pi)` has $`\Psi'(\xi) = \varphi'(2\pi\xi)`, and this is the
smoothing identity of Kenig, Ponce and Vega. Taking for {lean}`s` an interval of monotonicity of
$`\varphi` lets one apply it piecewise to phases that are not globally injective. -/
theorem lintegral_eNorm_integral_fourierChar_mul_smul_sq [CompleteSpace F]
    (hs : MeasurableSet s) (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ)
    (hinj : InjOn Ψ s) (hg : Integrable g) (hgs : ∀ᵐ ξ, ξ ∉ s → g ξ = 0)
    (hfin : ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ ≠ ∞) :
    ∫⁻ t, ‖∫ ξ, 𝐞 (t * Ψ ξ) • g ξ‖ₑ ^ 2 = ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ := by
  have h0 := ae_eq_zero_of_deriv_eq_zero hs hΨ hg.aestronglyMeasurable hfin
  have hGi := integrable_substitutionTransport hs hΨ hinj h0 hg
  have hGl := lintegral_eNorm_substitutionTransport_sq (g := g) hs hΨ hinj h0
  have hG₂ : MemLp (substitutionTransport s Ψ Ψ' g) 2 :=
    hGi.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2
      (hGl ▸ lt_top_iff_ne_top.2 hfin)
  simp_rw [← fourier_substitutionTransport (g := g) hs hΨ hinj hgs h0]
  rw [← eLpNorm_two_sq_eq_lintegral hGi.continuous_fourier.aestronglyMeasurable,
    hGi.eLpNorm_fourier_two_eq hG₂, eLpNorm_two_sq_eq_lintegral hGi.aestronglyMeasurable, hGl]

end TauCeti
