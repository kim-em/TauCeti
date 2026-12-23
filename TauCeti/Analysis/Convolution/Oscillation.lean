/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.MetricSpace.LogLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative of a convolution and the oscillation of a function

Let $`\rho` be a compactly supported $`C^1` kernel and $`f` a locally integrable function. The
integral of the derivative of $`\rho` vanishes, so a constant may be subtracted from $`f` in

$`D(\rho \star f)(x) = \int D\rho(t) f(x - t)\, dt`.

Hence the derivative at $`x` is bounded by the oscillation of $`f` around $`x` at the scale of the
support of $`\rho` ({forward}`HasCompactSupport.norm_fderiv_convolution_left_le_of_dist_le`). This
bounds the derivative of the mollification of a function which is neither bounded nor Lipschitz, if
it has a modulus of continuity. For example, the convolution of $`\rho` with a log-Lipschitz map
$`f` is Lipschitz, with a constant that depends only on $`\rho` and on the constant of $`f`
({forward}`TauCeti.LogLipschitzWith.lipschitzWith_convolution_left`).

The same subtraction bounds the error of a convolution itself. For a continuous compactly supported
kernel $`k` and a bilinear map $`L`,

$`(k \star f)(x) - L(\int k)(f(x)) = \int L(k(t))(f(x - t) - f(x))\, dt`

({forward}`HasCompactSupport.convolution_sub_eq_integral`), so this error is at most
$`C \int \|k(t)\| \|f(x - t) - f(x)\|\, dt` when $`\|L a b\| \le C \|a\| \|b\|`
({forward}`HasCompactSupport.eNorm_convolution_sub_le_lintegral`). Here and below the norms are
extended norms and the integrals are lower Lebesgue integrals in $`\mathbb{R}\ge0\infty`; local
integrability of $`f` alone does not make these bounds finite. The bound on $`D(\rho \star f)(x)`
above is the case $`k = D\rho` of this estimate. Minkowski's integral inequality turns the pointwise
bound into the $`L^p` bound

$`\|k \star f - L(\int k) f\|_p \le C \int \|k(t)\| \|f(\cdot + t) - f\|_p\, dt`

for $`1 \le p < \infty` ({forward}`HasCompactSupport.eLpNorm_convolution_sub_le_lintegral`), an
inequality between the {name}`MeasureTheory.eLpNorm` extended seminorm and a lower Lebesgue
integral, either of which may be infinite. For a normalized mollifier, $`\int k = 1`, this controls
the mollification error by the $`L^p` modulus of continuity of $`f`. For the derivative of a
mollifier, $`\int k = 0`, it controls the derivative of the mollification by the same modulus
({forward}`HasCompactSupport.eLpNorm_fderiv_convolution_left_le_lintegral`).

## Implementation notes

The bilinear map $`L` enters through a constant $`C` with $`\|L a b\| \le C \|a\| \|b\|` rather than
through its operator norm $`\|L\|`. For the derivative of a mollifier $`L` is
{name}`ContinuousLinearMap.precompL` (at $`E`) of the scalar multiplication
{name}`ContinuousLinearMap.lsmul` over $`\mathbb{R}`, a map
$`(E \to_{L[\mathbb{R}]} \mathbb{R}) \to_{L[\mathbb{R}]} F \to_{L[\mathbb{R}]} E \to_{L[\mathbb{R}]} F`.
With all of pinned Mathlib imported,
instance search fails to synthesize {name}`Norm` (and {name}`SeminormedAddCommGroup`) on this
three-fold nested space of continuous linear maps, as it does already for
{lean}`ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ`. So $`\|L\|` cannot be written there, and Mathlib's
{name (full := ContinuousLinearMap.norm_precompL_le)}`norm_precompL_le` cannot be applied to this
$`L`. The hypothesis is discharged directly with $`C = 1` instead.

## References

* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Princeton,
  1970, §A.1 (Minkowski's integral inequality).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ρ : E → ℝ} {f : E → F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- The bilinear map $`(a, b) \mapsto (v \mapsto a v \cdot b)`, through which the derivative of a
kernel acts in a convolution, satisfies $`\|a v \cdot b\| \le \|a\| \|b\| \|v\|`. -/
private theorem norm_precompL_lsmul_apply_le (a : E →L[ℝ] ℝ) (b : F) :
    ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E a b‖ ≤ (1 : ℝ≥0) * ‖a‖ * ‖b‖ := by
  have h : (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E a b = a.smulRight b := by
    ext v
    simp only [precompL_apply, lsmul_apply, smulRight_apply]
  rw [h, NNReal.coe_one, one_mul]
  exact (norm_smulRight_apply a b).le

section Translation

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {k : E → G}

omit [CompleteSpace F] in
/-- *The error of a convolution as an integral of increments.* For a continuous compactly
supported kernel {lean}`k`, a continuous bilinear map {lean}`L` and a locally integrable {lean}`f`,
$`(k \star f)(x) - L(\int k)(f(x)) = \int L(k(t))(f(x - t) - f(x))\, dt`. -/
theorem HasCompactSupport.convolution_sub_eq_integral (hkc : HasCompactSupport k)
    (hk : Continuous k) (L : G →L[ℝ] F →L[ℝ] H) (hf : LocallyIntegrable f μ) (x : E) :
    (k ⋆[L, μ] f) x - L (∫ t, k t ∂μ) (f x) = ∫ t, L (k t) (f (x - t) - f x) ∂μ := by
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport hkc
  have hint : Integrable (fun t ↦ L (k t) (f (x - t))) μ := hkc.convolutionExists_left L hk hf x
  have hintc : Integrable (fun t ↦ L (k t) (f x)) μ := (L.flip (f x)).integrable_comp hki
  have hconst : L (∫ t, k t ∂μ) (f x) = ∫ t, L (k t) (f x) ∂μ :=
    ((L.flip (f x)).integral_comp_comm hki).symm
  rw [convolution_def, hconst, ← integral_sub hint hintc]
  simp only [map_sub]

omit [CompleteSpace F] in
/-- *The error of a convolution is bounded by the oscillation.* For a continuous compactly supported
kernel {lean}`k`, a continuous bilinear map {lean}`L` with $`\|L a b\| \le C \|a\| \|b\|` and a
locally integrable {lean}`f`,
$`\|(k \star f)(x) - L(\int k)(f(x))\| \le C \int \|k(t)\| \|f(x - t) - f(x)\|\, dt`. -/
theorem HasCompactSupport.eNorm_convolution_sub_le_lintegral (hkc : HasCompactSupport k)
    (hk : Continuous k) {L : G →L[ℝ] F →L[ℝ] H} {C : ℝ≥0} (hL : ∀ a b, ‖L a b‖ ≤ C * ‖a‖ * ‖b‖)
    (hf : LocallyIntegrable f μ) (x : E) :
    ‖(k ⋆[L, μ] f) x - L (∫ t, k t ∂μ) (f x)‖ₑ ≤
      C * ∫⁻ t, ‖k t‖ₑ * ‖f (x - t) - f x‖ₑ ∂μ := by
  rw [hkc.convolution_sub_eq_integral hk L hf x, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  have h := ENNReal.ofReal_le_ofReal (hL (k t) (f (x - t) - f x))
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm, ofReal_norm, mul_assoc] at h

omit [CompleteSpace F] in
/-- *The $`L^p` error of a convolution is bounded by the $`L^p` modulus of continuity.* For a
continuous compactly supported kernel {lean}`k`, a continuous bilinear map {lean}`L` with
$`\|L a b\| \le C \|a\| \|b\|`, a locally integrable {lean}`f` and $`1 \le p < \infty`,
$`\|k \star f - L(\int k) f\|_p \le C \int \|k(t)\| \|f(\cdot + t) - f\|_p\, dt`. The left side is
the {name}`eLpNorm` extended seminorm and the right side a lower Lebesgue integral; both may be
infinite, since local integrability of {lean}`f` alone does not make the translation increments
$`f (\cdot + t) - f` lie in $`L^p`. -/
theorem HasCompactSupport.eLpNorm_convolution_sub_le_lintegral (hkc : HasCompactSupport k)
    (hk : Continuous k) {L : G →L[ℝ] F →L[ℝ] H} {C : ℝ≥0} (hL : ∀ a b, ‖L a b‖ ≤ C * ‖a‖ * ‖b‖)
    (hf : LocallyIntegrable f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ (k ⋆[L, μ] f) x - L (∫ t, k t ∂μ) (f x)) p μ ≤
      C * ∫⁻ t, ‖k t‖ₑ * eLpNorm (fun x ↦ f (x + t) - f x) p μ ∂μ := by
  have hF : AEStronglyMeasurable (Function.uncurry fun x t ↦ L (k t) (f (x - t) - f x))
      (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun z : E × E ↦ f (z.1 - z.2)) (μ.prod μ) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)
    have h2 : AEStronglyMeasurable (fun z : E × E ↦ f z.1) (μ.prod μ) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact L.continuous₂.comp_aestronglyMeasurable₂ (hk.comp continuous_snd).aestronglyMeasurable
      (h1.sub h2)
  -- Write the error as an integral of increments, then apply Minkowski's integral inequality.
  simp_rw [hkc.convolution_sub_eq_integral hk L hf]
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF hp hp_top).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun t ↦ ?_
  -- At a fixed step `t`, the inner `Lᵖ` norm is that of a translation increment.
  have hm : AEStronglyMeasurable (fun x ↦ f (x - t) - f x) μ :=
    (hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_right μ t)).sub
      hf.aestronglyMeasurable
  have htr : eLpNorm (fun x ↦ f (x - t) - f x) p μ = eLpNorm (fun x ↦ f (x + t) - f x) p μ := by
    rw [← eLpNorm_comp_add_right (fun x ↦ f (x - t) - f x) t, ← eLpNorm_neg]
    simp only [add_sub_cancel_right, Pi.neg_def, neg_sub]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((L (k t)).continuous.comp_aestronglyMeasurable hm) (.of_forall fun x ↦ hL _ _) p).trans_eq ?_
  rw [htr, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, mul_assoc]

/-- *The derivative of a mollification is bounded by the $`L^p` modulus of continuity.* For a
compactly supported $`C^1` kernel {lean}`ρ`, a locally integrable {lean}`f` and $`1 \le p < \infty`,
$`\|D(\rho \star f)\|_p \le \int \|D\rho(t)\| \|f(\cdot + t) - f\|_p\, dt`. As in
{name}`HasCompactSupport.eLpNorm_convolution_sub_le_lintegral`, this is an inequality between an
{name}`eLpNorm` extended seminorm and a lower Lebesgue integral, and both sides may be infinite. -/
theorem HasCompactSupport.eLpNorm_fderiv_convolution_left_le_lintegral (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 1 ρ) (hf : LocallyIntegrable f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f)) p μ ≤
      ∫⁻ t, ‖fderiv ℝ ρ t‖ₑ * eLpNorm (fun x ↦ f (x + t) - f x) p μ ∂μ := by
  set L : (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E
  -- The derivative of `ρ` integrates to zero, so `D(ρ ⋆ f) = Dρ ⋆ f - (∫ Dρ) f`.
  have hD : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f) =
      fun x ↦ (fderiv ℝ ρ ⋆[L, μ] f) x - L (∫ t, fderiv ℝ ρ t ∂μ) (f x) := by
    simp only [TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hρ hρc, map_zero, zero_apply,
      sub_zero]
    exact hρc.fderiv_convolution_left _ hρ hf
  rw [hD]
  simpa only [ENNReal.coe_one, one_mul] using (hρc.fderiv ℝ).eLpNorm_convolution_sub_le_lintegral
    (L := L) (C := 1) (hρ.continuous_fderiv one_ne_zero)
    (fun a b ↦ norm_precompL_lsmul_apply_le a b) hf hp hp_top

end Translation

/-- *The derivative of a convolution is bounded by the oscillation.* Let {lean}`ρ` be a compactly
supported $`C^1` kernel and {lean}`f` a locally integrable function. If $`f(x - t)` is within
{lean}`M` of {lean}`f x` for every $`t` in the support of {lean}`ρ`, then
$`\|D(\rho \star f)(x)\| \le M \int \|D\rho\|`. -/
theorem HasCompactSupport.norm_fderiv_convolution_left_le_of_dist_le
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hf : LocallyIntegrable f μ) {x : E}
    {M : ℝ} (hM : ∀ t ∈ tsupport ρ, dist (f (x - t)) (f x) ≤ M) :
    ‖fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f) x‖ ≤ M * ∫ t, ‖fderiv ℝ ρ t‖ ∂μ := by
  rcases isEmpty_or_nonempty (tsupport ρ) with hρ0 | ⟨t₀, ht₀⟩
  · -- The kernel vanishes, so does the convolution.
    have h0 : ρ = 0 := funext fun t ↦ image_eq_zero_of_notMem_tsupport fun ht ↦ hρ0.false ⟨t, ht⟩
    simp [h0]
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM t₀ ht₀)
  have hDc := hρ.continuous_fderiv one_ne_zero
  have hD : Integrable (fderiv ℝ ρ) μ := hDc.integrable_of_hasCompactSupport (hρc.fderiv ℝ)
  -- `D(ρ ⋆ f)(x)` is the error of the convolution of `Dρ`, whose integral vanishes.
  have h := (hρc.fderiv ℝ).eNorm_convolution_sub_le_lintegral (C := 1)
    (L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E) hDc
    (fun a b ↦ norm_precompL_lsmul_apply_le a b) hf x
  rw [TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hρ hρc, map_zero, zero_apply, sub_zero,
    ← hρc.fderiv_convolution_left _ hρ hf, ENNReal.coe_one, one_mul] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hM0, ofReal_integral_norm_eq_lintegral_eNorm hD,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ tsupport ρ
  · rw [mul_comm (ENNReal.ofReal M)]
    gcongr
    rw [← ofReal_norm, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hM t ht)
  · rw [fderiv_of_notMem_tsupport ℝ ht, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_mul,
      mul_zero]

/-- *The convolution of a log-Lipschitz map with a compactly supported $`C^1` kernel is Lipschitz.*
If the support of {lean}`ρ` lies in the closed ball of radius {lean}`R` around $`0` and {lean}`f` is
log-Lipschitz with constant {lean}`C`, then $`\rho \star f` is Lipschitz with constant
$`C (R + 1) \int \|D\rho\|`.
-/
theorem TauCeti.LogLipschitzWith.lipschitzWith_convolution_left {C : ℝ≥0}
    (hf : LogLipschitzWith C f) (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) {R : ℝ}
    (hR : ∀ t ∈ tsupport ρ, ‖t‖ ≤ R) :
    LipschitzWith (C * (R + 1) * ∫ t, ‖fderiv ℝ ρ t‖ ∂μ).toNNReal (ρ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hloc : LocallyIntegrable f μ := hf.continuous.locallyIntegrable
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((hρc.contDiff_convolution_left _ hρ hloc).differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine (hρc.norm_fderiv_convolution_left_le_of_dist_le hρ hloc fun t ht ↦ ?_).trans
    (Real.le_coe_toNNReal _)
  refine (hf.dist_le_mul_add_one _ _).trans ?_
  gcongr
  simpa using hR t ht
