/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
-- Proof-only: a function is almost everywhere at most its essential supremum on the sublevel
-- sets of a real function, `TauCeti.ae_le_essSup_restrict_preimage_Iic`.
import TauCeti.MeasureTheory.Function.EssSup.Iic
import scripts.DocRoles

set_option doc.verso true

/-!
# The radial envelope of a function

For a function $`k` on a normed space with a measure $`\mu`, the _radial envelope_ of $`k` is the
profile

$`\operatorname{radialEnvelope}(\mu, k, r) = \operatorname{ess\,sup}_{\|y\| \ge r} \|k(y)\|_e`,

the essential supremum of $`\|k\|_e` outside the open ball of radius $`r` about the origin
({forward}`TauCeti.radialEnvelope`). It is a radially decreasing majorant of $`k`, and the least one
on $`[0, \infty)` when open sets are measurable:

* it is antitone, hence measurable ({forward}`TauCeti.radialEnvelope_antitone`,
  {forward}`TauCeti.measurable_radialEnvelope`), and it may take the value $`\infty`, for instance
  near $`0`;
* it dominates $`k` almost everywhere,
  $`\|k(y)\|_e \le \operatorname{radialEnvelope}(\mu, k, \|y\|)`
  ({forward}`TauCeti.ae_eNorm_le_radialEnvelope`);
* if the open sets are measurable, it lies below every profile $`\psi` that is antitone on
  $`[0, \infty)` and dominates $`k` almost everywhere, at every radius $`r \ge 0`
  ({forward}`TauCeti.radialEnvelope_le_of_ae_le`).

Consequently, when the open sets are measurable,
$`\int \operatorname{radialEnvelope}(\mu, k, \|y\|) \, d\mu(y)` is the smallest mass of a radially
decreasing majorant of $`k` ({forward}`TauCeti.lintegral_radialEnvelope_le`). It dominates
$`\int \|k\|_e` and equals it when $`\|k\|_e` is almost everywhere a radially nonincreasing function
of $`\|y\|` ({forward}`TauCeti.lintegral_radialEnvelope_eq_lintegral_eNorm`). Kernels for which this
mass is finite are exactly those with an integrable radially decreasing majorant. For an additive
Haar measure $`\mu` on a proper normed additive group, convolution of such a kernel with a function
$`f` whose extended norm $`\|f\|_e` is almost everywhere measurable is controlled by the maximal
function of $`f` (see
{name (scope := "TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel")}`TauCeti.lintegral_eNorm_mul_eNorm_sub_le_lintegral_radialEnvelope_mul_maximalFunction`).

The domination almost everywhere uses no measurability of $`k`. For each fixed $`k`, it is the case
$`\varphi = -\|\cdot\|` of the bound
$`f(y) \le \operatorname{essSup}(f, \mu|_{\varphi^{-1}(\operatorname{Iic}(\varphi(y)))})`, valid for
almost every $`y` for each fixed function $`f` and each function $`\varphi` into a linear order with
a second-countable order topology ({name}`TauCeti.ae_le_essSup_restrict_preimage_Iic`), which is
proved by covering the exceptional set, for each rational level, by countably many null truncations.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume II_,
  Section 8.2.a, pp. 184–185.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter III,
  §2.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

section Norm

variable {E G : Type*} [Norm E] [MeasurableSpace E] [ENorm G] {μ : Measure E} {k : E → G}

/-- The *radial envelope* of {lean}`k` with respect to {lean}`μ`: at radius {lean}`r` it is the
essential supremum of $`\|k\|_e` on {lean}`{y : E | r ≤ ‖y‖}`, the complement of the open ball of
radius {lean}`r` about the origin. It dominates {lean}`k` almost everywhere, and when open sets are
measurable it is, on $`[0, \infty)`, the least radially decreasing majorant of {lean}`k` almost
everywhere. -/
noncomputable def radialEnvelope (μ : Measure E) (k : E → G) (r : ℝ) : ℝ≥0∞ :=
  essSup (fun y ↦ ‖k y‖ₑ) (μ.restrict {y | r ≤ ‖y‖})

theorem radialEnvelope_def (μ : Measure E) (k : E → G) (r : ℝ) :
    radialEnvelope μ k r = essSup (fun y ↦ ‖k y‖ₑ) (μ.restrict {y | r ≤ ‖y‖}) := (rfl)

/-- Kernels whose extended norms agree almost everywhere have the same radial envelope. -/
theorem radialEnvelope_congr_ae {H : Type*} [ENorm H] {k' : E → H}
    (h : (fun y ↦ ‖k y‖ₑ) =ᵐ[μ] (fun y ↦ ‖k' y‖ₑ)) :
    radialEnvelope μ k = radialEnvelope μ k' := by
  funext r
  exact essSup_congr_ae (ae_restrict_of_ae h)

/-- The radial envelope with respect to the zero measure is zero. -/
@[simp]
theorem radialEnvelope_zero_measure (k : E → G) (r : ℝ) :
    radialEnvelope (0 : Measure E) k r = 0 := by
  simp [radialEnvelope_def]

/-- The radial envelope of the zero kernel is zero. -/
@[simp]
theorem radialEnvelope_zero {H : Type*} [TopologicalSpace H] [ESeminormedAddMonoid H]
    (μ : Measure E) (r : ℝ) : radialEnvelope μ (0 : E → H) r = 0 := by
  simp [radialEnvelope_def, ← bot_eq_zero', essSup_const_bot]

/-- The radial envelope is antitone: a larger radius leaves a smaller region. -/
theorem radialEnvelope_antitone : Antitone (radialEnvelope μ k) := fun _ _ hrs ↦
  essSup_mono_measure' (Measure.restrict_mono (fun _ hy ↦ hrs.trans hy) le_rfl)

/-- The radial envelope is measurable, being antitone. -/
@[fun_prop]
theorem measurable_radialEnvelope : Measurable (radialEnvelope μ k) :=
  radialEnvelope_antitone.measurable

/-- *The radial envelope dominates the function almost everywhere*:
$`\|k(y)\|_e \le \operatorname{radialEnvelope}(\mu, k, \|y\|)` for {lean}`μ`-almost every $`y`. No
measurability of {lean}`k` is needed. -/
theorem ae_eNorm_le_radialEnvelope : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ radialEnvelope μ k ‖y‖ := by
  filter_upwards [ae_le_essSup_restrict_preimage_Iic (ν := μ) (fun y ↦ -‖y‖)
    (fun y ↦ ‖k y‖ₑ)] with y hy
  have hset : (fun z : E ↦ -‖z‖) ⁻¹' Iic (-‖y‖) = {z | ‖y‖ ≤ ‖z‖} := by
    ext z
    simp
  rwa [hset] at hy

/-- The integral of $`\|k\|_e` is at most the mass of the radial envelope. -/
theorem lintegral_eNorm_le_lintegral_radialEnvelope :
    ∫⁻ y, ‖k y‖ₑ ∂μ ≤ ∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ :=
  lintegral_mono_ae ae_eNorm_le_radialEnvelope

end Norm

section SeminormedAddGroup

variable {E G : Type*} [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [ENorm G] {μ : Measure E} {k : E → G} {r : ℝ}

omit [OpensMeasurableSpace E] in
/-- At a nonpositive radius the radial envelope is the essential supremum of $`\|k\|_e`. -/
theorem radialEnvelope_of_nonpos (hr : r ≤ 0) :
    radialEnvelope μ k r = essSup (fun y ↦ ‖k y‖ₑ) μ := by
  have hset : {y : E | r ≤ ‖y‖} = univ := eq_univ_of_forall fun y ↦ hr.trans (norm_nonneg y)
  rw [radialEnvelope_def, hset, Measure.restrict_univ]

/-- *Minimality of the radial envelope.* If {lean}`ψ` is antitone on $`[0, \infty)` and
$`\|k(y)\|_e \le \psi(\|y\|)` almost everywhere, then the radial envelope of {lean}`k` is at most
{lean}`ψ` on $`[0, \infty)`. -/
theorem radialEnvelope_le_of_ae_le {ψ : ℝ → ℝ≥0∞} (hψ : AntitoneOn ψ (Ici 0))
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ψ ‖y‖) (hr : 0 ≤ r) : radialEnvelope μ k r ≤ ψ r := by
  have hs : MeasurableSet {y : E | r ≤ ‖y‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hk] with y hyr hy
  exact hy.trans (hψ hr (norm_nonneg y) hyr)

/-- The mass of the radial envelope is at most that of every radially decreasing majorant. -/
theorem lintegral_radialEnvelope_le {ψ : ℝ → ℝ≥0∞} (hψ : AntitoneOn ψ (Ici 0))
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ψ ‖y‖) :
    ∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ ≤ ∫⁻ y, ψ ‖y‖ ∂μ :=
  lintegral_mono fun y ↦ radialEnvelope_le_of_ae_le hψ hk (norm_nonneg y)

/-- If $`\|k\|_e` agrees almost everywhere with $`\psi \|\cdot\|` for a profile {lean}`ψ` that is
antitone on $`[0, \infty)`, then the radial envelope of {lean}`k` has the mass of $`\|k\|_e`. -/
theorem lintegral_radialEnvelope_eq_lintegral_eNorm {ψ : ℝ → ℝ≥0∞} (hψ : AntitoneOn ψ (Ici 0))
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ = ψ ‖y‖) :
    ∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ = ∫⁻ y, ‖k y‖ₑ ∂μ :=
  le_antisymm ((lintegral_radialEnvelope_le hψ (hk.mono fun _ h ↦ h.le)).trans_eq
    (lintegral_congr_ae (hk.mono fun _ h ↦ h.symm))) lintegral_eNorm_le_lintegral_radialEnvelope

end SeminormedAddGroup

end TauCeti
