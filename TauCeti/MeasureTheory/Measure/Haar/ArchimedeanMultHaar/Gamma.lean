/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.PiUnits
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# Gamma integrals on a product of copies of $`\mathbb{C}^x`

Let $`\Phi` be a finite type, and give $`(\mathbb{C}^x)^{\Phi}` the product of the multiplicative
Haar measures $`2 dx dy / (x^2 + y^2)` of its factors ({name}`TauCeti.complexUnitsMultHaar`). For
$`m : \Phi \to \mathbb{N}`, the *gamma weight* is the Gaussian times a character of weight $`m`,
$`\operatorname{complexUnitsGammaWeight}(m, a) = \exp(-\sum_{\tau} |a_{\tau}|^2) \cdot \prod_{\tau} |a_{\tau}|^{2 m_{\tau}}`,
and the _gamma integral_ at a real $`x` is
$`\operatorname{complexUnitsGammaIntegral}(m, x) = \int \operatorname{complexUnitsGammaWeight}(m, a) \cdot |a|^x \, da`,
where $`|a| = \prod_{\tau} |a_{\tau}|^2`. These are the archimedean zeta integrals of the Gaussian
test function at a CM field, with $`\Phi` its set of infinite places.

The integral factors over $`\Phi`, and each factor is a classical Gamma integral. So for $`x` with
$`0 < m_{\tau} + x` for every $`\tau`,
$`\operatorname{complexUnitsGammaIntegral}(m, x) = \prod_{\tau} 2\pi \cdot \Gamma(m_{\tau} + x)`
({forward}`TauCeti.complexUnitsGammaIntegral_eq_prod`). In particular the integrand is integrable
there, the gamma integral is positive, and it is real-analytic in $`x`.

## Main definitions

* $`\operatorname{complexUnitsGammaWeight}(m, a)`: the Gaussian $`\exp(-\sum_{\tau} |a_{\tau}|^2)`
  times $`\prod_{\tau} |a_{\tau}|^{2 m_{\tau}}`.
* $`\operatorname{complexUnitsGammaIntegral}(m, x)`: the integral of
  $`\operatorname{complexUnitsGammaWeight}(m, a) \cdot |a|^x` over $`(\mathbb{C}^x)^{\Phi}`.

## Main results

* {forward}`TauCeti.integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar`: the one-variable integral
  $`\int \exp(-|z|^2) (|z|^2)^c \, d^{\times}z` over $`\mathbb{C}^x` is $`2\pi \cdot \Gamma(c)` for
  $`0 < c`.
* {forward}`TauCeti.complexUnitsGammaIntegral_eq_prod`:
  $`\operatorname{complexUnitsGammaIntegral}(m, x) = \prod_{\tau} 2\pi \cdot \Gamma(m_{\tau} + x)`.
* {forward}`TauCeti.complexUnitsGammaIntegral_pos`,
  {forward}`TauCeti.integrable_complexUnitsGammaWeight_mul_rpow`,
  {forward}`TauCeti.analyticOnNhd_complexUnitsGammaIntegral` and
  {forward}`TauCeti.analyticOnNhd_ofReal_complexUnitsGammaIntegral`: when $`0 < m_{\tau} + x` for
  every $`\tau`, the gamma integral is positive, its integrand is integrable, and it is
  real-analytic in $`x`, as a real-valued and as a complex-valued function.
* {forward}`TauCeti.complexUnitsGammaIntegral_pos_of_le`,
  {forward}`TauCeti.integrable_complexUnitsGammaWeight_mul_rpow_of_le` and
  {forward}`TauCeti.analyticOnNhd_ofReal_complexUnitsGammaIntegral_of_le`: the same for $`x > -k`,
  where $`k \le m_{\tau}` for every $`\tau`; the analyticity statement is the complex-valued one.
* {forward}`TauCeti.integral_complexUnitsGammaWeight_piUnits_mul_rpow` and
  {forward}`TauCeti.integrable_complexUnitsGammaWeight_piUnits_mul_rpow`: on the units of
  $`\Phi \to \mathbb{C}` (through {name}`MulEquiv.piUnits`), the gamma integral against any
  left-invariant measure $`\mu` finite on compacts is
  $`\operatorname{haarScalarFactor}(\mu, \operatorname{unitsPiMultHaar}(\Phi))` times
  $`\operatorname{complexUnitsGammaIntegral}(m, x)` (for
  $`\mu = \operatorname{unitsPiMultHaar}(\Phi)` the factor is $`1`, by
  {name (full := MeasureTheory.Measure.haarScalarFactor_self)}`Measure.haarScalarFactor_self`), and
  the integrand is integrable when $`0 < m_{\tau} + x` for every $`\tau`.

## Provenance

The definitions and the positivity, integrability and analyticity statements follow the source's
gamma weight, the source's gamma integral, the source's integrability lemma for the gamma weight
times a power, the source's positivity lemma for the gamma weight, the source's positivity lemma for
the gamma integral and the source's analyticity lemma for the gamma integral in
[src/Lib/SiegelWeil/Tower/FunctionalEquation.lean][FunctionalEquation] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). There they are stated on the units of $`\operatorname{InfinitePlace}(E) \to \mathbb{C}` for a
CM field $`E`, with the Haar measure of that group, and proved by a domination bound and a general
Mellin-analyticity lemma; the closed form is only a remark there. Here they are stated for any
finite $`\Phi` with the product of the Haar measures of $`\mathbb{C}^x`, and all of them are derived
from the closed form
{forward (full := TauCeti.complexUnitsGammaIntegral_eq_prod)}`complexUnitsGammaIntegral_eq_prod`,
which is new. The statements on the units of $`\Phi \to \mathbb{C}` are in the form of the source's
gamma integral there, an integral against a Haar measure of that group; their comparison with the
product measure is new.

[FunctionalEquation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Tower/FunctionalEquation.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory Real Set

namespace TauCeti

variable {Φ : Type*} [Fintype Φ]

/-- The *gamma weight* on $`(\mathbb{C}^x)^{\Phi}` for a weight $`m : \Phi \to \mathbb{N}`: the
Gaussian $`\exp(-\sum_{\tau} |a_{\tau}|^2)` times $`\prod_{\tau} |a_{\tau}|^{2 m_{\tau}}`. -/
noncomputable def complexUnitsGammaWeight (m : Φ → ℕ) (a : Φ → ℂˣ) : ℝ :=
  rexp (-∑ τ, ‖(a τ : ℂ)‖ ^ 2) * ∏ τ, (‖(a τ : ℂ)‖ ^ 2) ^ m τ

/-- The *gamma integral* $`\int \operatorname{complexUnitsGammaWeight}(m, a) \cdot |a|^x \, da` over
$`(\mathbb{C}^x)^{\Phi}`, for the product of the Haar measures $`2 dx dy / (x^2 + y^2)` of the
factors, where $`|a| = \prod_{\tau} |a_{\tau}|^2`. By
{forward}`TauCeti.complexUnitsGammaIntegral_eq_prod` it is
$`\prod_{\tau} 2\pi \cdot \Gamma(m_{\tau} + x)` when every $`m_{\tau} + x` is positive. -/
noncomputable def complexUnitsGammaIntegral (m : Φ → ℕ) (x : ℝ) : ℝ :=
  ∫ a, complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x
    ∂Measure.pi fun _ : Φ ↦ complexUnitsMultHaar

theorem complexUnitsGammaWeight_def (m : Φ → ℕ) (a : Φ → ℂˣ) :
    complexUnitsGammaWeight m a = rexp (-∑ τ, ‖(a τ : ℂ)‖ ^ 2) * ∏ τ, (‖(a τ : ℂ)‖ ^ 2) ^ m τ :=
  (rfl)

theorem complexUnitsGammaIntegral_def (m : Φ → ℕ) (x : ℝ) :
    complexUnitsGammaIntegral m x = ∫ a, complexUnitsGammaWeight m a *
      (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x ∂Measure.pi fun _ : Φ ↦ complexUnitsMultHaar :=
  (rfl)

/-- *The Gamma integral on $`\mathbb{C}^x`.* For $`0 < c`,
$`\int \exp(-|z|^2) (|z|^2)^c \, d^{\times}z = 2\pi \cdot \Gamma(c)` for the Haar measure
$`2 dx dy / (x^2 + y^2)`. -/
theorem integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar {c : ℝ} (hc : 0 < c) :
    ∫ z : ℂˣ, rexp (-‖(z : ℂ)‖ ^ 2) * (‖(z : ℂ)‖ ^ 2) ^ c ∂complexUnitsMultHaar =
      2 * π * Gamma c := by
  rw [integral_complexUnitsMultHaar (fun w ↦ rexp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ c),
    integral_complexMultHaar_comp_norm (fun t ↦ rexp (-t ^ 2) * (t ^ 2) ^ c),
    integral_multHaar_eq_setIntegral]
  have h : ∫ t in Ioi (0 : ℝ), t⁻¹ • (rexp (-t ^ 2) * (t ^ 2) ^ c) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 * c - 1) * rexp (-t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [smul_eq_mul, rpow_two, ← rpow_natCast, ← rpow_mul ht.le, rpow_sub_one ht.ne']
    push_cast
    ring
  rw [h, integral_rpow_mul_exp_neg_rpow two_pos (by linarith), smul_eq_mul]
  ring_nf

/-- The integrand of the gamma integral is the product over {lean}`Φ` of the one-variable integrands
$`\exp(-|z|^2) (|z|^2)^{m_{\tau} + x}`. -/
theorem complexUnitsGammaWeight_mul_rpow_eq_prod (m : Φ → ℕ) (x : ℝ) (a : Φ → ℂˣ) :
    complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x =
      ∏ τ, rexp (-‖(a τ : ℂ)‖ ^ 2) * (‖(a τ : ℂ)‖ ^ 2) ^ ((m τ : ℝ) + x) := by
  have h_sq (τ : Φ) : 0 < ‖(a τ : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.2 (a τ).ne_zero) 2
  rw [complexUnitsGammaWeight_def, ← Real.finsetProd_rpow _ _ fun τ _ ↦ (h_sq τ).le,
    ← Finset.sum_neg_distrib, exp_sum, mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [rpow_add (h_sq τ), rpow_natCast]

variable {m : Φ → ℕ}

/-- *The gamma integral in closed form.* If $`0 < m_{\tau} + x` for every $`\tau`, then
$`\operatorname{complexUnitsGammaIntegral}(m, x) = \prod_{\tau} 2\pi \cdot \Gamma(m_{\tau} + x)`. -/
theorem complexUnitsGammaIntegral_eq_prod {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    complexUnitsGammaIntegral m x = ∏ τ, 2 * π * Gamma ((m τ : ℝ) + x) := by
  simp_rw [complexUnitsGammaIntegral_def, complexUnitsGammaWeight_mul_rpow_eq_prod]
  rw [integral_fintype_prod_eq_prod (fun τ (z : ℂˣ) ↦
    rexp (-‖(z : ℂ)‖ ^ 2) * (‖(z : ℂ)‖ ^ 2) ^ ((m τ : ℝ) + x))]
  exact Finset.prod_congr rfl fun τ _ ↦ integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar (hx τ)

/-- The gamma integral is positive when $`0 < m_{\tau} + x` for every $`\tau`. -/
theorem complexUnitsGammaIntegral_pos {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    0 < complexUnitsGammaIntegral m x := by
  rw [complexUnitsGammaIntegral_eq_prod hx]
  exact Finset.prod_pos fun τ _ ↦ by have := Gamma_pos_of_pos (hx τ); positivity

/-- The gamma weight is positive. -/
theorem complexUnitsGammaWeight_pos (a : Φ → ℂˣ) : 0 < complexUnitsGammaWeight m a :=
  mul_pos (exp_pos _) <| Finset.prod_pos fun τ _ ↦
    pow_pos (pow_pos (norm_pos_iff.2 (a τ).ne_zero) 2) (m τ)

/-- The integrand $`\operatorname{complexUnitsGammaWeight}(m, a) \cdot |a|^x` of the gamma integral
is integrable when $`0 < m_{\tau} + x` for every $`\tau`. -/
theorem integrable_complexUnitsGammaWeight_mul_rpow {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    Integrable (fun a : Φ → ℂˣ ↦ complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
  Integrable.of_integral_ne_zero (complexUnitsGammaIntegral_pos hx).ne'

/-- The gamma integral is real-analytic on the open half-line of the {lean}`x` with
$`0 < m_{\tau} + x` for every $`\tau`. -/
theorem analyticOnNhd_complexUnitsGammaIntegral :
    AnalyticOnNhd ℝ (complexUnitsGammaIntegral m) {x | ∀ τ, 0 < (m τ : ℝ) + x} := by
  intro x hx
  have h_open : IsOpen {x : ℝ | ∀ τ, 0 < (m τ : ℝ) + x} := by
    have h : IsOpen (⋂ τ, {x : ℝ | 0 < (m τ : ℝ) + x}) := isOpen_iInter_of_finite fun τ ↦
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    convert h using 1
    ext
    simp
  have h_eq : complexUnitsGammaIntegral m =ᶠ[nhds x]
      fun y ↦ ∏ τ, 2 * π * Gamma ((m τ : ℝ) + y) :=
    Filter.eventually_of_mem (h_open.mem_nhds hx) fun y hy ↦ complexUnitsGammaIntegral_eq_prod hy
  refine AnalyticAt.congr ?_ h_eq.symm
  exact Finset.analyticAt_fun_prod _ fun τ _ ↦ analyticAt_const.mul <|
    (Real.analyticAt_Gamma fun n h ↦ by
      linarith [hx τ, (n.cast_nonneg : (0 : ℝ) ≤ n)]).comp (analyticAt_const.add analyticAt_id)

/-- The gamma integral, as a complex-valued function, is real-analytic on the open half-line of
the {lean}`x` with $`0 < m_{\tau} + x` for every $`\tau`. -/
theorem analyticOnNhd_ofReal_complexUnitsGammaIntegral :
    AnalyticOnNhd ℝ (fun x ↦ (complexUnitsGammaIntegral m x : ℂ)) {x | ∀ τ, 0 < (m τ : ℝ) + x} :=
  fun x hx ↦ (Complex.ofRealCLM.analyticAt _).comp (analyticOnNhd_complexUnitsGammaIntegral x hx)

/-! ### The forms with a lower bound $`k \le m_{\tau}` -/

variable {k : ℕ}

omit [Fintype Φ] in
private theorem pos_add_of_le (hk : ∀ τ, k ≤ m τ) {x : ℝ} (hx : -(k : ℝ) < x) (τ : Φ) :
    0 < (m τ : ℝ) + x := by
  linarith [(Nat.cast_le (α := ℝ)).2 (hk τ)]

/-- The gamma integral is positive for $`x > -k`, where $`k \le m_{\tau}` for every $`\tau`. -/
theorem complexUnitsGammaIntegral_pos_of_le (hk : ∀ τ, k ≤ m τ) {x : ℝ} (hx : -(k : ℝ) < x) :
    0 < complexUnitsGammaIntegral m x :=
  complexUnitsGammaIntegral_pos (pos_add_of_le hk hx)

/-- The integrand of the gamma integral is integrable for $`x > -k`, where $`k \le m_{\tau}` for
every $`\tau`. -/
theorem integrable_complexUnitsGammaWeight_mul_rpow_of_le (hk : ∀ τ, k ≤ m τ) {x : ℝ}
    (hx : -(k : ℝ) < x) :
    Integrable (fun a : Φ → ℂˣ ↦ complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
  integrable_complexUnitsGammaWeight_mul_rpow (pos_add_of_le hk hx)

/-- The gamma integral, as a complex-valued function, is real-analytic in $`x > -k`, where
$`k \le m_{\tau}` for every $`\tau`. -/
theorem analyticOnNhd_ofReal_complexUnitsGammaIntegral_of_le (hk : ∀ τ, k ≤ m τ) :
    AnalyticOnNhd ℝ (fun x ↦ (complexUnitsGammaIntegral m x : ℂ)) (Ioi (-(k : ℝ))) :=
  analyticOnNhd_ofReal_complexUnitsGammaIntegral.mono fun _ hx ↦ pos_add_of_le hk hx

section PiUnits

/-! ### The gamma integral on $`(\Phi \to \mathbb{C})^x` -/

variable (Φ) (m : Φ → ℕ)

/-- *The gamma integral on $`(\Phi \to \mathbb{C})^x`.* For a left-invariant measure {lean}`μ` on
$`(\Phi \to \mathbb{C})^x` that is finite on compacts, the integral of the gamma integrand, read
through {name}`MulEquiv.piUnits`, is {lean}`complexUnitsGammaIntegral m x` times
{lean}`Measure.haarScalarFactor μ (unitsPiMultHaar Φ)`, which depends only on {lean}`μ` (and is
positive when {lean}`μ` is a Haar measure). -/
theorem integral_complexUnitsGammaWeight_piUnits_mul_rpow (μ : Measure (Φ → ℂ)ˣ)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (x : ℝ) :
    ∫ a : (Φ → ℂ)ˣ, complexUnitsGammaWeight m (MulEquiv.piUnits a) *
      (∏ τ, ‖(MulEquiv.piUnits a τ : ℂ)‖ ^ 2) ^ x ∂μ =
        Measure.haarScalarFactor μ (unitsPiMultHaar Φ) * complexUnitsGammaIntegral m x := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ (unitsPiMultHaar Φ)]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, complexUnitsGammaIntegral_def,
    ← (measurePreserving_piUnits Φ).integral_comp'
      (fun b ↦ complexUnitsGammaWeight m b * (∏ τ, ‖(b τ : ℂ)‖ ^ 2) ^ x),
    MeasurableEquiv.coe_piUnits]

/-- The gamma integrand on $`(\Phi \to \mathbb{C})^x` is integrable against every left-invariant
measure that is finite on compacts, when $`0 < m_{\tau} + x` for every $`\tau`. -/
theorem integrable_complexUnitsGammaWeight_piUnits_mul_rpow (μ : Measure (Φ → ℂ)ˣ)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    Integrable (fun a : (Φ → ℂ)ˣ ↦ complexUnitsGammaWeight m (MulEquiv.piUnits a) *
      (∏ τ, ‖(MulEquiv.piUnits a τ : ℂ)‖ ^ 2) ^ x) μ := by
  rw [Measure.isMulLeftInvariant_eq_smul μ (unitsPiMultHaar Φ)]
  refine Integrable.smul_measure_nnreal ?_
  rw [← MeasurableEquiv.coe_piUnits]
  exact (measurePreserving_piUnits Φ).integrable_comp_of_integrable
    (integrable_complexUnitsGammaWeight_mul_rpow hx)

end PiUnits

end TauCeti
