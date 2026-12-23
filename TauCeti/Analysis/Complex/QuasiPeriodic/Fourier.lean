/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Complex.ExpSeries
import TauCeti.Analysis.Complex.Laurent.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.RiemannLebesgue
import Mathlib.Analysis.Analytic.IsolatedZeros
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted Fourier analysis of quasi-periodic entire functions

Via the exponential coordinate $`w = \exp(2\pi i z)` ({lean}`Function.Periodic.qParam 1`) and
Laurent expansion of periodic cusp functions on $`\mathbb{C} \setminus \{0\}`
({name}`TauCeti.hasLaurentSeriesOnAnnulus_cuspFunction`), every entire function
$`s : \mathbb{C} \to \mathbb{C}` satisfying $`s(z + 1) = \exp(2\pi i\alpha) \cdot s(z)` expands into
a twisted Fourier series with coefficients
$`\operatorname{twistedFourierCoeff}(\alpha, s, m) = \operatorname{fourierCoeffOn}(\operatorname{zero\_lt\_one}, t \mapsto \exp(-2\pi i\alpha t) \cdot s(t), m)`.
More generally, an entire $`s` with $`s(z + T) = \exp(\mu T) \cdot s(z)` for a period $`T > 0` and a
complex exponent $`\mu` is the sum of $`\sum c_n e^{(\mu + 2\pi i n/T)z}`, where $`c_n` are the
Fourier coefficients on $`[0, T]` of $`t \mapsto \exp(-\mu t) \cdot s(t)`.

## Main definitions

* {forward}`TauCeti.twistedFourierCoeff`: the $`m`-th twisted Fourier coefficient on $`[0, 1]`.

## Main results

* {forward}`TauCeti.twistedFourierCoeff_eq_integral`: the explicit integral formula
  $`\int_0^1 \exp(-2\pi i(m + \alpha)t) \cdot s(t) \, dt`.
* {forward}`TauCeti.twistedFourierCoeff_zero`, {forward}`TauCeti.twistedFourierCoeff_smul`,
  {forward}`TauCeti.twistedFourierCoeff_add`, and
  {forward}`TauCeti.twistedFourierCoeff_add_intCast`: linearity and integer twist-shift reindexing
  of {forward (full := TauCeti.twistedFourierCoeff)}`twistedFourierCoeff`.
* {forward}`TauCeti.hasSum_twistedFourierCoeff`: twisted Fourier expansion of quasi-periodic entire
  functions.
* {forward}`TauCeti.summable_norm_twistedFourierCoeff_mul_exp` and
  {forward}`TauCeti.summable_norm_twistedFourierCoeff`: exponential coefficient decay and absolute
  summability.
* {forward}`TauCeti.hasSum_fourierCoeffOn_mul_cexp` and
  {forward}`TauCeti.superGeometricDecay_fourierCoeffOn`: Fourier expansion of entire functions with
  $`s(z + T) = \exp(\mu T) \cdot s(z)`, and super-geometric decay of its coefficients.
* {forward}`TauCeti.tsum_mul_cexp_add_ofReal` and {forward}`TauCeti.fourierCoeffOn_tsum_mul_cexp`:
  conversely, $`\sum c_n e^{(\mu + 2\pi i n/T)z}` satisfies $`s(z + T) = \exp(\mu T) \cdot s(z)`,
  and for absolutely summable $`c` the $`c_n` are its Fourier coefficients on $`[0, T]`.
* {forward}`TauCeti.tendsto_twistedFourierCoeff_zero`: Riemann–Lebesgue decay of
  {forward (full := TauCeti.twistedFourierCoeff)}`twistedFourierCoeff`.
* {forward}`TauCeti.eq_zero_of_twistedFourierCoeff_eq_zero`: an entire function with all twisted
  Fourier coefficients zero vanishes identically.
* {forward}`TauCeti.periodic_cexp_mul_of_add_one`: $`1`-periodicity of
  $`z \mapsto \exp(-2\pi i(m + \alpha)z) \cdot s(z)` for quasi-periodic $`s`, and
  {forward}`TauCeti.periodic_cexp_neg_mul_mul`: $`T`-periodicity of
  $`z \mapsto \exp(-\mu z) \cdot s(z)` when $`s(z + T) = \exp(\mu T) \cdot s(z)`.

## References

* David Mumford, _Tata Lectures on Theta I_, Progress in Mathematics 28, Birkhäuser, 1983,
  Chapter I, §1–§4.
* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, 2nd edition, Grundlehren
  der mathematischen Wissenschaften 302, Springer, 2004, Chapter 2 and Chapter 3.
-/

public section

open Complex Filter Metric Set
open scoped Real ENNReal Topology

namespace TauCeti

/-- The {lean}`m`-th twisted Fourier coefficient of $`s : \mathbb{C} \to \mathbb{C}` with real shift
{lean}`α`, defined as the {lean}`m`-th Fourier coefficient on $`[0, 1]` of the untwisted restriction
$`t \mapsto \exp(-2\pi i\alpha t) \cdot s(t)`. -/
noncomputable def twistedFourierCoeff (α : ℝ) (s : ℂ → ℂ) (m : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn zero_lt_one (fun t : ℝ => cexp (-2 * π * I * α * t) * s t) m

/-- Unfolding {name}`twistedFourierCoeff` in terms of {name}`AddCircle.fourierCoeffOn`. -/
theorem twistedFourierCoeff_def (α : ℝ) (s : ℂ → ℂ) (m : ℤ) :
    twistedFourierCoeff α s m =
      AddCircle.fourierCoeffOn zero_lt_one (fun t : ℝ => cexp (-2 * π * I * α * t) * s t) m :=
  (rfl)

/-- Explicit integral formula $`\int_0^1 \exp(-2\pi i(m + \alpha)t) \cdot s(t) \, dt` for
{name}`twistedFourierCoeff`. -/
theorem twistedFourierCoeff_eq_integral (α : ℝ) (s : ℂ → ℂ) (m : ℤ) :
    twistedFourierCoeff α s m = ∫ t in (0 : ℝ)..1, cexp (-2 * π * I * (m + α) * t) * s t := by
  rw [twistedFourierCoeff_def, AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [smul_eq_mul, AddCircle.fourier_coe_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Shifting the twist parameter {lean}`α` by an integer {lean}`a` shifts the Fourier mode index by
{lean}`a`. -/
@[simp]
theorem twistedFourierCoeff_add_intCast (α : ℝ) (a : ℤ) (s : ℂ → ℂ) (m : ℤ) :
    twistedFourierCoeff (α + a) s m = twistedFourierCoeff α s (m + a) := by
  simp only [twistedFourierCoeff_eq_integral]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast
  ring_nf

/-- The twisted Fourier coefficients of the zero function vanish. -/
@[simp]
theorem twistedFourierCoeff_zero (α : ℝ) (m : ℤ) :
    twistedFourierCoeff α 0 m = 0 := by
  simp [twistedFourierCoeff_eq_integral]

/-- {name}`twistedFourierCoeff` commutes with complex scalar multiplication. -/
@[simp]
theorem twistedFourierCoeff_smul (α : ℝ) (c : ℂ) (s : ℂ → ℂ) (m : ℤ) :
    twistedFourierCoeff α (c • s) m = c * twistedFourierCoeff α s m := by
  have hfun : (fun t : ℝ => cexp (-2 * π * I * α * t) * (c • s) t) =
      c • fun t : ℝ => cexp (-2 * π * I * α * t) * s t := by
    ext t
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [twistedFourierCoeff_def, hfun, AddCircle.fourierCoeffOn_const_smul, smul_eq_mul,
    ← twistedFourierCoeff_def]

/-- {name}`twistedFourierCoeff` is additive on functions interval-integrable on $`[0, 1]`. -/
theorem twistedFourierCoeff_add {α : ℝ} {s₁ s₂ : ℂ → ℂ}
    (hs₁ : IntervalIntegrable (fun t : ℝ => s₁ t) MeasureTheory.volume 0 1)
    (hs₂ : IntervalIntegrable (fun t : ℝ => s₂ t) MeasureTheory.volume 0 1) (m : ℤ) :
    twistedFourierCoeff α (s₁ + s₂) m =
      twistedFourierCoeff α s₁ m + twistedFourierCoeff α s₂ m := by
  have hexp : ContinuousOn (fun t : ℝ => cexp (-2 * π * I * α * t)) (uIcc (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_ofReal).cexp).continuousOn
  simp only [twistedFourierCoeff_def, Pi.add_apply, mul_add]
  exact fourierCoeffOn_add zero_lt_one (hs₁.continuousOn_mul hexp) (hs₂.continuousOn_mul hexp) m

/-- If $`s(z + 1) = \exp(2\pi i\alpha) \cdot s(z)`, then
$`z \mapsto \exp(-2\pi i(m + \alpha)z) \cdot s(z)` is $`1`-periodic for every integer
$`m : \mathbb{Z}`. -/
theorem periodic_cexp_mul_of_add_one {α : ℝ} {s : ℂ → ℂ}
    (h1 : ∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) (m : ℤ) :
    Function.Periodic (fun z => cexp (-2 * π * I * (m + α) * z) * s z) 1 := by
  intro z
  simp only [h1, ← mul_assoc, ← Complex.exp_add]
  have hexp : -2 * π * I * (m + α) * (z + 1) + 2 * π * I * α =
      -2 * π * I * (m + α) * z + (-m : ℤ) * (2 * π * I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add _ ((-m : ℤ) * (2 * π * I)), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If $`s(z + T) = \exp(\mu T) \cdot s(z)`, then $`z \mapsto \exp(-\mu z) \cdot s(z)` is
{lean}`T`-periodic. -/
theorem periodic_cexp_neg_mul_mul {T : ℝ} {μ : ℂ} {s : ℂ → ℂ}
    (hper : ∀ z, s (z + T) = cexp (μ * T) * s z) :
    Function.Periodic (fun z ↦ cexp (-(μ * z)) * s z) T := by
  intro z
  simp only [hper, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma hasLaurentSeriesOnAnnulus_cuspFunction_cexp_neg_mul_mul {T : ℝ} (hT : 0 < T)
    {μ : ℂ} {s : ℂ → ℂ} (hs : Differentiable ℂ s) (hper : ∀ z, s (z + T) = cexp (μ * T) * s z) :
    HasLaurentSeriesOnAnnulus (Function.Periodic.cuspFunction T fun z ↦ cexp (-(μ * z)) * s z)
      (AddCircle.fourierCoeffOn hT fun t : ℝ ↦ cexp (-(μ * t)) * s t) 0 0 ⊤ :=
  hasLaurentSeriesOnAnnulus_cuspFunction hT (by fun_prop) (periodic_cexp_neg_mul_mul hper)

/-- *Fourier expansion of a quasi-periodic entire function.* If {lean}`s` is entire and
$`s(z + T) = \exp(\mu T) \cdot s(z)` with $`T > 0` and $`\mu : \mathbb{C}`, then
$`s(z) = \sum c_n e^{(\mu + 2\pi i n/T)z}` for every $`z \in \mathbb{C}`, where the $`c_n` are the
Fourier coefficients on $`[0, T]` of $`t \mapsto \exp(-\mu t) \cdot s(t)`. -/
theorem hasSum_fourierCoeffOn_mul_cexp {T : ℝ} (hT : 0 < T) {μ : ℂ} {s : ℂ → ℂ}
    (hs : Differentiable ℂ s) (hper : ∀ z, s (z + T) = cexp (μ * T) * s z) (z : ℂ) :
    HasSum (fun n : ℤ ↦ AddCircle.fourierCoeffOn hT (fun t : ℝ ↦ cexp (-(μ * t)) * s t) n *
      cexp ((μ + n * (2 * π * I / T)) * z)) (s z) := by
  have hL := hasLaurentSeriesOnAnnulus_cuspFunction_cexp_neg_mul_mul hT hs hper
  have hq : Function.Periodic.qParam T z ∈ eball 0 ⊤ \ closedBall 0 0 := by
    refine ⟨by simp, fun hmem => ?_⟩
    exact Function.Periodic.qParam_ne_zero z (by simpa using hmem)
  have hsum := (hL.hasSum hq).mul_left (cexp (μ * z))
  simp only [Function.Periodic.eq_cuspFunction hT.ne' (periodic_cexp_neg_mul_mul hper)] at hsum
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, Periodic.qParam_zpow, ← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  ring

/-- *Decay of Fourier coefficients of a quasi-periodic entire function.* If {lean}`s` is entire and
$`s(z + T) = \exp(\mu T) \cdot s(z)` with $`T > 0`, the Fourier coefficients on $`[0, T]` of
$`t \mapsto \exp(-\mu t) \cdot s(t)` decay faster than every geometric sequence. -/
theorem superGeometricDecay_fourierCoeffOn {T : ℝ} (hT : 0 < T) {μ : ℂ} {s : ℂ → ℂ}
    (hs : Differentiable ℂ s) (hper : ∀ z, s (z + T) = cexp (μ * T) * s z) :
    SuperGeometricDecay (AddCircle.fourierCoeffOn hT fun t : ℝ ↦ cexp (-(μ * t)) * s t) :=
  .of_summable_norm_mul_zpow fun _ hρ ↦
    (hasLaurentSeriesOnAnnulus_cuspFunction_cexp_neg_mul_mul hT hs hper).summable_norm_mul_zpow hρ
      ENNReal.ofReal_lt_top

/-- Shifting {lean}`z` by {lean}`T` multiplies $`\sum_n c(n) \cdot e^{(\mu + 2\pi i n/T)z}` by
$`e^{\mu T}`, for every $`c : \mathbb{Z} \to \mathbb{C}`: the sum of such a series satisfies
$`s(z + T) = \exp(\mu T) \cdot s(z)`. -/
theorem tsum_mul_cexp_add_ofReal (c : ℤ → ℂ) (T : ℝ) (μ z : ℂ) :
    ∑' n, c n * cexp ((μ + n * (2 * π * I / T)) * (z + T)) =
      cexp (μ * T) * ∑' n, c n * cexp ((μ + n * (2 * π * I / T)) * z) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  calc c n * cexp ((μ + n * (2 * π * I / T)) * (z + T))
      = c n * cexp (μ * T + (μ + n * (2 * π * I / T)) * z + n * (2 * π * I)) := by
        congr 2
        field_simp
        ring
    _ = cexp (μ * T) * (c n * cexp ((μ + n * (2 * π * I / T)) * z)) := by
        rw [Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
        ring

/-- *The coefficients of an exponential series.* If $`\sum \|c_n\| < \infty` and $`T > 0`, the
$`c_n` are the Fourier coefficients on $`[0, T]` of
$`t \mapsto \exp(-\mu t) \cdot \sum c_n e^{(\mu + 2\pi i n/T)t}`. This is the converse of
{name}`TauCeti.hasSum_fourierCoeffOn_mul_cexp`. -/
theorem fourierCoeffOn_tsum_mul_cexp {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ}
    (hc : Summable fun n ↦ ‖c n‖) (μ : ℂ) (m : ℤ) :
    AddCircle.fourierCoeffOn hT
      (fun t : ℝ ↦ cexp (-(μ * t)) * ∑' n, c n * cexp ((μ + n * (2 * π * I / T)) * t)) m =
      c m := by
  have : Fact (0 < T - 0) := ⟨by simpa using hT⟩
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  -- The function is the lift of `∑ c_n e^{2πint/T}` from the circle of length `T`.
  have hf : (fun t : ℝ ↦ cexp (-(μ * t)) * ∑' n, c n * cexp ((μ + n * (2 * π * I / T)) * t)) =
      fun t : ℝ ↦ ∑' n, AddCircle.fourier n (t : AddCircle (T - 0)) • c n := by
    funext t
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, mul_left_comm, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  rw [hf, ← congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := T - 0) hc) m,
    AddCircle.fourierCoeffOn_eq_integral,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, add_sub_cancel]

/-- {lean}`twistedFourierCoeff α s` are the Fourier coefficients on $`[0, 1]` of
$`t \mapsto \exp(-\mu t) \cdot s(t)` for $`\mu = 2\pi i\alpha`. -/
private lemma twistedFourierCoeff_eq_fourierCoeffOn (α : ℝ) (s : ℂ → ℂ) :
    twistedFourierCoeff α s =
      AddCircle.fourierCoeffOn zero_lt_one fun t : ℝ ↦ cexp (-(2 * π * I * α * t)) * s t := by
  funext m
  simp only [twistedFourierCoeff_def, neg_mul]

private lemma add_one_eq_cexp_mul_ofReal_one {α : ℝ} {s : ℂ → ℂ}
    (h1 : ∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) (z : ℂ) :
    s (z + ((1 : ℝ) : ℂ)) = cexp (2 * π * I * α * ((1 : ℝ) : ℂ)) * s z := by
  simpa using h1 z

/-- *Twisted Fourier expansion.* Every entire function $`s : \mathbb{C} \to \mathbb{C}` satisfying
$`s(z + 1) = \exp(2\pi i\alpha) \cdot s(z)` is the sum of its twisted Fourier series at every
$`z \in \mathbb{C}`. -/
theorem hasSum_twistedFourierCoeff {α : ℝ} {s : ℂ → ℂ} (hs : Differentiable ℂ s)
    (h1 : ∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) (z : ℂ) :
    HasSum (fun m : ℤ => twistedFourierCoeff α s m * cexp (2 * π * I * (m + α) * z)) (s z) := by
  rw [twistedFourierCoeff_eq_fourierCoeffOn]
  refine (hasSum_fourierCoeffOn_mul_cexp zero_lt_one hs (add_one_eq_cexp_mul_ofReal_one h1)
    z).congr_fun fun m ↦ ?_
  congr 2
  push_cast
  ring

/-- The twisted Fourier coefficients of a quasi-periodic entire function decay faster than every
exponential weight $`\exp(-2\pi m y)`. -/
theorem summable_norm_twistedFourierCoeff_mul_exp {α : ℝ} {s : ℂ → ℂ} (hs : Differentiable ℂ s)
    (h1 : ∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) (y : ℝ) :
    Summable (fun m : ℤ => ‖twistedFourierCoeff α s m‖ * Real.exp (-2 * π * m * y)) := by
  have hL := hasLaurentSeriesOnAnnulus_cuspFunction_cexp_neg_mul_mul zero_lt_one hs
    (add_one_eq_cexp_mul_ofReal_one h1)
  have hsum := hL.summable_norm_mul_zpow (ρ := Real.exp (-2 * π * y)) (Real.exp_pos _)
    (ENNReal.ofReal_lt_top)
  rw [← twistedFourierCoeff_eq_fourierCoeffOn] at hsum
  refine hsum.congr fun m => ?_
  congr 1
  rw [← Real.exp_intCast_mul]
  congr 1
  ring

/-- The twisted Fourier coefficients of a quasi-periodic entire function are absolutely summable. -/
theorem summable_norm_twistedFourierCoeff {α : ℝ} {s : ℂ → ℂ} (hs : Differentiable ℂ s)
    (h1 : ∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) :
    Summable (fun m : ℤ => ‖twistedFourierCoeff α s m‖) := by
  simpa using summable_norm_twistedFourierCoeff_mul_exp hs h1 0

/-- The twisted Fourier coefficients of any function $`s : \mathbb{C} \to \mathbb{C}` tend to $`0`
along the cofinite filter on $`\mathbb{Z}` (by the Riemann–Lebesgue lemma). -/
theorem tendsto_twistedFourierCoeff_zero (α : ℝ) (s : ℂ → ℂ) :
    Tendsto (twistedFourierCoeff α s) cofinite (𝓝 0) := by
  simpa only [funext (twistedFourierCoeff_def α s)] using
    tendsto_fourierCoeffOn_cofinite zero_lt_one (fun t : ℝ => cexp (-2 * π * I * α * t) * s t)

/-- An entire function whose twisted Fourier coefficients all vanish is identically zero. -/
theorem eq_zero_of_twistedFourierCoeff_eq_zero {α : ℝ} {s : ℂ → ℂ} (hs : Differentiable ℂ s)
    (h0 : ∀ m : ℤ, twistedFourierCoeff α s m = 0) : s = 0 := by
  let f : ℝ → ℂ := fun t => cexp (-2 * π * I * α * t) * s t
  have hf_cont : Continuous f :=
    ((continuous_const.mul continuous_ofReal).cexp).mul (hs.continuous.comp continuous_ofReal)
  have hf0 : EqOn f 0 (Icc (0 : ℝ) 1) :=
    eqOn_Icc_of_fourierCoeffOn_eq zero_lt_one hf_cont.continuousOn continuousOn_const fun m => by
      dsimp only [f]
      rw [← twistedFourierCoeff_def, h0, AddCircle.fourierCoeffOn_eq_integral]
      simp
  have hmem : (1 / 2 : ℝ) ∈ closure (Ioo (1 / 2 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact left_mem_Icc.mpr (by norm_num)
  have hsub : Complex.ofReal '' Ioo (1 / 2 : ℝ) 1 ⊆ {z : ℂ | s z = 0} \ {((1 / 2 : ℝ) : ℂ)} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(mul_eq_zero.mp (hf0 ⟨by linarith [ht.1], ht.2.le⟩)).resolve_left
      (Complex.exp_ne_zero _), fun heq => ht.1.ne' (Complex.ofReal_injective heq)⟩
  have hcl : ((1 / 2 : ℝ) : ℂ) ∈ closure ({z : ℂ | s z = 0} \ {((1 / 2 : ℝ) : ℂ)}) :=
    closure_mono hsub (mem_closure_image continuous_ofReal.continuousAt hmem)
  ext z
  exact (analyticOnNhd_univ_iff_differentiable.mpr hs).eqOn_zero_of_preconnected_of_mem_closure
    isPreconnected_univ (mem_univ _) hcl (mem_univ z)

end TauCeti
