/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.ImaginaryOrder
public import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.WeaklyHolomorphic
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bessel potentials of order with nonpositive real part as an analytic family on $`L^p`

Let $`E` be a finite-dimensional real inner product space and $`1 < p < \infty`. For a complex
number $`w` with $`re w \le 0`, the Bessel potential $`J^w`, the Fourier multiplier with symbol
$`\langle\xi\rangle^w = (1 + \|\xi\|^2)^{w / 2}` ({name}`TauCeti.japaneseBracketCpow`), is bounded
on $`L^p = H^{0,p}` with norm at most $`C (1 + \|w\|)^N` by the Mihlin–Hörmander theorem
({name}`TauCeti.exists_fourierMultiplierCLM_japaneseBracketCpow_eq_and_norm_le`). This file shows
that these operators form an analytic family: for every $`u \in H^{0,p}`, the map $`w \mapsto J^w u`
is continuous on the closed half-plane $`re w \le 0` and holomorphic on the open half-plane
$`\operatorname{re} w < 0`. With the polynomial bound this is what Stein's interpolation theorem
needs to interpolate between Bessel-potential spaces of different orders.

## The argument

For a Schwartz function $`\psi` the functions $`J^w \psi` are Schwartz functions.

* _Continuity._ By the logarithmic convexity of the $`L^p` norms,
  $`\|J^w \psi - J^{w_0} \psi\|_p \le \|J^w \psi - J^{w_0} \psi\|_r^{1 - \theta} \|J^w \psi - J^{w_0} \psi\|_\infty^{\theta}`
  for some $`1 < r < p` and $`0 < \theta \le 1`. The $`L^r` norm is bounded near $`w_0` by the
  Mihlin bound on $`L^r`, and the sup norm is at most
  $`\int \|(\langle\xi\rangle^w - \langle\xi\rangle^{w_0}) \mathcal{F}\psi(\xi)\| \, d\xi`, which
  tends to $`0` by dominated convergence.
* _Holomorphy._ The pairing of $`J^w \psi` with a test function is the pairing of the element
  $`J^w \psi` of $`H^0 = L^2`, which depends holomorphically on $`w`
  ({name}`SchwartzMap.hasDerivAt_toBesselPotentialSpaceCLM_besselPotentialCLM`). These pairings
  separate the points of $`H^{0,p}`, so a continuous function whose pairings are holomorphic is
  holomorphic ({name}`TauCeti.differentiableOn_of_continuousOn_of_forall_comp`).

A general $`u \in H^{0,p}` is a limit of Schwartz functions $`\psi_n`, and the bound
$`\|J^w (u - \psi_n)\| \le C (1 + \|w\|)^N \|u - \psi_n\|` makes $`J^w \psi_n \to J^w u` locally
uniformly in $`w`, so continuity and holomorphy pass to the limit.

## Main declarations

* {forward}`BesselPotentialSpace.besselPotentialNonposCLM`: $`J^w` as a bounded operator on
  $`H^{0,p}` for $`re w \le 0`, with
  {forward}`BesselPotentialSpace.toDistr_besselPotentialNonposCLM` and the bound
  {forward}`BesselPotentialSpace.exists_norm_besselPotentialNonposCLM_le`.
* {forward}`SchwartzMap.continuousOn_toBesselPotentialSpaceCLM_besselPotentialCLM`,
  {forward}`SchwartzMap.differentiableOn_toBesselPotentialSpaceCLM_besselPotentialCLM`: the same two
  statements for Schwartz functions, proved first.
* {forward}`BesselPotentialSpace.continuousOn_besselPotentialNonposCLM_apply`: $`w \mapsto J^w u` is
  continuous on $`re w \le 0`.
* {forward}`BesselPotentialSpace.differentiableOn_besselPotentialNonposCLM_apply`:
  $`w \mapsto J^w u` is holomorphic on $`\operatorname{re} w < 0`.

## References

* E. M. Stein, _Interpolation of linear operators_, Trans. Amer. Math. Soc. 83 (1956), 482–492.
* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, §6.4.
-/

public section

noncomputable section

open MeasureTheory Module TemperedDistribution Set Filter Topology
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace BesselPotentialSpace

open scoped Classical in
/-- *The Bessel potential of order with nonpositive real part on $`L^p`.* For $`1 < p < \infty` and
$`re w \le 0`, the Fourier multiplier $`J^w` with symbol $`\langle\xi\rangle^w` as a bounded
operator on $`H^{0,p}(E, F) = L^p(E, F)`: the Bessel potential {name}`besselPotentialCLM` applied to
{lean}`hp`, {lean}`hp_top` and {lean}`w` into $`H^{-re w,p}`, followed by the inclusion into
$`H^{0,p}`. For $`\operatorname{re} w > 0` it does not preserve $`H^{0,p}`, and the operator is
defined to be $`0`. -/
def besselPotentialNonposCLM (hp : 1 < p) (hp_top : p ≠ ∞) (w : ℂ) :
    H^{0, p}(E, F) →L[ℂ] H^{0, p}(E, F) :=
  if hw : w.re ≤ 0 then
    inclusion (by simpa using hw) ∘L
      (besselPotentialCLM hp hp_top w : H^{0, p}(E, F) →L[ℂ] H^{0 - w.re, p}(E, F))
  else 0

variable {hp : 1 < p} {hp_top : p ≠ ∞}

/-- For $`re w \le 0`, {name}`besselPotentialNonposCLM` applied to {lean}`hp`, {lean}`hp_top` and
{lean}`w` acts on the underlying tempered distributions as the Fourier multiplier with symbol
$`\langle\xi\rangle^w`. -/
@[simp]
theorem toDistr_besselPotentialNonposCLM {w : ℂ} (hw : w.re ≤ 0) (u : H^{0, p}(E, F)) :
    (besselPotentialNonposCLM hp hp_top w u).toDistr =
      fourierMultiplierCLM F (TauCeti.japaneseBracketCpow w) u.toDistr := by
  simp [besselPotentialNonposCLM, hw, toDistr_besselPotentialCLM]

/-- On Schwartz functions, {name}`besselPotentialNonposCLM` applied to {lean}`hp`, {lean}`hp_top`
and {lean}`w` is the Bessel potential
{lean}`(SchwartzMap.besselPotentialCLM w : 𝓢(E, F) →L[ℂ] 𝓢(E, F))` of complex order. -/
theorem besselPotentialNonposCLM_toBesselPotentialSpaceCLM {w : ℂ} (hw : w.re ≤ 0)
    (ψ : 𝓢(E, F)) :
    besselPotentialNonposCLM hp hp_top w (SchwartzMap.toBesselPotentialSpaceCLM 0 p ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 p (SchwartzMap.besselPotentialCLM w ψ) := by
  simp only [besselPotentialNonposCLM, hw, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    besselPotentialCLM_toBesselPotentialSpaceCLM, inclusion_toBesselPotentialSpaceCLM]

variable (hp hp_top) in
/-- *The norm of $`J^w` on $`L^p` grows polynomially in the order.* For $`1 < p < \infty` there is a
constant $`C` such that $`\|J^w\|_{L^p \to L^p} \le C (1 + \|w\|)^N` for $`re w \le 0`,
$`N = \lfloor\dim E / 2\rfloor + 1`. -/
theorem exists_norm_besselPotentialNonposCLM_le :
    ∃ C : ℝ≥0, ∀ w : ℂ, w.re ≤ 0 →
      ‖(besselPotentialNonposCLM hp hp_top w : H^{0, p}(E, F) →L[ℂ] H^{0, p}(E, F))‖ ≤
        C * (1 + ‖w‖) ^ (finrank ℝ E / 2 + 1) := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_fourierMultiplierCLM_japaneseBracketCpow_eq_and_norm_le (E := E) (F := F) hp
      hp_top
  refine ⟨C, fun w hw ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_⟩
  obtain ⟨g, hg, hgu⟩ := hC w hw u.toLp
  -- The `Lᵖ` function of `J^w u` is the `Lᵖ` function `g` given by the Mihlin bound.
  have hv : (besselPotentialNonposCLM hp hp_top w u).toLp = g := by
    refine Lp.toTemperedDistribution_injective ?_
    -- The injectivity lemma is stated for `fun f ↦ (f : 𝓢'(E, F))`; beta-reduce so that the
    -- rewrites below see the coercions of the two `Lᵖ` functions.
    beta_reduce
    rw [toTemperedDistribution_toLp_zero, toDistr_besselPotentialNonposCLM hw,
      ← toTemperedDistribution_toLp_zero, hg]
  rw [← norm_toLp_eq, hv, ← norm_toLp_eq u]
  exact hgu

/-! ### Schwartz functions -/

section Schwartz

variable (ψ : 𝓢(E, F))

omit [CompleteSpace F] in
/-- The sup norm of $`J^w \psi - J^{w_0} \psi` is at most
$`\int \|(\langle\xi\rangle^w - \langle\xi\rangle^{w_0}) \mathcal{F}\psi(\xi)\| \, d\xi`. -/
private theorem norm_besselPotentialCLM_sub_apply_le (w w₀ : ℂ) (x : E) :
    ‖(SchwartzMap.besselPotentialCLM w ψ - SchwartzMap.besselPotentialCLM w₀ ψ) x‖ ≤
      ∫ ξ, ‖(TauCeti.japaneseBracketCpow w ξ - TauCeti.japaneseBracketCpow w₀ ξ) • 𝓕 ψ ξ‖ := by
  have h : SchwartzMap.besselPotentialCLM w ψ - SchwartzMap.besselPotentialCLM w₀ ψ =
      𝓕⁻ (SchwartzMap.smulLeftCLM F (TauCeti.japaneseBracketCpow w) (𝓕 ψ) -
        SchwartzMap.smulLeftCLM F (TauCeti.japaneseBracketCpow w₀) (𝓕 ψ)) := by
    rw [SchwartzMap.besselPotentialCLM_def, SchwartzMap.besselPotentialCLM_def,
      SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourierInv_sub]
  rw [h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq
    (integral_congr_ae (.of_forall fun ξ ↦ ?_))
  simp [SchwartzMap.smulLeftCLM_apply_apply (TauCeti.hasTemperateGrowth_japaneseBracketCpow w),
    SchwartzMap.smulLeftCLM_apply_apply (TauCeti.hasTemperateGrowth_japaneseBracketCpow w₀),
    sub_smul]

omit [CompleteSpace F] in
/-- $`\int \|(\langle\xi\rangle^w - \langle\xi\rangle^{w_0}) \mathcal{F}\psi(\xi)\| \, d\xi` tends
to $`0` as $`w \to w_0` with $`re w \le 0`. -/
private theorem tendsto_integral_norm_japaneseBracketCpow_sub_smul {w₀ : ℂ} (hw₀ : w₀.re ≤ 0) :
    Tendsto (fun w ↦ ∫ ξ, ‖(TauCeti.japaneseBracketCpow w ξ -
      TauCeti.japaneseBracketCpow w₀ ξ) • 𝓕 ψ ξ‖) (𝓝[{w | w.re ≤ 0}] w₀) (𝓝 0) := by
  have hcont (ξ : E) : Continuous fun w : ℂ ↦ TauCeti.japaneseBracketCpow w ξ :=
    continuous_iff_continuousAt.2 fun z ↦ (TauCeti.hasDerivAt_japaneseBracketCpow z ξ).continuousAt
  have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[{w : ℂ | w.re ≤ 0}] w₀)
    (μ := volume) (F := fun (w : ℂ) (ξ : E) ↦ ‖(TauCeti.japaneseBracketCpow w ξ -
      TauCeti.japaneseBracketCpow w₀ ξ) • 𝓕 ψ ξ‖)
    (f := fun ξ ↦ ‖(TauCeti.japaneseBracketCpow w₀ ξ - TauCeti.japaneseBracketCpow w₀ ξ) •
      𝓕 ψ ξ‖) (fun ξ ↦ 2 * ‖𝓕 ψ ξ‖)
    (.of_forall fun w ↦ ?_) ?_ ((𝓕 ψ).integrable.norm.const_mul 2) (.of_forall fun ξ ↦ ?_)
  · simpa using h
  · exact ((((TauCeti.contDiff_japaneseBracketCpow (n := 0) w).continuous.sub
      (TauCeti.contDiff_japaneseBracketCpow (n := 0) w₀).continuous).smul
        (𝓕 ψ).continuous).norm).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with w hw
    refine .of_forall fun ξ ↦ ?_
    rw [norm_norm, norm_smul]
    gcongr
    linarith [norm_sub_le (TauCeti.japaneseBracketCpow w ξ) (TauCeti.japaneseBracketCpow w₀ ξ),
      TauCeti.norm_japaneseBracketCpow_le_one (hw : w.re ≤ 0) ξ,
      TauCeti.norm_japaneseBracketCpow_le_one hw₀ ξ]
  · exact ((((hcont ξ).sub continuous_const).smul continuous_const).norm.tendsto' w₀ _
      (by simp)).mono_left nhdsWithin_le_nhds

/-- The Mihlin bound for Schwartz functions: for $`re w \le 0`,
$`\|J^w \psi\|_p \le C (1 + \|w\|)^N \|\psi\|_p`. -/
private theorem exists_eLpNorm_besselPotentialCLM_le (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ w : ℂ, w.re ≤ 0 → ∀ ψ : 𝓢(E, F),
      (eLpNorm (SchwartzMap.besselPotentialCLM w ψ) p volume).toReal ≤
        C * (1 + ‖w‖) ^ (finrank ℝ E / 2 + 1) * (eLpNorm ψ p volume).toReal := by
  obtain ⟨C, hC⟩ := exists_norm_besselPotentialNonposCLM_le (E := E) (F := F) hp hp_top
  refine ⟨C, fun w hw ψ ↦ ?_⟩
  rw [← SchwartzMap.norm_toBesselPotentialSpaceCLM_zero,
    ← SchwartzMap.norm_toBesselPotentialSpaceCLM_zero,
    ← besselPotentialNonposCLM_toBesselPotentialSpaceCLM (hp := hp) (hp_top := hp_top) hw]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC w hw)

omit [CompleteSpace F] [Fact (1 ≤ p)] in
/-- The interpolation step: a Schwartz function {lean}`g` with $`\|g\|_r \le M` and
$`\|g\|_{\infty} \le I` has $`\|g\|_p \le M^{1 - \theta} I^{\theta}` when
$`1 / p = (1 - \theta) / r + \theta / \infty`. -/
private theorem toReal_eLpNorm_le_rpow_mul_rpow (g : 𝓢(E, F)) {r : ℝ≥0∞} {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ ≤ 1) (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * r⁻¹ + ENNReal.ofReal θ * ∞⁻¹) {M I : ℝ}
    (hM : 0 ≤ M) (hI : 0 ≤ I) (hgr : (eLpNorm g r volume).toReal ≤ M) (hg : ∀ x, ‖g x‖ ≤ I) :
    (eLpNorm g p volume).toReal ≤ M ^ (1 - θ) * I ^ θ := by
  have hgtop : eLpNorm g ∞ volume ≤ ENNReal.ofReal I := by
    rw [eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall hg)
  have hlog := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := volume) (f := ⇑g) ⟨hθ₀.le, hθ₁⟩ hpθ
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hlog.trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hM (by linarith),
    ← ENNReal.ofReal_rpow_of_nonneg hI hθ₀.le]
  gcongr
  exact (ENNReal.le_ofReal_iff_toReal_le (SchwartzMap.eLpNorm_lt_top g r volume).ne hM).2 hgr

omit [CompleteSpace F] [Fact (1 ≤ p)] in
/-- Near {lean}`w₀`, the $`L^r` norms of $`J^w \psi - J^{w_0} \psi` are bounded, by the Mihlin bound
on $`L^r`. -/
private theorem toReal_eLpNorm_besselPotentialCLM_sub_le {r : ℝ≥0∞} (hr : 1 ≤ r) {C : ℝ≥0}
    (hC : ∀ w : ℂ, w.re ≤ 0 → ∀ ψ : 𝓢(E, F),
      (eLpNorm (SchwartzMap.besselPotentialCLM w ψ) r volume).toReal ≤
        C * (1 + ‖w‖) ^ (finrank ℝ E / 2 + 1) * (eLpNorm ψ r volume).toReal)
    {w w₀ : ℂ} (hw : w.re ≤ 0) (hw₀ : w₀.re ≤ 0) (hw₁ : w ∈ Metric.closedBall w₀ 1) :
    (eLpNorm ⇑(SchwartzMap.besselPotentialCLM w ψ - SchwartzMap.besselPotentialCLM w₀ ψ) r
      volume).toReal ≤
      C * (2 + ‖w₀‖) ^ (finrank ℝ E / 2 + 1) * (eLpNorm ψ r volume).toReal +
        C * (1 + ‖w₀‖) ^ (finrank ℝ E / 2 + 1) * (eLpNorm ψ r volume).toReal := by
  have h₁ : ‖w‖ ≤ ‖w₀‖ + 1 := norm_le_of_mem_closedBall hw₁
  have hsub := eLpNorm_sub_le (μ := volume) (p := r)
    (f := ⇑(SchwartzMap.besselPotentialCLM w ψ))
    (g := ⇑(SchwartzMap.besselPotentialCLM w₀ ψ)) hr
  rw [FunLike.coe_sub]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨(SchwartzMap.eLpNorm_lt_top _ _ volume).ne, (SchwartzMap.eLpNorm_lt_top _ _ volume).ne⟩)
      hsub).trans ?_
  rw [ENNReal.toReal_add (SchwartzMap.eLpNorm_lt_top _ _ volume).ne
    (SchwartzMap.eLpNorm_lt_top _ _ volume).ne]
  refine add_le_add ((hC w hw ψ).trans ?_) (hC w₀ hw₀ ψ)
  have h₂ : 1 + ‖w‖ ≤ 2 + ‖w₀‖ := by linarith
  gcongr ?_ * _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) C.coe_nonneg

/-- For a Schwartz function {lean}`ψ`, the map $`w \mapsto J^w \psi` into $`H^{0,p}` is continuous
on the closed half-plane $`re w \le 0`, $`1 < p < \infty`. -/
theorem _root_.SchwartzMap.continuousOn_toBesselPotentialSpaceCLM_besselPotentialCLM (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ContinuousOn (fun w ↦ SchwartzMap.toBesselPotentialSpaceCLM 0 p
      (SchwartzMap.besselPotentialCLM w ψ)) {w | w.re ≤ 0} := by
  intro w₀ hw₀
  replace hw₀ : w₀.re ≤ 0 := hw₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← map_sub, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero]
  -- Interpolate the `Lᵖ` norm between an `Lʳ` norm, `1 < r < p`, and the sup norm.
  obtain ⟨r, hr₁, hrp⟩ := exists_between hp
  have : Fact (1 ≤ r) := ⟨hr₁.le⟩
  have hr_top : r ≠ ∞ := (hrp.trans_le le_top).ne
  obtain ⟨θ, ⟨hθ₀, hθ₁⟩, hpθ⟩ :=
    TauCeti.exists_inv_eq_of_mem_Ioo (zero_lt_one.trans hr₁).ne' ⟨hrp, hp_top.lt_top⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_besselPotentialCLM_le (E := E) (F := F) hr₁ hr_top
  set N := finrank ℝ E / 2 + 1
  -- A bound on the `Lʳ` norms near `w₀`.
  set M : ℝ := C * (2 + ‖w₀‖) ^ N * (eLpNorm ψ r volume).toReal +
    C * (1 + ‖w₀‖) ^ N * (eLpNorm ψ r volume).toReal
  set I : ℂ → ℝ := fun w ↦ ∫ ξ, ‖(TauCeti.japaneseBracketCpow w ξ -
    TauCeti.japaneseBracketCpow w₀ ξ) • 𝓕 ψ ξ‖
  have hbound : ∀ᶠ w in 𝓝[{w | w.re ≤ 0}] w₀,
      (eLpNorm (⇑(SchwartzMap.besselPotentialCLM w ψ - SchwartzMap.besselPotentialCLM w₀ ψ))
        p volume).toReal ≤ M ^ (1 - θ) * I w ^ θ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds w₀
      zero_lt_one)] with w hw hw₁
    replace hw : w.re ≤ 0 := hw
    set g := SchwartzMap.besselPotentialCLM w ψ - SchwartzMap.besselPotentialCLM w₀ ψ
    have hgr : (eLpNorm g r volume).toReal ≤ M :=
      toReal_eLpNorm_besselPotentialCLM_sub_le ψ hr₁.le hC hw hw₀ hw₁
    exact toReal_eLpNorm_le_rpow_mul_rpow g hθ₀ hθ₁.le hpθ (by positivity)
      (integral_nonneg fun _ ↦ norm_nonneg _) hgr (norm_besselPotentialCLM_sub_apply_le ψ w w₀)
  refine squeeze_zero' (.of_forall fun _ ↦ ENNReal.toReal_nonneg) hbound ?_
  have hlim := ((tendsto_integral_norm_japaneseBracketCpow_sub_smul ψ hw₀).rpow_const
    (Or.inr hθ₀.le)).const_mul (M ^ (1 - θ))
  simpa [Real.zero_rpow hθ₀.ne'] using hlim

/-- For a Schwartz function {lean}`ψ`, the map $`w \mapsto J^w \psi` into $`H^{0,p}` is holomorphic
on the open half-plane $`\operatorname{re} w < 0`, $`1 < p < \infty`. -/
theorem _root_.SchwartzMap.differentiableOn_toBesselPotentialSpaceCLM_besselPotentialCLM
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    DifferentiableOn ℂ (fun w ↦ SchwartzMap.toBesselPotentialSpaceCLM 0 p
      (SchwartzMap.besselPotentialCLM w ψ)) {w | w.re < 0} := by
  refine TauCeti.differentiableOn_of_continuousOn_of_forall_comp
    (fun φ : 𝓢(E, ℂ) ↦ PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F φ ∘L toDistrCLM E F 0 p)
    (fun u hu ↦ ?_)
    ((SchwartzMap.continuousOn_toBesselPotentialSpaceCLM_besselPotentialCLM ψ hp hp_top).mono
      fun w (hw : w.re < 0) ↦ (hw.le : w.re ≤ 0)) (fun φ ↦ ?_)
    (isOpen_lt Complex.continuous_re continuous_const)
  · ext1
    ext φ
    have h := hu φ
    simp only [ContinuousLinearMap.comp_apply, PointwiseConvergenceCLM.evalCLM_apply,
      toDistrCLM_apply] at h
    exact h
  · -- The pairing only sees the tempered distribution `J^w ψ`, which is also an element of
    -- `H^0 = L²` depending holomorphically on `w`.
    have h : (fun w ↦ (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F φ ∘L toDistrCLM E F 0 p)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 p (SchwartzMap.besselPotentialCLM w ψ))) =
        fun w ↦ (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F φ ∘L toDistrCLM E F 0 2)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (SchwartzMap.besselPotentialCLM w ψ)) := by
      funext w
      simp [toDistrCLM_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    rw [h]
    exact fun w _ ↦ ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F φ ∘L
      toDistrCLM E F 0 2).hasFDerivAt.comp_hasDerivAt w
        (SchwartzMap.hasDerivAt_toBesselPotentialSpaceCLM_besselPotentialCLM 0 ψ w)
          ).differentiableAt.differentiableWithinAt

end Schwartz

/-! ### General elements of $`L^p` -/

/-- $`J^w` applied to Schwartz approximations of {lean}`u` converges to $`J^w u` locally uniformly
on the closed half-plane $`re w \le 0`. -/
private theorem exists_tendstoLocallyUniformlyOn (u : H^{0, p}(E, F)) :
    ∃ ψ : ℕ → 𝓢(E, F), TendstoLocallyUniformlyOn
      (fun n w ↦ besselPotentialNonposCLM hp hp_top w (SchwartzMap.toBesselPotentialSpaceCLM 0 p
        (ψ n))) (fun w ↦ besselPotentialNonposCLM hp hp_top w u) atTop {w | w.re ≤ 0} := by
  obtain ⟨C, hC⟩ := exists_norm_besselPotentialNonposCLM_le (E := E) (F := F) hp hp_top
  choose ψ hψ using fun n : ℕ ↦ (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E)
    (F := F) 0 hp_top).exists_dist_lt u (Nat.one_div_pos_of_nat (n := n))
  refine ⟨ψ, Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε w₀ _ ↦ ?_⟩
  set N := finrank ℝ E / 2 + 1
  set B : ℝ := C * (2 + ‖w₀‖) ^ N + 1
  have hB : 0 < B := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (div_pos hε hB)
  refine ⟨{w | w.re ≤ 0} ∩ Metric.closedBall w₀ 1,
    inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds w₀ zero_lt_one), ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn w hw
  rw [dist_eq_norm, ← map_sub]
  have hw₁ : ‖w‖ ≤ ‖w₀‖ + 1 := norm_le_of_mem_closedBall hw.2
  have hun : ‖u - SchwartzMap.toBesselPotentialSpaceCLM 0 p (ψ n)‖ < ε / B := by
    rw [← dist_eq_norm]
    refine (hψ n).trans (lt_of_le_of_lt ?_ hn₀)
    gcongr
  calc ‖besselPotentialNonposCLM hp hp_top w (u - SchwartzMap.toBesselPotentialSpaceCLM 0 p (ψ n))‖
      ≤ C * (1 + ‖w‖) ^ N * ‖u - SchwartzMap.toBesselPotentialSpaceCLM 0 p (ψ n)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC w hw.1)
    _ ≤ B * ‖u - SchwartzMap.toBesselPotentialSpaceCLM 0 p (ψ n)‖ := by
        gcongr
        have : (1 + ‖w‖) ^ N ≤ (2 + ‖w₀‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        nlinarith [C.coe_nonneg]
    _ < B * (ε / B) := by gcongr
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-- *Continuity of the analytic family.* For $`1 < p < \infty` and $`u \in H^{0,p}`, the map
$`w \mapsto J^w u` is continuous on the closed half-plane $`re w \le 0`. -/
theorem continuousOn_besselPotentialNonposCLM_apply (u : H^{0, p}(E, F)) :
    ContinuousOn (fun w ↦ besselPotentialNonposCLM hp hp_top w u) {w | w.re ≤ 0} := by
  obtain ⟨ψ, hψ⟩ := exists_tendstoLocallyUniformlyOn (hp := hp) (hp_top := hp_top) u
  refine hψ.continuousOn (.of_forall fun n ↦ ?_)
  exact (SchwartzMap.continuousOn_toBesselPotentialSpaceCLM_besselPotentialCLM (ψ n) hp
    hp_top).congr
    fun w hw ↦ besselPotentialNonposCLM_toBesselPotentialSpaceCLM hw (ψ n)

/-- *Holomorphy of the analytic family.* For $`1 < p < \infty` and $`u \in H^{0,p}`, the map
$`w \mapsto J^w u` is holomorphic on the open half-plane $`\operatorname{re} w < 0`. -/
theorem differentiableOn_besselPotentialNonposCLM_apply (u : H^{0, p}(E, F)) :
    DifferentiableOn ℂ (fun w ↦ besselPotentialNonposCLM hp hp_top w u) {w | w.re < 0} := by
  obtain ⟨ψ, hψ⟩ := exists_tendstoLocallyUniformlyOn (hp := hp) (hp_top := hp_top) u
  refine TendstoLocallyUniformlyOn.differentiableOn
    (TendstoLocallyUniformlyOn.mono hψ fun w (hw : w.re < 0) ↦ (hw.le : w.re ≤ 0))
    (.of_forall fun n ↦ ?_) (isOpen_lt Complex.continuous_re continuous_const)
  exact (SchwartzMap.differentiableOn_toBesselPotentialSpaceCLM_besselPotentialCLM (ψ n) hp
    hp_top).congr
    fun w (hw : w.re < 0) ↦ besselPotentialNonposCLM_toBesselPotentialSpaceCLM hw.le (ψ n)

end BesselPotentialSpace
