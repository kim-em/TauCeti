/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import scripts.DocRoles

set_option doc.verso true

/-!
# Fatou's theorem for Poisson integrals of measures

Let $`\nu` be a Poisson-finite measure on $`\mathbb{R}`, with Lebesgue decomposition
$`\nu = w dx + \nu_s`, where $`w = d\nu / dx` is the Radon–Nikodym derivative and $`\nu_s` the
singular part. For almost every $`x`, the Poisson integral $`P[\nu](z)` tends to $`w(x)` as
$`z \to x` nontangentially; in particular $`P[\nu_s] \to 0` nontangentially almost everywhere. Off
one null set this holds through the cones $`\Gamma^{\alpha}_{\infty}(x)` of every aperture
$`\alpha`.

The absolutely continuous part is Fatou's theorem for functions in $`L^1(\Pi)`
({name}`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun`). For the singular
part, the proof works at every $`x` with $`\nu_s(B(x, r)) / |B(x, r)| \to 0` as $`r \to 0^+`, which
holds almost everywhere by the Besicovitch differentiation theorem since $`d\nu_s / dx = 0` almost
everywhere. At such a point split $`\nu_s` into its parts on the closed ball $`B(x, \delta)` and off
it.

* Near part. The superlevel sets of the Poisson kernel at a pole $`x + iy` are balls centred at
  $`x`, so the layer cake formula bounds its Poisson integral by any $`M` with
  $`\mu(B(x, r)) \le M |B(x, r)|` for all $`r > 0`
  ({name}`TauCeti.upperHalfPlanePoissonLIntegral_le_of_measure_ball_le`). On the cone the Poisson
  integral is at most $`\max 2 (1 + 2 \alpha^2)` times that at the vertical pole of the same height
  ({name}`TauCeti.upperHalfPlanePoissonLIntegral_le_mul_of_mem_nontangentialCone`).
* Far part. For $`|\operatorname{Re} z - x| \le \delta / 2` and $`|s - x| > \delta`,
  $`P(z, s) \le K \operatorname{Im} z / (1 + s^2)`
  ({name}`TauCeti.upperHalfPlanePoissonKernel_le_of_lt_abs_sub`), so the far part is at most
  $`K \operatorname{Im} z \int d\nu / (1 + s^2)`, which tends to $`0`.

## Main results

* {forward}`TauCeti.upperHalfPlanePoissonLIntegral_restrict_closedBall_le`: the Poisson integral at
  a vertical pole over $`x` of the restriction of $`\nu` to $`B(x, \delta)` is at most any $`M`
  bounding the ball averages of $`\nu` around $`x` up to radius $`\delta`.
* {forward}`TauCeti.tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_zero_of_tendsto`: if
  $`\nu(B(x, r)) / |B(x, r)| \to 0`, then $`P[\nu] \to 0` nontangentially at $`x`.
* {forward}`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_of_mutuallySingular`,
  {forward}`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_singularPart`: for
  $`\mu` singular with respect to Lebesgue measure, in particular for $`\nu_s`, $`P[\mu] \to 0`
  nontangentially almost everywhere.
* {forward}`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral`: *Fatou's theorem
  for measures*: $`P[\nu] \to d\nu / dx` nontangentially almost everywhere, through cones of every
  aperture.
* {forward}`TauCeti.ae_tendsto_nontangentialFilter_of_eq_mul_im_add_upperHalfPlanePoissonIntegral`:
  the same for every $`u = \beta \operatorname{Im} + P[\nu]` on the upper half-plane, since
  $`\beta \operatorname{Im} z \to 0` nontangentially.

## References

* J. B. Garnett, _Bounded Analytic Functions_, revised 1st ed., Springer (2007), Chapter I, §§3-5.
* L. Mauth, _On pointwise convergence of the non-linear Fourier transform_, arXiv:2210.12286
  (2022), Lemmas 4 and 7.
-/

public section

noncomputable section

namespace TauCeti

open Complex MeasureTheory Filter Metric Set Topology

open scoped ENNReal NNReal Real

/-- *The near part.* If $`\nu(B(x, r)) \le M |B(x, r)|` for $`0 < r \le \delta`, then the extended
Poisson integral of the restriction of {lean}`ν` to $`B(x, \delta)` is at most {lean}`M` at every
vertical pole $`x + iy`. -/
theorem upperHalfPlanePoissonLIntegral_restrict_closedBall_le {ν : Measure ℝ} {x δ : ℝ}
    {M : ℝ≥0∞} (hδ : 0 < δ)
    (hM : ∀ r ∈ Ioc 0 δ, ν (closedBall x r) ≤ M * volume (closedBall x r)) (y : ℝ) :
    upperHalfPlanePoissonLIntegral (ν.restrict (closedBall x δ)) ((x : ℂ) + y * I) ≤ M := by
  refine upperHalfPlanePoissonLIntegral_le_of_measure_ball_le fun r hr => ?_
  have hre : ((x : ℂ) + y * I).re = x := by simp
  rw [hre, Measure.restrict_apply measurableSet_ball]
  rcases le_or_gt r δ with hrδ | hrδ
  · calc ν (ball x r ∩ closedBall x δ) ≤ ν (closedBall x r) :=
          measure_mono (inter_subset_left.trans ball_subset_closedBall)
      _ ≤ M * volume (closedBall x r) := hM r ⟨hr, hrδ⟩
      _ = M * volume (ball x r) := by rw [Real.volume_closedBall, Real.volume_ball]
  · calc ν (ball x r ∩ closedBall x δ) ≤ ν (closedBall x δ) :=
          measure_mono inter_subset_right
      _ ≤ M * volume (closedBall x δ) := hM δ ⟨hδ, le_rfl⟩
      _ ≤ M * volume (ball x r) := by
          rw [Real.volume_closedBall, Real.volume_ball]
          gcongr

/-- *The far part.* If $`|\operatorname{Re} z - x| \le \delta / 2`, the integral of the Poisson
kernel $`P(z, \cdot)` against {lean}`ν` off $`B(x, \delta)` is at most
$`\operatorname{Im} z \cdot K \int d\nu / (1 + s^2)`, with the constant
$`K = 4 (2 + (1 + 2 x^2) / \delta^2) / \pi` of
{name}`TauCeti.upperHalfPlanePoissonKernel_le_of_lt_abs_sub`. -/
theorem setLIntegral_compl_closedBall_upperHalfPlanePoissonKernel_le (ν : Measure ℝ) {z : ℂ}
    {x δ : ℝ} (hδ : 0 < δ) (hzx : |z.re - x| ≤ δ / 2) :
    ∫⁻ s in (closedBall x δ)ᶜ, ENNReal.ofReal (upperHalfPlanePoissonKernel z s) ∂ν ≤
      ENNReal.ofReal (z.im * (4 * (2 + (1 + 2 * x ^ 2) / δ ^ 2) / π)) *
        ∫⁻ s, ENNReal.ofReal (1 + s ^ 2)⁻¹ ∂ν := by
  rcases lt_or_ge z.im 0 with hz | hz
  · simp [ENNReal.ofReal_of_nonpos, upperHalfPlanePoissonKernel_nonpos hz.le]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_closedBall.compl fun s hs => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hs' : δ < |s - x| := by simpa [Real.dist_eq] using hs
  rw [← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal (upperHalfPlanePoissonKernel_le_of_lt_abs_sub hz hδ hzx hs')

/-- *Vanishing nontangential limits at points of zero density.* Let {lean}`ν` be Poisson-finite and
let {lean}`x` be a point where $`\nu(B(x, r)) / |B(x, r)| \to 0` as $`r \to 0^+`. Then the extended
Poisson integral $`P[\nu](z) \to 0` as $`z \to x` nontangentially, through the cones
$`\Gamma^{\alpha}_{\infty}(x)` of every aperture {lean}`α`. -/
theorem tendsto_nontangentialFilter_upperHalfPlanePoissonLIntegral_zero_of_tendsto
    {ν : Measure ℝ} (hν : IsPoissonFinite ν) {x : ℝ}
    (hx : Tendsto (fun r => ν (closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0))
    (α : ℝ) :
    Tendsto (upperHalfPlanePoissonLIntegral ν) (nontangentialFilter α x) (𝓝 0) := by
  set C : ℝ≥0∞ := ENNReal.ofReal (max 2 (1 + 2 * α ^ 2))
  have hC0 : C ≠ 0 := by
    simp only [C, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact lt_max_of_lt_left two_pos
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  -- The near part: choose `δ` from the density condition.
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ > 0, ∀ r ∈ Ioc 0 δ,
      ν (closedBall x r) / volume (closedBall x r) ≤ ε / 2 / C := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      (hx.eventually (ge_mem_nhds (ENNReal.div_pos hε2.ne' ENNReal.ofReal_ne_top)))
    exact ⟨u, hu, fun r hr => hsub hr⟩
  have hball : ∀ r ∈ Ioc 0 δ, ν (closedBall x r) ≤ ε / 2 / C * volume (closedBall x r) :=
    fun r hr => (ENNReal.div_le_iff (by simp [Real.volume_closedBall, hr.1])
      measure_closedBall_lt_top.ne).1 (hδc r hr)
  have hfar : Tendsto (fun z : ℂ =>
      ENNReal.ofReal (z.im * (4 * (2 + (1 + 2 * x ^ 2) / δ ^ 2) / π)) *
        ∫⁻ s, ENNReal.ofReal (1 + s ^ 2)⁻¹ ∂ν) (nontangentialFilter α x) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((tendsto_im_nontangentialFilter α x).mul_const _))
      (Or.inr ((isPoissonFinite_iff_lintegral_lt_top ν).1 hν).ne)
  filter_upwards [hfar.eventually (ge_mem_nhds hε2),
    eventually_nontangentialFilter_abs_re_sub_le α x hδ,
    nontangentialCone_mem_nontangentialFilter α x (h := ⊤) (by simp)] with z hzfar ⟨_, hzx⟩ hz'
  rw [upperHalfPlanePoissonLIntegral_def, ← lintegral_add_compl _ measurableSet_closedBall]
  calc _ ≤ ε / 2 + ε / 2 := by
        gcongr
        · rw [← upperHalfPlanePoissonLIntegral_def]
          calc _ ≤ C * upperHalfPlanePoissonLIntegral (ν.restrict (closedBall x δ))
                ((x : ℂ) + z.im * I) :=
                upperHalfPlanePoissonLIntegral_le_mul_of_mem_nontangentialCone _ hz'
            _ ≤ C * (ε / 2 / C) := by
                gcongr
                exact upperHalfPlanePoissonLIntegral_restrict_closedBall_le hδ hball _
            _ = ε / 2 := ENNReal.mul_div_cancel hC0 ENNReal.ofReal_ne_top
        · exact (setLIntegral_compl_closedBall_upperHalfPlanePoissonKernel_le ν hδ hzx).trans
            hzfar
    _ = ε := ENNReal.add_halves ε

/-- *Vanishing nontangential limits at points of zero density.* Let {lean}`x` be a point where
$`\nu(B(x, r)) / |B(x, r)| \to 0` as $`r \to 0^+`. Then $`P[\nu](z) \to 0` as $`z \to x`
nontangentially, through the cones $`\Gamma^{\alpha}_{\infty}(x)` of every aperture {lean}`α`. For
{lean}`ν` not Poisson-finite, $`P[\nu]` is the junk value $`0`. -/
theorem tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_zero_of_tendsto
    {ν : Measure ℝ} {x : ℝ}
    (hx : Tendsto (fun r => ν (closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0))
    (α : ℝ) :
    Tendsto (upperHalfPlanePoissonIntegral ν) (nontangentialFilter α x) (𝓝 0) := by
  by_cases hν : IsPoissonFinite ν
  swap
  · rw [funext (upperHalfPlanePoissonIntegral_of_not_isPoissonFinite hν)]
    exact tendsto_const_nhds
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nontangentialFilter_upperHalfPlanePoissonLIntegral_zero_of_tendsto hν hx α)
  refine h.congr' ?_
  filter_upwards [nontangentialCone_mem_nontangentialFilter α x (h := ⊤) (by simp)] with z hz
  have hz0 := (mem_nontangentialCone.1 hz).1
  rw [Function.comp_apply, ← ofReal_upperHalfPlanePoissonIntegral hν,
    ENNReal.toReal_ofReal (upperHalfPlanePoissonIntegral_nonneg ν hz0.le)]

/-- *Singular measures have vanishing nontangential limits.* For a measure {lean}`μ` singular with
respect to Lebesgue measure, $`P[\mu](z) \to 0` as $`z \to x` nontangentially at almost every $`x`,
through the cones of every aperture. -/
theorem ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_of_mutuallySingular
    {μ : Measure ℝ} (hμ : μ ⟂ₘ volume) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (upperHalfPlanePoissonIntegral μ) (nontangentialFilter α x) (𝓝 0) := by
  by_cases hμP : IsPoissonFinite μ
  swap
  · rw [funext (upperHalfPlanePoissonIntegral_of_not_isPoissonFinite hμP)]
    exact .of_forall fun _ _ => tendsto_const_nhds
  have := hμP.isFiniteMeasureOnCompacts
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,
    (Measure.rnDeriv_eq_zero μ volume).2 hμ] with x hx hx0 α
  rw [hx0, Pi.zero_apply] at hx
  exact tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_zero_of_tendsto hx α

/-- *The singular part has vanishing nontangential limits.* The Poisson integral of the singular
part $`\nu_s` of a measure {lean}`ν` with respect to Lebesgue measure tends to $`0` nontangentially
at almost every $`x`, through the cones of every aperture. -/
theorem ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_singularPart
    (ν : Measure ℝ) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (upperHalfPlanePoissonIntegral (ν.singularPart volume))
      (nontangentialFilter α x) (𝓝 0) :=
  ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_of_mutuallySingular
    (ν.mutuallySingular_singularPart volume)

/-- *Fatou's theorem for Poisson integrals of measures.* Let {lean}`ν` be a Poisson-finite measure
on $`\mathbb{R}`, with Lebesgue decomposition $`\nu = w dx + \nu_s`, $`w = d\nu / dx`. For almost
every $`x`, $`P[\nu](z) \to w(x)` as $`z \to x` nontangentially; the null set does not depend on the
aperture, so off it the limits through the cones $`\Gamma^{\alpha}_{\infty}(x)` exist and equal
$`w(x)` for every $`\alpha`. -/
theorem ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral
    {ν : Measure ℝ} (hν : IsPoissonFinite ν) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (upperHalfPlanePoissonIntegral ν) (nontangentialFilter α x)
      (𝓝 (ν.rnDeriv volume x).toReal) := by
  have := hν.isFiniteMeasureOnCompacts
  set w : ℝ → ℝ≥0 := fun x => (ν.rnDeriv volume x).toNNReal
  have hwm : AEMeasurable w := (Measure.measurable_rnDeriv ν volume).ennreal_toNNReal.aemeasurable
  have hwd : volume.withDensity (fun x => (w x : ℝ≥0∞)) = volume.withDensity (ν.rnDeriv volume) :=
    withDensity_congr_ae (by
      filter_upwards [Measure.rnDeriv_lt_top ν volume] with x hx
      exact ENNReal.coe_toNNReal hx.ne)
  have hle : volume.withDensity (fun x => (w x : ℝ≥0∞)) ≤ ν :=
    hwd ▸ Measure.withDensity_rnDeriv_le ν volume
  set h : ℝ → ℂ := fun x => ((w x : ℝ) : ℂ)
  have hh : Integrable h upperHalfPlanePoissonMeasure := by
    have hhm : AEStronglyMeasurable h volume :=
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).measurable.comp_aemeasurable
        hwm).aestronglyMeasurable
    refine (integrable_upperHalfPlanePoissonMeasure_iff hhm).2 ?_
    have hnorm : (fun x => ‖h x‖ₑ) = fun x => (w x : ℝ≥0∞) := funext fun x => by
      simp [h, eNorm_eq_nnNorm, Complex.nnNorm_real]
    rw [hnorm]
    exact lt_top_iff_ne_top.2 fun h0 =>
      ((upperHalfPlanePoissonLIntegral_eq_top_iff (by simp)).1 h0) (hν.mono hle)
  have hνs : IsPoissonFinite (ν.singularPart volume) := hν.mono (ν.singularPart_le volume)
  have hac : IsPoissonFinite (volume.withDensity (ν.rnDeriv volume)) :=
    hν.mono (Measure.withDensity_rnDeriv_le ν volume)
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral_singularPart ν,
    ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun hh] with x hxs hxa α
  have hre := (Complex.continuous_re.tendsto _).comp (hxa α)
  have hsum := (hxs α).add hre
  have hlim : (0 : ℝ) + (h x).re = (ν.rnDeriv volume x).toReal := by
    simp [h, w, ENNReal.coe_toNNReal_eq_toReal]
  rw [hlim] at hsum
  refine hsum.congr fun z => ?_
  rw [Function.comp_apply,
    upperHalfPlanePoissonIntegralFun_eq_upperHalfPlanePoissonIntegral_withDensity hwm, ofReal_re,
    hwd]
  conv_rhs => rw [ν.haveLebesgueDecomposition_add volume]
  simp only [upperHalfPlanePoissonIntegral_def]
  rw [integral_add_measure (hνs.integrable_upperHalfPlanePoissonKernel z)
    (hac.integrable_upperHalfPlanePoissonKernel z)]

/-- *Fatou's theorem for $`\beta \operatorname{Im} + P[\nu]`.* If
$`u = \beta \operatorname{Im} + P[\nu]` on the upper half-plane for a Poisson-finite measure
{lean}`ν`, then at almost every $`x`, $`u(z) \to d\nu / dx (x)` as $`z \to x` nontangentially,
through the cones of every aperture. -/
theorem ae_tendsto_nontangentialFilter_of_eq_mul_im_add_upperHalfPlanePoissonIntegral
    {u : ℂ → ℝ} {ν : Measure ℝ} (hν : IsPoissonFinite ν) {β : ℝ}
    (h : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      u z = β * z.im + upperHalfPlanePoissonIntegral ν z) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto u (nontangentialFilter α x) (𝓝 (ν.rnDeriv volume x).toReal) := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral hν] with x hx α
  have hlim := ((tendsto_im_nontangentialFilter α x).const_mul β).add (hx α)
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_im_pos_nontangentialFilter α x] with z hz
  exact (h z hz).symm

end TauCeti
