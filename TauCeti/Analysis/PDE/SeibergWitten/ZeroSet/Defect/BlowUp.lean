/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Energy
import TauCeti.Analysis.PDE.SeibergWitten.Rescaling
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic defect bound in blown-up coordinates

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta` and defect energy
$`E_r(B) = (r / 4) \int_B \lvert 1 - \lvert\alpha\rvert^2 - \lvert\beta\rvert^2 \rvert`
({name}`TauCeti.SeibergWitten.defectMeasure`). Its natural length scale is $`h = (2 r)^{-1/2}`, and
the blow-up of the solution about a point $`x_0` of a flat chart is its pullback along
$`z \mapsto x_0 + h \cdot z` ({module}`TauCeti.Analysis.PDE.SeibergWitten.Rescaling`). This file
shows that Taubes's quadratic upper bound on the defect energy turns into a quadratic bound on the
defect of the blown-up fields, and that this bound passes to their limits.

*Change of variables.* Over the preimage of a set $`s` under the blow-up, the blown-up defect
density $`\lvert 1 - \lvert\alpha\rvert^2 - \lvert\beta\rvert^2 \rvert` integrates to
$`8 h^2 \lvert h\rvert^{-n} E_r(s)`, where $`n` is the dimension of the chart
({forward}`TauCeti.SeibergWitten.setLIntegral_preimage_add_smul_eq_mul_defectMeasure`): the change
of variables contributes $`\lvert h\rvert^{-n}`, and $`4 / r = 8 h^2`. In dimension four the factor
is $`8 / h^2`, so a bound $`E_r(B_{\sigma}) \le C \sigma^2` on the balls about a point becomes the
scale-free bound
$`\int_{B_R} \lvert 1 - \lvert\alpha\rvert^2 - \lvert\beta\rvert^2 \rvert \le 8 C R^2` on the
blown-up balls of radius $`R`. This is why the quadratic growth of the defect energy, rather than
the growth $`\sigma^4` of the volume, is the right normalization for the blow-up.

*The bound for one solution.* Taubes's monotonicity inequality gives
$`E_r(B_{\sigma}) \le C \sigma^2` only for radii $`c_0 / \sqrt{r} \le \sigma \le \sigma_0`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UpperDensity")}`TauCeti.exists_forall_measure_closedBall_le_of_ae_le`).
Below the smallest scale $`c_0 / \sqrt{r} = \sqrt{2} c_0 h` the bound at that scale still applies,
since the balls grow. So the blown-up defect satisfies
$`\int_{B_R(y)} \lvert 1 - \lvert\alpha\rvert^2 - \lvert\beta\rvert^2 \rvert \le 8 C (1 + 2 c_0^2) R^2`
for every $`R \ge 1` with $`h R \le \sigma_0`
({forward}`TauCeti.SeibergWitten.setLIntegral_ball_comp_add_smul_le`).

*The bound for blown-up limits.* Along solutions with $`r \to \infty`, the scale $`h` tends to zero,
so the range $`h R \le \sigma_0` eventually contains every radius. If the moduli of the blown-up
sections converge pointwise to $`|\alpha|` and those of the blown-up $`\beta` to zero, Fatou's lemma
gives $`\int_{B_R(y)} \lvert 1 - \lvert\alpha\rvert^2 \rvert \le 8 C (1 + 2 c_0^2) R^2` for every
$`R \ge 1` ({forward}`TauCeti.SeibergWitten.setLIntegral_ball_abs_one_sub_norm_sq_le_of_tendsto`),
and in particular $`\int_{B_R(y)} (1 - \lvert\alpha\rvert^2) \le 8 C (1 + 2 c_0^2) R^2`
({forward}`TauCeti.SeibergWitten.setIntegral_ball_one_sub_norm_sq_le_of_tendsto`). Only the moduli
enter, so no gauge needs to be fixed for this convergence. The last bound is the quadratic growth
hypothesis of the classification of zero-free flat limits
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ConfinedLimit")}`TauCeti.SeibergWitten.norm_eq_one_and_eq_neg_phaseForm_of_sum_covariantDeriv_smul_eq_zero`):
in four dimensions it excludes the limit $`\alpha \equiv 0`, whose defect grows like $`R^4`.

## Main results

* {forward}`TauCeti.SeibergWitten.setLIntegral_preimage_add_smul_eq_mul_defectMeasure`: the blown-up
  defect integrates to $`8 h^2 \lvert h\rvert^{-n}` times the defect energy.
* {forward}`TauCeti.SeibergWitten.setLIntegral_ball_comp_add_smul_le`: the quadratic bound on the
  blown-up defect of one solution.
* {forward}`TauCeti.SeibergWitten.setLIntegral_ball_abs_one_sub_norm_sq_le_of_tendsto`,
  {forward}`TauCeti.SeibergWitten.setIntegral_ball_one_sub_norm_sq_le_of_tendsto`: the quadratic
  bound on the defect of a blown-up limit.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Propositions 3.1 and 4.2.
-/

public section

open Filter Metric MeasureTheory Module Set Topology
open scoped ENNReal

namespace TauCeti.SeibergWitten

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedAddCommGroup H] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- *The defect energy in blown-up coordinates.* Pull a field back along the blow-up
$`z \mapsto x_0 + h \cdot z` at the scale $`h \ne 0` of the parameter {lean}`r`, $`h^2 r = 1 / 2`.
Over the preimage of a set {lean}`s`, the blown-up defect density
$`\lvert 1 - \lvert\varphi\rvert^2 - \lvert\beta\rvert^2 \rvert` integrates to
$`8 h^2 \lvert h\rvert^{-n}` times the defect energy
$`E_r(s) = (r / 4) \int_s \lvert 1 - \lvert\varphi\rvert^2 - \lvert\beta\rvert^2 \rvert`, where $`n`
is the dimension of {lean}`E`. In dimension four the factor is $`8 / h^2`. -/
theorem setLIntegral_preimage_add_smul_eq_mul_defectMeasure {r h : ℝ} (hh : h ≠ 0)
    (hr : h ^ 2 * r = 1 / 2) (φ : E → G) (β : E → F) (x₀ : E) (s : Set E) :
    ∫⁻ z in (fun z ↦ x₀ + h • z) ⁻¹' s,
        ENNReal.ofReal |1 - ‖φ (x₀ + h • z)‖ ^ 2 - ‖β (x₀ + h • z)‖ ^ 2| ∂μ =
      ENNReal.ofReal (8 * h ^ 2 / |h| ^ finrank ℝ E) * defectMeasure μ r φ β s := by
  have hr0 : 0 ≤ r / 4 := by linarith [pos_of_sq_mul_eq hr]
  rw [Measure.setLIntegral_comp_add_smul μ (fun x ↦ ENNReal.ofReal |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2|)
    x₀ hh s, defectMeasure_apply]
  simp_rw [ENNReal.ofReal_mul hr0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hpow : |h| ^ finrank ℝ E ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 hh)
  rw [abs_inv, abs_pow]
  field_simp
  linarith

/-- *The quadratic bound on the blown-up defect.* Let {lean}`E` have dimension four and let
$`h^2 r = 1 / 2`, $`h > 0`. Suppose that the defect energy of the closed balls about
$`p = x_0 + h \cdot y` satisfies Taubes's quadratic upper bound $`E_r(B_{\sigma}(p)) \le C \sigma^2`
for every radius $`c_0 / \sqrt{r} \le \sigma \le \sigma_0`. Then, for every $`R \ge 1` with
$`h R \le \sigma_0`, the defect of the fields blown up about {lean}`x₀` satisfies

$`\int_{B_R(y)} \lvert 1 - \lvert\varphi(x_0 + h \cdot z)\rvert^2 - \lvert\beta(x_0 + h \cdot z)\rvert^2 \rvert \, dz \le 8 C (1 + 2 c_0^2) R^2`,

with a constant independent of {lean}`r`. -/
theorem setLIntegral_ball_comp_add_smul_le (hE : finrank ℝ E = 4) {r h c₀ σ₀ C R : ℝ}
    (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2) (hC : 0 ≤ C) {φ : E → G} {β : E → F} {x₀ y : E}
    (hbound : ∀ σ, c₀ / √r ≤ σ → σ ≤ σ₀ →
      defectMeasure μ r φ β (closedBall (x₀ + h • y) σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    (hc₀ : c₀ / √r ≤ σ₀) (hR : 1 ≤ R) (hRσ₀ : h * R ≤ σ₀) :
    ∫⁻ z in ball y R, ENNReal.ofReal |1 - ‖φ (x₀ + h • z)‖ ^ 2 - ‖β (x₀ + h • z)‖ ^ 2| ∂μ ≤
      ENNReal.ofReal (8 * C * (1 + 2 * c₀ ^ 2) * R ^ 2) := by
  have hball : (fun z ↦ x₀ + h • z) ⁻¹' ball (x₀ + h • y) (h * R) = ball y R := by
    ext z
    simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_lt_mul_iff_right₀ hh]
  rw [← hball, setLIntegral_preimage_add_smul_eq_mul_defectMeasure hh.ne' hr, hE, abs_of_pos hh]
  -- The smallest admissible radius is `c₀ / √r = √2 c₀ h`.
  have hsq : (c₀ / √r) ^ 2 = 2 * c₀ ^ 2 * h ^ 2 := by
    have hr0 := pos_of_sq_mul_eq hr
    rw [div_pow, Real.sq_sqrt hr0.le]
    field_simp
    nlinarith
  -- The ball of radius `h R` lies in the closed ball of radius `max (h R) (c₀ / √r)`, where the
  -- quadratic bound applies.
  have key : defectMeasure μ r φ β (ball (x₀ + h • y) (h * R)) ≤
      ENNReal.ofReal (C * (h ^ 2 * R ^ 2 + 2 * c₀ ^ 2 * h ^ 2)) := by
    rcases le_total (c₀ / √r) (h * R) with hle | hle
    · calc defectMeasure μ r φ β (ball (x₀ + h • y) (h * R))
          ≤ defectMeasure μ r φ β (closedBall (x₀ + h • y) (h * R)) :=
            measure_mono ball_subset_closedBall
        _ ≤ ENNReal.ofReal (C * (h * R) ^ 2) := hbound _ hle hRσ₀
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (c₀ * h)])
    · calc defectMeasure μ r φ β (ball (x₀ + h • y) (h * R))
          ≤ defectMeasure μ r φ β (closedBall (x₀ + h • y) (c₀ / √r)) :=
            measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hle))
        _ ≤ ENNReal.ofReal (C * (c₀ / √r) ^ 2) := hbound _ le_rfl hc₀
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hsq]; nlinarith [sq_nonneg (h * R)])
  calc ENNReal.ofReal (8 * h ^ 2 / h ^ 4) * defectMeasure μ r φ β (ball (x₀ + h • y) (h * R))
      ≤ ENNReal.ofReal (8 * h ^ 2 / h ^ 4) *
          ENNReal.ofReal (C * (h ^ 2 * R ^ 2 + 2 * c₀ ^ 2 * h ^ 2)) := by gcongr
    _ = ENNReal.ofReal (8 * C * (R ^ 2 + 2 * c₀ ^ 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ ≤ ENNReal.ofReal (8 * C * (1 + 2 * c₀ ^ 2) * R ^ 2) :=
      ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg c₀))
          (sub_nonneg.2 (one_le_pow₀ (n := 2) hR))])

/-- *The quadratic bound on the defect of a blown-up limit.* Let {lean}`E` have dimension four, and
consider fields $`\varphi i`, $`\beta i` at parameters $`r i \to \infty` with scales $`h i > 0`,
$`(h i)^2 (r i) = 1 / 2`, blown up about points $`x i`. Suppose that, eventually, the defect energy
of the closed balls about $`x i + h i \cdot y` satisfies Taubes's quadratic upper bound
$`E_{r i}(B_{\sigma}) \le C \sigma^2` for every radius $`c_0 / \sqrt{r i} \le \sigma \le \sigma_0`,
and that on the ball $`B_R(y)`, $`R \ge 1`, the moduli of the blown-up fields converge pointwise,
$`|\varphi i (x i + h i \cdot z)| \to |\alpha z|` and $`|\beta i (x i + h i \cdot z)| \to 0`. Then

$`\int_{B_R(y)} \lvert 1 - \lvert\alpha\rvert^2 \rvert \le 8 C (1 + 2 c_0^2) R^2`. -/
theorem setLIntegral_ball_abs_one_sub_norm_sq_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (hE : finrank ℝ E = 4) {C c₀ σ₀ R : ℝ} (hC : 0 ≤ C)
    (hσ₀ : 0 < σ₀) (hR : 1 ≤ R) {r h : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hrh : ∀ i, h i ^ 2 * r i = 1 / 2) (hr : Tendsto r l atTop) {φ : ι → E → G}
    {β : ι → E → F} {x : ι → E} {α : E → H} {y : E} (hφm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hβm : ∀ i, AEStronglyMeasurable (β i) μ)
    (hφ : ∀ z ∈ ball y R, Tendsto (fun i ↦ ‖φ i (x i + h i • z)‖) l (𝓝 ‖α z‖))
    (hβ : ∀ z ∈ ball y R, Tendsto (fun i ↦ ‖β i (x i + h i • z)‖) l (𝓝 0))
    (hbound : ∀ᶠ i in l, ∀ σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (φ i) (β i) (closedBall (x i + h i • y) σ) ≤
        ENNReal.ofReal (C * σ ^ 2)) :
    ∫⁻ z in ball y R, ENNReal.ofReal |1 - ‖α z‖ ^ 2| ∂μ ≤
      ENNReal.ofReal (8 * C * (1 + 2 * c₀ ^ 2) * R ^ 2) := by
  set f : ι → E → ℝ≥0∞ := fun i z ↦
    ENNReal.ofReal |1 - ‖φ i (x i + h i • z)‖ ^ 2 - ‖β i (x i + h i • z)‖ ^ 2|
  -- Eventually the scale `h i R` and the smallest radius `c₀ / √(r i)` are below `σ₀`.
  have hsq : Tendsto (fun i ↦ (h i * R) ^ 2) l (𝓝 0) := by
    have h2 : Tendsto (fun i ↦ (2 * r i)⁻¹) l (𝓝 0) :=
      (hr.const_mul_atTop two_pos).inv_tendsto_atTop
    have h3 : (fun i ↦ (h i * R) ^ 2) = fun i ↦ (2 * r i)⁻¹ * R ^ 2 := by
      funext i
      rw [mul_pow, eq_inv_of_mul_eq_one_left (by linear_combination 2 * hrh i :
        h i ^ 2 * (2 * r i) = 1)]
    simpa [h3] using h2.mul_const (R ^ 2)
  have hsmall : Tendsto (fun i ↦ c₀ / √(r i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr)
  -- Each blown-up defect is bounded on `B_R(y)`, eventually.
  have hle : ∀ᶠ i in l, ∫⁻ z in ball y R, f i z ∂μ ≤
      ENNReal.ofReal (8 * C * (1 + 2 * c₀ ^ 2) * R ^ 2) := by
    filter_upwards [hbound, hsq.eventually (gt_mem_nhds (pow_pos hσ₀ 2)),
      hsmall.eventually (gt_mem_nhds hσ₀)] with i hi hhR hc
    exact setLIntegral_ball_comp_add_smul_le hE (hh i) (hrh i) hC hi hc.le hR
      (lt_of_pow_lt_pow_left₀ 2 hσ₀.le hhR).le
  -- On `B_R(y)` the blown-up defects converge pointwise to the defect of the limit.
  have hlim : ∀ z ∈ ball y R, liminf (fun i ↦ f i z) l = ENNReal.ofReal |1 - ‖α z‖ ^ 2| := by
    intro z hz
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hφ z hz).pow 2) |>.sub ((hβ z hz).pow 2)
    rw [zero_pow two_ne_zero, sub_zero] at this
    exact (ENNReal.tendsto_ofReal this.abs).liminf_eq
  have hmeas : ∀ i, AEMeasurable (f i) (μ.restrict (ball y R)) := fun i ↦ by
    have hT := Measure.quasiMeasurePreserving_add_smul μ (x i) (hh i).ne'
    have hφT := ((hφm i).comp_quasiMeasurePreserving hT).norm
    have hβT := ((hβm i).comp_quasiMeasurePreserving hT).norm
    exact (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |1 - p.1 ^ 2 - p.2 ^ 2|)
      |>.comp_aestronglyMeasurable (hφT.prodMk hβT)).aemeasurable.restrict
  calc ∫⁻ z in ball y R, ENNReal.ofReal |1 - ‖α z‖ ^ 2| ∂μ
      = ∫⁻ z in ball y R, liminf (fun i ↦ f i z) l ∂μ :=
        (setLIntegral_congr_fun measurableSet_ball fun z hz ↦ hlim z hz).symm
    _ ≤ liminf (fun i ↦ ∫⁻ z in ball y R, f i z ∂μ) l := lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_frequently_le' hle.frequently

/-- *The quadratic growth of the defect of a blown-up limit.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.setLIntegral_ball_abs_one_sub_norm_sq_le_of_tendsto`, the defect of the
limit satisfies $`\int_{B_R(y)} (1 - \lvert\alpha\rvert^2) \le 8 C (1 + 2 c_0^2) R^2`. This is the
quadratic growth hypothesis of the classification of zero-free flat limits. -/
theorem setIntegral_ball_one_sub_norm_sq_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (hE : finrank ℝ E = 4) {C c₀ σ₀ R : ℝ} (hC : 0 ≤ C)
    (hσ₀ : 0 < σ₀) (hR : 1 ≤ R) {r h : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hrh : ∀ i, h i ^ 2 * r i = 1 / 2) (hr : Tendsto r l atTop) {φ : ι → E → G}
    {β : ι → E → F} {x : ι → E} {α : E → H} {y : E} (hφm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hβm : ∀ i, AEStronglyMeasurable (β i) μ)
    (hφ : ∀ z ∈ ball y R, Tendsto (fun i ↦ ‖φ i (x i + h i • z)‖) l (𝓝 ‖α z‖))
    (hβ : ∀ z ∈ ball y R, Tendsto (fun i ↦ ‖β i (x i + h i • z)‖) l (𝓝 0))
    (hbound : ∀ᶠ i in l, ∀ σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (φ i) (β i) (closedBall (x i + h i • y) σ) ≤
        ENNReal.ofReal (C * σ ^ 2)) :
    ∫ z in ball y R, (1 - ‖α z‖ ^ 2) ∂μ ≤ 8 * C * (1 + 2 * c₀ ^ 2) * R ^ 2 := by
  have hbd := setLIntegral_ball_abs_one_sub_norm_sq_le_of_tendsto hE hC hσ₀ hR hh hrh hr hφm hβm
    hφ hβ hbound
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa only [Real.norm_eq_abs] using hbd)

end TauCeti.SeibergWitten
