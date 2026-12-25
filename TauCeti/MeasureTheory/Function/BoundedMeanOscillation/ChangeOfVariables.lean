/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.MeasureTheory.Integral.Average.Oscillation

set_option doc.verso true

/-!
# Mean oscillation under changes of variables

Let $`\Phi : X \to Y` be an $`L`-Lipschitz map between pseudometric measure spaces, $`L > 0`, whose
push-forward of $`\mu` is dominated by a multiple of $`\nu`, $`\Phi_* \mu \le K \nu`, and suppose
that the balls $`B(\Phi(c), L s)` are not much larger than the balls $`B(c, s)`:
$`\nu(B(\Phi(c), L s)) \le D \mu(B(c, s))`. This file proves that precomposition with $`\Phi`
controls mean oscillation scale by scale,

$$`\eta_{f \circ \Phi}(r) \le 2 K D \eta_f(L r)`

({forward}`LipschitzWith.vmoModulus_comp_le_of_map_le`), and hence
$`\|f \circ \Phi\|_{\mathrm{BMO}} \le 2 K D \|f\|_{\mathrm{BMO}}`
({forward}`LipschitzWith.bmoSeminorm_comp_le_of_map_le`), and that $`f \circ \Phi` has bounded,
respectively vanishing, mean oscillation when $`f` has ({forward}`TauCeti.MemBMO.comp_of_map_le`,
{forward}`TauCeti.MemVMO.comp_of_map_le`).

On a finite-dimensional real normed space $`E` with an additive Haar measure $`\mu`, the ball
condition holds with $`D = L^n`, $`n = \dim E`, for every map, so only the Lipschitz bound and the
bound $`\Phi_* \mu \le K \mu` on the push-forward remain
({forward}`LipschitzWith.vmoModulus_comp_le_pow_finrank_of_map_le`,
{forward}`LipschitzWith.bmoSeminorm_comp_le_pow_finrank_of_map_le`,
{forward}`TauCeti.MemBMO.comp_of_map_le_of_addHaar`,
{forward}`TauCeti.MemVMO.comp_of_map_le_of_addHaar`). For a diffeomorphism the push-forward bound
says that the Jacobian determinant of $`\Phi` is at least $`1 / K`. Measure-preserving maps have
$`K = 1`; the shear $`(t, y) \mapsto (t - \gamma(y), y)` by a Lipschitz $`\gamma`, which flattens
the region above the graph of $`\gamma`, is such a map.

Such changes of variables flatten the boundary of a domain. Flattening also multiplies the
coefficients by derivatives of the chart, which are bounded and uniformly continuous; products of
that kind are treated in
{module -checked}`TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Bilinear`. With both
results, a coefficient field of vanishing mean oscillation stays one after flattening, which is
what the $`W^{2,p}` and $`W^{1,p}` estimates for coefficients of vanishing mean oscillation up to
the boundary require of the transformed equation.

## The argument

On a ball $`B = B(c, s)`, with $`B' = B(\Phi(c), L s) \supseteq \Phi(B)` and $`k` the average of
$`f` over $`B'`, the mean oscillation of $`f \circ \Phi` on $`B` is at most the average of
$`\|f(\Phi(x)) - f(\Phi(y))\|` over pairs of points of $`B`, hence at most twice the mean deviation
$`⨍_B \|f \circ \Phi - k\|`. Pushing the integral forward along $`\Phi`,

$$`\int_B \|f(\Phi(x)) - k\| \, d\mu \le \int_{B'} \|f - k\| \, d(\Phi_* \mu) \le
K \int_{B'} \|f - k\| \, d\nu`,

and $`\nu(B') \le D \mu(B)` turns this into $`⨍_B \|f \circ \Phi - k\| \le K D ⨍_{B'} \|f - k\|`,
the mean oscillation of $`f` on a ball of radius $`L s`. No integrability of $`f` is needed for
these estimates.

## References

* D. Sarason, _Functions of vanishing mean oscillation_, Trans. Amer. Math. Soc. *207* (1975),
  391–405.
* F. Chiarenza, M. Frasca and P. Longo, _$`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients_, Trans. Amer. Math. Soc. *336* (1993),
  841–853 (flattening the boundary of a domain for coefficients of vanishing mean oscillation).
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

section PseudoMetricSpace

variable {X Y F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup F] {μ : Measure X}
  {ν : Measure Y} {f : Y → F} {Φ : X → Y} {L K D : ℝ≥0} [NormedSpace ℝ F] [CompleteSpace F]

/-- *Mean oscillation under a change of variables.* Let $`\Phi : X \to Y` be {lean}`L`-Lipschitz,
$`L \ne 0`, with $`\Phi_* \mu \le K \nu`, and suppose that
$`\nu (B(\Phi c, L s)) \le D \mu (B(c, s))` for every ball. Then
$`\eta_{f \circ \Phi}(r) \le 2 K D \eta_f(L r)`. -/
theorem _root_.LipschitzWith.vmoModulus_comp_le_of_map_le (hΦ : LipschitzWith L Φ)
    (hL : L ≠ 0) (hmap : μ.map Φ ≤ K • ν)
    (hD : ∀ c s, 0 < s → ν (ball (Φ c) (L * s)) ≤ D * μ (ball c s))
    (hf : AEStronglyMeasurable f ν) (r : ℝ) :
    vmoModulus (f ∘ Φ) μ r ≤ 2 * K * D * vmoModulus f ν (L * r) := by
  rw [vmoModulus_congr_ae ((QuasiMeasurePreserving.of_map_le_smul
    hΦ.continuous.measurable.aemeasurable hmap).ae_eq_comp hf.ae_eq_mk),
    vmoModulus_congr_ae hf.ae_eq_mk]
  set g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  refine vmoModulus_le fun c s hs => ?_
  rcases le_or_gt s 0 with hs0 | hs0
  · simp [ball_eq_empty.2 hs0]
  set k := ⨍ y in ball (Φ c) (L * s), g y ∂ν
  calc ⨍⁻ x in ball c s, ‖(g ∘ Φ) x - ⨍ z in ball c s, (g ∘ Φ) z ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ x in ball c s, ⨍⁻ y in ball c s, ‖g (Φ x) - g (Φ y)‖ₑ ∂μ ∂μ :=
        setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage
          (hg.comp_measurable hΦ.continuous.measurable).aestronglyMeasurable
    _ ≤ 2 * ⨍⁻ x in ball c s, ‖g (Φ x) - k‖ₑ ∂μ :=
        setLAverage_setLAverage_enorm_sub_le k
    _ ≤ 2 * (K * D * ⨍⁻ y in ball (Φ c) (L * s), ‖g y - k‖ₑ ∂ν) := by
        gcongr
        exact hΦ.setLAverage_ball_comp_le_of_map_le hL hmap
          (hg.sub stronglyMeasurable_const).eNorm (hD c s hs0)
    _ ≤ 2 * (K * D * vmoModulus g ν (L * r)) := by
        gcongr
        exact setLAverage_enorm_sub_setAverage_le_vmoModulus g ν (Φ c)
          (mul_le_mul_of_nonneg_left hs L.coe_nonneg)
    _ = 2 * K * D * vmoModulus g ν (L * r) := by ring

/-- *The BMO seminorm under a change of variables.* Under the hypotheses of
{name}`LipschitzWith.vmoModulus_comp_le_of_map_le`, $`\|f \circ \Phi\|_{BMO} \le 2 K D \|f\|_{BMO}`.
-/
theorem _root_.LipschitzWith.bmoSeminorm_comp_le_of_map_le (hΦ : LipschitzWith L Φ)
    (hL : L ≠ 0) (hmap : μ.map Φ ≤ K • ν)
    (hD : ∀ c s, 0 < s → ν (ball (Φ c) (L * s)) ≤ D * μ (ball c s))
    (hf : AEStronglyMeasurable f ν) :
    bmoSeminorm (f ∘ Φ) μ ≤ 2 * K * D * bmoSeminorm f ν := by
  rw [← iSup_vmoModulus]
  exact iSup_le fun r => (hΦ.vmoModulus_comp_le_of_map_le hL hmap hD hf r).trans
    (mul_le_mul_right (vmoModulus_le_bmoSeminorm f ν _) _)

/-- *Bounded mean oscillation under a change of variables.* Under the hypotheses of
{name}`LipschitzWith.vmoModulus_comp_le_of_map_le`, $`f \circ \Phi` has bounded mean oscillation
when {lean}`f` has. -/
theorem MemBMO.comp_of_map_le [SecondCountableTopology Y] (hf : MemBMO f ν)
    (hΦ : LipschitzWith L Φ) (hL : L ≠ 0)
    (hmap : μ.map Φ ≤ K • ν)
    (hD : ∀ c s, 0 < s → ν (ball (Φ c) (L * s)) ≤ D * μ (ball c s)) :
    MemBMO (f ∘ Φ) μ :=
  memBMO_iff.2 ⟨hf.locallyIntegrable.comp_of_map_le hΦ.continuous hmap ENNReal.coe_ne_top,
    (hΦ.bmoSeminorm_comp_le_of_map_le hL hmap hD
      hf.locallyIntegrable.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top (by finiteness) hf.bmoSeminorm_lt_top)⟩

/-- *Vanishing mean oscillation under a change of variables.* Under the hypotheses of
{name}`LipschitzWith.vmoModulus_comp_le_of_map_le`, $`f \circ \Phi` has vanishing mean oscillation
when {lean}`f` has. -/
theorem MemVMO.comp_of_map_le [SecondCountableTopology Y] (hf : MemVMO f ν)
    (hΦ : LipschitzWith L Φ) (hL : L ≠ 0)
    (hmap : μ.map Φ ≤ K • ν)
    (hD : ∀ c s, 0 < s → ν (ball (Φ c) (L * s)) ≤ D * μ (ball c s)) :
    MemVMO (f ∘ Φ) μ := by
  refine memVMO_iff_tendsto.2 ⟨hf.memBMO.comp_of_map_le hΦ hL hmap hD, ?_⟩
  have hscale : Tendsto (fun r : ℝ => (L : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_const_mul_nhdsGT_zero (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL))
  have hlim := ENNReal.Tendsto.const_mul (hf.tendsto_vmoModulus.comp hscale)
    (Or.inr (show 2 * (K : ℝ≥0∞) * D ≠ ∞ by finiteness))
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun r => hΦ.vmoModulus_comp_le_of_map_le hL hmap hD
      hf.memBMO.locallyIntegrable.aestronglyMeasurable r

end PseudoMetricSpace

section AddHaar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {Φ : E → E} {L K : ℝ≥0}

/-- For an additive Haar measure, the ball $`B(\Phi c, L s)` has $`L^n` times the measure of
$`B(c, s)`, $`n = \dim E`. -/
private theorem addHaar_ball_mul_le (hL : L ≠ 0) (c : E) (s : ℝ) :
    μ (ball (Φ c) (L * s)) ≤ ((L ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) * μ (ball c s) := by
  rw [μ.addHaar_ball_mul_of_pos _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)),
    μ.addHaar_ball_center c,
    ENNReal.ofReal_pow L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]

/-- *Mean oscillation under a change of variables of {lean}`E`.* For an additive Haar measure on a
finite-dimensional space {lean}`E` of dimension $`n`, if $`\Phi : E \to E` is {lean}`L`-Lipschitz,
$`L \ne 0`, with $`\Phi_* \mu \le K \mu`, then $`\eta_{f \circ \Phi}(r) \le 2 K L^n \eta_f(L r)`. -/
theorem _root_.LipschitzWith.vmoModulus_comp_le_pow_finrank_of_map_le (hΦ : LipschitzWith L Φ)
    (hL : L ≠ 0) (hmap : μ.map Φ ≤ K • μ) (hf : AEStronglyMeasurable f μ) (r : ℝ) :
    vmoModulus (f ∘ Φ) μ r ≤ 2 * K * L ^ Module.finrank ℝ E * vmoModulus f μ (L * r) := by
  simpa using hΦ.vmoModulus_comp_le_of_map_le hL hmap
    (fun c s _ => addHaar_ball_mul_le hL c s) hf r

/-- *The BMO seminorm under a change of variables of {lean}`E`.* For an additive Haar measure on a
finite-dimensional space {lean}`E` of dimension $`n`, if $`\Phi : E \to E` is {lean}`L`-Lipschitz,
$`L \ne 0`, with $`\Phi_* \mu \le K \mu`, then $`\|f \circ \Phi\|_{BMO} \le 2 K L^n \|f\|_{BMO}`. -/
theorem _root_.LipschitzWith.bmoSeminorm_comp_le_pow_finrank_of_map_le (hΦ : LipschitzWith L Φ)
    (hL : L ≠ 0) (hmap : μ.map Φ ≤ K • μ) (hf : AEStronglyMeasurable f μ) :
    bmoSeminorm (f ∘ Φ) μ ≤ 2 * K * L ^ Module.finrank ℝ E * bmoSeminorm f μ := by
  simpa using hΦ.bmoSeminorm_comp_le_of_map_le hL hmap
    (fun c s _ => addHaar_ball_mul_le hL c s) hf

/-- *Bounded mean oscillation under a change of variables of {lean}`E`.* For an additive Haar
measure on a finite-dimensional space {lean}`E`, if $`\Phi : E \to E` is Lipschitz with
$`\Phi_* \mu \le K \mu`, then $`f \circ \Phi` has bounded mean oscillation when {lean}`f` has. -/
theorem MemBMO.comp_of_map_le_of_addHaar (hf : MemBMO f μ) (hΦ : LipschitzWith L Φ)
    (hmap : μ.map Φ ≤ K • μ) : MemBMO (f ∘ Φ) μ :=
  hf.comp_of_map_le (hΦ.weaken (le_max_left L 1)) (by positivity) hmap
    fun c s _ => addHaar_ball_mul_le (by positivity) c s

/-- *Vanishing mean oscillation under a change of variables of {lean}`E`.* For an additive Haar
measure on a finite-dimensional space {lean}`E`, if $`\Phi : E \to E` is Lipschitz with
$`\Phi_* \mu \le K \mu`, then $`f \circ \Phi` has vanishing mean oscillation when {lean}`f` has. In
particular this holds for measure-preserving Lipschitz maps. -/
theorem MemVMO.comp_of_map_le_of_addHaar (hf : MemVMO f μ) (hΦ : LipschitzWith L Φ)
    (hmap : μ.map Φ ≤ K • μ) : MemVMO (f ∘ Φ) μ :=
  hf.comp_of_map_le (hΦ.weaken (le_max_left L 1)) (by positivity) hmap
    fun c s _ => addHaar_ball_mul_le (by positivity) c s

end AddHaar

end TauCeti
