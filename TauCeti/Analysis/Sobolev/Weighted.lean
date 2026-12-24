/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted Lebesgue and Sobolev classes with the Bartnik weight

Let $`E` be a finite-dimensional real normed space of dimension $`n`. Following Bartnik, a function
$`v` lies in the weighted Lebesgue space $`L^p_{\delta}` when

$`\|v\|_{L^p_{\delta}} = \left(\int \|v(x)\|^p \|x\|^{-\delta p - n} \, dx\right)^{1 / p} < \infty`,

and for $`p = \infty` the norm is the essential supremum of $`\|v x\| \|x\|^{-\delta}`. Both are the
$`L^p` seminorm of $`x \mapsto \|x\|^{-\delta - n / p} \cdot v x`, which is how
{forward}`TauCeti.weightedELpNorm` is defined, for an arbitrary measure on $`E`. The weight is meant
for the exterior $`\{x \mid R < \|x\|\}` of a ball of positive radius, where $`\|x\|` is a radius
function on an asymptotically Euclidean end; the exterior is selected by restricting the measure, as
in the restriction of $`\mu` to the complement of $`\operatorname{closedBall}(0, R)`. With this
convention the model function $`\|x\|^{-t}` lies in $`L^p_{\delta}` for finite $`p` exactly when
$`\delta > -t`, independently of $`p` and $`n`, every $`O(\|x\|^{-t})` function lies in
$`L^p_{\delta}` for $`\delta > -t`, and the $`L^\infty` endpoint is reached at $`\delta = -t`. For
finite $`p` the space is $`L^p` of the measure with density $`\|x\|^{-\delta p - n}`, but a density
does not change essential suprema; multiplying the function by the weight treats $`p = \infty` in
the same way as finite $`p`.

The weighted Sobolev class {forward_lean}`TauCeti.MemWeightedSobolev v k p δ U μ` asks that $`v` be
$`C^k` on the set $`U` and that its $`j`-th derivative lie in $`L^p_{\delta - j}` for every
$`j \le k`, with the norm $`\sum_{j \le k} \|D^j v\|_{L^p_{\delta - j}}`
({forward}`TauCeti.weightedSobolevENorm`). These are the weighted classes of continuously
differentiable coefficients, such as the coefficients $`g_{ij} - \delta_{ij}` of a
metric in an asymptotically Euclidean chart; weak derivatives and the completion are not treated
here.

## Main declarations

* {forward}`TauCeti.weightedELpNorm`, {forward}`TauCeti.MemWeightedLp`: the weighted $`L^p_{\delta}`
  norm and membership.
* {forward}`TauCeti.MemWeightedLp.of_le_mul`, {forward}`TauCeti.MemWeightedLp.mono_weight`:
  domination and monotonicity in the weight $`\delta` on an exterior.
* {forward}`TauCeti.memWeightedLp_norm_rpow_compl_closedBall_iff`: $`\|x\|^{-t}` is in
  $`L^p_{\delta}` of an exterior, for finite nonzero $`p`, exactly when $`-t < \delta`, and
  {forward}`TauCeti.weightedELpNorm_norm_rpow_compl_closedBall` computes its norm.
* {forward}`TauCeti.memWeightedLp_const_compl_closedBall_iff`: a nonzero constant is in
  $`L^p_{\delta}` of an exterior exactly when $`0 < \delta`.
* {forward}`TauCeti.memWeightedLp_of_isBigO`: a measurable function that is $`O(\|x\|^{-t})` on an
  exterior is in $`L^p_{\delta}` for every $`p \ne 0` and $`\delta > -t`.
* {forward}`TauCeti.memWeightedLp_top_of_isBigO`,
  {forward}`TauCeti.weightedELpNorm_norm_rpow_compl_closedBall_top`: at the endpoint $`p = \infty`
  the same function is in $`L^\infty_{-t}`, and $`\|x\|^{-t}` has norm $`1` there.
* {forward}`TauCeti.MemWeightedSobolev`, {forward}`TauCeti.weightedSobolevENorm`, and
  {forward}`TauCeti.memWeightedSobolev_of_isBigO`: a $`C^k` function whose derivatives of order
  $`j \le k` are $`O(\|x\|^{-t - j})` on an exterior is in $`W^{k,p}_{\delta}` for every $`p \ne 0`
  and $`\delta > -t`.

## References

* R. Bartnik, _The mass of an asymptotically flat manifold_, Comm. Pure Appl. Math. 39 (1986),
  §1 (the weighted norms and their indexing).
* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), §9.
* S. Cecchini and R. Zeidler, *The positive mass theorem and distance estimates in the spin
  setting*, arXiv:2108.11972, equations (2.3)–(2.4).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter Asymptotics
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The weighted Lebesgue norm -/

/-- The Bartnik weighted $`L^p_{\delta}` norm of {lean}`v` with respect to {lean}`μ`: the $`L^p`
seminorm of $`x \mapsto \|x\|^{-\delta - n / p} \cdot v x`, where $`n` is the dimension of
{lean}`E`. For finite {lean}`p` its {lean}`p`-th power is
$`\int \|v(x)\|^p \|x\|^{-\delta p - n} \, d\mu`, and for $`p = \infty` it is the essential supremum
of $`\|v x\| \|x\|^{-\delta}`. It is meant for {lean}`μ` concentrated outside a ball of positive
radius. -/
def weightedELpNorm (v : E → F) (p : ℝ≥0∞) (δ : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  eLpNorm (fun x => ‖x‖ ^ (-δ - Module.finrank ℝ E * p⁻¹.toReal) • v x) p μ

/-- Membership in the Bartnik weighted space $`L^p_{\delta}` for {lean}`μ`: the function
$`x \mapsto \|x\|^{-\delta - n / p} \cdot v x` is in $`L^p(\mu)`, where $`n` is the dimension of
{lean}`E`. -/
def MemWeightedLp (v : E → F) (p : ℝ≥0∞) (δ : ℝ) (μ : Measure E) : Prop :=
  MemLp (fun x => ‖x‖ ^ (-δ - Module.finrank ℝ E * p⁻¹.toReal) • v x) p μ

/-- The weighted norm unfolds to the $`L^p` seminorm of the weighted function. -/
theorem weightedELpNorm_def (v : E → F) (p : ℝ≥0∞) (δ : ℝ) (μ : Measure E) :
    weightedELpNorm v p δ μ =
      eLpNorm (fun x => ‖x‖ ^ (-δ - Module.finrank ℝ E * p⁻¹.toReal) • v x) p μ :=
  (rfl)

/-- Membership in $`L^p_{\delta}` unfolds to $`L^p` membership of the weighted function. -/
theorem memWeightedLp_iff_memLp {v : E → F} {p : ℝ≥0∞} {δ : ℝ} {μ : Measure E} :
    MemWeightedLp v p δ μ ↔
      MemLp (fun x => ‖x‖ ^ (-δ - Module.finrank ℝ E * p⁻¹.toReal) • v x) p μ :=
  Iff.rfl

theorem memWeightedLp_iff {v : E → F} {p : ℝ≥0∞} {δ : ℝ} {μ : Measure E} (hp0 : p ≠ 0) :
    MemWeightedLp v p δ μ ↔ weightedELpNorm v p δ μ < ∞ := by
  rw [memWeightedLp_iff_memLp, memLp_iff_eLpNorm_of_ne_zero hp0, weightedELpNorm_def]

/-- At the weight $`\delta = -n / p` the weight is identically $`1`: $`L^p_{\delta}` is plain
$`L^p`. -/
theorem weightedELpNorm_neg_finrank_mul (v : E → F) (p : ℝ≥0∞) (μ : Measure E) :
    weightedELpNorm v p (-(Module.finrank ℝ E * p⁻¹.toReal)) μ = eLpNorm v p μ := by
  simp [weightedELpNorm_def]

/-- At the weight $`\delta = -n / p` membership in $`L^p_{\delta}` is membership in $`L^p`. -/
theorem memWeightedLp_neg_finrank_mul_iff {v : E → F} {p : ℝ≥0∞} {μ : Measure E} :
    MemWeightedLp v p (-(Module.finrank ℝ E * p⁻¹.toReal)) μ ↔ MemLp v p μ := by
  simp [memWeightedLp_iff_memLp]

/-- The triangle inequality for the weighted norm, for $`1 \le p`. -/
theorem weightedELpNorm_add_le (v w : E → F) {p : ℝ≥0∞} (hp : 1 ≤ p) (δ : ℝ) (μ : Measure E) :
    weightedELpNorm (v + w) p δ μ ≤ weightedELpNorm v p δ μ + weightedELpNorm w p δ μ := by
  simp only [weightedELpNorm_def, Pi.add_apply, smul_add]
  exact eLpNorm_add_le hp

/-- The weighted norm is homogeneous under real scalars. -/
theorem weightedELpNorm_const_smul (c : ℝ) (v : E → F) (p : ℝ≥0∞) (δ : ℝ) (μ : Measure E) :
    weightedELpNorm (c • v) p δ μ = ‖c‖ₑ * weightedELpNorm v p δ μ := by
  rw [weightedELpNorm_def, weightedELpNorm_def, ← eLpNorm_const_smul]
  congr 1
  funext x
  exact smul_comm _ _ _

/-- The weighted norm is monotone in the measure. -/
theorem weightedELpNorm_mono_measure (v : E → F) (p : ℝ≥0∞) (δ : ℝ) {μ ν : Measure E}
    (hνμ : ν ≤ μ) : weightedELpNorm v p δ ν ≤ weightedELpNorm v p δ μ := by
  simp only [weightedELpNorm_def]
  exact eLpNorm_mono_measure _ hνμ

theorem MemWeightedLp.add {v w : E → F} {p : ℝ≥0∞} {δ : ℝ} {μ : Measure E}
    (hv : MemWeightedLp v p δ μ) (hw : MemWeightedLp w p δ μ) :
    MemWeightedLp (v + w) p δ μ := by
  rw [memWeightedLp_iff_memLp] at hv hw ⊢
  simp only [Pi.add_apply, smul_add]
  exact hv.add hw

theorem MemWeightedLp.const_smul {v : E → F} {p : ℝ≥0∞} {δ : ℝ} {μ : Measure E}
    (hv : MemWeightedLp v p δ μ) (c : ℝ) : MemWeightedLp (c • v) p δ μ := by
  rw [memWeightedLp_iff_memLp] at hv ⊢
  convert hv.const_smul c using 1
  funext x
  exact smul_comm _ _ _

theorem MemWeightedLp.mono_measure {v : E → F} {p : ℝ≥0∞} {δ : ℝ} {μ ν : Measure E}
    (hv : MemWeightedLp v p δ μ) (hνμ : ν ≤ μ) : MemWeightedLp v p δ ν :=
  memWeightedLp_iff_memLp.2 ((memWeightedLp_iff_memLp.1 hv).mono_measure hνμ)

/-- The exponent rule $`(-(t + \delta) - n / p) p = -(t + \delta) p - n` for $`p \ne 0`. -/
private theorem weight_exponent_mul {p : ℝ≥0∞} (hp : p.toReal ≠ 0) (n t δ : ℝ) :
    (-(t + δ) - n * p⁻¹.toReal) * p.toReal = -((t + δ) * p.toReal) - n := by
  rw [ENNReal.toReal_inv]
  field_simp

section Measurable

variable [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- Almost every point of the exterior $`\{x \mid R < \|x\|\}` satisfies $`R < \|x\|`. -/
private theorem ae_restrict_compl_closedBall_lt_norm (μ : Measure E) (R : ℝ) :
    ∀ᵐ x ∂μ.restrict (closedBall (0 : E) R)ᶜ, R < ‖x‖ := by
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
  simpa using hx

/-- On the exterior $`\{x \mid R < \|x\|\}`, $`R \ge 0`, the weighted model function is a single
power: $`\|x\|^{-\delta - n / p} \|x\|^{-t} = \|x\|^{-(t + \delta) - n / p}`. -/
private theorem weight_smul_norm_rpow_ae_eq (μ : Measure E) {R : ℝ} (hR : 0 ≤ R) (p : ℝ≥0∞)
    (t δ : ℝ) :
    (fun x : E => ‖x‖ ^ (-δ - Module.finrank ℝ E * p⁻¹.toReal) • ‖x‖ ^ (-t)) =ᵐ[
      μ.restrict (closedBall (0 : E) R)ᶜ]
      fun x => ‖x‖ ^ (-(t + δ) - Module.finrank ℝ E * p⁻¹.toReal) := by
  filter_upwards [ae_restrict_compl_closedBall_lt_norm μ R] with x hx
  rw [smul_eq_mul, ← Real.rpow_add (hR.trans_lt hx)]
  ring_nf

omit [BorelSpace E] in
/-- On a measure that does not charge the origin, a function in $`L^p_{\delta}` is almost everywhere
strongly measurable. -/
theorem MemWeightedLp.aestronglyMeasurable [OpensMeasurableSpace E]
    {v : E → F} {p : ℝ≥0∞} {δ : ℝ} {μ : Measure E}
    (hv : MemWeightedLp v p δ μ) (h0 : ∀ᵐ x ∂μ, x ≠ 0) : AEStronglyMeasurable v μ := by
  set a := -δ - Module.finrank ℝ E * p⁻¹.toReal
  have hmeas : AEStronglyMeasurable (fun x : E => ‖x‖ ^ (-a)) μ :=
    (by fun_prop : Measurable fun x : E => ‖x‖ ^ (-a)).aestronglyMeasurable
  refine (hmeas.smul (memWeightedLp_iff_memLp.1 hv).aestronglyMeasurable).congr ?_
  filter_upwards [h0] with x hx
  simp only [Pi.smul_apply']
  rw [smul_smul, ← Real.rpow_add (norm_pos_iff.2 hx), neg_add_cancel, Real.rpow_zero, one_smul]

/-- Domination: a measurable function bounded almost everywhere by a constant multiple of a
function in $`L^p_{\delta}` is in $`L^p_{\delta}`. -/
theorem MemWeightedLp.of_le_mul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {v : E → F} {w : E → G} {p : ℝ≥0∞} {δ c : ℝ} {μ : Measure E}
    (hw : MemWeightedLp w p δ μ) (hv : AEStronglyMeasurable v μ)
    (hvw : ∀ᵐ x ∂μ, ‖v x‖ ≤ c * ‖w x‖) : MemWeightedLp v p δ μ := by
  set a := -δ - Module.finrank ℝ E * p⁻¹.toReal
  rw [memWeightedLp_iff_memLp] at hw ⊢
  refine hw.of_le_mul (c := c)
    ((by fun_prop : Measurable fun x : E => ‖x‖ ^ a).aestronglyMeasurable.smul hv) ?_
  filter_upwards [hvw] with x hx
  rw [norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- On an exterior $`\{x \mid R < \|x\|\}` with $`R > 0`, the weighted spaces decrease as the weight
grows: $`L^p_{\delta} \subseteq L^p_{\delta'}` for $`\delta \le \delta'`. -/
theorem MemWeightedLp.mono_weight {v : E → F} {p : ℝ≥0∞} {δ δ' R : ℝ} {μ : Measure E}
    (hR : 0 < R) (hδ : δ ≤ δ') (hv : MemWeightedLp v p δ (μ.restrict (closedBall 0 R)ᶜ)) :
    MemWeightedLp v p δ' (μ.restrict (closedBall 0 R)ᶜ) := by
  set n := (Module.finrank ℝ E : ℝ) * p⁻¹.toReal
  rw [memWeightedLp_iff_memLp] at hv ⊢
  have hmem := ae_restrict_compl_closedBall_lt_norm μ R
  have heq : (fun x : E => ‖x‖ ^ (-δ' - n) • v x) =ᵐ[μ.restrict (closedBall (0 : E) R)ᶜ]
      fun x => ‖x‖ ^ (δ - δ') • ‖x‖ ^ (-δ - n) • v x := by
    filter_upwards [hmem] with x hx
    rw [smul_smul, ← Real.rpow_add (hR.trans hx)]
    ring_nf
  have hmeas : AEStronglyMeasurable (fun x : E => ‖x‖ ^ (-δ' - n) • v x)
      (μ.restrict (closedBall (0 : E) R)ᶜ) :=
    ((by fun_prop : Measurable fun x : E => ‖x‖ ^ (δ - δ')).aestronglyMeasurable.smul
      hv.aestronglyMeasurable).congr heq.symm
  refine hv.of_le_mul (c := R ^ (δ - δ')) hmeas ?_
  filter_upwards [heq, hmem] with x hx hxR
  rw [hx, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hR hxR.le (by linarith)) (norm_nonneg _)

/-- *The $`L^\infty` endpoint.* A measurable function that is $`O(\|x\|^{-t})` on the exterior
$`\{x \mid R < \|x\|\}`, $`R \ge 0`, lies in $`L^\infty_{-t}` there; by
{name}`MemWeightedLp.mono_weight` it then lies in $`L^\infty_{\delta}` for every $`\delta \ge -t`
when $`R > 0`. -/
theorem memWeightedLp_top_of_isBigO {μ : Measure E} {v : E → F} {t R : ℝ} (hR : 0 ≤ R)
    (hv : AEStronglyMeasurable v (μ.restrict (closedBall 0 R)ᶜ))
    (hO : v =O[𝓟 (closedBall 0 R)ᶜ] fun x => ‖x‖ ^ (-t)) :
    MemWeightedLp v ∞ (-t) (μ.restrict (closedBall 0 R)ᶜ) := by
  obtain ⟨c, hc⟩ := isBigO_principal.1 hO
  rw [memWeightedLp_iff_memLp]
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero, neg_neg]
  refine memLp_top_of_bound
    ((by fun_prop : Measurable fun x : E => ‖x‖ ^ t).aestronglyMeasurable.smul hv) c ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl,
    ae_restrict_compl_closedBall_lt_norm μ R] with x hx hxR
  have hx0 : 0 < ‖x‖ := hR.trans_lt hxR
  have hbound := hc x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)] at hbound
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  calc ‖x‖ ^ t * ‖v x‖ ≤ ‖x‖ ^ t * (c * ‖x‖ ^ (-t)) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (norm_nonneg x) _)
    _ = c := by
        rw [mul_left_comm, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, mul_one]

/-- The $`L^\infty_{-t}` norm of $`\|x\|^{-t}` on a nonempty exterior $`\{x \mid R < \|x\|\}`,
$`R \ge 0`, is $`1`.
-/
theorem weightedELpNorm_norm_rpow_compl_closedBall_top [Nontrivial E] {μ : Measure E}
    [μ.IsOpenPosMeasure] {t R : ℝ} (hR : 0 ≤ R) :
    weightedELpNorm (fun x : E => ‖x‖ ^ (-t)) ∞ (-t) (μ.restrict (closedBall 0 R)ᶜ) = 1 := by
  have hcongr : (fun x : E => ‖x‖ ^ (- -t - Module.finrank ℝ E * (∞ : ℝ≥0∞)⁻¹.toReal) •
      ‖x‖ ^ (-t)) =ᵐ[μ.restrict (closedBall (0 : E) R)ᶜ] fun _ => (1 : ℝ) := by
    filter_upwards [weight_smul_norm_rpow_ae_eq μ hR ∞ t (-t)] with x hx
    rw [hx]
    simp
  have hne : μ.restrict (closedBall (0 : E) R)ᶜ ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ E R
    exact (isClosed_closedBall.isOpen_compl.measure_pos μ ⟨x, by simpa using hx⟩).ne'
  rw [weightedELpNorm_def, eLpNorm_congr_ae hcongr, eLpNorm_const _ ENNReal.top_ne_zero hne]
  simp

end Measurable

/-! ### Powers of the norm and decay classes on an exterior -/

section Exterior

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- *The model tail.* For finite nonzero {lean}`p` and $`R > 0`, the function $`\|x\|^{-t}` lies in
$`L^p_{\delta}` of the exterior $`\{x \mid R < \|x\|\}` exactly when $`-t < \delta`. At
$`\delta = -t` the tail integral $`\int \|x\|^{-n}` diverges logarithmically. -/
theorem memWeightedLp_norm_rpow_compl_closedBall_iff [Nontrivial E] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {t δ R : ℝ} (hR : 0 < R) :
    MemWeightedLp (fun x : E => ‖x‖ ^ (-t)) p δ (μ.restrict (closedBall 0 R)ᶜ) ↔ -t < δ := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [memWeightedLp_iff_memLp, memLp_congr_ae (weight_smul_norm_rpow_ae_eq μ hR.le p t δ),
    memLp_norm_rpow_compl_closedBall_iff hR hp0 hp, weight_exponent_mul hp'.ne', sub_lt_iff_lt_add,
    neg_add_cancel, neg_lt_zero, mul_pos_iff_of_pos_right hp']
  constructor <;> intro h <;> linarith

/-- *The norm of the model tail.* For finite nonzero {lean}`p`, $`R > 0` and $`-t < \delta`,

$`\left\|\|x\|^{-t}\right\|_{L^p_{\delta}}^p = n |B_1| R^{-(t + \delta) p} / ((t + \delta) p)`

on the exterior $`\{x \mid R < \|x\|\}`, where $`|B_1|` is the measure of the unit ball. -/
theorem weightedELpNorm_norm_rpow_compl_closedBall {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {t δ R : ℝ} (hR : 0 < R) (hδ : -t < δ) :
    weightedELpNorm (fun x : E => ‖x‖ ^ (-t)) p δ (μ.restrict (closedBall 0 R)ᶜ) =
      ENNReal.ofReal (Module.finrank ℝ E * μ.real (ball 0 1) *
        (R ^ (-((t + δ) * p.toReal)) / ((t + δ) * p.toReal))) ^ (1 / p.toReal) := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set n := (Module.finrank ℝ E : ℝ)
  set s := (-(t + δ) - n * p⁻¹.toReal) * p.toReal
  have hs : s = -((t + δ) * p.toReal) - n := weight_exponent_mul hp'.ne' n t δ
  have hns : n + s = -((t + δ) * p.toReal) := by rw [hs]; ring
  have hmeas : AEStronglyMeasurable (fun x : E => ‖x‖ ^ (-(t + δ) - n * p⁻¹.toReal))
      (μ.restrict (closedBall (0 : E) R)ᶜ) :=
    (by fun_prop : Measurable fun x : E => ‖x‖ ^ (-(t + δ) - n * p⁻¹.toReal)).aestronglyMeasurable
  have hpos : 0 < (t + δ) * p.toReal := mul_pos (by linarith) hp'
  have hint : IntegrableOn (fun x : E => ‖x‖ ^ s) (closedBall 0 R)ᶜ μ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · rw [closedBall_eq_singleton_of_subsingleton hR.le, eq_of_nonempty_of_subsingleton {0} univ,
        compl_univ]
      exact integrableOn_empty
    · exact (integrableOn_norm_rpow_compl_closedBall_iff hR).2 (by linarith)
  have hlin : ∫⁻ x, ‖‖x‖ ^ (-(t + δ) - n * p⁻¹.toReal)‖ₑ ^ p.toReal
      ∂μ.restrict (closedBall (0 : E) R)ᶜ = ENNReal.ofReal (∫ x in (closedBall (0 : E) R)ᶜ,
        ‖x‖ ^ s ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) s)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hp'.le,
      ← Real.rpow_mul (norm_nonneg x)]
  rw [weightedELpNorm_def, eLpNorm_congr_ae (weight_smul_norm_rpow_ae_eq μ hR.le p t δ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas, hlin,
    integral_norm_rpow_compl_closedBall (by linarith) hR, hns, neg_neg]

/-- A nonzero constant lies in $`L^p_{\delta}` of the exterior $`\{x \mid R < \|x\|\}`, for finite
nonzero {lean}`p` and $`R > 0`, exactly when $`0 < \delta`. In particular constants are not in
$`L^2_{-(n - 2)/2}` for $`n \ge 2`. -/
theorem memWeightedLp_const_compl_closedBall_iff [Nontrivial E] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {δ R : ℝ} (hR : 0 < R) {c : F} (hc : c ≠ 0) :
    MemWeightedLp (fun _ : E => c) p δ (μ.restrict (closedBall 0 R)ᶜ) ↔ 0 < δ := by
  have hmodel := memWeightedLp_norm_rpow_compl_closedBall_iff (μ := μ) hp0 hp (t := 0)
    (δ := δ) hR
  simp only [neg_zero, Real.rpow_zero] at hmodel
  rw [← hmodel]
  constructor
  · intro h
    refine h.of_le_mul (c := ‖c‖⁻¹) aestronglyMeasurable_const (Eventually.of_forall fun _ => ?_)
    rw [norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]
  · intro h
    refine h.of_le_mul (c := ‖c‖) aestronglyMeasurable_const (Eventually.of_forall fun _ => ?_)
    rw [norm_one, mul_one]

/-- *Decay implies weighted integrability.* A measurable function that is $`O(\|x\|^{-t})` on the
exterior $`\{x \mid R < \|x\|\}`, $`R > 0`, lies in $`L^p_{\delta}` there for every $`p \ne 0` and
every $`\delta > -t`. -/
theorem memWeightedLp_of_isBigO {v : E → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) {t δ R : ℝ} (hR : 0 < R)
    (hδ : -t < δ) (hv : AEStronglyMeasurable v (μ.restrict (closedBall 0 R)ᶜ))
    (hO : v =O[𝓟 (closedBall 0 R)ᶜ] fun x => ‖x‖ ^ (-t)) :
    MemWeightedLp v p δ (μ.restrict (closedBall 0 R)ᶜ) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact (memWeightedLp_top_of_isBigO hR.le hv hO).mono_weight hR hδ.le
  obtain ⟨c, hc⟩ := isBigO_principal.1 hO
  have hmodel : MemWeightedLp (fun x : E => ‖x‖ ^ (-t)) p δ (μ.restrict (closedBall 0 R)ᶜ) := by
    rw [memWeightedLp_iff hp0, weightedELpNorm_norm_rpow_compl_closedBall hp0 hp hR hδ]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine hmodel.of_le_mul (c := c) hv ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
  exact hc x hx

end Exterior

/-! ### The weighted Sobolev class of continuously differentiable functions -/

/-- The weighted Sobolev norm $`\sum_{j \le k} \|D^j v\|_{L^p_{\delta - j}}` of {lean}`v` on the set
{lean}`U` with respect to {lean}`μ`, the derivatives being taken within {lean}`U`. It is meant for
{lean}`v` of class $`C^k` on an open set {lean}`U`. -/
def weightedSobolevENorm (v : E → F) (k : ℕ) (p : ℝ≥0∞) (δ : ℝ) (U : Set E) (μ : Measure E) :
    ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), weightedELpNorm (iteratedFDerivWithin ℝ j v U) p (δ - j)
    (μ.restrict U)

/-- The weighted Sobolev norm unfolds to the sum of the weighted norms of the derivatives. -/
theorem weightedSobolevENorm_def (v : E → F) (k : ℕ) (p : ℝ≥0∞) (δ : ℝ) (U : Set E)
    (μ : Measure E) :
    weightedSobolevENorm v k p δ U μ = ∑ j ∈ Finset.range (k + 1),
      weightedELpNorm (iteratedFDerivWithin ℝ j v U) p (δ - j) (μ.restrict U) :=
  (rfl)

/-- The weighted Sobolev class $`W^{k,p}_{\delta}` of continuously differentiable functions on
{lean}`U`: {lean}`v` is $`C^k` on {lean}`U` and its derivative of order $`j` within {lean}`U` lies
in $`L^p_{\delta - j}` of {lean}`μ` restricted to {lean}`U`, for every $`j \le k`. -/
def MemWeightedSobolev (v : E → F) (k : ℕ) (p : ℝ≥0∞) (δ : ℝ) (U : Set E) (μ : Measure E) :
    Prop :=
  ContDiffOn ℝ k v U ∧
    ∀ j ≤ k, MemWeightedLp (iteratedFDerivWithin ℝ j v U) p (δ - j) (μ.restrict U)

theorem memWeightedSobolev_iff {v : E → F} {k : ℕ} {p : ℝ≥0∞} {δ : ℝ} {U : Set E}
    {μ : Measure E} : MemWeightedSobolev v k p δ U μ ↔ ContDiffOn ℝ k v U ∧
      ∀ j ≤ k, MemWeightedLp (iteratedFDerivWithin ℝ j v U) p (δ - j) (μ.restrict U) :=
  Iff.rfl

/-- A function lies in $`W^{k,p}_{\delta}` exactly when it is $`C^k` on {lean}`U` and its weighted
Sobolev norm is finite. -/
theorem memWeightedSobolev_iff_weightedSobolevENorm_lt_top {v : E → F} {k : ℕ} {p : ℝ≥0∞}
    {δ : ℝ} {U : Set E} {μ : Measure E} (hp0 : p ≠ 0) :
    MemWeightedSobolev v k p δ U μ ↔
      ContDiffOn ℝ k v U ∧ weightedSobolevENorm v k p δ U μ < ∞ := by
  simp only [memWeightedSobolev_iff, weightedSobolevENorm_def, ENNReal.sum_lt_top,
    Finset.mem_range, Nat.lt_succ_iff, memWeightedLp_iff hp0]

namespace MemWeightedSobolev

variable {v : E → F} {k : ℕ} {p : ℝ≥0∞} {δ : ℝ} {U : Set E} {μ : Measure E}

theorem contDiffOn (h : MemWeightedSobolev v k p δ U μ) : ContDiffOn ℝ k v U := h.1

theorem memWeightedLp_iteratedFDerivWithin (h : MemWeightedSobolev v k p δ U μ) {j : ℕ}
    (hj : j ≤ k) : MemWeightedLp (iteratedFDerivWithin ℝ j v U) p (δ - j) (μ.restrict U) :=
  h.2 j hj

theorem weightedSobolevENorm_lt_top (h : MemWeightedSobolev v k p δ U μ) :
    weightedSobolevENorm v k p δ U μ < ∞ := by
  rw [weightedSobolevENorm_def]
  refine ENNReal.sum_lt_top.2 fun j hj => ?_
  exact (memWeightedLp_iff_memLp.1
    (h.2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))).eLpNorm_lt_top

/-- A function in $`W^{k,p}_{\delta}` is in $`W^{j,p}_{\delta}` for $`j \le k`. -/
theorem of_le (h : MemWeightedSobolev v k p δ U μ) {j : ℕ} (hj : j ≤ k) :
    MemWeightedSobolev v j p δ U μ :=
  ⟨h.1.of_le (by exact_mod_cast hj), fun i hi => h.2 i (hi.trans hj)⟩

/-- A function in $`W^{k,p}_{\delta}` is itself in $`L^p_{\delta}`. -/
theorem memWeightedLp (h : MemWeightedSobolev v k p δ U μ) :
    MemWeightedLp v p δ (μ.restrict U) := by
  have h0 := h.memWeightedLp_iteratedFDerivWithin (Nat.zero_le k)
  rw [Nat.cast_zero, sub_zero, memWeightedLp_iff_memLp] at h0
  rw [memWeightedLp_iff_memLp]
  -- Evaluating a `0`-multilinear map is a continuous linear map, sending `D⁰ v x` to `v x`.
  have hcomp := h0.continuousLinearMap_comp
    (continuousMultilinearCurryFin0 ℝ E F : (E [×0]→L[ℝ] F) →L[ℝ] F)
  convert hcomp using 1
  funext x
  rw [LinearIsometryEquiv.coe_coe'', map_smul,
    continuousMultilinearCurryFin0_apply, iteratedFDerivWithin_zero_apply]

end MemWeightedSobolev

/-- *Decay implies weighted Sobolev regularity.* On the exterior $`\{x \mid R < \|x\|\}`, $`R > 0`,
a $`C^k` function whose derivatives of order $`j \le k` are $`O(\|x\|^{-t - j})` lies in
$`W^{k,p}_{\delta}` for every $`p \ne 0` and every $`\delta > -t`. This is the passage from the
decay of the coefficients of a metric in an asymptotically Euclidean chart to weighted Sobolev
membership at a weight $`-q` with $`q < t`. -/
theorem memWeightedSobolev_of_isBigO [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {v : E → F} {k : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) {t δ R : ℝ} (hR : 0 < R)
    (hδ : -t < δ) (hv : ContDiffOn ℝ k v (closedBall 0 R)ᶜ)
    (hO : ∀ j ≤ k, iteratedFDeriv ℝ j v =O[𝓟 (closedBall 0 R)ᶜ] fun x => ‖x‖ ^ (-t - j)) :
    MemWeightedSobolev v k p δ (closedBall 0 R)ᶜ μ := by
  have hU : IsOpen (closedBall (0 : E) R)ᶜ := isClosed_closedBall.isOpen_compl
  refine ⟨hv, fun j hj => ?_⟩
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ j v (closedBall 0 R)ᶜ) (closedBall 0 R)ᶜ :=
    hv.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn
  have hO' : iteratedFDerivWithin ℝ j v (closedBall 0 R)ᶜ =O[𝓟 (closedBall 0 R)ᶜ]
      fun x => ‖x‖ ^ (-(t + j)) := by
    refine ((hO j hj).congr' ?_ (Eventually.of_forall fun x => by ring_nf)).trans
      (isBigO_refl _ _)
    filter_upwards [mem_principal_self _] with x hx
    rw [iteratedFDerivWithin_of_isOpen j hU hx]
  exact memWeightedLp_of_isBigO hp0 hR (by linarith)
    (hcont.aestronglyMeasurable hU.measurableSet) hO'

end TauCeti

