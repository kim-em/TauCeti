/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^{\infty}` seminorm as the limit of the $`L^p` seminorms

The $`L^{\infty}` seminorm $`\operatorname{eLpNorm}(f, \infty, \mu)` is recovered from the
finite-exponent seminorms as $`p \to \infty`. When $`f` is almost everywhere strongly measurable,
$`\operatorname{eLpNorm}(f, \infty, \mu)` is the essential supremum of $`\|f\|_{e}`
({name}`MeasureTheory.eLpNorm_exponent_top`), so this is the classical limit
$`\|f\|_p \to \|f\|_{\infty}`:

* against an arbitrary measure, $`\operatorname{eLpNorm}(f, \infty, \mu)` is at most the $`\liminf`
  of $`\operatorname{eLpNorm}(f, p, \mu)`, by Chebyshev's inequality applied on a set of positive
  measure where $`\|f\|_{e}` is close to its essential supremum;
* against a finite measure, $`\operatorname{eLpNorm}(f, p, \mu)` converges to
  $`\operatorname{eLpNorm}(f, \infty, \mu)`, the missing half being the comparison
  $`\operatorname{eLpNorm}(f, p, \mu) \le \operatorname{eLpNorm}(f, \infty, \mu) \cdot \mu(\operatorname{univ})^{1 / p}`.

No measurability hypothesis is needed: if $`f` is not almost everywhere strongly measurable, then
$`\operatorname{eLpNorm}(f, p, \mu) = \infty` for every exponent $`p`, including $`\infty`, and both
statements are immediate. In that case $`\operatorname{eLpNorm}(f, \infty, \mu)` need not agree with
the essential supremum of $`\|f\|_{e}`.

The finite-measure hypothesis cannot be dropped from the convergence statement: for the constant
function $`1` on $`\mathbb{R}` with Lebesgue measure, every finite-exponent seminorm is $`\infty`
while the $`L^{\infty}` seminorm is $`1`.

The exponent runs over $`\mathbb{R}\ge0`, coerced to $`\mathbb{R}\ge0\infty`, so that
{name}`Filter.atTop` is the limit $`p \to \infty`; the endpoint $`\infty` itself is
{name}`MeasureTheory.eLpNorm_exponent_top`.

## Main statements

* {forward}`TauCeti.eLpNorm_exponent_top_le_liminf` — $`\operatorname{eLpNorm}(f, \infty, \mu)` is
  at most the $`\liminf` of the finite-exponent seminorms, for every measure;
* {forward}`TauCeti.eLpNorm_exponent_top_le_of_eventually_le` — an eventual bound
  $`\operatorname{eLpNorm}(f, p, \mu) \le M \cdot a^{1 / p}` as $`p \to \infty` with $`a \ne \infty`
  gives $`\operatorname{eLpNorm}(f, \infty, \mu) \le M`;
* {forward}`TauCeti.ae_enorm_le_of_tendsto_of_eLpNorm_le` — bounds
  $`\operatorname{eLpNorm}(f, p(i), \mu) \le a(i)` along exponents $`p i \to \infty` with
  $`a i \to L` give $`\|f\|_{e} \le L` almost everywhere;
* {forward}`TauCeti.tendsto_eLpNorm_atTop` — for a finite measure, the finite-exponent seminorms
  converge to $`\operatorname{eLpNorm}(f, \infty, \mu)`;
* {forward}`TauCeti.ae_norm_le_of_eventually_nnreal_eLpNorm_le` — an eventual bound
  $`\operatorname{eLpNorm}(f, q, \mu) \le \operatorname{ofReal}(M \cdot a^{1 / q})` as
  $`q \to \infty` with $`0 \le M` and $`0 \le a` gives $`\|f y\| \le M` almost everywhere.

## References

* G. B. Folland, _Real Analysis_, 2nd ed., Wiley 1999, Chapter 6, Exercise 7: the same limit
  $`\|f\|_q \to \|f\|_{\infty}`, stated there for $`f \in L^p \cap L^{\infty}` with $`p < \infty`
  rather than for a finite measure.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

section ENorm

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε]
  {μ : Measure α} {f : α → ε}

/-- *The $`L^{\infty}` seminorm is below the limit inferior of the $`L^p` seminorms.* For every
measure and every {lean}`f`, {lean}`eLpNorm f ∞ μ` is at most the {name}`liminf` of
$`\operatorname{eLpNorm}(f, p, \mu)` as $`p \to \infty`. No finiteness of the measure is needed. For
almost everywhere strongly measurable {lean}`f`, the left side is the essential supremum of
$`\|f\|_{e}`.
-/
theorem eLpNorm_exponent_top_le_liminf :
    eLpNorm f ∞ μ ≤ liminf (fun p : ℝ≥0 ↦ eLpNorm f p μ) atTop := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  -- `‖f‖ₑ` reaches `s` on a set of positive measure, otherwise `s` bounds the essential supremum.
  set c := μ {x | s ≤ ‖f x‖ₑ}
  have hc0 : c ≠ 0 := fun hc ↦ hs.not_ge <| by
    rw [eLpNorm_exponent_top hf]
    exact essSup_le_of_ae_le s <| (ae_iff.2 (by simpa only [not_lt] using hc)).mono
      fun _ ↦ le_of_lt
  -- Chebyshev gives `s * min c 1 ^ (1 / p) ≤ eLpNorm f p μ`, and the left side tends to `s`.
  set c' := min c 1
  have hlim := (ENNReal.tendsto_const_mul_rpow_one_div_atTop s (c := c') (by simp [c', hc0])
    (by simp [c'])).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hlim.eventually (lt_mem_nhds hrs), eventually_ne_atTop 0] with p hp hp0
  refine hp.le.trans ?_
  have hppos : 0 < (p : ℝ) := by positivity
  have hcheb := mul_meas_ge_le_pow_eLpNorm' μ (ENNReal.coe_ne_zero.2 hp0) ENNReal.coe_ne_top
    (f := f) s
  rw [ENNReal.coe_toReal] at hcheb
  rw [Function.comp_apply, id_eq, ← ENNReal.rpow_le_rpow_iff hppos,
    ENNReal.mul_rpow_of_nonneg _ _ hppos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hppos.ne',
    ENNReal.rpow_one]
  exact (mul_le_mul' le_rfl (min_le_left c 1)).trans hcheb

/-- *$`L^{\infty}` seminorm bound from eventual $`L^p` seminorm bounds.* If $`a \ne \infty` and
$`\operatorname{eLpNorm}(f, p, \mu) \le M \cdot a^{1 / p}` for all sufficiently large
$`p : \mathbb{R}\ge0`, then {lean}`eLpNorm f ∞ μ ≤ M`. -/
theorem eLpNorm_exponent_top_le_of_eventually_le {M a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ᶠ p : ℝ≥0 in atTop, eLpNorm f p μ ≤ M * a ^ (1 / (p : ℝ))) :
    eLpNorm f ∞ μ ≤ M := by
  set a' := max 1 a
  have hlim := (ENNReal.tendsto_const_mul_rpow_one_div_atTop M (c := a')
    (zero_lt_one.trans_le (le_max_left 1 a)).ne' (max_ne_top ENNReal.one_ne_top ha)).comp
    (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine eLpNorm_exponent_top_le_liminf.trans ((liminf_le_liminf ?_).trans_eq hlim.liminf_eq)
  exact h.mono fun p hp ↦ hp.trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_max_right 1 a) (by positivity)))

/-- *An $`L^{\infty}` bound from $`L^p` bounds along exponents tending to $`\infty`.* If
$`\operatorname{eLpNorm}(f, p(i), \mu) \le a(i)` eventually along a filter {lean}`l`, the exponents
$`p(i)` tend to $`\infty` and the bounds $`a(i)` tend to {lean}`L`, then $`\|f\|_{e} \le L` almost
everywhere. This is the passage to the limit in Moser's iteration. -/
theorem ae_enorm_le_of_tendsto_of_eLpNorm_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : ι → ℝ≥0} {a : ι → ℝ≥0∞} {L : ℝ≥0∞} (hp : Tendsto p l atTop) (ha : Tendsto a l (𝓝 L))
    (h : ∀ᶠ i in l, eLpNorm f (p i) μ ≤ a i) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ L := by
  have htop : eLpNorm f ∞ μ ≤ L :=
    eLpNorm_exponent_top_le_liminf.trans <| hp.liminf_le_liminf_comp.trans <|
      (liminf_le_liminf h).trans_eq ha.liminf_eq
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  exact hx.trans (eLpNormEssSup_le_eLpNorm_top.trans htop)

/-- *The $`L^p` seminorms converge to the $`L^{\infty}` seminorm.* Against a finite measure, for
every {lean}`f`, $`\operatorname{eLpNorm}(f, p, \mu)` tends to {lean}`eLpNorm f ∞ μ` as
$`p \to \infty`. For almost everywhere strongly measurable {lean}`f`, the limit is the essential
supremum of $`\|f\|_{e}`. -/
theorem tendsto_eLpNorm_atTop [IsFiniteMeasure μ] :
    Tendsto (fun p : ℝ≥0 ↦ eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ)) := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  refine tendsto_of_le_liminf_of_limsup_le eLpNorm_exponent_top_le_liminf ?_
  -- The comparison with the `L^∞` seminorm weighted by the root of the total mass.
  have hlim := (ENNReal.tendsto_const_mul_rpow_one_div_atTop (eLpNorm f ∞ μ) (c := μ Set.univ)
    (by simp [NeZero.ne μ]) (measure_ne_top μ _)).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine (limsup_le_limsup (.of_forall fun p ↦ ?_)).trans_eq hlim.limsup_eq
  simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_top : (p : ℝ≥0∞) ≤ ∞) hf

end ENorm

/-- *Pointwise $`L^{\infty}` bound from eventual $`L^q` seminorm bounds.* If $`0 \le M`, $`0 \le a`,
and $`\operatorname{eLpNorm}(f, q, \mu) \le \operatorname{ofReal}(M \cdot a^{1 / q})` for all
sufficiently large $`q : \mathbb{R}\ge0`, then $`\|f y\| \le M` for {lean}`μ`-almost every $`y`. -/
theorem ae_norm_le_of_eventually_nnreal_eLpNorm_le {α F : Type*} [MeasurableSpace α]
    [SeminormedAddGroup F] {μ : Measure α} {f : α → F} {M a : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    (h : ∀ᶠ q : ℝ≥0 in atTop, eLpNorm f q μ ≤ ENNReal.ofReal (M * a ^ (1 / (q : ℝ)))) :
    ∀ᵐ y ∂μ, ‖f y‖ ≤ M := by
  have htop : eLpNorm f ∞ μ ≤ ENNReal.ofReal M :=
    eLpNorm_exponent_top_le_of_eventually_le (a := ENNReal.ofReal a) ENNReal.ofReal_ne_top <|
      h.mono fun q hq ↦ hq.trans_eq <| by
        rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_rpow_of_nonneg ha (by positivity)]
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with y hy
  exact (ENNReal.ofReal_le_ofReal_iff hM).1
    (by simpa only [ofReal_norm] using hy.trans (eLpNormEssSup_le_eLpNorm_top.trans htop))

end TauCeti
