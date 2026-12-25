/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Operator.LocalBound
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Singular integral operators map bounded functions to functions of bounded mean oscillation

A Calderón–Zygmund operator is bounded on $`L^p` for $`1 < p < \infty` but not on $`L^{\infty}`. The
substitute at the endpoint $`p = \infty` is that it maps bounded functions to functions of *bounded
mean oscillation*: there is a constant $`C` with

$`⨍_Q \|T f - (T f)_Q\| \le C \|f\|_{\infty}`, where $`(T f)_Q = ⨍_Q T f`,

for every ball $`Q`. Such a function need not be bounded, but by the John–Nirenberg inequality
({name (scope := "TauCeti.MeasureTheory.Integral.JohnNirenberg")}`TauCeti.measure_lt_norm_sub_setAverage_closedBall_le`)
it is exponentially integrable on every cube of $`\mathbb{R}^n`.

Let $`T` be a bounded linear operator on $`L^2`, given away from the support of its argument by a
kernel $`K`: if $`b \in L^2` vanishes on a ball, then $`T b(x) = \int K(x, y)(b(y)) \, dy` for
almost every $`x` in that ball. Assume $`K` satisfies *Hörmander's condition in the first variable*,

$`\int_{\operatorname{dist} y x' > 2 \operatorname{dist} x x'} \|K x y - K x' y\| dy \le B` for all
$`x`, $`x'`,

which is the condition
{name (scope := "TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType")}`TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander`
imposes on the transposed kernel $`(x, y) \mapsto K y x`. Then for every $`f \in L^2` and every
closed ball $`Q = \operatorname{closedBall}(c, r)` with $`r > 0` and
$`\mu(\operatorname{closedBall}(c, 5 r)) \le D(\mu, Q)`,

$`⨍_Q \|T f - (T f)_Q\| \le 2 (\sqrt{D} \|T\| + B) \|f\|_{\infty}`

({forward}`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_hormander_of_measure_closedBall_le`).
In a finite-dimensional normed space with an additive Haar measure, $`D = 5^n` works for every ball,
so the same estimate holds on every ball with constant $`2 (5^{n/2} \|T\| + B) \|f\|_{\infty}`
({forward}`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_hormander`). Both estimates
are inequalities in $`\mathbb{R}\ge0\infty`, stated for $`f \in L^2`, where $`T f` is defined. When
$`B < \infty` and $`\|f\|_{\infty} < \infty` the constant is finite, and then $`T f` has bounded
mean oscillation.

## The proof

Split $`f = f_1 + f_2`, where $`f_1` is $`f` on the enlarged ball
$`5Q = \operatorname{closedBall}(c, 5 r)` and zero off it. The local part is controlled by the
$`L^2` bound: by the Cauchy–Schwarz inequality,
$`⨍_Q \|T f_1\| \le \mu(Q)^{-1/2} \|T\| \|f_1\|_2 \le \sqrt{D} \|T\| \|f\|_{\infty}`. The far part
$`f_2` vanishes on $`5Q`, so on $`Q` it is given by the kernel, and for $`x, x' \in Q` every point
$`y` with $`f_2 y \ne 0` satisfies $`\operatorname{dist} y x' > 4 r \ge 2 \operatorname{dist} x x'`.
Hörmander's condition therefore gives $`\|T f_2 x - T f_2 x'\| \le B \|f\|_{\infty}`
({forward}`TauCeti.enorm_integral_sub_integral_le_of_hormander`): $`T f_2` is nearly constant on
$`Q`. Comparing $`T f` with the constant $`T f_2 x'` bounds its mean oscillation, and replacing the
constant by the average costs a factor $`2` ({name}`TauCeti.setLAverage_enorm_sub_setAverage_le`).
These last two steps only use that $`T f` stays within $`B \|f\|_{\infty}` of $`T f_1` plus a
constant on $`Q`
({forward}`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_enorm_sub_apply_sub_le`).

## Main declarations

* {forward}`TauCeti.enorm_integral_sub_integral_le_of_hormander`: a bounded function vanishing near
  $`x'` has kernel integrals at $`x` and $`x'` that differ by at most $`B \|b\|_{\infty}`.
* {forward}`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_enorm_sub_apply_sub_le`: the
  comparison step, for any function within $`B \|f\|_{\infty}` of $`T f_1` plus a constant on a set,
  where $`f_1` is $`f` cut off to a set of comparable measure.
* {forward}`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_hormander_of_measure_closedBall_le`:
  the mean oscillation of $`T f` on a ball, in a metric measure space with a doubling bound for that
  ball.
* {forward}`ContinuousLinearMap.setLAverage_enorm_sub_setAverage_le_of_hormander`:
  the mean oscillation of $`T f` on every ball of a finite-dimensional normed space with Haar
  measure; when $`B < \infty` and $`\|f\|_{\infty} < \infty`, $`T f` has bounded mean oscillation.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Chapter IV.
* L. Grafakos, _Modern Fourier Analysis_, Chapter 3.
* J. Duoandikoetxea, _Fourier Analysis_, Chapter 6.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Set
open scoped ENNReal

section Kernel

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *Hörmander's condition in the first variable.* Let {lean}`K` be a kernel whose difference at the
points {lean}`x`, {lean}`x'` satisfies
$`\int_{\operatorname{dist} y x' > 2 \operatorname{dist} x x'} \|K x y - K x' y\| dy \le B`. If
$`\|b\| \le M` almost everywhere and {lean}`b` vanishes almost everywhere on
{lean}`closedBall x' (2 * dist x x')`, then the kernel integrals of {lean}`b` at {lean}`x` and at
{lean}`x'` differ by at most {lean}`B * M`. No integrability of {lean}`fun y => K x y (b y)` is
assumed. -/
theorem enorm_integral_sub_integral_le_of_hormander {K : X → X → E →L[ℝ] F} {x x' : X}
    (hKx : AEStronglyMeasurable (K x) μ) (hKx' : AEStronglyMeasurable (K x') μ) {B : ℝ≥0∞}
    (hB : ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ∂μ ≤ B)
    {b : X → E} (hb : AEStronglyMeasurable b μ) {M : ℝ≥0∞} (hM : ∀ᵐ y ∂μ, ‖b y‖ₑ ≤ M)
    (hsupp : ∀ᵐ y ∂μ, y ∈ closedBall x' (2 * dist x x') → b y = 0) :
    ‖∫ y, K x y (b y) ∂μ - ∫ y, K x' y (b y) ∂μ‖ₑ ≤ B * M := by
  have hKd : AEStronglyMeasurable (fun y => K x y - K x' y) μ := hKx.sub hKx'
  have hS : MeasurableSet {y | 2 * dist x x' < dist y x'} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  -- Since `b` vanishes off the region of Hörmander's condition, the difference of the integrands
  -- has integral at most `B M`.
  have hlint : ∫⁻ y, ‖(K x y - K x' y) (b y)‖ₑ ∂μ ≤ B * M := by
    calc ∫⁻ y, ‖(K x y - K x' y) (b y)‖ₑ ∂μ
        ≤ ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ * M ∂μ := by
          rw [← lintegral_indicator hS]
          refine lintegral_mono_ae ?_
          filter_upwards [hM, hsupp] with y hy hy'
          by_cases h : 2 * dist x x' < dist y x'
          · rw [indicator_of_mem (show y ∈ {y | 2 * dist x x' < dist y x'} from h)]
            exact (ContinuousLinearMap.le_opENorm _ _).trans (by gcongr)
          · rw [hy' (mem_closedBall.2 (not_lt.1 h))]
            simp
      _ = (∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ∂μ) * M :=
          lintegral_mul_const'' _ hKd.eNorm.restrict
      _ ≤ B * M := by gcongr
  have hmeas (z : X) (hKz : AEStronglyMeasurable (K z) μ) :
      AEStronglyMeasurable (fun y => K z y (b y)) μ := by
    simpa using (ContinuousLinearMap.apply ℝ F).aestronglyMeasurable_comp₂ hb hKz
  refine (MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub (hmeas x hKx)
    (hmeas x' hKx')).trans (le_of_eq_of_le ?_ hlint)
  simp

end Kernel

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory Metric Set TauCeti
open scoped ENNReal

section LocalPart

variable {X 𝕜 𝕜' E F : Type*} [MeasurableSpace X] {μ : Measure X} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace ℝ F] [CompleteSpace F]

/-- *Mean oscillation from a local part and a nearly constant far part.* Let {lean}`T` be a bounded
(semi)linear operator on $`L^2(\mu)`, let $`\mu t \le D \mu s`, and let $`f' \in L^2` agree almost
everywhere with {lean}`f` cut off to {lean}`t`. If {lean}`g` is integrable on {lean}`s` and, almost
everywhere on {lean}`s`, stays within $`B \|f\|_{\infty}` of {lean}`fun x => T f' x + a` for a
constant {lean}`a`, then the mean oscillation of {lean}`g` on {lean}`s` is at most
$`2 (\sqrt{D} \|T\| + B) \|f\|_{\infty}`: the local part {lean}`T f'` contributes
$`\sqrt{D} \|T\| \|f\|_{\infty}` on average by the $`L^2` bound, and replacing {lean}`a` by the
average of {lean}`g` costs a factor $`2`. -/
theorem setLAverage_enorm_sub_setAverage_le_of_enorm_sub_apply_sub_le
    (T : Lp E 2 μ →SL[σ] Lp F 2 μ) {f : X → E} {f' : Lp E 2 μ} {s t : Set X} {D : ℝ≥0∞}
    (hf' : f' =ᵐ[μ] t.indicator f) (hD : μ t ≤ D * μ s) {g : X → F} (hg : IntegrableOn g s μ)
    {a : F} {B : ℝ≥0∞} (ha : ∀ᵐ x ∂μ.restrict s, ‖g x - T f' x - a‖ₑ ≤ B * eLpNorm f ∞ μ) :
    ⨍⁻ x in s, ‖g x - ⨍ z in s, g z ∂μ‖ₑ ∂μ ≤
      2 * (D ^ (2⁻¹ : ℝ) * ‖T‖ₑ + B) * eLpNorm f ∞ μ := by
  set M := eLpNorm f ∞ μ
  -- A set of measure `0` or `∞` has mean oscillation `0`.
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  -- The local part is controlled by the `L²` bound.
  have hloc : ∫⁻ x in s, ‖T f' x‖ₑ ∂μ ≤ D ^ (2⁻¹ : ℝ) * ‖T‖ₑ * M * μ s := by
    refine (T.setLIntegral_enorm_apply_le_of_ae_eq_indicator_of_measure_le hf' hD).trans ?_
    rw [ENNReal.toReal_ofNat]
    gcongr
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hconst : ⨍⁻ x in s, ‖g x - a‖ₑ ∂μ ≤ (D ^ (2⁻¹ : ℝ) * ‖T‖ₑ + B) * M := by
    rw [setLAverage_eq, ENNReal.div_le_iff h0 htop]
    calc ∫⁻ x in s, ‖g x - a‖ₑ ∂μ
        ≤ ∫⁻ x in s, (‖T f' x‖ₑ + B * M) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ha] with x hx
          rw [show g x - a = T f' x + (g x - T f' x - a) by abel]
          exact (eNorm_add_le _ _).trans (by gcongr)
      _ = ∫⁻ x in s, ‖T f' x‖ₑ ∂μ + B * M * μ s := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ D ^ (2⁻¹ : ℝ) * ‖T‖ₑ * M * μ s + B * M * μ s := by gcongr
      _ = (D ^ (2⁻¹ : ℝ) * ‖T‖ₑ + B) * M * μ s := by ring
  calc ⨍⁻ x in s, ‖g x - ⨍ z in s, g z ∂μ‖ₑ ∂μ
      ≤ 2 * ⨍⁻ x in s, ‖g x - a‖ₑ ∂μ := setLAverage_enorm_sub_setAverage_le hg a
    _ ≤ _ := by rw [mul_assoc]; gcongr

end LocalPart

section Doubling

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The far part: if $`b \in L^2` is bounded by {lean}`M` and vanishes on
{lean}`closedBall c (5 * r)`, then on {lean}`closedBall c r` the function {lean}`T b` stays within
{lean}`B * M` of a constant, by Hörmander's condition. -/
private theorem exists_ae_enorm_apply_sub_le_of_hormander (T : Lp E 2 μ →L[ℝ] Lp F 2 μ)
    {K : X → X → E →L[ℝ] F} (hK : ∀ x, AEStronglyMeasurable (K x) μ) {B : ℝ≥0∞}
    (hB : ∀ x x', ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp E 2 μ) (y : X) (ρ : ℝ), (∀ᵐ z ∂μ, z ∈ ball y ρ → b z = 0) →
      ∀ᵐ x ∂μ, x ∈ ball y ρ → T b x = ∫ z, K x z (b z) ∂μ)
    {b : Lp E 2 μ} {M : ℝ≥0∞} (hM : ∀ᵐ y ∂μ, ‖b y‖ₑ ≤ M) {c : X} {r : ℝ} (hr : 0 < r)
    (hvan : ∀ᵐ y ∂μ, y ∈ closedBall c (5 * r) → b y = 0) (h0 : μ (closedBall c r) ≠ 0) :
    ∃ a : F, ∀ᵐ x ∂μ.restrict (closedBall c r), ‖T b x - a‖ₑ ≤ B * M := by
  have hQ : MeasurableSet (closedBall c r) := measurableSet_closedBall
  -- On the ball, `T b` is given by the kernel.
  have hQrep : ∀ᵐ x ∂μ.restrict (closedBall c r), T b x = ∫ z, K x z (b z) ∂μ := by
    rw [ae_restrict_iff' hQ]
    filter_upwards [hrep b c (5 * r) (by
      filter_upwards [hvan] with y h hy using h (ball_subset_closedBall hy))] with x hx hxQ
    exact hx (closedBall_subset_ball (by linarith) hxQ)
  obtain ⟨x', hx'Q, hx'⟩ : ∃ x' ∈ closedBall c r, T b x' = ∫ z, K x' z (b z) ∂μ := by
    have : (ae (μ.restrict (closedBall c r))).NeBot := ae_restrict_neBot.2 h0
    exact ((ae_restrict_mem hQ).and hQrep).exists
  refine ⟨T b x', ?_⟩
  filter_upwards [hQrep, ae_restrict_mem hQ] with x hx hxQ
  rw [hx, hx']
  refine enorm_integral_sub_integral_le_of_hormander (hK x) (hK x') (hB x x')
    (Lp.aestronglyMeasurable b) hM ?_
  -- Every `y` with `dist y x' ≤ 2 dist x x'` lies in `closedBall c (5 r)`, where `b` vanishes.
  filter_upwards [hvan] with y hy hyb
  refine hy ?_
  rw [mem_closedBall] at hyb hxQ hx'Q ⊢
  linarith [dist_triangle y x' c, dist_triangle_right x x' c]

/-- *Singular integral operators map $`L^{\infty}` to BMO*, on one ball. Let {lean}`T` be a bounded
linear operator on $`L^2(\mu)` such that $`T b(x) = \int K(x, y)(b(y)) \, dy` for almost every $`x`
in any ball on which $`b` vanishes, where the kernel {lean}`K` satisfies Hörmander's condition in
the first variable,
$`\int_{\operatorname{dist} y x' > 2 \operatorname{dist} x x'} \|K x y - K x' y\| dy \le B` for all
$`x`, $`x'`. If
$`\mu(\operatorname{closedBall}(c, 5 r)) \le D(\mu, \operatorname{closedBall}(c, r))` with $`r > 0`,
then for every $`f \in L^2` the mean oscillation of {lean}`T f` on {lean}`closedBall c r` is at most
$`2 (\sqrt{D} \|T\| + B) \|f\|_{\infty}`. -/
theorem setLAverage_enorm_sub_setAverage_le_of_hormander_of_measure_closedBall_le
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {K : X → X → E →L[ℝ] F}
    (hK : ∀ x, AEStronglyMeasurable (K x) μ) {B : ℝ≥0∞}
    (hB : ∀ x x', ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp E 2 μ) (y : X) (ρ : ℝ), (∀ᵐ z ∂μ, z ∈ ball y ρ → b z = 0) →
      ∀ᵐ x ∂μ, x ∈ ball y ρ → T b x = ∫ z, K x z (b z) ∂μ)
    (f : Lp E 2 μ) {c : X} {r : ℝ} (hr : 0 < r) {D : ℝ≥0∞}
    (hD : μ (closedBall c (5 * r)) ≤ D * μ (closedBall c r)) :
    ⨍⁻ x in closedBall c r, ‖T f x - ⨍ z in closedBall c r, T f z ∂μ‖ₑ ∂μ ≤
      2 * (D ^ (2⁻¹ : ℝ) * ‖T‖ₑ + B) * eLpNorm f ∞ μ := by
  set M := eLpNorm (f : X → E) ∞ μ
  -- A ball of measure `0` or `∞` has mean oscillation `0`.
  rcases eq_or_ne (μ (closedBall c r)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ (closedBall c r)) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  -- Split `f = f₁ + f₂`, with `f₁ = f - f₂` supported on the enlarged ball and `f₂` vanishing
  -- there.
  obtain ⟨f₂, hf₂⟩ : ∃ f₂ : Lp E 2 μ, f₂ =ᵐ[μ] (closedBall c (5 * r))ᶜ.indicator f :=
    ⟨_, ((Lp.memLp f).indicator measurableSet_closedBall.compl.nullMeasurableSet).coeFn_toLp⟩
  have hf₁ : ⇑(f - f₂) =ᵐ[μ] (closedBall c (5 * r)).indicator f := by
    filter_upwards [Lp.coeFn_sub f f₂, hf₂] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
    by_cases hx : x ∈ closedBall c (5 * r) <;> simp [hx]
  have hTf : ⇑(T f) =ᵐ[μ] ⇑(T (f - f₂)) + ⇑(T f₂) := by
    have h := Lp.coeFn_add (T (f - f₂)) (T f₂)
    rwa [← map_add, sub_add_cancel] at h
  have hM₂ : ∀ᵐ y ∂μ, ‖f₂ y‖ₑ ≤ M := by
    filter_upwards [hf₂, ae_le_eLpNormEssSup (f := f) (μ := μ)] with y h1 h2
    rw [h1]
    exact (eNorm_indicator_le_eNorm_self _ _).trans (h2.trans eLpNormEssSup_le_eLpNorm_top)
  have hvan : ∀ᵐ y ∂μ, y ∈ closedBall c (5 * r) → f₂ y = 0 := by
    filter_upwards [hf₂] with y h hy using by rw [h, indicator_of_notMem (notMem_compl_iff.2 hy)]
  obtain ⟨a, ha⟩ := exists_ae_enorm_apply_sub_le_of_hormander T hK hB hrep hM₂ hr hvan h0
  have hint : IntegrableOn (T f) (closedBall c r) μ :=
    have := isFiniteMeasure_restrict.2 htop; ((Lp.memLp (T f)).restrict _).integrable one_le_two
  -- `T f = T f₁ + T f₂` stays within `B M` of `T f₁ + a`.
  refine T.setLAverage_enorm_sub_setAverage_le_of_enorm_sub_apply_sub_le (a := a) hf₁ hD hint ?_
  filter_upwards [ae_restrict_of_ae hTf, ha] with x h1 h2
  rwa [h1, Pi.add_apply, add_sub_cancel_left]

end Doubling

section AddHaar

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- *Singular integral operators map $`L^{\infty}` to BMO.* Let {lean}`T` be a bounded linear
operator on $`L^2(\mu)`, for an additive Haar measure {lean}`μ` on a finite-dimensional real normed
space {lean}`V` of dimension $`n`, such that $`T b(x) = \int K(x, y)(b(y)) \, dy` for almost every
$`x` in any ball on which $`b` vanishes, where the kernel {lean}`K` satisfies Hörmander's condition
in the first variable,
$`\int_{\operatorname{dist} y x' > 2 \operatorname{dist} x x'} \|K x y - K x' y\| dy \le B` for all
$`x`, $`x'`. Then for every $`f \in L^2` and every closed ball $`Q`,

$`⨍_Q \|T f - (T f)_Q\| \le 2 (5^{n/2} \|T\| + B) \|f\|_{\infty}`

as an inequality in $`\mathbb{R}\ge0\infty`. In particular, if $`B < \infty` and
$`\|f\|_{\infty} < \infty`, then {lean}`T f` has bounded mean oscillation. -/
theorem setLAverage_enorm_sub_setAverage_le_of_hormander
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {K : V → V → E →L[ℝ] F}
    (hK : ∀ x, AEStronglyMeasurable (K x) μ) {B : ℝ≥0∞}
    (hB : ∀ x x', ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp E 2 μ) (y : V) (ρ : ℝ), (∀ᵐ z ∂μ, z ∈ ball y ρ → b z = 0) →
      ∀ᵐ x ∂μ, x ∈ ball y ρ → T b x = ∫ z, K x z (b z) ∂μ)
    (f : Lp E 2 μ) (c : V) (r : ℝ) :
    ⨍⁻ x in closedBall c r, ‖T f x - ⨍ z in closedBall c r, T f z ∂μ‖ₑ ∂μ ≤
      2 * ((5 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + B) * eLpNorm f ∞ μ := by
  have key : ∀ ρ : ℝ, 0 < ρ →
      ⨍⁻ x in closedBall c ρ, ‖T f x - ⨍ z in closedBall c ρ, T f z ∂μ‖ₑ ∂μ ≤
        2 * ((5 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + B) * eLpNorm f ∞ μ := by
    refine fun ρ hρ =>
      setLAverage_enorm_sub_setAverage_le_of_hormander_of_measure_closedBall_le T hK hB hrep f hρ
        (le_of_eq ?_)
    rw [Measure.addHaar_closedBall_mul μ c (by norm_num : (0 : ℝ) ≤ 5) hρ.le,
      Measure.addHaar_closedBall_center μ c, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rcases lt_or_ge 0 r with hr | hr
  · exact key r hr
  rcases eq_or_ne (μ (closedBall c r)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  -- A closed ball of nonpositive radius and positive measure is a point carrying an atom, so the
  -- space is trivial and the ball is also the closed ball of radius `1`.
  have hr0 : r = 0 := by
    refine le_antisymm hr (not_lt.1 fun hr' => h0 ?_)
    rw [closedBall_eq_empty.2 hr', measure_empty]
  subst hr0
  have : Subsingleton V := by
    by_contra hV
    rw [not_subsingleton_iff_nontrivial] at hV
    exact h0 (by rw [closedBall_zero, measure_singleton])
  have hball : closedBall c 0 = closedBall c 1 := by
    ext x
    simp [Subsingleton.elim x c]
  rw [hball]
  exact key 1 one_pos

end AddHaar

end ContinuousLinearMap
