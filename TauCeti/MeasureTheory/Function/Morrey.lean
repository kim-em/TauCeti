/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.MeasureTheory.Integral.Dilation
import scripts.DocRoles

set_option doc.verso true

/-!
# Morrey spaces

Let $`\mu` be a measure on a metric space and $`\Omega` a set. For exponents $`p` and $`\lambda`,
the *Morrey norm* of $`f` on $`\Omega` is

$`\|f\|_{L^{p,\lambda}(\Omega)} = \left(\sup_{x \in \Omega, r > 0} r^{-\lambda} \int_{B(x, r) \cap \Omega} \|f\|^p\right)^{1/p}`,

and the Morrey space $`L^{p,\lambda}(\Omega)` consists of the functions for which it is finite. As
for the Campanato seminorm
{name (scope := "TauCeti.MeasureTheory.Function.Campanato")}`TauCeti.MeasureTheory.campanatoSeminormPow`,
and following Giaquinta–Martinazzi, the declaration {forward}`TauCeti.MeasureTheory.morreyNormPow`
is the $`p`-th power $`\|f\|_{L^{p,\lambda}(\Omega)}^p`, the supremum itself, without the $`p`-th
root.

For a Haar measure in dimension $`n`, the Morrey condition with $`\lambda = n` says that $`\|f\|^p`
has bounded averages on balls, so it is implied by $`f \in L^{\infty}`, and on a nonempty set the
condition with $`\lambda = 0` says that $`f \in L^p(\Omega)`. In between, the Morrey spaces measure
how fast the mass of $`\|f\|^p` on small balls decays. They serve as spaces of data and lower-order
coefficients for elliptic equations: Morrey's $`C^{1,\alpha}` estimates for divergence-form
equations admit zero-order coefficients and data in $`L^{1, n - 1 + \alpha}`, $`0 < \alpha < 1`, a
class that contains $`L^q` for $`q = n / (1 - \alpha)` by Hölder's inequality. This is the class of
zero-order coefficients in Rosales' divergence-form Hopf lemma, where the Morrey space
$`L^{1,\alpha}(U)` of the paper is $`L^{1, n - 1 + \alpha}(U)` here, with centres in the whole space
rather than in $`U`.

## Main declarations

All declarations are in the TauCeti.MeasureTheory namespace.

* {forward (full := TauCeti.MeasureTheory.morreyNormPow)}`morreyNormPow`: the $`p`-th power
  $`\|f\|_{L^{p,\lambda}(\Omega)}^p` of the Morrey norm on a set.
* {forward (full := TauCeti.MeasureTheory.morreyNormPow_le_iff)}`morreyNormPow_le_iff`,
  {forward (full := TauCeti.MeasureTheory.le_morreyNormPow)}`le_morreyNormPow`: the characterization
  of upper bounds.
* {forward (full := TauCeti.MeasureTheory.setLIntegral_closedBall_le_morreyNormPow)}`setLIntegral_closedBall_le_morreyNormPow`:
  the Morrey norm also controls the balls centred outside $`\Omega`, at the cost of a factor
  $`2^{\lambda}` for $`\lambda \ge 0`. So the Morrey norms defined with all centres in the ambient
  space, as in Rosales' paper, and with centres in $`\Omega` are equivalent.
* {forward (full := TauCeti.MeasureTheory.setLIntegral_closedBall_indicator_le)}`setLIntegral_closedBall_indicator_le`,
  {forward (full := TauCeti.MeasureTheory.morreyNormPow_univ_indicator_le)}`morreyNormPow_univ_indicator_le`:
  the extension by zero of a function in $`L^{p,\lambda}(\Omega)`, $`p > 0`, lies in the Morrey
  space of the whole space, with norm at most $`2^{\lambda}` times its norm on $`\Omega`.
* {forward (full := TauCeti.MeasureTheory.integrable_of_hasCompactSupport_of_morreyNormPow_ne_top)}`integrable_of_hasCompactSupport_of_morreyNormPow_ne_top`:
  a compactly supported function of finite Morrey norm $`\|f\|_{L^{1,\lambda}}` is integrable.
* {forward (full := TauCeti.MeasureTheory.morreyNormPow_mono_set)}`morreyNormPow_mono_set`,
  {forward (full := TauCeti.MeasureTheory.morreyNormPow_mono_ae)}`morreyNormPow_mono_ae`,
  {forward (full := TauCeti.MeasureTheory.morreyNormPow_smul)}`morreyNormPow_smul`,
  {forward (full := TauCeti.MeasureTheory.morreyNormPow_neg)}`morreyNormPow_neg`,
  {forward (full := TauCeti.MeasureTheory.morreyNormPow_add_rpow_le)}`morreyNormPow_add_rpow_le`:
  monotonicity in the set and in the pointwise norm, homogeneity, invariance under negation, and for
  $`p \ge 1` the triangle inequality for the Morrey norm itself.
  {forward (full := TauCeti.MeasureTheory.morreyNormPow_smul_le)}`morreyNormPow_smul_le` is
  homogeneity as a rescaled upper bound.
* {forward (full := TauCeti.MeasureTheory.morreyNormPow_le_ofReal_rpow_mul_of_le)}`morreyNormPow_le_ofReal_rpow_mul_of_le`:
  on a set of diameter at most $`d`, lowering the exponent from $`\lambda` to
  $`0 \le \lambda' \le \lambda` multiplies the $`p`-th power of the Morrey norm
  ({forward (full := TauCeti.MeasureTheory.morreyNormPow)}`morreyNormPow`) by at most
  $`d^{\lambda - \lambda'}`, so $`L^{p,\lambda} \subseteq L^{p,\lambda'}` on bounded sets.
* {forward (full := TauCeti.MeasureTheory.morreyNormPow_le_eLpNorm_rpow_mul)}`morreyNormPow_le_eLpNorm_rpow_mul`:
  *Hölder's inequality* $`L^q \subseteq L^{p, n (1 - p / q)}` for $`0 < p \le q < \infty` on a
  finite-dimensional space with a Haar measure, with an explicit constant. For $`p = 1` and $`q > n`
  this is $`L^q \subseteq L^{1, n - 1 + \alpha}` with $`\alpha = 1 - n / q`.
* {forward (full := TauCeti.MeasureTheory.morreyNormPow_comp_add_smul)}`morreyNormPow_comp_add_smul`:
  *scaling*. Under the affine change of variables $`y \mapsto x_0 + \varepsilon y`,
  $`\varepsilon > 0`, the $`p`-th power of the Morrey norm
  ({forward (full := TauCeti.MeasureTheory.morreyNormPow)}`morreyNormPow`) is multiplied by
  $`\varepsilon^{\lambda - n}`. This is how a coefficient in a Morrey space behaves under the
  blow-up of an equation at a boundary point.
* {forward (full := TauCeti.MeasureTheory.morreyNormPow_one_convolution_le)}`morreyNormPow_one_convolution_le`:
  convolution with an integrable kernel does not leave $`L^{1,\lambda}`: the Morrey norm of the
  convolution is at most $`2^{\lambda} \|v\|_{L^1}` times the Morrey norm of the function. This is
  the mollification step of the existence theory for equations with coefficients in Morrey spaces.

## References

* C. B. Morrey, _Multiple Integrals in the Calculus of Variations_, Springer, 1966, §3.5.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Definition 5.1.
* L. Rosales, _Generalizing Hopf's boundary point lemma_, Canad. Math. Bull. (2019),
  arXiv:1806.07003, Definition 2.1, Remark 2.2, Lemma 2.7 and estimate (4.4).
-/

public section

noncomputable section

open Metric Set MeasureTheory Module
open scoped ENNReal Convolution

namespace TauCeti

namespace MeasureTheory

section Basic

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {Ω Ω' : Set X} {p lam : ℝ} {f g : X → F} {x : X} {r : ℝ}

variable (μ Ω p lam f) in
/-- The {lean}`p`-th power $`\|f\|_{L^{p,\lambda}(\Omega)}^p` of the *Morrey norm* of {lean}`f` on
{lean}`Ω` with exponents {lean}`p` and $`\lambda`: the supremum, over the points $`x \in \Omega` and
the radii $`r > 0`, of

$`r^{-\lambda} \int_{B(x, r) \cap \Omega} \|f\|^p`,

where $`B(x, r)` is the closed ball and the integral is taken for {lean}`μ.restrict Ω`. Following
Giaquinta–Martinazzi, no {lean}`p`-th root is taken; the Morrey norm itself is its {lean}`p`-th
root. The *Morrey space* $`L^{p,\lambda}(\Omega)` consists of the functions for which it is finite.
-/
def morreyNormPow : ℝ≥0∞ :=
  ⨆ x ∈ Ω, ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-lam)) *
    ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω

/-- The defining formula of {name}`morreyNormPow`, the supremum of the rescaled {lean}`p`-th power
masses over the points of {lean}`Ω` and the positive radii. -/
theorem morreyNormPow_def :
    morreyNormPow μ Ω p lam f = ⨆ x ∈ Ω, ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-lam)) *
      ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω := by
  simp only [morreyNormPow]

/-- The Morrey norm is at most {lean}`C` exactly when each of the quantities of which it is the
supremum is. -/
theorem morreyNormPow_le_iff {C : ℝ≥0∞} :
    morreyNormPow μ Ω p lam f ≤ C ↔ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω ≤ C := by
  simp only [morreyNormPow, iSup_le_iff]

/-- The quantity attached to a point $`x \in \Omega` and a radius $`r > 0` is at most the Morrey
norm. -/
theorem le_morreyNormPow (hx : x ∈ Ω) (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω ≤
      morreyNormPow μ Ω p lam f :=
  morreyNormPow_le_iff.1 le_rfl x hx r hr

/-- The Morrey norm only depends on the almost-everywhere class of {lean}`f` on {lean}`Ω`. -/
theorem morreyNormPow_congr_ae (h : f =ᵐ[μ.restrict Ω] g) :
    morreyNormPow μ Ω p lam f = morreyNormPow μ Ω p lam g := by
  simp only [morreyNormPow]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with y hy
  rw [hy]

/-- *Monotonicity.* For $`p \ge 0`, the Morrey norm is monotone in the pointwise norm: if
$`\|f\| \le \|h\|` almost everywhere on {lean}`Ω`, then
$`\|f\|_{L^{p,\lambda}(\Omega)} \le \|h\|_{L^{p,\lambda}(\Omega)}`. The two functions may take
values in different normed groups. -/
theorem morreyNormPow_mono_ae {G : Type*} [NormedAddCommGroup G] {h : X → G} (hp : 0 ≤ p)
    (hfh : ∀ᵐ y ∂μ.restrict Ω, ‖f y‖ ≤ ‖h y‖) :
    morreyNormPow μ Ω p lam f ≤ morreyNormPow μ Ω p lam h := by
  refine morreyNormPow_le_iff.2 fun x hx r hr ↦ ?_
  refine le_trans ?_ (le_morreyNormPow hx hr)
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [ae_restrict_of_ae hfh] with y hy
  exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 hy) hp

/-- The Morrey norm on the empty set vanishes. -/
@[simp]
theorem morreyNormPow_empty : morreyNormPow μ ∅ p lam f = 0 := by
  simp [morreyNormPow]

/-- For $`p > 0`, the Morrey norm of the zero function vanishes. -/
@[simp]
theorem morreyNormPow_zero (hp : 0 < p) : morreyNormPow μ Ω p lam (0 : X → F) = 0 := by
  simp [morreyNormPow, ENNReal.zero_rpow_of_pos hp]

/-- *Mass on balls centred in {lean}`Ω`.* The {lean}`p`-th power mass of {lean}`f` on
$`B(x, r) \cap \Omega`, $`x \in \Omega`, is at most $`r^{\lambda}` times the Morrey norm. -/
theorem setLIntegral_closedBall_le_morreyNormPow_of_mem (hx : x ∈ Ω) (hr : 0 < r) :
    ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω ≤
      ENNReal.ofReal (r ^ lam) * morreyNormPow μ Ω p lam f := by
  have h1 : ENNReal.ofReal (r ^ lam) * ENNReal.ofReal (r ^ (-lam)) = 1 := by
    simp [← ENNReal.ofReal_rpow_add hr]
  calc _ = ENNReal.ofReal (r ^ lam) * (ENNReal.ofReal (r ^ (-lam)) *
        ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω) := by rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := by gcongr; exact le_morreyNormPow hx hr

/-- *Mass on arbitrary balls.* The {lean}`p`-th power mass of {lean}`f` on $`B(x, r) \cap \Omega` is
at most $`(2 r)^{\lambda}` times the Morrey norm, for every centre {lean}`x`, in {lean}`Ω` or not: a
ball $`B(x, r)` meeting {lean}`Ω` in positive measure lies in a ball $`B(y, 2 r)` centred at a point
$`y \in \Omega`. So the Morrey norm with centres in {lean}`Ω` is equivalent to the one with all
centres, up to the factor $`2^{\lambda}`. -/
theorem setLIntegral_closedBall_le_morreyNormPow [OpensMeasurableSpace X] (hr : 0 < r) :
    ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω ≤
      ENNReal.ofReal ((2 * r) ^ lam) * morreyNormPow μ Ω p lam f := by
  by_cases h0 : μ.restrict Ω (closedBall x r) = 0
  · rw [setLIntegral_measure_zero _ _ h0]
    exact zero_le
  rw [Measure.restrict_apply measurableSet_closedBall] at h0
  obtain ⟨y, hyx, hyΩ⟩ := nonempty_of_measure_ne_zero h0
  have hsub : closedBall x r ⊆ closedBall y (2 * r) := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall] at hyx
    rw [dist_comm]
    linarith
  calc _ ≤ ∫⁻ z in closedBall y (2 * r), ‖f z‖ₑ ^ p ∂μ.restrict Ω := lintegral_mono_set hsub
    _ ≤ _ := setLIntegral_closedBall_le_morreyNormPow_of_mem hyΩ (by positivity)

/-- The factor by which the mass bound on balls centred outside $`\Omega` exceeds $`r^{\lambda}`
times the Morrey norm: $`r^{-\lambda} (2 r)^{\lambda} = 2^{\lambda}`. -/
private theorem ofReal_rpow_neg_mul_ofReal_two_mul_rpow (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-lam)) * ENNReal.ofReal ((2 * r) ^ lam) = ENNReal.ofReal (2 ^ lam) := by
  rw [Real.mul_rpow zero_le_two hr.le, ENNReal.ofReal_mul (by positivity), mul_left_comm,
    ← ENNReal.ofReal_rpow_add hr]
  simp

/-- *Mass of the extension by zero.* For $`p > 0`, the {lean}`p`-th power mass of the extension of
{lean}`f` by zero off {lean}`Ω` on any closed ball $`B(x, r)`, for the full measure, is at most
$`(2 r)^{\lambda}` times the Morrey norm of {lean}`f` on {lean}`Ω`. -/
theorem setLIntegral_closedBall_indicator_le [OpensMeasurableSpace X] (hp : 0 < p) (hr : 0 < r) :
    ∫⁻ y in closedBall x r, ‖Ω.indicator f y‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal ((2 * r) ^ lam) * morreyNormPow μ Ω p lam f := by
  rw [funext (TauCeti.eNorm_indicator_rpow Ω f hp)]
  refine ((lintegral_indicator_le _ _).trans_eq ?_).trans
    (setLIntegral_closedBall_le_morreyNormPow (x := x) hr)
  rw [Measure.restrict_restrict' measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall, inter_comm]

/-- *Extension by zero.* For $`p > 0`, the Morrey norm on the whole space of the extension of
{lean}`f` by zero off {lean}`Ω` is at most $`2^{\lambda}` times the Morrey norm of {lean}`f` on
{lean}`Ω`. So the extension by zero maps $`L^{p,\lambda}(\Omega)` into the Morrey space
$`L^{p,\lambda}` of the whole space, the one in which data are given to the potential estimates. -/
theorem morreyNormPow_univ_indicator_le [OpensMeasurableSpace X] (hp : 0 < p) :
    morreyNormPow μ univ p lam (Ω.indicator f) ≤
      ENNReal.ofReal (2 ^ lam) * morreyNormPow μ Ω p lam f := by
  refine morreyNormPow_le_iff.2 fun x _ r hr ↦ ?_
  rw [Measure.restrict_univ]
  calc _ ≤ ENNReal.ofReal (r ^ (-lam)) *
        (ENNReal.ofReal ((2 * r) ^ lam) * morreyNormPow μ Ω p lam f) := by
        gcongr
        exact setLIntegral_closedBall_indicator_le hp hr
    _ = _ := by rw [← mul_assoc, ofReal_rpow_neg_mul_ofReal_two_mul_rpow hr]

/-- *Compactly supported Morrey functions are integrable.* An a.e.-strongly measurable, compactly
supported {lean}`f` whose Morrey norm $`\|f\|_{L^{1,\lambda}}` on the whole space is finite is
integrable: its support lies in a closed ball, whose mass the Morrey norm bounds. -/
theorem integrable_of_hasCompactSupport_of_morreyNormPow_ne_top (hf : AEStronglyMeasurable f μ)
    (hfc : HasCompactSupport f) (hM : morreyNormPow μ univ 1 lam f ≠ ∞) : Integrable f μ := by
  refine ⟨hf, ?_⟩
  have hsupp : Function.support (fun y => ‖f y‖ₑ) ⊆ tsupport f :=
    (Function.support_comp_subset eNorm_zero f).trans (subset_tsupport f)
  rcases (tsupport f).eq_empty_or_nonempty with h0 | ⟨x, -⟩
  · rw [HasFiniteIntegral, ← setLIntegral_eq_of_support_subset (hsupp.trans h0.subset)]
    simp
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall x
  rw [HasFiniteIntegral, ← setLIntegral_eq_of_support_subset
    (hsupp.trans (hR.trans (closedBall_subset_closedBall (le_max_left R 1))))]
  have h1 := setLIntegral_closedBall_le_morreyNormPow_of_mem (μ := μ) (p := 1) (f := f)
    (lam := lam) (mem_univ x) (r := max R 1) (by positivity)
  simp only [ENNReal.rpow_one, Measure.restrict_univ] at h1
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM.lt_top)

/-- The Morrey norm is monotone in the set: shrinking {lean}`Ω` removes centres and mass. -/
theorem morreyNormPow_mono_set (h : Ω' ⊆ Ω) :
    morreyNormPow μ Ω' p lam f ≤ morreyNormPow μ Ω p lam f := by
  refine morreyNormPow_le_iff.2 fun x hx r hr ↦ ?_
  calc _ ≤ ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ.restrict Ω := by
        gcongr
    _ ≤ _ := le_morreyNormPow (h hx) hr

/-- *Lowering the exponent on a bounded set.* On a set {lean}`Ω` of diameter at most $`d > 0`, the
{lean}`p`-th power of the Morrey norm ({name}`morreyNormPow`) with an exponent
$`0 \le \lambda' \le \lambda` is at most $`d^{\lambda - \lambda'}` times that with exponent
$`\lambda`. So on bounded sets $`L^{p,\lambda}(\Omega) \subseteq L^{p,\lambda'}(\Omega)`. -/
theorem morreyNormPow_le_ofReal_rpow_mul_of_le [OpensMeasurableSpace X] {lam' d : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hd : diam Ω ≤ d) (hd0 : 0 < d) (hlam' : 0 ≤ lam')
    (hle : lam' ≤ lam) :
    morreyNormPow μ Ω p lam' f ≤ ENNReal.ofReal (d ^ (lam - lam')) * morreyNormPow μ Ω p lam f := by
  refine morreyNormPow_le_iff.2 fun x hx r hr ↦ ?_
  set I : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ y in closedBall x s, ‖f y‖ₑ ^ p ∂μ.restrict Ω
  have hexp : ∀ s : ℝ, 0 < s → s ^ (-lam') = s ^ (lam - lam') * s ^ (-lam) := fun s hs ↦ by
    rw [← Real.rpow_add hs]
    ring_nf
  -- The bound `r^(-λ') ≤ d^(λ - λ') ρ^(-λ)` at a radius `ρ ∈ {r, d}` with the mass of radius `r`.
  suffices h : ∃ ρ > 0, r ^ (-lam') ≤ d ^ (lam - lam') * ρ ^ (-lam) ∧ I r ≤ I ρ by
    obtain ⟨ρ, hρ, h1, h2⟩ := h
    calc ENNReal.ofReal (r ^ (-lam')) * I r
        ≤ ENNReal.ofReal (d ^ (lam - lam') * ρ ^ (-lam)) * I ρ := by gcongr
      _ = ENNReal.ofReal (d ^ (lam - lam')) * (ENNReal.ofReal (ρ ^ (-lam)) * I ρ) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ _ := by gcongr; exact le_morreyNormPow hx hρ
  rcases le_or_gt r d with hrd | hdr
  · -- A small ball gains the factor `r^(λ - λ') ≤ d^(λ - λ')`.
    refine ⟨r, hr, ?_, le_rfl⟩
    rw [hexp r hr]
    gcongr
  · -- A ball of radius `r > d` centred in `Ω` contains `Ω`, as does the ball of radius `d`.
    refine ⟨d, hd0, ?_, le_of_eq ?_⟩
    · rw [← hexp d hd0]
      exact Real.rpow_le_rpow_of_nonpos hd0 hdr.le (neg_nonpos.2 hlam')
    · have hae : ∀ s, d ≤ s → ∀ᵐ y ∂μ.restrict Ω, y ∈ closedBall x s := fun s hs ↦ by
        refine measure_mono_null (t := (closedBall x s)ᶜ) (fun y hy ↦ hy) ?_
        rw [Measure.restrict_apply measurableSet_closedBall.compl]
        refine measure_mono_null (fun y hy ↦ hy.1 ?_) measure_empty
        exact (dist_le_diam_of_mem hΩ hy.2 hx).trans (hd.trans hs)
      simp only [I, Measure.restrict_eq_self_of_ae_mem (hae r hdr.le),
        Measure.restrict_eq_self_of_ae_mem (hae d le_rfl)]

/-- *Homogeneity.* For $`p \ge 0`, multiplying {lean}`f` by a scalar {lean}`c` multiplies the
{lean}`p`-th power of the Morrey norm by $`\|c\|^p`. -/
theorem morreyNormPow_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] (hp : 0 ≤ p) (c : 𝕜) :
    morreyNormPow μ Ω p lam (c • f) = ‖c‖ₑ ^ p * morreyNormPow μ Ω p lam f := by
  have hc : ‖c‖ₑ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top
  simp only [morreyNormPow, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

/-- A bound {lean}`K` on the {lean}`p`-th power of the Morrey norm of {lean}`f`, $`p \ge 0`, gives
the bound $`K \|c\|^p` for $`c \cdot f` ({name}`morreyNormPow_smul`). -/
theorem morreyNormPow_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] {K : ℝ≥0∞}
    (hp : 0 ≤ p) (c : 𝕜) (h : morreyNormPow μ Ω p lam f ≤ K) :
    morreyNormPow μ Ω p lam (c • f) ≤ K * ‖c‖ₑ ^ p := by
  rw [morreyNormPow_smul hp, mul_comm]
  gcongr

/-- The Morrey norm is invariant under negation. -/
@[simp]
theorem morreyNormPow_neg : morreyNormPow μ Ω p lam (-f) = morreyNormPow μ Ω p lam f := by
  simp only [morreyNormPow, Pi.neg_apply, eNorm_neg]

/-- *The triangle inequality* for the Morrey norm
$`\|f\|_{L^{p,\lambda}(\Omega)} = (\operatorname{morreyNormPow}(\mu, \Omega, p, \lambda, f))^{1/p}`
with $`p \ge 1`, from Minkowski's inequality on each ball. -/
theorem morreyNormPow_add_rpow_le (hp : 1 ≤ p) (hf : AEStronglyMeasurable f (μ.restrict Ω))
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    morreyNormPow μ Ω p lam (f + g) ^ (1 / p) ≤
      morreyNormPow μ Ω p lam f ^ (1 / p) + morreyNormPow μ Ω p lam g ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set M := morreyNormPow μ Ω p lam f ^ (1 / p) + morreyNormPow μ Ω p lam g ^ (1 / p)
  suffices h : morreyNormPow μ Ω p lam (f + g) ≤ M ^ p by
    calc _ ≤ (M ^ p) ^ (1 / p) := by gcongr
      _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine morreyNormPow_le_iff.2 fun x hx r hr ↦ ?_
  set c := ENNReal.ofReal (r ^ (-lam))
  set ν := (μ.restrict Ω).restrict (closedBall x r)
  -- Minkowski's inequality on the ball, then the bounds on each ball by the two Morrey norms.
  have hmink : (∫⁻ y, ‖(f + g) y‖ₑ ^ p ∂ν) ^ (1 / p) ≤
      (∫⁻ y, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) + (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) ^ (1 / p) := by
    simpa only [eLpNorm'_eq_lintegral_eNorm] using eLpNorm'_add_le hf.restrict hg.restrict hp
  have hterm : ∀ h : X → F, (c * ∫⁻ y, ‖h y‖ₑ ^ p ∂ν) ^ (1 / p) ≤
      morreyNormPow μ Ω p lam h ^ (1 / p) := fun h ↦ by
    gcongr
    exact le_morreyNormPow hx hr
  calc c * ∫⁻ y, ‖(f + g) y‖ₑ ^ p ∂ν = ((c * ∫⁻ y, ‖(f + g) y‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ M ^ p := by
        gcongr
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        calc c ^ (1 / p) * (∫⁻ y, ‖(f + g) y‖ₑ ^ p ∂ν) ^ (1 / p)
            ≤ c ^ (1 / p) * ((∫⁻ y, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) +
                (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) ^ (1 / p)) := by gcongr
          _ = (c * ∫⁻ y, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) + (c * ∫⁻ y, ‖g y‖ₑ ^ p ∂ν) ^ (1 / p) := by
            rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          _ ≤ M := add_le_add (hterm f) (hterm g)

end Basic

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] {Ω : Set E} {p q lam : ℝ} {f : E → F}

/-- *Hölder's inequality* $`L^q \subseteq L^{p, n (1 - p / q)}`. For $`0 < p \le q < \infty`, on a
finite-dimensional space of dimension $`n` with an additive Haar measure, the {lean}`p`-th power of
the Morrey norm with exponent $`\lambda = n (1 - p / q)` is at most
$`\|f\|_{L^q(\Omega)}^p \, \mu(B(0, 1))^{1 - p / q}`. For $`p = 1` and $`q > n` this is the
inclusion $`L^q \subseteq L^{1, n - 1 + \alpha}` with $`\alpha = 1 - n / q`. -/
theorem morreyNormPow_le_eLpNorm_rpow_mul (hp : 0 < p) (hpq : p ≤ q)
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    morreyNormPow μ Ω p (finrank ℝ E * (1 - p / q)) f ≤
      eLpNorm f (ENNReal.ofReal q) (μ.restrict Ω) ^ p * μ (closedBall 0 1) ^ (1 - p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hs : 0 ≤ 1 - p / q := sub_nonneg.2 ((div_le_one hq).2 hpq)
  refine morreyNormPow_le_iff.2 fun x _ r hr ↦ ?_
  set ν := (μ.restrict Ω).restrict (closedBall x r)
  -- Hölder's inequality on the ball, then the volume of the ball.
  have hν : ν univ ≤ ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) * μ (closedBall 0 1) := by
    rw [Measure.restrict_apply_univ, Real.rpow_natCast, ← Measure.addHaar_closedBall' μ x hr.le]
    exact Measure.restrict_apply_le _ _
  have hq' : eLpNorm' f q ν ≤ eLpNorm f (ENNReal.ofReal q) (μ.restrict Ω) := by
    rw [eLpNorm_eq_eLpNorm' (by simpa using hq) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hq.le]
    exact eLpNorm'_mono_measure _ Measure.restrict_le_self hq.le
  have hexp : (1 / p - 1 / q) * p = 1 - p / q := by field_simp
  have hone : ENNReal.ofReal (r ^ (-(finrank ℝ E * (1 - p / q)))) *
      ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) ^ (1 - p / q) = 1 := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, ← Real.rpow_mul hr.le,
      ← ENNReal.ofReal_rpow_add hr]
    simp
  calc ENNReal.ofReal (r ^ (-(finrank ℝ E * (1 - p / q)))) * ∫⁻ y, ‖f y‖ₑ ^ p ∂ν
      = ENNReal.ofReal (r ^ (-(finrank ℝ E * (1 - p / q)))) * eLpNorm' f p ν ^ p := by
        rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp]
    _ ≤ ENNReal.ofReal (r ^ (-(finrank ℝ E * (1 - p / q)))) *
        (eLpNorm f (ENNReal.ofReal q) (μ.restrict Ω) *
          (ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) * μ (closedBall 0 1)) ^ (1 / p - 1 / q)) ^ p := by
        gcongr
        calc eLpNorm' f p ν ≤ eLpNorm' f q ν * ν univ ^ (1 / p - 1 / q) :=
              eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ hp hpq hf.restrict
          _ ≤ _ := by
              gcongr
              · exact sub_nonneg.2 (one_div_le_one_div_of_le hp hpq)
    _ = eLpNorm f (ENNReal.ofReal q) (μ.restrict Ω) ^ p * μ (closedBall 0 1) ^ (1 - p / q) *
        (ENNReal.ofReal (r ^ (-(finrank ℝ E * (1 - p / q)))) *
          ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) ^ (1 - p / q)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, hexp,
          ENNReal.mul_rpow_of_nonneg _ _ hs]
        ring
    _ = _ := by rw [hone, mul_one]

/-- One direction of {forward}`morreyNormPow_comp_add_smul`. -/
private theorem morreyNormPow_comp_add_smul_le (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    morreyNormPow μ ((fun y ↦ x₀ + ε • y) ⁻¹' Ω) p lam (fun y ↦ f (x₀ + ε • y)) ≤
      ENNReal.ofReal (ε ^ (lam - finrank ℝ E)) * morreyNormPow μ Ω p lam f := by
  refine morreyNormPow_le_iff.2 fun x hx r hr ↦ ?_
  have hpre : closedBall x r ∩ (fun y ↦ x₀ + ε • y) ⁻¹' Ω =
      (fun y ↦ x₀ + ε • y) ⁻¹' (closedBall (x₀ + ε • x) (ε * r) ∩ Ω) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_closedBall, dist_add_left, dist_smul₀,
      Real.norm_eq_abs, abs_of_pos hε]
    rw [mul_le_mul_iff_of_pos_left hε]
  -- The change of variables `z = x₀ + ε y` maps `B(x, r)` onto `B(x₀ + ε x, ε r)`.
  rw [Measure.restrict_restrict measurableSet_closedBall, hpre,
    Measure.setLIntegral_comp_add_smul μ (fun z ↦ ‖f z‖ₑ ^ p) x₀ hε.ne',
    ← Measure.restrict_restrict measurableSet_closedBall]
  have hfac : ENNReal.ofReal (r ^ (-lam)) * ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| =
      ENNReal.ofReal (ε ^ (lam - finrank ℝ E)) * ENNReal.ofReal ((ε * r) ^ (-lam)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [abs_of_pos (by positivity), Real.rpow_sub hε, Real.rpow_natCast,
      Real.mul_rpow hε.le hr.le, Real.rpow_neg hε.le]
    field_simp
  rw [← mul_assoc, hfac, mul_assoc]
  gcongr
  exact le_morreyNormPow hx (mul_pos hε hr)

/-- *Scaling of the Morrey norm.* Under the affine change of variables
$`y \mapsto x_0 + \varepsilon y`, $`\varepsilon > 0`, of a finite-dimensional space of dimension
$`n` with an additive Haar measure, the {lean}`p`-th power of the Morrey norm with exponent
$`\lambda` is multiplied by $`\varepsilon^{\lambda - n}`. For instance a coefficient
$`d \in L^{1, n - 1 + \alpha}` becomes $`\varepsilon^2 d(x_0 + \varepsilon \cdot)`, of Morrey norm
$`\varepsilon^{1 + \alpha} \|d\|`, under the blow-up of a second-order equation at {lean}`x₀`. -/
theorem morreyNormPow_comp_add_smul (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    morreyNormPow μ ((fun y ↦ x₀ + ε • y) ⁻¹' Ω) p lam (fun y ↦ f (x₀ + ε • y)) =
      ENNReal.ofReal (ε ^ (lam - finrank ℝ E)) * morreyNormPow μ Ω p lam f := by
  refine le_antisymm (morreyNormPow_comp_add_smul_le x₀ hε) ?_
  -- The inverse change of variables is again affine, `z ↦ -ε⁻¹ x₀ + ε⁻¹ z`.
  have hinv : ∀ z : E, x₀ + ε • (-(ε⁻¹ • x₀) + ε⁻¹ • z) = z := fun z ↦ by
    simp [smul_smul, hε.ne']
  have h := morreyNormPow_comp_add_smul_le (μ := μ) (Ω := (fun y ↦ x₀ + ε • y) ⁻¹' Ω) (p := p)
    (lam := lam) (f := fun y ↦ f (x₀ + ε • y)) (-(ε⁻¹ • x₀)) (inv_pos.2 hε)
  simp only [hinv, preimage_preimage, preimage_id'] at h
  have hone : ENNReal.ofReal (ε ^ (lam - finrank ℝ E)) *
      ENNReal.ofReal (ε⁻¹ ^ (lam - finrank ℝ E)) = 1 := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← ENNReal.ofReal_rpow_add hε]
    simp
  calc _ ≤ ENNReal.ofReal (ε ^ (lam - finrank ℝ E)) * (ENNReal.ofReal (ε⁻¹ ^ (lam - finrank ℝ E)) *
        morreyNormPow μ ((fun y ↦ x₀ + ε • y) ⁻¹' Ω) p lam (fun y ↦ f (x₀ + ε • y))) := by gcongr
    _ = _ := by rw [← mul_assoc, hone, one_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The mass of a translate of {lean}`Ω.indicator f` on a ball, for the full measure, is controlled
by the Morrey norm of {lean}`f` on {lean}`Ω`, whatever the centre of the ball. -/
private theorem setLIntegral_closedBall_indicator_sub_le (x t : E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in closedBall x r, ‖Ω.indicator f (y - t)‖ₑ ∂μ ≤
      ENNReal.ofReal ((2 * r) ^ lam) * morreyNormPow μ Ω 1 lam f := by
  calc ∫⁻ y in closedBall x r, ‖Ω.indicator f (y - t)‖ₑ ∂μ
      = ∫⁻ z in closedBall (x - t) r, ‖Ω.indicator f z‖ₑ ∂μ := by
        have hpre : (· - t) ⁻¹' closedBall (x - t) r = closedBall x r := by
          ext y
          simp only [mem_preimage, mem_closedBall, dist_sub_right]
        rw [← hpre]
        exact (measurePreserving_sub_right μ t).setLIntegral_comp_preimage_emb
          (measurableEmbedding_subRight t) (fun z ↦ ‖Ω.indicator f z‖ₑ) _
    _ ≤ _ := by
        simpa only [ENNReal.rpow_one] using
          setLIntegral_closedBall_indicator_le (μ := μ) (Ω := Ω) (lam := lam) (f := f)
            (x := x - t) one_pos hr

/-- *Convolution stays in $`L^{1,\lambda}`.* For a kernel {lean}`v` and the extension
{lean}`Ω.indicator f` of {lean}`f` by zero, the Morrey norm of the convolution
{lean}`v ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Ω.indicator f` on any set {lean}`V` is at most
$`2^{\lambda} \|v\|_{L^1}` times the Morrey norm of {lean}`f` on {lean}`Ω`. With a mollifier of unit
mass this is the mollification of a coefficient in a Morrey space, at the cost of the factor
$`2^{\lambda}` that the centres in {lean}`V` rather than in {lean}`Ω` require. -/
theorem morreyNormPow_one_convolution_le [NormedSpace ℝ F] (V : Set E) {v : E → ℝ}
    (hv : AEStronglyMeasurable v μ) (hf : AEStronglyMeasurable (Ω.indicator f) μ) :
    morreyNormPow μ V 1 lam (v ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Ω.indicator f) ≤
      ENNReal.ofReal (2 ^ lam) * eLpNorm v 1 μ * morreyNormPow μ Ω 1 lam f := by
  refine morreyNormPow_le_iff.2 fun x _ r hr ↦ ?_
  set M := morreyNormPow μ Ω 1 lam f
  set B := closedBall x r
  have hmeas : AEMeasurable (Function.uncurry fun y t ↦ ‖v t‖ₑ * ‖Ω.indicator f (y - t)‖ₑ)
      ((μ.restrict B).prod μ) := by
    have h := (hv.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf).eNorm.restrict
      (s := B ×ˢ univ)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h
    simpa only [ContinuousLinearMap.lsmul_apply, eNorm_smul, Function.uncurry_def] using h
  -- Bound the convolution pointwise, swap the integrals and use the bound on translated balls.
  have hint : ∫⁻ y in B, ‖(v ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Ω.indicator f) y‖ₑ ^ (1 : ℝ)
      ∂μ.restrict V ≤ eLpNorm v 1 μ * (ENNReal.ofReal ((2 * r) ^ lam) * M) := by
    calc _ ≤ ∫⁻ y in B, ‖(v ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Ω.indicator f) y‖ₑ ∂μ := by
          simp only [ENNReal.rpow_one]
          exact lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
      _ ≤ ∫⁻ y in B, ∫⁻ t, ‖v t‖ₑ * ‖Ω.indicator f (y - t)‖ₑ ∂μ ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [convolution_def]
          refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
          simp only [ContinuousLinearMap.lsmul_apply, eNorm_smul]
      _ = ∫⁻ t, ‖v t‖ₑ * ∫⁻ y in B, ‖Ω.indicator f (y - t)‖ₑ ∂μ ∂μ := by
          rw [lintegral_lintegral_swap hmeas]
          exact lintegral_congr fun t ↦ lintegral_const_mul' _ _ eNorm_ne_top
      _ ≤ ∫⁻ t, ‖v t‖ₑ * (ENNReal.ofReal ((2 * r) ^ lam) * M) ∂μ :=
          lintegral_mono fun t ↦ by gcongr; exact setLIntegral_closedBall_indicator_sub_le x t hr
      _ = _ := by
          rw [lintegral_mul_const'' _ hv.eNorm, eLpNorm_one_eq_lintegral_eNorm hv]
  calc _ ≤ ENNReal.ofReal (r ^ (-lam)) *
        (eLpNorm v 1 μ * (ENNReal.ofReal ((2 * r) ^ lam) * M)) := by gcongr
    _ = eLpNorm v 1 μ * (ENNReal.ofReal (r ^ (-lam)) * ENNReal.ofReal ((2 * r) ^ lam)) * M := by
        ring
    _ = _ := by rw [ofReal_rpow_neg_mul_ofReal_two_mul_rpow hr]; ring

end Haar

end MeasureTheory

end TauCeti
