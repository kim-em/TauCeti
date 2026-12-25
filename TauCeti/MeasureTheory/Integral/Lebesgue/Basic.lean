/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import scripts.DocRoles

set_option doc.verso true

/-!
# Additional lemmas for the lower Lebesgue integral

This file records null-measurable monotonicity and constant lower bounds for set Lebesgue integrals,
extending Mathlib's {name}`MeasureTheory.setLIntegral_mono_ae'` and
{name}`MeasureTheory.setLIntegral_mono'` from {name}`MeasurableSet` to
{name}`MeasureTheory.NullMeasurableSet` (parallel to
{name}`MeasureTheory.setLIntegral_congr_fun_ae₀` and {name}`MeasureTheory.setLIntegral_congr_fun₀`).
It also records the matching upper bound: if $`\mu t \le m` and $`f x \cdot m \le w` on $`t`, then
$`\int_t f \, d\mu \le w`, with no measurability assumptions.

## Main statements

* {forward}`TauCeti.setLIntegral_mono_ae'₀`: monotonicity of the set Lebesgue integral over a
  null-measurable set from an almost-everywhere bound on the set.
* {forward}`TauCeti.setLIntegral_mono'₀`: monotonicity of the set Lebesgue integral over a
  null-measurable set from a pointwise bound on the set.
* {forward}`TauCeti.mul_measure_le_setLIntegral_ae₀`: if $`c \le f x` for $`\mu`-almost every
  $`x \in s` and $`s` is null-measurable, then $`c \cdot \mu(s) \le \int^-_{s} f(x) \, d\mu`.
* {forward}`TauCeti.mul_measure_le_setLIntegral₀`: pointwise form of
  {forward}`TauCeti.mul_measure_le_setLIntegral_ae₀`.
* {forward}`TauCeti.setLIntegral_le_of_measure_le_of_forall_mul_le`: if $`\mu t \le m` and
  $`f(x) \cdot m \le w` for every $`x \in t`, then $`\int^-_{t} f(x) \, d\mu \le w`.
* {forward}`TauCeti.eq_of_forall_mul_eq_mul_of_lintegral_eq`: two proportional
  $`\mathbb{R}\ge0`-valued functions with the same nonzero finite Lebesgue integral are equal.
* {forward}`MeasureTheory.exists_measurable_le_lintegral_rpow_eq`: every
  $`f : \alpha \to \mathbb{R}\ge0\infty` has a measurable minorant $`g \le f` with
  $`\int^- g^p = \int^- f^p`, for $`p \ge 0`.
* {forward}`TauCeti.lintegral_div_const_rpow`: dividing by a constant $`t \ne 0` scales the integral
  of a $`p`-th power, $`p \ge 0`, by $`t^{-p}`:
  $`\int^- (h / t)^p \, d\mu = (t^p)^{-1} \int^- h^p \, d\mu`.
* {forward}`TauCeti.measure_ne_top_of_setLIntegral_ne_top`: if $`f` is bounded below by a nonzero
  constant outside a set of finite measure, then finite lower integral on $`s` forces
  $`\mu s \ne \infty`.
* {forward}`TauCeti.setLIntegral_le_add_mul_measure_sdiff`: if $`f \le c` almost everywhere on
  $`s \setminus t`, then
  $`\int^-_{s} f(x) \, d\mu \le \left(\int^-_{t} f(x) \, d\mu\right) + c \cdot \mu(s \setminus t)`.
* {forward}`TauCeti.setLIntegral_le_of_measure_le` and
  {forward}`TauCeti.setLIntegral_eq_iff_of_measure_eq`: the bathtub inequality and its equality
  characterization for lower Lebesgue integrals.

## References

* E. H. Lieb and M. Loss, _Analysis_, 2nd ed., AMS, 2001, Theorem 1.14 (bathtub principle).
  See also the [errata for p. 28](https://loss.math.gatech.edu/other/2ndedition/errata161118.pdf)
  on finiteness of the minimum in the uniqueness statement.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Monotonicity of the set Lebesgue integral over a null-measurable set, under an almost-everywhere
bound on the set. This extends Mathlib's {name}`MeasureTheory.setLIntegral_mono_ae'` from
{name}`MeasurableSet` to {name}`NullMeasurableSet`. -/
theorem setLIntegral_mono_ae'₀ {s : Set α} {f g : α → ℝ≥0∞} (hs : NullMeasurableSet s μ)
    (hfg : ∀ᵐ x ∂μ, x ∈ s → f x ≤ g x) : ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ :=
  lintegral_mono_ae <| (ae_restrict_iff'₀ hs).2 hfg

/-- Monotonicity of the set Lebesgue integral over a null-measurable set, under a pointwise bound on
the set. This extends Mathlib's {name}`MeasureTheory.setLIntegral_mono'` from {name}`MeasurableSet`
to {name}`NullMeasurableSet`. -/
theorem setLIntegral_mono'₀ {s : Set α} {f g : α → ℝ≥0∞} (hs : NullMeasurableSet s μ)
    (hfg : ∀ x ∈ s, f x ≤ g x) : ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ :=
  setLIntegral_mono_ae'₀ hs (ae_of_all _ hfg)

/-- If $`c \le f x` for {lean}`μ`-almost every $`x \in s` and {lean}`s` is null-measurable, then
{lean}`c * μ s ≤ ∫⁻ x in s, f x ∂μ`. -/
theorem mul_measure_le_setLIntegral_ae₀ {s : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : NullMeasurableSet s μ) (hcf : ∀ᵐ x ∂μ, x ∈ s → c ≤ f x) :
    c * μ s ≤ ∫⁻ x in s, f x ∂μ := by
  rw [← setLIntegral_const]
  exact setLIntegral_mono_ae'₀ hs hcf

/-- If $`c \le f x` for every $`x \in s` and {lean}`s` is null-measurable, then
{lean}`c * μ s ≤ ∫⁻ x in s, f x ∂μ`. -/
theorem mul_measure_le_setLIntegral₀ {s : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : NullMeasurableSet s μ) (hcf : ∀ x ∈ s, c ≤ f x) :
    c * μ s ≤ ∫⁻ x in s, f x ∂μ :=
  mul_measure_le_setLIntegral_ae₀ hs (ae_of_all _ hcf)

/-- If {lean}`μ t ≤ m` and $`f x \cdot m \le w` on {lean}`t`, then the integral of {lean}`f` over
{lean}`t` is at most {lean}`w`. Neither {lean}`f` nor {lean}`t` needs to be measurable. -/
theorem setLIntegral_le_of_measure_le_of_forall_mul_le {f : α → ℝ≥0∞} {t : Set α} {m w : ℝ≥0∞}
    (hm : μ t ≤ m) (h : ∀ x ∈ t, f x * m ≤ w) : ∫⁻ x in t, f x ∂μ ≤ w := by
  rcases eq_or_ne m 0 with h0 | h0
  · rw [setLIntegral_measure_zero _ _ (nonpos_iff_eq_zero.1 (h0 ▸ hm))]
    exact zero_le
  rcases eq_or_ne w ∞ with htop | htop
  · exact htop ▸ le_top
  calc ∫⁻ x in t, f x ∂μ
    _ ≤ ∫⁻ _ in t, w / m ∂μ := setLIntegral_mono measurable_const fun x hx ↦
        (ENNReal.le_div_iff_mul_le (.inl h0) (.inr htop)).2 (h x hx)
    _ = w / m * μ t := setLIntegral_const t _
    _ ≤ m * (w / m) := by rw [mul_comm]; gcongr
    _ ≤ w := ENNReal.mul_div_le

/-- Two functions $`f g : \alpha \to \mathbb{R}\ge0` with $`g(x) \cdot f(y) = f(x) \cdot g(y)` for
every $`x`, where {lean}`f y ≠ 0` (so {lean}`g` is a constant multiple of {lean}`f`), and with the
same nonzero finite Lebesgue integral, are equal. -/
theorem eq_of_forall_mul_eq_mul_of_lintegral_eq {f g : α → ℝ≥0} {y : α}
    (hy : f y ≠ 0) (hprop : ∀ x, g x * f y = f x * g y)
    (hmass : ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ x, (g x : ℝ≥0∞) ∂μ)
    (hmass₀ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ 0) (hmass₁ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) : f = g := by
  set c : ℝ≥0 := g y / f y
  have hc (x : α) : g x = c * f x := by
    rw [div_mul_eq_mul_div, eq_div_iff hy, hprop, mul_comm]
  have hint : ∫⁻ x, (g x : ℝ≥0∞) ∂μ = c * ∫⁻ x, (f x : ℝ≥0∞) ∂μ := by
    simp only [hc, ENNReal.coe_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have hc1 : (c : ℝ≥0∞) = 1 := by
    refine (ENNReal.mul_left_inj hmass₀ hmass₁).mp ?_
    rw [one_mul, ← hint, ← hmass]
  funext x
  rw [hc x, ENNReal.coe_eq_one.mp hc1, one_mul]

/-- Dividing by a constant: $`\int^- (h / t)^p \, d\mu = (t^p)^{-1} \int^- h^p \, d\mu` for
$`t \ne 0` and $`p \ge 0`. -/
theorem lintegral_div_const_rpow (h : α → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x, (h x / t) ^ p ∂μ = (t ^ p)⁻¹ * ∫⁻ x, h x ^ p ∂μ := by
  simp_rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.inv_rpow]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity)), mul_comm]

/-- Every function $`f : \alpha \to \mathbb{R}\ge0\infty` has a measurable minorant $`g \le f` with
the same integral $`\int^- g^p = \int^- f^p`, for every exponent $`p \ge 0`. -/
theorem _root_.MeasureTheory.exists_measurable_le_lintegral_rpow_eq (f : α → ℝ≥0∞) {p : ℝ}
    (hp : 0 ≤ p) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ f ∧ ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, g a ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨0, measurable_zero, zero_le, by simp only [ENNReal.rpow_zero]⟩
  obtain ⟨u, hu, hu_le, hu_eq⟩ := exists_measurable_le_lintegral_eq μ fun a ↦ f a ^ p
  refine ⟨fun a ↦ u a ^ (1 / p), hu.pow_const _, fun a ↦ ?_, ?_⟩
  · calc u a ^ (1 / p) ≤ (f a ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (hu_le a) (by positivity)
      _ = f a := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  · simp_rw [hu_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

-- Restrict to `s` first so only the complement of the measurable hull needs to be measurable.
private theorem mul_measure_sdiff_toMeasurable_le_setLIntegral {s t : Set α} {f : α → ℝ≥0∞}
    {c : ℝ≥0∞} (hcf : ∀ᵐ x ∂μ, x ∉ t → c ≤ f x) :
    c * μ (s \ toMeasurable μ t) ≤ ∫⁻ x in s \ toMeasurable μ t, f x ∂μ := by
  have hm := (measurableSet_toMeasurable μ t).compl
  rw [sdiff_eq, inter_comm, ← Measure.restrict_apply hm, ← Measure.restrict_restrict hm]
  exact mul_measure_le_setLIntegral_ae₀ hm.nullMeasurableSet <|
    (ae_restrict_of_ae hcf).mono fun _ h hx ↦ h fun ht ↦ hx (subset_toMeasurable μ t ht)

/-- If {lean}`f` is bounded below by a nonzero constant {lean}`c` almost everywhere outside a set
{lean}`t` of finite measure, then any set {lean}`s` on which {lean}`f` has finite lower integral has
finite measure. Neither {lean}`f`, {lean}`s`, nor {lean}`t` needs to be measurable. -/
theorem measure_ne_top_of_setLIntegral_ne_top {s t : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (ht : μ t ≠ ∞) (hc : c ≠ 0) (hcf : ∀ᵐ x ∂μ, x ∉ t → c ≤ f x)
    (hf : (∫⁻ x in s, f x ∂μ) ≠ ∞) : μ s ≠ ∞ := by
  have htail : c * μ (s \ toMeasurable μ t) ≠ ∞ :=
    ne_top_of_le_ne_top hf <| (mul_measure_sdiff_toMeasurable_le_setLIntegral hcf).trans
      (lintegral_mono_set sdiff_subset)
  rw [← measure_inter_add_sdiff s (measurableSet_toMeasurable μ t)]
  exact ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top (by rwa [measure_toMeasurable]) (measure_mono inter_subset_right),
      (ENNReal.lt_top_of_mul_ne_top_right htail hc).ne⟩

/-- Bounding {lean}`∫⁻ x in s, f x ∂μ` by {lean}`∫⁻ x in t, f x ∂μ` plus an upper bound on
{lean}`s \ t`: if $`f \le c` almost everywhere on {lean}`s \ t`, then
{lean}`∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t)`. Neither {lean}`f`, {lean}`s`, nor
{lean}`t` needs to be measurable. -/
theorem setLIntegral_le_add_mul_measure_sdiff {f : α → ℝ≥0∞} {s : Set α} (t : Set α)
    {c : ℝ≥0∞} (hfc : ∀ᵐ x ∂μ, x ∈ s \ t → f x ≤ c) :
    ∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t) := by
  calc ∫⁻ x in s, f x ∂μ
      ≤ ∫⁻ x in t ∪ s \ t, f x ∂μ := lintegral_mono_set (by simp)
    _ ≤ (∫⁻ x in t, f x ∂μ) + ∫⁻ x in s \ t, f x ∂μ := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t) := by
        gcongr
        exact (setLIntegral_mono_ae aemeasurable_const hfc).trans_eq (setLIntegral_const _ _)

/-- *Bathtub inequality.* If {lean}`I` has finite measure {lean}`μ I ≤ μ s` and $`f \le c` almost
everywhere on {lean}`I` while $`c \le f` almost everywhere outside {lean}`I`, then
{lean}`∫⁻ x in I, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ`. Neither {lean}`f`, {lean}`I`, nor {lean}`s` needs to
be measurable, and {lean}`μ s` may be infinite.

This set version of the bathtub principle (Lieb and Loss, _Analysis_, Theorem 1.14) compares
the mass removed from {lean}`I` with the mass added outside it. The direct comparison avoids any
σ-finiteness assumption on {lean}`μ`. -/
theorem setLIntegral_le_of_measure_le {I s : Set α} (hfin : μ I ≠ ∞) (hmass : μ I ≤ μ s)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hle : ∀ᵐ x ∂μ, x ∈ I → f x ≤ c) (hge : ∀ᵐ x ∂μ, x ∉ I → c ≤ f x) :
    ∫⁻ x in I, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ := by
  -- Take the hull of `s` for the finite measure restricted to `I`, even when `μ s = ∞`.
  -- The two intersections then carry the same measure, leaving only the differences to compare.
  let T := toMeasurable μ I
  let U := toMeasurable (μ.restrict I) s
  have hT : MeasurableSet T := measurableSet_toMeasurable μ I
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hfin' : μ (s ∩ T) ≠ ∞ :=
    ne_top_of_le_ne_top (by rwa [measure_toMeasurable]) (measure_mono inter_subset_right)
  have hinter : μ.restrict (I ∩ U) = μ.restrict (s ∩ T) := by
    have h : μ.restrict I s ≠ ∞ := by
      rwa [← Measure.restrict_toMeasurable hfin, Measure.restrict_apply' hT]
    rw [inter_comm, ← Measure.restrict_restrict hU, Measure.restrict_toMeasurable h,
      ← Measure.restrict_toMeasurable hfin, Measure.restrict_restrict' hT]
  have hdiff : μ (I \ U) ≤ μ (s \ T) := by
    have heq : μ (I ∩ U) = μ (s ∩ T) := by
      rw [← Measure.restrict_apply_univ, hinter, Measure.restrict_apply_univ]
    rw [← ENNReal.add_le_add_iff_left hfin', measure_inter_add_sdiff s hT, ← heq,
      measure_inter_add_sdiff I hU]
    exact hmass
  have hupper : ∫⁻ x in I \ U, f x ∂μ ≤ c * μ (I \ U) :=
    (setLIntegral_mono_ae (s := I \ U) aemeasurable_const (hle.mono fun _ h hx ↦ h hx.1)).trans_eq
      (setLIntegral_const _ _)
  rw [← lintegral_inter_add_sdiff f I hU, ← lintegral_inter_add_sdiff f s hT, hinter]
  exact add_le_add le_rfl <| hupper.trans <| (mul_le_mul_right hdiff c).trans
    (mul_measure_sdiff_toMeasurable_le_setLIntegral hge)

/-- *Equality in the bathtub inequality.* If {lean}`I` and {lean}`s` are null-measurable sets of the
same finite measure, {lean}`∫⁻ x in I, f x ∂μ ≠ ∞`, $`f < c` almost everywhere on {lean}`I`, and
$`c \le f` almost everywhere outside {lean}`I`, then {lean}`∫⁻ x in I, f x ∂μ = ∫⁻ x in s, f x ∂μ`
if and only if {lean}`s =ᵐ[μ] I`. The function {lean}`f` need not be measurable and {lean}`c` may be
$`\infty`.

As in the uniqueness clause of Lieb and Loss, _Analysis_, Theorem 1.14 (with errata), the
minimum must be finite. Otherwise every competitor of the same measure has infinite integral. -/
theorem setLIntegral_eq_iff_of_measure_eq {I s : Set α} (hI : NullMeasurableSet I μ)
    (hs : NullMeasurableSet s μ) (hfin : μ I ≠ ∞) (hmass : μ I = μ s)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hIfin : (∫⁻ x in I, f x ∂μ) ≠ ∞)
    (hlt : ∀ᵐ x ∂μ, x ∈ I → f x < c) (hge : ∀ᵐ x ∂μ, x ∉ I → c ≤ f x) :
    (∫⁻ x in I, f x ∂μ) = (∫⁻ x in s, f x ∂μ) ↔ s =ᵐ[μ] I := by
  refine ⟨fun heq ↦ ?_, fun h ↦ setLIntegral_congr h.symm⟩
  have hdiff : μ (I \ s) = μ (s \ I) :=
    measure_sdiff_symm hI hs hmass (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  have hsplitI : (∫⁻ x in I ∩ s, f x ∂μ) + ∫⁻ x in I \ s, f x ∂μ = ∫⁻ x in I, f x ∂μ := by
    rw [← lintegral_add_measure, Measure.restrict_inter_add_sdiff₀ I hs]
  have hsplits : (∫⁻ x in I ∩ s, f x ∂μ) + ∫⁻ x in s \ I, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
    rw [inter_comm, ← lintegral_add_measure, Measure.restrict_inter_add_sdiff₀ s hI]
  have hinter_fin : (∫⁻ x in I ∩ s, f x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hIfin (lintegral_mono_set inter_subset_left)
  have hseq : (∫⁻ x in I \ s, f x ∂μ) = ∫⁻ x in s \ I, f x ∂μ :=
    (ENNReal.add_right_inj hinter_fin).mp (by rw [hsplitI, hsplits, heq])
  have hlower : ∫⁻ _ in I \ s, c ∂μ ≤ ∫⁻ x in s \ I, f x ∂μ := by
    rw [setLIntegral_const, hdiff]
    exact mul_measure_le_setLIntegral_ae₀ (hs.diff hI) (hge.mono fun _ h hx ↦ h hx.2)
  have hIs_zero : μ (I \ s) = 0 := by
    by_contra hne
    have hlt_int : ∫⁻ x in I \ s, f x ∂μ < ∫⁻ _ in I \ s, c ∂μ :=
      lintegral_strict_mono (by simp [Measure.restrict_eq_zero, hne]) aemeasurable_const
        (ne_top_of_le_ne_top hIfin (lintegral_mono_set sdiff_subset))
        ((ae_restrict_iff'₀ (hI.diff hs)).2 (hlt.mono fun _ h hx ↦ h hx.1))
    exact hlt_int.not_ge (hlower.trans_eq hseq.symm)
  exact ae_eq_set.mpr ⟨hdiff.symm.trans hIs_zero, hIs_zero⟩

end TauCeti
