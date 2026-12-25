/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` seminorm bounds out of bounds between the integrals $`\int^{-} \|\cdot\|_{e}^{p}`

For $`0 < p < \infty` the $`L^p` seminorm of an a.e. strongly measurable $`v` is the $`p`-th root of
$`\int^{-} \|v(x)\|_{e}^{p} \, d\mu(x)` (a function that is not a.e. strongly measurable has
seminorm $`\infty`), so a bound $`\int^{-} \|v\|_{e}^{p} \le c^{p} \int^{-} \|w\|_{e}^{p}` between
those integrals, with a real factor $`c \ge 0`, implies the bound $`\|v\|_p \le c \cdot \|w\|_p`
between the seminorms; this also holds at $`p = 0`, but not at $`p = \infty`. This file records that
implication, which is the direction an estimate proved by integration produces.

The two functions are allowed to take values in different spaces, and those spaces need carry
nothing beyond an extended norm, since that is all {name (full := MeasureTheory.eLpNorm)}`eLpNorm`
reads. In particular the statement covers comparing a function with its derivative.

## Main declarations

* {forward}`TauCeti.eLpNorm_rpow_eq_lintegral`: for an a.e. measurable
  $`\mathbb{R}\ge0\infty`-valued function, the $`p`-th power of the $`L^p` seminorm is the integral
  $`\int^{-} f^{p}`; {forward}`TauCeti.eLpNorm_eq_lintegral_rpow` is the same identity solved for
  the seminorm, and {forward}`TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow` the same identity at a
  real exponent $`q`, read through {forward_lean}`ENNReal.ofReal q`.
* {forward}`TauCeti.eLpNorm_two_sq_eq_lintegral`: the square of the $`L^2` seminorm is the integral
  of the squared extended norm.
* {forward}`TauCeti.memLp_two_and_eLpNorm_le_of_lintegral_sq_le`: a squared-norm integral bound
  gives membership in $`L^2` and a seminorm bound.
* {forward}`TauCeti.tendsto_lintegral_norm_sub_sq_of_tendsto_Lp_two`: convergence in $`L^2` gives
  convergence of squared error integrals for almost-everywhere representatives.
* {forward}`TauCeti.lintegral_enorm_indicator_rpow_two`: the integral of $`\|1_S F\|_{e}^{2}` is the
  square of the $`L^2(S)` seminorm of $`F`;
  {forward}`TauCeti.lintegral_enorm_indicator_rpow_two_ne_top` records that it is finite for
  $`F \in L^2(S)`.
* {forward}`TauCeti.eLpNorm_ennreal_le_of_ae_tendsto`: the $`\mathbb{R}\ge0\infty`-valued Fatou
  lemma for the $`L^p` seminorm, along any countably generated filter at arbitrary
  $`p : \mathbb{R}\ge0\infty`.
* {forward}`TauCeti.ae_lt_top_of_eLpNorm_ne_top`: at any nonzero exponent, an
  $`\mathbb{R}\ge0\infty`-valued function with finite $`L^p` seminorm is finite almost everywhere.
* {forward}`TauCeti.exists_measurable_le_lt_eLpNorm`: on a σ-finite space, the $`L^p` seminorm of an
  $`\mathbb{R}\ge0\infty`-valued function, $`0 < p < \infty`, is approximated from below by the
  seminorms of measurable minorants with finite seminorm.
* {forward}`TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le`: for an a.e. strongly measurable $`v`,
  a real factor $`c \ge 0` and a finite exponent $`p` ($`0` included), from
  $`\int^{-} \|v\|_{e}^{p} \, d\mu \le c^{p} \int^{-} \|w\|_{e}^{p} \, d\nu` conclude
  $`\|v\|_{p,\mu} \le c \cdot \|w\|_{p,\nu}`, for measures $`\mu` and $`\nu` on possibly different
  spaces; no measurability of $`w` is needed.
* {forward}`TauCeti.rpow_lintegral_le_measure_univ_rpow_mul`: Hölder's extended-valued integral
  inequality $`\left(\int^{-} u\right)^{r} \le \mu(\operatorname{univ})^{r - 1} \int^{-} u^{r}` for
  $`u : \alpha \to \mathbb{R}\ge0\infty`. On a finite measure space it expresses the nesting
  $`L^r \subseteq L^1`; for a general $`\mu` it is only the inequality.
-/

public section

namespace TauCeti

open Filter
open MeasureTheory
open scoped ENNReal NNReal Topology

/-- For a finite nonzero exponent, the {lean}`p`-th power of the $`L^p` seminorm of an a.e.
measurable $`\mathbb{R}\ge0\infty`-valued function is the integral of the {lean}`p`-th power of that
function. This is {name}`MeasureTheory.lintegral_rpow_eNorm_eq_rpow_eLpNorm'` read at an
$`\mathbb{R}\ge0\infty`-valued exponent and at a function whose enorm is the identity, which is the
shape the extended-valued estimates use. -/
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℝ≥0∞} {μ : Measure α}
    (hf : AEMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ a, f a ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp hf.aestronglyMeasurable,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp)]
  simp

/-- For a finite nonzero exponent, the $`L^p` seminorm of an a.e. measurable
$`\mathbb{R}\ge0\infty`-valued function is the {lean}`p`-th root of the integral of the {lean}`p`-th
power of that function. -/
theorem eLpNorm_eq_lintegral_rpow {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℝ≥0∞} {μ : Measure α}
    (hf : AEMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ a, f a ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]

/-- For a real exponent $`0 < q`, the integral of the {lean}`q`-th power of an a.e. measurable
$`\mathbb{R}\ge0\infty`-valued function is the {lean}`q`-th power of its $`L^q` seminorm. This is
{name}`TauCeti.eLpNorm_rpow_eq_lintegral` read at the exponent {lean}`ENNReal.ofReal q`. -/
theorem lintegral_rpow_eq_eLpNorm_ofReal_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ a, f a ^ q ∂μ = eLpNorm f (ENNReal.ofReal q) μ ^ q := by
  have h := eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hf
  rw [ENNReal.toReal_ofReal hq.le] at h
  exact h.symm

/-- The square of the $`L^2` seminorm of an a.e. strongly measurable function is the integral of
its squared extended norm. -/
theorem eLpNorm_two_sq_eq_lintegral {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ENorm ε] {f : α → ε} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  simpa only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hf

/-- A bound on the integral of the squared norm gives membership in $`L^2` and the
corresponding bound on its seminorm. -/
theorem memLp_two_and_eLpNorm_le_of_lintegral_sq_le
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → F} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (C ^ 2)) :
    MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  have he : eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
    apply eLpNorm_le_of_lintegral_rpow_le (by norm_num) (by norm_num) hf
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow hC, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] using h
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (he.trans_lt ENNReal.ofReal_lt_top), he⟩

/-- Almost-everywhere representatives of a family converging in $`L^2` have squared error
integrals tending to zero along any filter, with values in any normed additive commutative group. -/
theorem tendsto_lintegral_norm_sub_sq_of_tendsto_Lp_two
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {l : Filter ι} {v : ι → Lp F 2 μ} {f : ι → X → F} {w : Lp F 2 μ}
    (hv : ∀ i, v i =ᵐ[μ] f i) (hlim : Tendsto v l (𝓝 w)) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (‖f i x - w x‖ ^ 2) ∂μ) l (𝓝 0) := by
  have he (i : ι) : eLpNorm (fun x ↦ f i x - w x) 2 μ =
      eLpNorm ((v i : X → F) - (w : X → F)) 2 μ :=
    eLpNorm_congr_ae ((hv i).symm.sub Filter.EventuallyEq.rfl)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v w).mp hlim
  have hnorm : Tendsto (fun i ↦ eLpNorm (fun x ↦ f i x - w x) 2 μ) l (𝓝 0) := by
    simpa only [he] using ht
  have hm (i : ι) : AEStronglyMeasurable (fun x ↦ f i x - w x) μ :=
    ((Lp.aestronglyMeasurable (v i)).congr (hv i)).sub (Lp.aestronglyMeasurable w)
  simpa only [eLpNorm_two_sq_eq_lintegral (hm _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), zero_pow two_ne_zero] using
    ENNReal.Tendsto.pow (n := 2) hnorm

/-- For a function {lean}`F` that is a.e. strongly measurable on a null-measurable set {lean}`S`,
the integral of $`\|1_S F\|_{e}^{2}` is the square of the $`L^2(S)` seminorm of {lean}`F`. -/
theorem lintegral_enorm_indicator_rpow_two {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {μ : Measure α} {S : Set α} (hS : NullMeasurableSet S μ) {F : α → ε}
    (hF : AEStronglyMeasurable F (μ.restrict S)) :
    ∫⁻ x, ‖S.indicator F x‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm F 2 (μ.restrict S) ^ 2 := by
  have h (x : α) : ‖S.indicator F x‖ₑ ^ (2 : ℝ) = S.indicator (fun y => ‖F y‖ₑ ^ 2) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [h]
  rw [lintegral_indicator₀ hS, eLpNorm_two_sq_eq_lintegral hF]

/-- For $`F \in L^2(S)` on a null-measurable set {lean}`S`, the integral of $`\|1_S F\|_{e}^{2}` is
finite. -/
theorem lintegral_enorm_indicator_rpow_two_ne_top {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ESeminormedAddMonoid ε] {μ : Measure α} {S : Set α}
    (hS : NullMeasurableSet S μ) {F : α → ε} (hF : MemLp F 2 (μ.restrict S)) :
    ∫⁻ x, ‖S.indicator F x‖ₑ ^ (2 : ℝ) ∂μ ≠ ∞ := by
  rw [lintegral_enorm_indicator_rpow_two hS hF.aestronglyMeasurable]
  exact ENNReal.pow_ne_top hF.eLpNorm_ne_top

/-- *Fatou's lemma for the $`L^p` seminorm of $`\mathbb{R}\ge0\infty`-valued functions*, at every
exponent $`p : \mathbb{R}\ge0\infty` (including $`0` and $`\infty`) and along any countably
generated filter: an almost everywhere pointwise limit of functions whose $`L^p` seminorms are
frequently at most {lean}`C` also has $`L^p` seminorm at most {lean}`C`. Almost everywhere
measurability of the limit is deduced from the pointwise convergence. -/
theorem eLpNorm_ennreal_le_of_ae_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {ι : Type*} {u : Filter ι} [IsCountablyGenerated u]
    {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) u (𝓝 (g x)))
    (hle : ∃ᶠ i in u, eLpNorm (f i) p μ ≤ C) :
    eLpNorm g p μ ≤ C := by
  -- Pass to a sequence along which the bound holds at every index.
  obtain ⟨v, hv, hle⟩ := exists_seq_forall_of_frequently hle
  replace hf (n : ℕ) : AEMeasurable (f (v n)) μ := hf (v n)
  replace hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (v n) x) atTop (𝓝 (g x)) :=
    hlim.mono fun x hx ↦ hx.comp hv
  have hg : AEMeasurable g μ := ENNReal.aemeasurable_of_tendsto hf hlim
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hg.aestronglyMeasurable]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [eLpNorm_exponent_top, hg.aestronglyMeasurable, (hf _).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self] at hle ⊢
    rw [essSup_congr_ae (hlim.mono fun x hx ↦ hx.liminf_eq.symm)]
    exact (ENNReal.essSup_liminf_le _).trans (liminf_le_of_frequently_le' (.of_forall hle))
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [← ENNReal.rpow_le_rpow_iff hr, eLpNorm_rpow_eq_lintegral hp0 hp hg]
    calc ∫⁻ x, g x ^ p.toReal ∂μ
        = ∫⁻ x, atTop.liminf (fun n ↦ f (v n) x ^ p.toReal) ∂μ :=
          lintegral_congr_ae <| hlim.mono fun x hx ↦
            ((ENNReal.continuous_rpow_const.tendsto (g x)).comp hx).liminf_eq.symm
      _ ≤ atTop.liminf fun n ↦ ∫⁻ x, f (v n) x ^ p.toReal ∂μ :=
          lintegral_liminf_le' fun n ↦ (hf n).pow_const _
      _ ≤ C ^ p.toReal := by
          refine liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)
          rw [← eLpNorm_rpow_eq_lintegral hp0 hp (hf n)]
          exact ENNReal.rpow_le_rpow (hle n) hr.le

/-- At any nonzero exponent (including $`\infty`), an $`\mathbb{R}\ge0\infty`-valued function with
finite $`L^p` seminorm is finite almost everywhere. -/
theorem ae_lt_top_of_eLpNorm_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {f : α → ℝ≥0∞} (h : eLpNorm f p μ ≠ ∞) :
    ∀ᵐ x ∂μ, f x < ∞ := by
  have hf : AEMeasurable f μ := (aestronglyMeasurable_of_eLpNorm_ne_top h).aemeasurable
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm] at h
    simp only [eNorm_eq_self] at h
    exact ae_lt_of_essSup_lt h.lt_top
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hint : ∫⁻ x, f x ^ p.toReal ∂μ ≠ ∞ := by
      rw [← eLpNorm_rpow_eq_lintegral hp0 hp hf]
      exact (ENNReal.rpow_lt_top_of_nonneg hr.le h).ne
    filter_upwards [ae_lt_top' (hf.pow_const p.toReal) hint] with x hx
    rwa [← ENNReal.lt_rpow_inv_iff hr, ENNReal.top_rpow_of_pos (inv_pos.2 hr)] at hx

/-- *Lower approximation of the $`L^p` seminorm.* On a σ-finite space, for $`0 < p < \infty`, every
{lean}`c` below the $`L^p` seminorm of an a.e. measurable $`\mathbb{R}\ge0\infty`-valued function
{lean}`f` is also below the $`L^p` seminorm of some measurable $`g \le f` whose $`L^p` seminorm is
finite. -/
theorem exists_measurable_le_lt_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {c : ℝ≥0∞} (hc : c < eLpNorm f p μ) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ f ∧ eLpNorm g p μ ≠ ∞ ∧ c < eLpNorm g p μ := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow hp0 hp hf, one_div, ENNReal.lt_rpow_inv_iff hr,
    lintegral_eq_nnreal, lt_iSup_iff] at hc
  obtain ⟨φ, hc⟩ := hc
  rw [lt_iSup_iff] at hc
  obtain ⟨hφf, hc⟩ := hc
  rw [← SimpleFunc.lintegral_eq_lintegral, SimpleFunc.coe_map] at hc
  -- A simple function `u ≤ φ ≤ f ^ p` of finite integral; `g` is its `p`-th root.
  obtain ⟨u, huφ, hufin, hcu⟩ := exists_lt_lintegral_simpleFunc_of_lt_lintegral (f := φ) hc
  have hg : Measurable fun x ↦ (u x : ℝ≥0∞) ^ p.toReal⁻¹ :=
    u.measurable.coe_nnreal_ennreal.pow_const _
  have hnorm : eLpNorm (fun x ↦ (u x : ℝ≥0∞) ^ p.toReal⁻¹) p μ =
      (∫⁻ x, u x ∂μ) ^ p.toReal⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow hp0 hp hg.aemeasurable, one_div]
    simp_rw [ENNReal.rpow_inv_rpow hr.ne']
  refine ⟨_, hg, fun x ↦ ?_, ?_, ?_⟩
  · rw [← ENNReal.rpow_rpow_inv hr.ne' (f x)]
    exact ENNReal.rpow_le_rpow ((ENNReal.coe_le_coe.2 (huφ x)).trans (hφf x)) (inv_pos.2 hr).le
  · rw [hnorm]
    exact ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hr).le hufin.ne
  · rwa [hnorm, ENNReal.lt_rpow_inv_iff hr]

/-- Turn a bound between the $`\int^{-} \|\cdot\|_{e}^{p}` integrals into a bound between the $`L^p`
seminorms. The two functions may have different codomains, which is what lets such a bound compare a
function with its derivative; only a topology and an extended norm on each is needed.

Only the function on the left has to be a.e. strongly measurable: without that its $`L^p` seminorm
is $`\infty` by definition, whatever the integral bound says, while a non-measurable {lean}`w` only
makes the right-hand side larger. The factor {lean}`c` is a nonnegative real number, and the
exponent must be finite: $`0` is allowed, where the left-hand side vanishes, but $`\infty` is not,
since there {lean}`p.toReal = 0` and the hypothesis carries no information. The two integrals may be
taken against different measures {lean}`μ` and {lean}`ν`, even on different spaces, as when an
estimate is transported by a change of variables. -/
theorem eLpNorm_le_eLpNorm_of_lintegral_rpow_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {G H : Type*} [ENorm G] [TopologicalSpace G] [ENorm H] [TopologicalSpace H]
    {v : α → G} {w : β → H} {c : ℝ}
    (hc : 0 ≤ c) {p : ℝ≥0∞} (hp : p ≠ ∞) (hv : AEStronglyMeasurable v μ)
    (h : ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) :
    eLpNorm v p μ ≤ ENNReal.ofReal c * eLpNorm w p ν := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hv]
    exact zero_le
  have hr0 : (0 : ℝ) < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hwle : (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ≤ eLpNorm w p ν := by
    by_cases hw : AEStronglyMeasurable w ν
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hw).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hv]
  calc (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal c * (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hc hr0.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal c * eLpNorm w p ν := by gcongr

/-- *Hölder's inequality in extended-valued $`\int^{-}` form*, raised to the power {lean}`r`: the
$`L^1` integral of $`u : \alpha \to \mathbb{R}\ge0\infty` is controlled by its $`L^r` integral at
the cost of the factor {lean}`μ Set.univ ^ (r - 1)`. Stated for an $`\mathbb{R}\ge0\infty`-valued
{lean}`u`, so a norm-valued application passes $`x \mapsto \|f(x)\|_{e}`; no measurability of
{lean}`u` is needed.

On a finite measure space this is the nesting $`L^r \subseteq L^1`; for a general {lean}`μ` it is
only the displayed inequality, which does not by itself give that inclusion. No finiteness is
assumed, and the bound is not vacuous when {lean}`μ Set.univ = ∞`: arithmetic in
$`\mathbb{R}\ge0\infty` makes the right-hand side $`0` rather than $`\infty` whenever
$`\int^{-} \|f\|_{e}^{r} = 0`, and the inequality still holds there: a zero lower integral of $`u^r`
forces a zero lower integral of {lean}`u`. (This does not make a nonmeasurable {lean}`u` vanish
almost everywhere.) -/
theorem rpow_lintegral_le_measure_univ_rpow_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, u x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
  have main (g : α → ℝ≥0∞) (hu : AEMeasurable g μ) :
      (∫⁻ x, g x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := by
    have hf : AEStronglyMeasurable g μ := hu.aestronglyMeasurable
    have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
    have hCr : eLpNorm g (ENNReal.ofReal r) μ = (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hf,
        ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
    have holder : ∫⁻ x, g x ∂μ
        ≤ (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r) := by
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := g) (μ := μ) hle hf
      rw [eLpNorm_one_eq_lintegral_eNorm hf, hCr, ENNReal.toReal_one,
        ENNReal.toReal_ofReal hr0.le, div_one] at this
      simpa only [eNorm_eq_self] using this
    have hinv : 1 / r * r = 1 := by field_simp
    have hexp : (1 - 1 / r) * r = r - 1 := by field_simp
    calc (∫⁻ x, g x ∂μ) ^ r
        ≤ ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r)) ^ r :=
          ENNReal.rpow_le_rpow holder hr0.le
      _ = ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r)) ^ r * (μ Set.univ ^ (1 - 1 / r)) ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le
      _ = (∫⁻ x, g x ^ r ∂μ) * μ Set.univ ^ (r - 1) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hinv, hexp, ENNReal.rpow_one]
      _ = μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := mul_comm _ _
  -- Replace `u` by a measurable minorant `g ≤ u` with the same lower integral.
  obtain ⟨g, hgm, hgu, hg⟩ := exists_measurable_le_lintegral_eq μ u
  calc (∫⁻ x, u x ∂μ) ^ r = (∫⁻ x, g x ∂μ) ^ r := by rw [hg]
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := main g hgm.aemeasurable
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
        gcongr with x
        exact hgu x

end TauCeti
