/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Distributions.Gaussian.Moments
import scripts.DocRoles

set_option doc.verso true

/-!
# Pre-Brownian motion relative to a filtration

Mathlib's {name}`ProbabilityTheory.IsPreBrownianReal` prescribes only the finite-dimensional laws of
$`W`. A martingale statement needs a filtration, and the law of $`W` alone does not say how $`W`
interacts with it: {forward_lean}`TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P` adds that
$`W` is adapted to $`\mathcal{F}` and that every increment $`W_t - W_s`, $`s \le t`, is independent
of $`\mathcal{F}_s`. A pre-Brownian motion is a pre-Brownian motion relative to its own natural
filtration ({forward}`ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownianReal_natural`).
Conversely, an adapted process whose values $`W_t` have law $`N(0, t)` and whose increments
$`W_t - W_s` are independent of $`\mathcal{F}_s` is a pre-Brownian motion relative to $`\mathcal{F}`
({forward}`MeasureTheory.Adapted.isFilteredPreBrownianReal`); this is how a change of measure is
shown to produce a new Brownian motion.

## Main declarations

* {forward}`TauCeti.Probability.IsFilteredPreBrownianReal`: a pre-Brownian motion relative to a
  filtration.
* {forward}`TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_shift`,
  {forward}`TauCeti.Probability.IsFilteredPreBrownianReal.indep_shift`, and
  {forward}`TauCeti.Probability.IsFilteredPreBrownianReal.shift`: deterministic time shifts share
  the full path-space law of $`W`, have full future increment path independent of $`\mathcal{F} s`,
  and remain filtered pre-Brownian relative to the shifted filtration
  {name}`MeasureTheory.Filtration.comp` of $`\mathcal{F}` along $`t \mapsto s + t`.
* {forward}`ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownianReal_natural`: the natural
  filtration.
* {forward}`ProbabilityTheory.IsPreBrownianReal.hasLaw_sub_of_le`: for $`s \le t`, the increment
  $`W_t - W_s` has law $`N(0, t - s)`.
* {forward}`ProbabilityTheory.IsPreBrownianReal.memLp_pow_sub`: every power of an increment has
  every finite $`L^p` moment, in either time order.
* {forward}`ProbabilityTheory.IsPreBrownianReal.integral_sq_sub_of_le` and
  {forward}`ProbabilityTheory.IsPreBrownianReal.integral_pow_four_sub`: the second moment of an
  increment (for $`s \le t`) and its fourth moment (in either time order).
* {forward}`ProbabilityTheory.IsPreBrownianReal.memLp_sq_sub_sub`: the centered square
  $`(W_t - W_s)^2 - (t - s)` has every finite $`L^p` moment, in either time order.
* {forward}`ProbabilityTheory.IsPreBrownianReal.integral_sq_sub_sub_eq_zero` and
  {forward}`ProbabilityTheory.IsPreBrownianReal.integral_sq_sq_sub_sub`: for $`s \le t`, the
  centered square has mean zero and second moment $`2 (t - s)^2`.
* {forward}`MeasureTheory.Adapted.isFilteredPreBrownianReal`: the characterization by Gaussian
  marginals and increments independent of the past.

## References

* I. Karatzas, S. E. Shreve, _Brownian Motion and Stochastic Calculus_, Springer, 1991, §2.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- {lean}`W` is a *pre-Brownian motion relative to the filtration {lean}`ℱ`* under {lean}`P`: its
finite-dimensional laws are those of Brownian motion, it is adapted to {lean}`ℱ`, and for $`s \le t`
the increment $`W(t) - W(s)` is independent of $`\mathcal{F} s`. -/
structure IsFilteredPreBrownianReal (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop extends IsPreBrownianReal W P where
  /-- $`W(t)` is $`\mathcal{F} t`-measurable. -/
  adapted : Adapted ℱ W
  /-- The increment {lean}`W t - W s` is independent of {lean}`ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t → Indep (.comap (W t - W s) inferInstance) (ℱ s) P

/-- A random variable measurable at the left endpoint is independent of the following
Brownian increment. -/
theorem IsFilteredPreBrownianReal.indepFun_sub {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Type*} [MeasurableSpace E] {Y : Ω → E}
    (hY : Measurable[ℱ s] Y) : IndepFun Y (W t - W s) P :=
  (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left (hW.indep_sub hst).symm hY.comap_le)

namespace IsFilteredPreBrownianReal

/-- A Brownian value is independent of every random variable known at time zero. -/
theorem indepFun_eval_of_measurable_zero {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {E : Type*} [MeasurableSpace E] {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) (t : ℝ≥0) :
    IndepFun (W t) ξ P := by
  have h : IndepFun (W t - W 0) ξ P :=
    indep_of_indep_of_le_right (hW.indep_sub (zero_le (a := t))) hξ.comap_le
  refine h.congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

/-- Every deterministic shifted increment path $`t \mapsto W (s + t) \omega - W s \omega` has the
same full path-space law {lean}`P.map (fun ω t ↦ W t ω)` as {lean}`W`. -/
theorem hasLaw_shift {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ≥0) :
    HasLaw (fun ω t ↦ W (s + t) ω - W s ω) (P.map (fun ω t ↦ W t ω)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hshift_ae : AEMeasurable (fun ω t ↦ W (s + t) ω - W s ω) P :=
    (measurable_pi_iff.2 fun t ↦
      (hW.adapted.measurable (i := s + t)).sub (hW.adapted.measurable (i := s))).aemeasurable
  have hW_ae : AEMeasurable (fun ω t ↦ W t ω) P :=
    (measurable_pi_iff.2 fun _ ↦ hW.adapted.measurable).aemeasurable
  refine ⟨hshift_ae, (map_eq_iff_forall_finset_map_restrict_eq hshift_ae hW_ae).2 fun I ↦ ?_⟩
  exact ((hW.toIsPreBrownianReal.shift s).hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm

/-- At a deterministic time {lean}`s`, the entire shifted increment process
$`t \mapsto W (s + t) - W s` is independent of {lean}`ℱ s`. -/
theorem indep_shift {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ≥0) :
    Indep (.comap (fun ω t ↦ W (s + t) ω - W s ω) inferInstance) (ℱ s) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact hW.adapted.indep_comap_shift_sub hW.indep_sub s

/-- Shifting time by {lean}`s` and recentering at {lean}`W s` produces a filtered pre-Brownian
motion relative to the shifted filtration {lean}`ℱ.comp (monotone_id.const_add s)`. -/
theorem shift {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ≥0) :
    IsFilteredPreBrownianReal (ℱ.comp (monotone_id.const_add s))
      (fun t ω ↦ W (s + t) ω - W s ω) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.shift s
  adapted t := by
    rw [Filtration.measurable_comp_iff]
    exact (hW.adapted (s + t)).sub ((hW.adapted s).mono (ℱ.mono le_self_add) le_rfl)
  indep_sub u v huv := by
    rw [Filtration.comp_apply]
    dsimp only [id_eq]
    have heq : ((fun ω ↦ W (s + v) ω - W s ω) - fun ω ↦ W (s + u) ω - W s ω) =
        W (s + v) - W (s + u) := funext fun ω ↦ sub_sub_sub_cancel_right _ _ _
    rw [heq]
    exact hW.indep_sub (add_le_add_right huv s)

end IsFilteredPreBrownianReal

/-- Fixed-time almost-sure equality preserves the filtered pre-Brownian property, provided
the replacement is adapted to the same filtration. Adaptedness is not inferred from a.e. equality
on a raw filtration. -/
theorem IsFilteredPreBrownianReal.congr {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsFilteredPreBrownianReal ℱ B P) (hW : Adapted ℱ W)
    (h : ∀ t, B t =ᵐ[P] W t) : IsFilteredPreBrownianReal ℱ W P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.congr h
  adapted := hW
  indep_sub s t hst := by
    have hi : @IndepFun Ω ℝ Ω mΩ inferInstance (ℱ s) (B t - B s) id P := by
      simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hB.indep_sub hst
    have hj := hi.congr ((h t).sub (h s)) (Filter.EventuallyEq.refl ..)
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hj

end TauCeti.Probability

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A pre-Brownian motion is a pre-Brownian motion relative to its natural filtration: by the weak
Markov property {name}`ProbabilityTheory.IsPreBrownianReal.indepFun_shift`, the increments after
time $`s` are independent of $`(B u, u \le s)`. -/
theorem isFilteredPreBrownianReal_natural (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) :
    IsFilteredPreBrownianReal (Filtration.natural B hmeas) B P where
  toIsPreBrownianReal := hB
  adapted t := (Filtration.stronglyAdapted_natural hmeas t).measurable
  indep_sub s t hst := by
    rw [Filtration.natural_eq_comap]
    refine indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp (hB.indepFun_shift s)) ?_
    have : B t - B s = (fun x : ℝ≥0 → ℝ ↦ x (t - s)) ∘ fun ω u ↦ B (s + u) ω - B s ω := by
      ext ω
      simp [add_tsub_cancel_of_le hst]
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- Every natural power of a pre-Brownian increment has every finite $`L^p` moment, in either
time order. -/
theorem memLp_pow_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) (n : ℕ) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ (B t ω - B s ω) ^ n) p P := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := (hB.hasLaw_eval 0).isProbabilityMeasure
    simpa only [pow_zero] using (memLp_const (μ := P) (p := p) (1 : ℝ))
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have h := (hB.hasLaw_sub t s).memLp (memLp_id_gaussianReal' (p * n) (by finiteness))
  have hpow : MemLp (fun ω ↦ ‖(B t - B s) ω‖ ^ n) p P := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast,
      ENNReal.mul_div_cancel_right hn' (ENNReal.natCast_ne_top n)] using
      h.norm_rpow_div (q := n) (Or.inr hn') (ENNReal.natCast_ne_top n)
  exact hpow.congr_norm (h.aestronglyMeasurable.pow n)
    (ae_of_all _ fun ω ↦ by simp [norm_pow])

/-- Every natural power of a pre-Brownian value has every finite $`L^p` moment. -/
theorem memLp_pow_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ B t ω ^ n) p P := by
  refine (hB.memLp_pow_sub 0 t n hp).ae_eq ?_
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

/-- Every natural power of a pre-Brownian value is integrable. -/
theorem integrable_pow_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ B t ω ^ n) P :=
  memLp_one_iff_integrable.mp (hB.memLp_pow_eval t n ENNReal.one_ne_top)

/-- The second moment of a pre-Brownian value is its time. -/
theorem integral_sq_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, B t ω ^ 2 ∂P = (t : ℝ) := by
  simpa using (hB.hasLaw_eval t).integral_sq_gaussianReal

/-- For $`s \le t`, the increment {lean}`B t - B s` of a pre-Brownian motion has law $`N(0, t - s)`.
-/
theorem hasLaw_sub_of_le (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (B t - B s) (gaussianReal 0 (t - s)) P := by
  convert hB.hasLaw_sub t s using 2
  ext
  simp [Real.nnDist_eq, hst]

/-- Every natural power of a pre-Brownian increment is integrable, in either time order. -/
theorem integrable_pow_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ (B t ω - B s ω) ^ n) P :=
  memLp_one_iff_integrable.mp (hB.memLp_pow_sub s t n ENNReal.one_ne_top)

/-- The second moment of a Brownian increment is the elapsed time. -/
theorem integral_sq_sub_of_le (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = (t : ℝ) - s := by
  simpa [NNReal.coe_sub hst] using (hB.hasLaw_sub_of_le hst).integral_sq_gaussianReal

/-- The fourth moment of a Brownian increment is three times the squared elapsed time, in either
time order. -/
theorem integral_pow_four_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    ∫ ω, (B t ω - B s ω) ^ 4 ∂P = 3 * ((t : ℝ) - s) ^ 2 := by
  simpa [Real.dist_eq] using (hB.hasLaw_sub t s).integral_sub_pow_four_gaussianReal

/-- The square of a Brownian increment minus the signed time difference has every finite $`L^p`
moment, in either time order. This expression is centered when $`s \le t`. -/
theorem memLp_sq_sub_sub (hB : IsPreBrownianReal B P) {s t : ℝ≥0} {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) p P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (hB.memLp_pow_sub s t 2 hp).sub (memLp_const _)

/-- The centered square of a Brownian increment has mean zero. -/
theorem integral_sq_sub_sub_eq_zero (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (B t ω - B s ω) ^ 2 - ((t : ℝ) - s) ∂P) = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [integral_sub (hB.integrable_pow_sub s t 2) (integrable_const _),
    hB.integral_sq_sub_of_le hst, integral_const]
  simp

/-- The second moment of a centered squared Brownian increment is twice the squared
length of its time interval. -/
theorem integral_sq_sq_sub_sub (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ^ 2 ∂P) =
      2 * ((t : ℝ) - s) ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h4i := hB.integrable_pow_sub s t 4
  have h2i := hB.integrable_pow_sub s t 2
  have hexp : ∀ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ^ 2 =
      (B t ω - B s ω) ^ 4 - 2 * ((t : ℝ) - s) * (B t ω - B s ω) ^ 2 +
        ((t : ℝ) - s) ^ 2 := fun ω ↦ by ring
  simp_rw [hexp]
  have hsub : Integrable (fun ω ↦ (B t ω - B s ω) ^ 4 -
      2 * ((t : ℝ) - s) * (B t ω - B s ω) ^ 2) P := by
    simpa only [Pi.sub_def] using h4i.sub (h2i.const_mul (2 * ((t : ℝ) - s)))
  rw [integral_add hsub (integrable_const _),
    integral_sub h4i (h2i.const_mul _), integral_const_mul,
    hB.integral_pow_four_sub s t, hB.integral_sq_sub_of_le hst, integral_const]
  simp only [smul_eq_mul, probReal_univ, one_mul]
  ring

end ProbabilityTheory.IsPreBrownianReal

namespace MeasureTheory.Adapted

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ}

/-- An adapted process whose values $`X(t)` have law $`N(0, t)` and whose increments $`X(t) - X(s)`,
$`s \le t`, are independent of $`\mathcal{F} s` is a pre-Brownian motion relative to {lean}`ℱ`. The
increment laws $`N(0, t - s)` and the start at $`0` follow and need not be assumed. -/
theorem isFilteredPreBrownianReal (hX : Adapted ℱ X)
    (hlaw : ∀ t, HasLaw (X t) (gaussianReal 0 t) P)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P) :
    IsFilteredPreBrownianReal ℱ X P := by
  have := (hlaw 0).isProbabilityMeasure
  exact ⟨(hX.hasIndepIncrements hindep).isPreBrownianReal_of_hasLaw hlaw, hX, hindep⟩

end MeasureTheory.Adapted
