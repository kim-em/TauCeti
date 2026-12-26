/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.Margin
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.RandomizedSmoothing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The certified radius of a smoothed classifier

A _base classifier_ is a measurable map $`C : E \to \iota` to a type of classes. Under Gaussian
input noise of scale $`\sigma`, its _class probabilities_ at $`x` are
$`\operatorname{classProb}(\sigma, C, c, x) = \gamma(\{z \mid C(x + \sigma \cdot z) = c\})`, where
$`\gamma = \operatorname{stdGaussian}(E)`; they are the smoothings of the indicators of the decision
regions {forward_lean}`C ⁻¹' {c}`. The _smoothed classifier_ predicts a class of largest
probability. It is _certified at $`x` with class $`A` and radius $`R`_,
$`\operatorname{SmoothCertified}(\sigma, C, x, A, R)`, when every class $`c \ne A` has strictly
smaller probability than $`A` at every point of the open ball of radius $`R` about $`x`; the
smoothed prediction is then $`A` throughout that ball. This is the certificate
{name}`TauCeti.CertifiedOn` of the class probabilities, read as logits, on that ball.

The main result is the certified radius of Cohen, Rosenfeld and Kolter. Write $`\Phi` for the
standard Gaussian cdf, $`\Phi^{-1}` for its quantile and $`P_c(x)` for
$`\operatorname{classProb}(\sigma, C, c, x)`. If $`\mathit{pA} \le P_A(x)` and
$`P_c(x) \le \mathit{pB}` for every $`c \ne A`, with $`\mathit{pA}, \mathit{pB} \in (0, 1)`, then
the smoothed classifier is certified at $`x` with class $`A` and radius
$`(\sigma / 2)(\Phi^{-1}(\mathit{pA}) - \Phi^{-1}(\mathit{pB}))`. No hypothesis on the true
probabilities beyond these bounds is needed. The proof applies the Gaussian shift inequality, in the
form for smoothings, to the indicators of {forward_lean}`C ⁻¹' {A}` and {forward_lean}`C ⁻¹' {c}`.
Since two distinct classes have total probability at most one, a lower bound $`\mathit{pA}` alone
certifies the radius $`\sigma \Phi^{-1}(\mathit{pA})`; this is the one-sided form used with a Monte
Carlo lower confidence bound for $`P_A(x)`.

## Main definitions

* {forward}`TauCeti.Probability.RandomizedSmoothing.classProb`: the class probabilities under
  Gaussian noise.
* {forward}`TauCeti.Probability.RandomizedSmoothing.SmoothCertified`: certification of the smoothed
  classifier on an open ball.

## Main results

* {forward}`TauCeti.Probability.RandomizedSmoothing.classProb_eq_smooth`: class probabilities are
  smoothings of indicators.
* {forward}`TauCeti.Probability.RandomizedSmoothing.sum_classProb`: over finitely many classes, the
  class probabilities sum to one.
* {forward}`TauCeti.Probability.RandomizedSmoothing.smoothCertified_of_bounds`: Cohen's certified
  radius.
* {forward}`TauCeti.Probability.RandomizedSmoothing.smoothCertified_of_lower_bound`: the one-sided
  radius.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Theorem 1 with its proof in Appendix A.
* A prior formalization of this radius over {forward_lean}`EuclideanSpace ℝ (Fin (n + 1))` is in
  lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  the file LeanMlir/Proofs/Certificates/Smoothing/Gaussian.lean, BSD-3 licensed).
-/

public section

noncomputable section

open Metric MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] {ι : Type*}

/-! ### Class probabilities and certification -/

/-- The probability that the base classifier {lean}`C` returns the class {lean}`c` at the noisy
input $`x + \sigma \cdot z`, where $`z` has standard Gaussian law. -/
def classProb (σ : ℝ) (C : E → ι) (c : ι) (x : E) : ℝ :=
  (stdGaussian E).real {z | C (x + σ • z) = c}

/-- The probability defining a class probability. -/
theorem classProb_def (σ : ℝ) (C : E → ι) (c : ι) (x : E) :
    classProb σ C c x = (stdGaussian E).real {z | C (x + σ • z) = c} := (rfl)

/-- Class probabilities are nonnegative. -/
theorem classProb_nonneg (σ : ℝ) (C : E → ι) (c : ι) (x : E) : 0 ≤ classProb σ C c x :=
  measureReal_nonneg

/-- The smoothed classifier is _certified at {lean}`x` with class {lean}`A` and radius {lean}`R`_
when, at every point of the open ball of radius {lean}`R` about {lean}`x`, every class other than
{lean}`A` has strictly smaller probability than {lean}`A` under Gaussian noise of scale {lean}`σ`:
the class probabilities, read as logits, are certified on that ball with class {lean}`A`. -/
def SmoothCertified (σ : ℝ) (C : E → ι) (x : E) (A : ι) (R : ℝ) : Prop :=
  CertifiedOn (fun y c => classProb σ C c y) (ball x R) A

variable {σ : ℝ} {C : E → ι} {x : E} {A : ι} {R R' : ℝ}

/-- Certification is the certificate of the class probabilities on the open ball. -/
theorem smoothCertified_iff_certifiedOn :
    SmoothCertified σ C x A R ↔ CertifiedOn (fun y c => classProb σ C c y) (ball x R) A :=
  Iff.rfl

/-- Certification compares the class probabilities at every translate $`x + \delta` with
$`\|\delta\| < R`. -/
theorem smoothCertified_iff :
    SmoothCertified σ C x A R ↔
      ∀ δ : E, ‖δ‖ < R → ∀ c, c ≠ A → classProb σ C c (x + δ) < classProb σ C A (x + δ) := by
  rw [smoothCertified_iff_certifiedOn, certifiedOn_iff]
  constructor
  · intro h δ hδ
    exact h (x + δ) (by simpa [mem_ball, dist_eq_norm] using hδ)
  · intro h y hy
    simpa using h (y - x) (by rwa [mem_ball, dist_eq_norm] at hy)

/-- Certification is antitone in the radius. -/
theorem SmoothCertified.mono (h : SmoothCertified σ C x A R) (hR : R' ≤ R) :
    SmoothCertified σ C x A R' :=
  CertifiedOn.mono h (ball_subset_ball hR)

/-- Every nonpositive radius is certified, since the open ball is then empty. -/
theorem smoothCertified_of_nonpos (hR : R ≤ 0) : SmoothCertified σ C x A R := by
  rw [smoothCertified_iff_certifiedOn, ball_eq_empty.2 hR]
  exact certifiedOn_empty _ _

/-- At a positive certified radius, the certified class is strictly the most probable at the
centre. -/
theorem SmoothCertified.classProb_lt (h : SmoothCertified σ C x A R) (hR : 0 < R) {c : ι}
    (hc : c ≠ A) : classProb σ C c x < classProb σ C A x :=
  CertifiedOn.lt_of_ball h hR hc

/-- With at most one class, certification holds at every radius. -/
theorem smoothCertified_of_subsingleton [Subsingleton ι] : SmoothCertified σ C x A R :=
  smoothCertified_iff.2 fun _ _ c hc => absurd (Subsingleton.elim c A) hc

/-- Class probabilities are at most one. -/
theorem classProb_le_one (σ : ℝ) (C : E → ι) (c : ι) (x : E) : classProb σ C c x ≤ 1 :=
  measureReal_le_one

/-- A constant classifier returns its class with probability one. -/
@[simp]
theorem classProb_const_self (σ : ℝ) (a : ι) (x : E) : classProb σ (fun _ => a) a x = 1 := by
  simp [classProb_def]

/-- A constant classifier returns every other class with probability zero. -/
@[simp]
theorem classProb_const_of_ne (σ : ℝ) {a c : ι} (h : a ≠ c) (x : E) :
    classProb σ (fun _ => a) c x = 0 := by
  simp [classProb_def, h]

/-- A constant classifier is certified with its class at every radius. -/
theorem smoothCertified_const : SmoothCertified σ (fun _ => A) x A R :=
  smoothCertified_iff.2 fun _ _ c hc => by simp [Ne.symm hc]

variable [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- A class probability is the smoothing of the indicator of the decision region of the class. -/
theorem classProb_eq_smooth (hC : Measurable C) (σ : ℝ) (c : ι) (x : E) :
    classProb σ C c x = smooth σ ((C ⁻¹' {c}).indicator 1) x := by
  have hs : MeasurableSet {z : E | C (x + σ • z) = c} :=
    (hC.comp (by fun_prop)) (measurableSet_singleton c)
  rw [classProb_def, smooth_def, ← integral_indicator_one hs]
  -- The event is the preimage of the decision region under `z ↦ x + σ • z`.
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases h : C (x + σ • z) = c <;> simp [h]

/-- Over finitely many classes, the class probabilities of a measurable classifier sum to one. -/
theorem sum_classProb [Fintype ι] (hC : Measurable C) (σ : ℝ) (x : E) :
    ∑ c, classProb σ C c x = 1 := by
  have hg : Measurable fun z => C (x + σ • z) := hC.comp (by fun_prop)
  have : IsProbabilityMeasure ((stdGaussian E).map fun z => C (x + σ • z)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have h : ∀ c, classProb σ C c x = ((stdGaussian E).map fun z => C (x + σ • z)).real {c} :=
    fun c => (map_measureReal_apply hg (measurableSet_singleton c)).symm
  simp_rw [h, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Two distinct classes have total probability at most one. -/
theorem classProb_add_classProb_le_one (hC : Measurable C) (σ : ℝ) {c a : ι} (hca : c ≠ a)
    (x : E) : classProb σ C c x + classProb σ C a x ≤ 1 := by
  have hdisj : Disjoint {z | C (x + σ • z) = c} {z | C (x + σ • z) = a} :=
    disjoint_left.2 fun _ hc ha => hca ((Eq.symm hc).trans ha)
  rw [classProb_def, classProb_def,
    ← measureReal_union hdisj ((hC.comp (by fun_prop)) (measurableSet_singleton a))]
  exact measureReal_le_one

/-- A class other than {lean}`a` has probability at most one minus the probability of {lean}`a`. -/
theorem classProb_le_one_sub (hC : Measurable C) (σ : ℝ) {c a : ι} (hca : c ≠ a) (x : E) :
    classProb σ C c x ≤ 1 - classProb σ C a x := by
  linarith [classProb_add_classProb_le_one hC σ hca x]

/-! ### The certified radius -/

/-- *Cohen's certified radius.* If the class probability of {lean}`A` at {lean}`x` is at least
{lean}`pA` and every other class has probability at most {lean}`pB` at {lean}`x`, with
$`\mathit{pA}, \mathit{pB} \in (0, 1)`, then the smoothed classifier is certified at {lean}`x` with
class {lean}`A` and radius $`(\sigma / 2)(\Phi^{-1}(\mathit{pA}) - \Phi^{-1}(\mathit{pB}))`, where
$`\Phi^{-1}` is the standard Gaussian quantile. -/
theorem smoothCertified_of_bounds (hσ : 0 ≤ σ) (hC : Measurable C) {pA pB : ℝ}
    (hpA : pA ∈ Ioo 0 1) (hpB : pB ∈ Ioo 0 1) (hA : pA ≤ classProb σ C A x)
    (hB : ∀ c, c ≠ A → classProb σ C c x ≤ pB) :
    SmoothCertified σ C x A
      (σ / 2 * ((gaussianReal 0 1).quantile pA - (gaussianReal 0 1).quantile pB)) := by
  rcases hσ.eq_or_lt with rfl | hσ
  · exact smoothCertified_of_nonpos (by simp)
  refine smoothCertified_iff.2 fun δ hδ c hc => ?_
  set a := (gaussianReal 0 1).quantile pA
  set b := (gaussianReal 0 1).quantile pB
  have hind : ∀ d : ι, (∀ z, 0 ≤ (C ⁻¹' {d}).indicator (1 : E → ℝ) z) ∧
      ∀ z, (C ⁻¹' {d}).indicator (1 : E → ℝ) z ≤ 1 := fun d =>
    ⟨fun z => indicator_nonneg (fun _ _ => zero_le_one) z,
      fun z => indicator_le_self' (fun _ _ => zero_le_one) z⟩
  -- The shift inequality moves the lower bound for `A` down, and the upper bound for `c` up,
  -- by `‖δ‖ / σ` on the probit scale.
  have hlow := cdf_gaussianReal_sub_norm_div_le_smooth_add (hind A).1 (hind A).2 hσ.ne' (x := x)
    (t := a) (by rwa [cdf_quantile_gaussianReal 0 one_ne_zero hpA, ← classProb_eq_smooth hC]) δ
  have hup := smooth_add_le_cdf_gaussianReal_add_norm_div (hind c).1 (hind c).2 hσ.ne' (x := x)
    (t := b) (by rw [cdf_quantile_gaussianReal 0 one_ne_zero hpB, ← classProb_eq_smooth hC]
                 exact hB c hc) δ
  rw [← classProb_eq_smooth hC, abs_of_pos hσ] at hlow hup
  -- Below the radius the two shifted bounds are still strictly ordered.
  have hgap : b + ‖δ‖ / σ < a - ‖δ‖ / σ := by
    have : 2 * ‖δ‖ < σ * (a - b) := by linarith
    have : 2 * (‖δ‖ / σ) < a - b := by rw [← mul_div_assoc, div_lt_iff₀ hσ]; linarith
    linarith
  exact hup.trans_lt ((strictMono_cdf_gaussianReal 0 one_ne_zero hgap).trans_le hlow)

/-- *The one-sided certified radius.* If the class probability of {lean}`A` at {lean}`x` is at least
{lean}`pA ∈ Ioo 0 1`, then the smoothed classifier is certified at {lean}`x` with class {lean}`A`
and radius $`\sigma \Phi^{-1}(\mathit{pA})`. This radius is positive exactly when $`\sigma > 0` and
{lean}`pA > 1 / 2`. -/
theorem smoothCertified_of_lower_bound (hσ : 0 ≤ σ) (hC : Measurable C) {pA : ℝ}
    (hpA : pA ∈ Ioo 0 1) (hA : pA ≤ classProb σ C A x) :
    SmoothCertified σ C x A (σ * (gaussianReal 0 1).quantile pA) := by
  have h := smoothCertified_of_bounds (pB := 1 - pA) hσ hC hpA
    ⟨by linarith [hpA.2], by linarith [hpA.1]⟩ hA
    fun c hc => (classProb_le_one_sub hC σ hc x).trans (by linarith)
  rw [quantile_gaussianReal_one_sub 0 1 hpA] at h
  convert h using 1
  ring

end TauCeti.Probability.RandomizedSmoothing
