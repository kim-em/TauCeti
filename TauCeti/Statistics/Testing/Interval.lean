/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Chord
public import TauCeti.Probability.Quantile.IntervalWeight
public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Testing.NeymanPearson
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformly most powerful interval tests

In a one-parameter exponential family
$`P_{\eta} = \operatorname{exponentialFamilyMeasure}(\nu, T, \eta)` with a real statistic $`T` that
is not $`\nu`-almost everywhere constant, fix two natural parameters $`\eta_1 < \eta_2` and a level
$`\alpha \in (0, 1)`. Consider testing $`\eta \le \eta_1 \lor \eta \ge \eta_2` against
$`\eta_1 < \eta < \eta_2`. The interval test
$`\operatorname{intervalTest}(T(x), c_1, c_2, \gamma_1, \gamma_2)`, which rejects when
$`c_1 < T < c_2` and randomizes at the endpoints, can be chosen of size exactly $`\alpha` at both
$`\eta_1` and $`\eta_2`, and it is then uniformly most powerful of level $`\alpha`.

The test is the interval weight of a window $`(a, a + \alpha)` of levels of the law $`\mu` of $`T`
under $`P_{\eta_1}`: its size at $`\eta_1` is the length $`\alpha` of the window, and its size at
$`\eta_2` is the average over the window of the increasing likelihood ratio
$`\exp ((\eta_2 - \eta_1) T)`, which the intermediate value theorem makes equal to its overall
average.

Optimality is the generalized Neyman–Pearson lemma with the two constraints at $`\eta_1` and
$`\eta_2`. At an alternative $`\eta_1 < \eta < \eta_2`, a positive combination of $`\exp(\eta_1(t))`
and $`\exp(\eta_2(t))` lies below $`\exp(\eta(t))` on $`[c_1, c_2]` and above it outside
$`(c_1, c_2)`, so the interval test maximizes the power at $`\eta` among tests of size at most
$`\alpha` at $`\eta_1` and $`\eta_2`. At a null parameter $`\eta < \eta_1` or $`\eta > \eta_2` the
roles of the three exponentials are exchanged: the complementary test maximizes the power at $`\eta`
among tests with the same sizes at $`\eta_1` and $`\eta_2`, and comparison with the constant test
$`1 - \alpha` gives the level.

## Main results

* {forward}`TauCeti.exists_intervalTest_integral_eq`: an interval test in $`T` of size exactly
  $`\alpha` at $`\eta_1` and at $`\eta_2`.
* {forward}`TauCeti.isUniformlyMostPowerfulTest_intervalTest`: every interval test with size
  $`\alpha` at $`\eta_1` and at $`\eta_2` is uniformly most powerful of level $`\alpha` for
  $`\eta \le \eta_1 \lor \eta \ge \eta_2` against $`\eta_1 < \eta < \eta_2`.
* {forward}`TauCeti.exists_ump_interval_test`: the uniformly most powerful interval test exists.

## References

* M. J. Schervish, _Theory of Statistics_, Springer (1995), Lemma 4.81 and Theorem 4.82.
* E. L. Lehmann and J. P. Romano, _Testing Statistical Hypotheses_, Section 3.7.

The construction follows the lean-CKSD project ({url}`https://github.com/bjbraams/lean-CKSD`), file
[CKSD/Inference/IntervalTestConstruction.lean](https://github.com/bjbraams/lean-CKSD/blob/HEAD/CKSD/Inference/IntervalTestConstruction.lean).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {T : X → ℝ}

omit [MeasurableSpace X] in
/-- If $`F \le G` on $`[c_1, c_2]` and $`G \le F` outside $`(c_1, c_2)`, an interval test is $`1`
where $`F < G` and $`0` where $`G < F`. -/
private lemma intervalTest_threshold {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (γ₁ γ₂ : ℝ) {F G : ℝ → ℝ}
    (hin : ∀ t, c₁ ≤ t → t ≤ c₂ → F t ≤ G t) (hout : ∀ t, t ≤ c₁ ∨ c₂ ≤ t → G t ≤ F t)
    (t : ℝ) :
    (F t < G t → intervalTest t c₁ c₂ γ₁ γ₂ = 1) ∧
      (G t < F t → intervalTest t c₁ c₂ γ₁ γ₂ = 0) := by
  refine ⟨fun h ↦ intervalTest_of_mem_Ioo ⟨?_, ?_⟩ _ _,
    fun h ↦ intervalTest_of_notMem_Ioo ?_ ?_ ?_ _ _⟩
  · by_contra h'
    exact (hout t (.inl (not_lt.1 h'))).not_gt h
  · by_contra h'
    exact (hout t (.inr (not_lt.1 h'))).not_gt h
  · exact fun h' ↦ (hin t h'.1.le h'.2.le).not_gt h
  · rintro rfl
    exact (hin t le_rfl hc).not_gt h
  · rintro rfl
    exact (hin t hc le_rfl).not_gt h

/-- $`w \le A^{-1} u - A^{-1} B v` is $`A w + B v \le u`, for $`A > 0`. -/
private lemma le_inv_mul_add_iff {A B u v w : ℝ} (hA : 0 < A) :
    w ≤ A⁻¹ * u + -(A⁻¹ * B) * v ↔ A * w + B * v ≤ u := by
  rw [show A⁻¹ * u + -(A⁻¹ * B) * v = A⁻¹ * (u - B * v) by ring, le_inv_mul_iff₀ hA]
  constructor <;> intro h <;> linarith

/-- $`A^{-1} u - A^{-1} B v \le w` is $`u \le A w + B v`, for $`A > 0`. -/
private lemma inv_mul_add_le_iff {A B u v w : ℝ} (hA : 0 < A) :
    A⁻¹ * u + -(A⁻¹ * B) * v ≤ w ↔ u ≤ A * w + B * v := by
  rw [show A⁻¹ * u + -(A⁻¹ * B) * v = A⁻¹ * (u - B * v) by ring, inv_mul_le_iff₀ hA]
  constructor <;> intro h <;> linarith

/-- *Power at an alternative.* Let {lean}`φ` be $`1` where $`\exp(\eta(T))` exceeds the nonnegative
combination {lean}`fun x => k₁ * exp (η₁ * T x) + k₂ * exp (η₂ * T x)` and $`0` where it falls
below. Every test {lean}`ψ` whose power at {lean}`η₁` and at {lean}`η₂` is at most that of {lean}`φ`
has power at most that of {lean}`φ` at {lean}`η`. -/
private lemma integral_le_of_threshold_alternative [NeZero ν] {η₁ η₂ η : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T)
    {φ ψ : X → ℝ} (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ) {k₁ k₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hthr : ∀ x, (k₁ * exp (η₁ * T x) + k₂ * exp (η₂ * T x) < exp (η * T x) → φ x = 1) ∧
      (exp (η * T x) < k₁ * exp (η₁ * T x) + k₂ * exp (η₂ * T x) → φ x = 0))
    (h₁ : ∫ x, ψ x ∂exponentialFamilyMeasure ν T η₁ ≤ ∫ x, φ x ∂exponentialFamilyMeasure ν T η₁)
    (h₂ : ∫ x, ψ x ∂exponentialFamilyMeasure ν T η₂ ≤ ∫ x, φ x ∂exponentialFamilyMeasure ν T η₂) :
    ∫ x, ψ x ∂exponentialFamilyMeasure ν T η ≤ ∫ x, φ x ∂exponentialFamilyMeasure ν T η := by
  by_cases hη : η ∈ naturalParameterSpace ν T
  swap
  · simp only [exponentialFamilyMeasure_of_notMem hη, integral_zero_measure, le_refl]
  have e₁ := integrable_exp_mul_of_mem_naturalParameterSpace hη₁
  have e₂ := integrable_exp_mul_of_mem_naturalParameterSpace hη₂
  simp only [integral_exponentialFamilyMeasure_eq_div_mgf] at h₁ h₂ ⊢
  rw [div_le_div_iff_of_pos_right (mgf_pos_iff.2 e₁)] at h₁
  rw [div_le_div_iff_of_pos_right (mgf_pos_iff.2 e₂)] at h₂
  refine div_le_div_of_nonneg_right ?_ mgf_nonneg
  refine integral_le_of_generalized_neyman_pearson ν (fun x ↦ exp (η * T x))
    ![fun x ↦ exp (η₁ * T x), fun x ↦ exp (η₂ * T x)] ![k₁, k₂]
    (integrable_exp_mul_of_mem_naturalParameterSpace hη)
    (fun i ↦ by fin_cases i; exacts [e₁, e₂]) φ ψ
    (fun i ↦ by fin_cases i; exacts [hφ.integrable_mul e₁, hφ.integrable_mul e₂]) hψ
    (ae_of_all _ fun x ↦ by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hthr x) ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hk₁) (mul_le_mul_of_nonneg_left h₂ hk₂)

/-- *Power at a null parameter.* Let {lean}`φ` be a test of size {lean}`α` at {lean}`η₁` and at
{lean}`η₂` that is $`0` where $`\exp(\eta(T))` exceeds the combination
{lean}`fun x => k₁ * exp (η₁ * T x) + k₂ * exp (η₂ * T x)` and $`1` where it falls below. Then the
power of {lean}`φ` at {lean}`η` is at most {lean}`α`. -/
private lemma integral_le_of_threshold_null [NeZero ν] {η₁ η₂ η α : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T)
    {φ : X → ℝ} (hφ : IsStatisticalTest φ) (hα : α ∈ Icc (0 : ℝ) 1) {k₁ k₂ : ℝ}
    (hthr : ∀ x, (k₁ * exp (η₁ * T x) + k₂ * exp (η₂ * T x) < exp (η * T x) → φ x = 0) ∧
      (exp (η * T x) < k₁ * exp (η₁ * T x) + k₂ * exp (η₂ * T x) → φ x = 1))
    (h₁ : ∫ x, φ x ∂exponentialFamilyMeasure ν T η₁ = α)
    (h₂ : ∫ x, φ x ∂exponentialFamilyMeasure ν T η₂ = α) :
    ∫ x, φ x ∂exponentialFamilyMeasure ν T η ≤ α := by
  by_cases hη : η ∈ naturalParameterSpace ν T
  swap
  · rw [exponentialFamilyMeasure_of_notMem hη, integral_zero_measure]
    exact hα.1
  have e₁ := integrable_exp_mul_of_mem_naturalParameterSpace hη₁
  have e₂ := integrable_exp_mul_of_mem_naturalParameterSpace hη₂
  have e := integrable_exp_mul_of_mem_naturalParameterSpace hη
  have hZ : 0 < mgf T ν η := mgf_pos_iff.2 e
  simp only [integral_exponentialFamilyMeasure_eq_div_mgf] at h₁ h₂ ⊢
  rw [div_eq_iff (mgf_pos_iff.2 e₁).ne'] at h₁
  rw [div_eq_iff (mgf_pos_iff.2 e₂).ne'] at h₂
  rw [div_le_iff₀ hZ]
  -- The integrals of the complementary test `1 - φ` against the three weights.
  have hsub {f : X → ℝ} (hf : Integrable f ν) :
      ∫ x, (1 - φ x) * f x ∂ν = ∫ x, f x ∂ν - ∫ x, φ x * f x ∂ν := by
    simp_rw [sub_mul, one_mul]
    exact integral_sub hf (hφ.integrable_mul hf)
  -- The complementary test is at least as powerful at `η` as the constant test `1 - α`.
  have hNP := integral_le_of_generalized_neyman_pearson ν (fun x ↦ exp (η * T x))
    ![fun x ↦ exp (η₁ * T x), fun x ↦ exp (η₂ * T x)] ![k₁, k₂] e
    (fun i ↦ by fin_cases i; exacts [e₁, e₂]) (fun x ↦ 1 - φ x) (fun _ ↦ 1 - α)
    (fun i ↦ by fin_cases i; exacts [hφ.one_sub.integrable_mul e₁, hφ.one_sub.integrable_mul e₂])
    (IsStatisticalTest.const ⟨by linarith [hα.2], by linarith [hα.1]⟩)
    (ae_of_all _ fun x ↦ by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h ↦ by rw [(hthr x).1 h, sub_zero], fun h ↦ by rw [(hthr x).2 h, sub_self]⟩)
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        integral_const_mul, hsub e₁, hsub e₂, h₁, h₂]
      exact le_of_eq (by simp only [mgf]; ring))
  rw [integral_const_mul, hsub e] at hNP
  simp only [mgf] at hZ ⊢
  linarith

omit [MeasurableSpace X] in
/-- A weight equal to $`1` on $`(c_1, c_2)` and to $`0` outside $`[c_1, c_2]` is the interval test
with its own endpoint values as randomizations. -/
private lemma intervalTest_eq_of_weight {w : ℝ → ℝ} {c₁ c₂ : ℝ} (hw1 : ∀ t ∈ Ioo c₁ c₂, w t = 1)
    (hw0 : ∀ t ∉ Icc c₁ c₂, w t = 0) (t : ℝ) : intervalTest t c₁ c₂ (w c₁) (w c₂) = w t := by
  by_cases h : t ∈ Ioo c₁ c₂
  · rw [intervalTest_of_mem_Ioo h, hw1 t h]
  by_cases h₁ : t = c₁
  · rw [h₁, intervalTest_left]
  by_cases h₂ : t = c₂
  · rw [h₂, intervalTest_right_of_ne (h₂ ▸ h₁)]
  rw [intervalTest_of_notMem_Ioo h h₁ h₂,
    hw0 t fun ht ↦ h ⟨lt_of_le_of_ne ht.1 (Ne.symm h₁), lt_of_le_of_ne ht.2 h₂⟩]

/-- *Interval tests of prescribed size at two parameters.* For a measurable real statistic {lean}`T`
that is not {lean}`ν`-almost everywhere constant, natural parameters $`\eta_1 < \eta_2` and
$`0 < \alpha < 1`, some interval test
$`\operatorname{intervalTest}(T(x), c_1, c_2, \gamma_1, \gamma_2)` with $`c_1 \le c_2` and
randomizations in $`[0, 1]` has size exactly {lean}`α` under both $`P_{\eta_1}` and $`P_{\eta_2}`.
-/
theorem exists_intervalTest_integral_eq (ν : Measure X) (T : X → ℝ) (hT : Measurable T)
    (hnc : ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, T x = c) {η₁ η₂ : ℝ} (hη₁ : η₁ ∈ naturalParameterSpace ν T)
    (hη₂ : η₂ ∈ naturalParameterSpace ν T) (hη : η₁ < η₂) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    ∃ c₁ c₂ γ₁ γ₂ : ℝ, c₁ ≤ c₂ ∧ γ₁ ∈ Icc 0 1 ∧ γ₂ ∈ Icc 0 1 ∧
      ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₁ = α ∧
      ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ = α := by
  have : NeZero ν := ⟨fun h ↦ hnc 0 (by simp [h])⟩
  have : IsProbabilityMeasure (exponentialFamilyMeasure ν T η₁) :=
    isProbabilityMeasure_exponentialFamilyMeasure hη₁
  -- `μ` is the law of `T` under `P_{η₁}`, and `exp ((η₂ - η₁) t)` the likelihood ratio.
  set μ := (exponentialFamilyMeasure ν T η₁).map T
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 ‹_›
  have hmap {f : ℝ → ℝ} (hf : Measurable f) :
      ∫ x, f (T x) ∂exponentialFamilyMeasure ν T η₁ = ∫ t, f t ∂μ :=
    (integral_map hT.aemeasurable hf.aestronglyMeasurable).symm
  have hμ : ∀ c, ¬ ∀ᵐ t ∂μ, t = c := fun c h ↦ by
    rw [ae_map_iff hT.aemeasurable measurableSet_eq, exponentialFamilyMeasure_def] at h
    exact hnc c ((absolutelyContinuous_tilted (mem_naturalParameterSpace.1 hη₁)).ae_le h)
  have hh : StrictMono fun t : ℝ ↦ exp ((η₂ - η₁) * t) := fun s t hst ↦
    exp_lt_exp.2 (mul_lt_mul_of_pos_left hst (sub_pos.2 hη))
  have hiP : Integrable (fun x ↦ exp ((η₂ - η₁) * T x)) (exponentialFamilyMeasure ν T η₁) := by
    simpa only [Real.inner_apply, mul_comm] using
      integrable_exp_inner_sub_exponentialFamilyMeasure hη₁ hη₂
  have hi : Integrable (fun t ↦ exp ((η₂ - η₁) * t)) μ :=
    (integrable_map_measure (by fun_prop) hT.aemeasurable).2 hiP
  -- A window of levels with the right average, and its interval weight.
  obtain ⟨a, ha₀, ha₁, hwin⟩ := μ.exists_setIntegral_Ioo_add_quantile_eq_mul hμ hh hi hα.1 hα.2
  obtain ⟨w, hwm, hw01, hw1, hw0, hwint⟩ :=
    μ.exists_integral_mul_eq_setIntegral_Ioo_quantile ha₀ (le_add_of_nonneg_right hα.1.le) ha₁
  set c₁ := μ.quantile a
  set c₂ := μ.quantile (a + α)
  have hc : c₁ ≤ c₂ := Measure.monotoneOn_quantile μ ⟨ha₀, by linarith [hα.1]⟩
    ⟨by linarith [hα.1], ha₁⟩ (by linarith [hα.1])
  have hw := intervalTest_eq_of_weight hw1 hw0
  refine ⟨c₁, c₂, w c₁, w c₂, hc, hw01 _, hw01 _, ?_, ?_⟩
  · simp_rw [hw]
    have h1 := hwint (fun _ ↦ 1) (integrable_const 1)
    simp only [one_mul] at h1
    rw [hmap hwm, h1, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [hα.1]),
      smul_eq_mul, mul_one, add_sub_cancel_left]
  · -- The size at `η₂` is the average of the likelihood ratio over the window.
    simp_rw [hw]
    have hZ : 0 < ∫ x, exp ((η₂ - η₁) * T x) ∂exponentialFamilyMeasure ν T η₁ :=
      integral_exp_pos hiP
    rw [exponentialFamilyMeasure_eq_tilted hη₁ η₂, integral_tilted]
    simp_rw [Real.inner_apply, smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div, div_eq_iff hZ.ne', hmap (f := fun t ↦ exp ((η₂ - η₁) * t) * w t)
      (by fun_prop), hwint _ hi, hwin, hmap (f := fun t ↦ exp ((η₂ - η₁) * t)) (by fun_prop)]

/-- An interval test of size {lean}`α` at $`\eta_1 < \eta_2` has power at most {lean}`α` at every
$`\theta < \eta_1`: there $`\exp(\eta_1(t))` is the middle exponential. -/
private lemma integral_intervalTest_le_of_lt [NeZero ν] {η₁ η₂ α c₁ c₂ γ₁ γ₂ θ : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T) (hη : η₁ < η₂)
    (hc : c₁ ≤ c₂) (hφ : IsStatisticalTest fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂)
    (hα : α ∈ Icc (0 : ℝ) 1)
    (h₁ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₁ = α)
    (h₂ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ = α)
    (hθ : θ < η₁) : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T θ ≤ α := by
  obtain ⟨A, B, hA, -, hk⟩ := Real.exists_chord_mul_exp_add_mul_exp hθ hη hc
  refine integral_le_of_threshold_null hη₁ hη₂ hφ hα (k₁ := A⁻¹) (k₂ := -(A⁻¹ * B))
    (fun x ↦ ?_) h₁ h₂
  exact (intervalTest_threshold hc γ₁ γ₂ (F := fun t ↦ exp (θ * t))
    (G := fun t ↦ A⁻¹ * exp (η₁ * t) + -(A⁻¹ * B) * exp (η₂ * t))
    (fun t h₁ h₂ ↦ (le_inv_mul_add_iff hA).2 ((hk t).1 h₁ h₂))
    (fun t h ↦ (inv_mul_add_le_iff hA).2 ((hk t).2 h)) (T x)).symm

/-- An interval test of size {lean}`α` at $`\eta_1 < \eta_2` has power at most {lean}`α` at every
$`\theta > \eta_2`: there $`\exp(\eta_2(t))` is the middle exponential. -/
private lemma integral_intervalTest_le_of_gt [NeZero ν] {η₁ η₂ α c₁ c₂ γ₁ γ₂ θ : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T) (hη : η₁ < η₂)
    (hc : c₁ ≤ c₂) (hφ : IsStatisticalTest fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂)
    (hα : α ∈ Icc (0 : ℝ) 1)
    (h₁ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₁ = α)
    (h₂ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ = α)
    (hθ : η₂ < θ) : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T θ ≤ α := by
  obtain ⟨A, B, -, hB, hk⟩ := Real.exists_chord_mul_exp_add_mul_exp hη hθ hc
  refine integral_le_of_threshold_null hη₁ hη₂ hφ hα (k₁ := -(B⁻¹ * A)) (k₂ := B⁻¹)
    (fun x ↦ ?_) h₁ h₂
  have hG (t : ℝ) : -(B⁻¹ * A) * exp (η₁ * t) + B⁻¹ * exp (η₂ * t) =
      B⁻¹ * exp (η₂ * t) + -(B⁻¹ * A) * exp (η₁ * t) := add_comm _ _
  simp only [hG]
  exact (intervalTest_threshold hc γ₁ γ₂ (F := fun t ↦ exp (θ * t))
    (G := fun t ↦ B⁻¹ * exp (η₂ * t) + -(B⁻¹ * A) * exp (η₁ * t))
    (fun t h₁ h₂ ↦ (le_inv_mul_add_iff hB).2 (by linarith [(hk t).1 h₁ h₂]))
    (fun t h ↦ (inv_mul_add_le_iff hB).2 (by linarith [(hk t).2 h])) (T x)).symm

/-- *Interval tests are uniformly most powerful.* In the one-parameter exponential family
$`P_{\eta} = \operatorname{exponentialFamilyMeasure}(\nu, T, \eta)`, with parameters ranging over
any set {lean}`U` of reals, let $`\eta_1 < \eta_2` be natural parameters in {lean}`U`. An interval
test $`\operatorname{intervalTest}(T(x), c_1, c_2, \gamma_1, \gamma_2)` with $`c_1 \le c_2` and
randomizations in $`[0, 1]`, of size {lean}`α` at {lean}`η₁` and at {lean}`η₂`, is uniformly most
powerful of level {lean}`α` for $`\eta \le \eta_1 \lor \eta \ge \eta_2` against
$`\eta_1 < \eta < \eta_2`. -/
theorem isUniformlyMostPowerfulTest_intervalTest (ν : Measure X) (T : X → ℝ)
    (hT : Measurable T) (U : Set ℝ) (η₁ η₂ : U) (hη₁ : (η₁ : ℝ) ∈ naturalParameterSpace ν T)
    (hη₂ : (η₂ : ℝ) ∈ naturalParameterSpace ν T) (hη : (η₁ : ℝ) < η₂) {α c₁ c₂ γ₁ γ₂ : ℝ}
    (hc : c₁ ≤ c₂) (hγ₁ : γ₁ ∈ Icc 0 1) (hγ₂ : γ₂ ∈ Icc 0 1) :
    let P := fun η : U ↦ exponentialFamilyMeasure ν T η.val
    testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₁ = α →
      testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₂ = α →
        IsUniformlyMostPowerfulTest P {η | η.val ≤ η₁.val ∨ η₂.val ≤ η.val}
          {η | η₁.val < η.val ∧ η.val < η₂.val} α (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) := by
  intro P h₁ h₂
  have hφ : IsStatisticalTest fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂ :=
    isStatisticalTest_intervalTest hT c₁ c₂ hγ₁ hγ₂
  rcases eq_zero_or_neZero ν with rfl | hν
  · -- For the zero reference measure every power vanishes.
    have hP (η : U) : P η = 0 := exponentialFamilyMeasure_zero_measure T η.val
    simp only [testPower_def, hP, integral_zero_measure] at h₁
    subst h₁
    exact .mk (.mk hφ fun θ _ ↦ by simp [testPower_def, hP]) fun ψ _ θ _ ↦ by
      simp [testPower_def, hP]
  have : IsProbabilityMeasure (P η₁) := isProbabilityMeasure_exponentialFamilyMeasure hη₁
  rw [testPower_def] at h₁ h₂
  have hα : α ∈ Icc (0 : ℝ) 1 := h₁ ▸ hφ.integral_mem_Icc _
  refine .mk (.mk hφ fun θ hθ ↦ ?_) fun ψ hψ θ hθ ↦ ?_
  · rw [testPower_def]
    rcases hθ with hθ | hθ
    · rcases hθ.lt_or_eq with hθ | hθ
      · exact integral_intervalTest_le_of_lt hη₁ hη₂ hη hc hφ hα h₁ h₂ hθ
      · rw [Subtype.ext hθ, h₁]
    · rcases hθ.lt_or_eq with hθ | hθ
      · exact integral_intervalTest_le_of_gt hη₁ hη₂ hη hc hφ hα h₁ h₂ hθ
      · rw [← Subtype.ext hθ, h₂]
  · -- At an alternative, `exp (η t)` is the middle exponential.
    rw [testPower_def, testPower_def]
    obtain ⟨A, B, hA, hB, hk⟩ := Real.exists_chord_mul_exp_add_mul_exp hθ.1 hθ.2 hc
    refine integral_le_of_threshold_alternative hη₁ hη₂ hφ hψ.isStatisticalTest hA.le hB.le
      (fun x ↦ intervalTest_threshold hc γ₁ γ₂ (fun t h₁ h₂ ↦ (hk t).1 h₁ h₂)
        (fun t h ↦ (hk t).2 h) (T x)) ?_ ?_
    · rw [h₁]
      simpa only [testPower_def] using hψ.testPower_le (.inl le_rfl)
    · rw [h₂]
      simpa only [testPower_def] using hψ.testPower_le (.inr le_rfl)

/-- *The uniformly most powerful interval test.* In the one-parameter exponential family
$`P_{\eta} = \operatorname{exponentialFamilyMeasure}(\nu, T, \eta)` of a measurable real statistic
{lean}`T` that is not {lean}`ν`-almost everywhere constant, with parameters ranging over any set
{lean}`U` of reals, let $`\eta_1 < \eta_2` be natural parameters in {lean}`U` and $`0 < \alpha < 1`.
Some interval test in {lean}`T` has size exactly {lean}`α` at {lean}`η₁` and at {lean}`η₂` and is
uniformly most powerful of level {lean}`α` for $`\eta \le \eta_1 \lor \eta \ge \eta_2` against
$`\eta_1 < \eta < \eta_2`. -/
theorem exists_ump_interval_test (ν : Measure X) (T : X → ℝ) (hT : Measurable T)
    (hnc : ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, T x = c) (U : Set ℝ) (η₁ η₂ : U)
    (hη₁ : (η₁ : ℝ) ∈ naturalParameterSpace ν T) (hη₂ : (η₂ : ℝ) ∈ naturalParameterSpace ν T)
    (hη : (η₁ : ℝ) < η₂) (α : ℝ) (hα : α ∈ Ioo 0 1) :
    let P := fun η : U ↦ exponentialFamilyMeasure ν T η.val
    ∃ c₁ c₂ γ₁ γ₂ : ℝ, c₁ ≤ c₂ ∧ γ₁ ∈ Icc 0 1 ∧ γ₂ ∈ Icc 0 1 ∧
      testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₁ = α ∧
      testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₂ = α ∧
      IsUniformlyMostPowerfulTest P {η | η.val ≤ η₁.val ∨ η₂.val ≤ η.val}
        {η | η₁.val < η.val ∧ η.val < η₂.val} α (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) := by
  intro P
  obtain ⟨c₁, c₂, γ₁, γ₂, hc, hγ₁, hγ₂, h₁, h₂⟩ :=
    exists_intervalTest_integral_eq ν T hT hnc hη₁ hη₂ hη hα
  have h₁' : testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₁ = α := by
    rw [testPower_def]; exact h₁
  have h₂' : testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₂ = α := by
    rw [testPower_def]; exact h₂
  exact ⟨c₁, c₂, γ₁, γ₂, hc, hγ₁, hγ₂, h₁', h₂',
    isUniformlyMostPowerfulTest_intervalTest ν T hT U η₁ η₂ hη₁ hη₂ hη hc hγ₁ hγ₂ h₁' h₂'⟩

end TauCeti
