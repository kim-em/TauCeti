/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.InfinitelyDivisible.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Stable laws

A probability law $`\mu` on $`\mathbb{R}` is _stable_ ({forward}`TauCeti.IsStableLaw`) when it is
not degenerate and, for every $`n \ge 1`, the sum of $`n` independent draws from $`\mu` has the law
of $`a X + b` for some $`a > 0` and $`b`, where $`X` has law $`\mu`. It is _stable with index
$`\alpha`_ ({forward}`TauCeti.IsStableLawWithIndex`) when one can take $`a = n^{1 / \alpha}`.

A stable law is infinitely divisible: if $`X_1 + \cdots + X_n` has the law of $`a X + b`, then $`n`
independent copies of $`(X - b / n) / a` sum to a variable with the law of $`X`.

In terms of the characteristic function $`\varphi` of $`\mu`, the stability relation for $`n`, $`a`,
$`b` reads $`\varphi(t)^n = \exp (i b t) \varphi(a t)`. With it, a nondegenerate normal law is
stable with index $`2` and a nondegenerate Cauchy law is stable with index $`1`.

## Main definitions

* {forward_lean}`TauCeti.IsStableLaw μ`: $`\mu` is a stable law on $`\mathbb{R}`.
* {forward_lean}`TauCeti.IsStableLawWithIndex α μ`: $`\mu` is a stable law on $`\mathbb{R}` with
  index $`\alpha`.

## Main results

* {forward}`TauCeti.IsStableLaw.isInfinitelyDivisible`: a stable law is infinitely divisible.
* {forward}`TauCeti.IsStableLawWithIndex.isStableLaw`: a law that is stable with an index is stable.
* {forward}`TauCeti.iidSumLaw_eq_map_mul_add_iff_charFun`,
  {forward}`TauCeti.isStableLaw_iff_charFun`, {forward}`TauCeti.isStableLawWithIndex_iff_charFun`:
  the stability relation in terms of the characteristic function.
* {forward}`TauCeti.not_isDegenerate_iidSumLaw`: the sum of $`k \ge 1` independent draws from a
  nondegenerate law is nondegenerate.
* {forward}`TauCeti.isStableLawWithIndex_two_gaussianReal`: a normal law with nonzero variance is
  stable with index $`2`.
* {forward}`TauCeti.isStableLawWithIndex_one_cauchyMeasure`: a Cauchy law with nonzero scale is
  stable with index $`1`.

## References

* A. Klenke, _Probability Theory: A Comprehensive Course_, 3rd ed., Universitext, Springer,
  2020, Definition 16.20, pp. 382–383.
* V. V. Petrov, _Sums of Independent Random Variables_, Ergebnisse der Mathematik 82, Springer,
  1975, Chapter IV.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex

open scoped NNReal

namespace TauCeti

variable {μ : Measure ℝ} {α : ℝ}

/-! ### Stable laws -/

/-- A law on $`\mathbb{R}` is *stable* (in the broad sense) when it is a nondegenerate probability
law and, for every $`n \ge 1`, the sum of $`n` independent draws from it has the law of $`a X + b`
for some $`a > 0` and $`b`. -/
def IsStableLaw (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
    ∀ n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ a * x + b

theorem isStableLaw_iff :
    IsStableLaw μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ a * x + b :=
  Iff.rfl

/-- A stable law is a probability law. -/
theorem IsStableLaw.isProbabilityMeasure (h : IsStableLaw μ) : IsProbabilityMeasure μ :=
  h.1

/-- A stable law is not a point mass. -/
theorem IsStableLaw.not_isDegenerate (h : IsStableLaw μ) : ¬ IsDegenerate μ :=
  h.2.1

/-- The stability relation: for $`n \ge 1`, the sum of {lean}`n` independent draws from a stable law
{lean}`μ` has the law of $`a X + b` for some $`a > 0` and $`b`. -/
theorem IsStableLaw.exists_iidSumLaw_eq_map (h : IsStableLaw μ) {n : ℕ} (hn : 0 < n) :
    ∃ a > 0, ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ a * x + b :=
  h.2.2 n hn

/-- *A stable law is infinitely divisible*: if the sum of $`n` independent draws from {lean}`μ` has
the law of $`a X + b` with $`a > 0`, then the law of $`(X - b / n) / a` is an $`n`-th root of
{lean}`μ`. -/
theorem IsStableLaw.isInfinitelyDivisible (h : IsStableLaw μ) : IsInfinitelyDivisible μ := by
  have := h.isProbabilityMeasure
  refine isInfinitelyDivisible_iff.2 ⟨h.isProbabilityMeasure, fun n hn ↦ ?_⟩
  obtain ⟨a, ha, b, hab⟩ := h.exists_iidSumLaw_eq_map hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨μ.map fun x ↦ a⁻¹ • x + -(a⁻¹ * b / n), inferInstance, ?_⟩
  rw [iidSumLaw_map_smul_add, hab, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id using 2
  ext x
  simp only [Function.comp_apply, smul_eq_mul, nsmul_eq_mul, id_eq]
  field_simp
  ring

/-! ### Stable laws with an index -/

/-- A law on $`\mathbb{R}` is *stable with index {lean}`α`* when it is a nondegenerate probability
law and, for every $`n \ge 1`, the sum of $`n` independent draws from it has the law of
$`n^{1 / \alpha} X + b` for some $`b`. The definition is stated for every real {lean}`α`; for
$`\alpha = 0` the factor is $`n^0 = 1`. -/
def IsStableLawWithIndex (α : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
    ∀ n : ℕ, 0 < n → ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ (n : ℝ) ^ α⁻¹ * x + b

theorem isStableLawWithIndex_iff :
    IsStableLawWithIndex α μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ (n : ℝ) ^ α⁻¹ * x + b :=
  Iff.rfl

/-- A law that is stable with an index is a probability law. -/
theorem IsStableLawWithIndex.isProbabilityMeasure (h : IsStableLawWithIndex α μ) :
    IsProbabilityMeasure μ :=
  h.1

/-- A law that is stable with an index is not a point mass. -/
theorem IsStableLawWithIndex.not_isDegenerate (h : IsStableLawWithIndex α μ) :
    ¬ IsDegenerate μ :=
  h.2.1

/-- The stability relation with index {lean}`α`: for $`n \ge 1`, the sum of {lean}`n` independent
draws from {lean}`μ` has the law of $`n^{1 / \alpha} X + b` for some $`b`. -/
theorem IsStableLawWithIndex.exists_iidSumLaw_eq_map (h : IsStableLawWithIndex α μ) {n : ℕ}
    (hn : 0 < n) : ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ (n : ℝ) ^ α⁻¹ * x + b :=
  h.2.2 n hn

/-- A law that is stable with index {lean}`α` is stable, with the factors $`a = n^{1 / \alpha}`. -/
theorem IsStableLawWithIndex.isStableLaw (h : IsStableLawWithIndex α μ) : IsStableLaw μ :=
  ⟨h.isProbabilityMeasure, h.not_isDegenerate, fun _ hn ↦
    ⟨_, Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _, h.exists_iidSumLaw_eq_map hn⟩⟩

/-! ### The stability relation for characteristic functions -/

/-- For a finite measure {lean}`μ` on $`\mathbb{R}`, the sum of {lean}`n` independent draws from
{lean}`μ` has the law of $`a X + b` exactly when the characteristic function $`\varphi` of {lean}`μ`
satisfies $`\varphi(t)^n = \exp (i b t) \varphi(a t)` for all $`t`. -/
theorem iidSumLaw_eq_map_mul_add_iff_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ)
    (a b : ℝ) :
    (iidSumLaw μ n = μ.map fun x ↦ a * x + b) ↔
      ∀ t : ℝ, charFun μ t ^ n = cexp (b * t * I) * charFun μ (a * t) := by
  have hmap : (fun x : ℝ ↦ a * x + b) = fun x ↦ b + a * x := funext fun x ↦ add_comm _ _
  rw [hmap]
  refine ⟨fun h t ↦ ?_, fun h ↦ Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  · rw [← charFun_iidSumLaw, h, Probability.charFun_map_affine]
  · rw [charFun_iidSumLaw, h, Probability.charFun_map_affine]

/-- A law on $`\mathbb{R}` is stable exactly when it is a nondegenerate probability law whose
characteristic function $`\varphi` satisfies, for every $`n \ge 1`,
$`\varphi(t)^n = \exp (i b t) \varphi(a t)` for some $`a > 0` and $`b`. -/
theorem isStableLaw_iff_charFun :
    IsStableLaw μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ,
        ∀ t : ℝ, charFun μ t ^ n = cexp (b * t * I) * charFun μ (a * t) := by
  refine and_congr_right fun _ ↦ ?_
  simp_rw [iidSumLaw_eq_map_mul_add_iff_charFun]

/-- A law on $`\mathbb{R}` is stable with index {lean}`α` exactly when it is a nondegenerate
probability law whose characteristic function $`\varphi` satisfies, for every $`n \ge 1`,
$`\varphi(t)^n = \exp (i b t) \varphi(n^{1 / \alpha} t)` for some $`b`. -/
theorem isStableLawWithIndex_iff_charFun :
    IsStableLawWithIndex α μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ b : ℝ,
        ∀ t : ℝ, charFun μ t ^ n = cexp (b * t * I) * charFun μ ((n : ℝ) ^ α⁻¹ * t) := by
  refine and_congr_right fun _ ↦ ?_
  simp_rw [iidSumLaw_eq_map_mul_add_iff_charFun]

/-- The sum of $`k \ge 1` independent draws from a nondegenerate σ-finite measure on $`\mathbb{R}`
is nondegenerate. -/
theorem not_isDegenerate_iidSumLaw [SigmaFinite μ] (hμ : ¬ IsDegenerate μ) {k : ℕ} (hk : 0 < k) :
    ¬ IsDegenerate (iidSumLaw μ k) := by
  refine fun h ↦ hμ (isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦ ?_)
  have := h.norm_charFun_eq_one t
  rwa [charFun_iidSumLaw, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne'] at this

/-! ### Examples -/

/-- A normal law with nonzero variance is stable with index $`2`: its characteristic function
$`\varphi(t) = \exp(i(m, t) - v(t^2) / 2)` satisfies
$`\varphi(t)^n = \exp (i (n - \sqrt{n}) m t) \varphi(\sqrt{n} t)`. -/
theorem isStableLawWithIndex_two_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsStableLawWithIndex 2 (gaussianReal m v) := by
  refine isStableLawWithIndex_iff.2 ⟨inferInstance, fun h ↦ ?_, fun n _ ↦
    ⟨(n - (n : ℝ) ^ (2 : ℝ)⁻¹) * m, ?_⟩⟩
  · have h1 := h.norm_charFun_eq_one 1
    rw [charFun_gaussianReal, Complex.norm_exp] at h1
    exact hv (by simpa using h1)
  · have hsq : ((n : ℝ) ^ (2 : ℝ)⁻¹) ^ 2 = n := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    simp_rw [add_comm ((n : ℝ) ^ (2 : ℝ)⁻¹ * _)]
    rw [iidSumLaw_eq_convolutionPower, Probability.gaussianReal_convolutionPower,
      Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext
      simp [hsq]

/-- A Cauchy law with nonzero scale is stable with index $`1`: its characteristic function
$`\varphi(t) = \exp (i x_0 t - \gamma |t|)` satisfies $`\varphi(t)^n = \varphi(n t)`. -/
theorem isStableLawWithIndex_one_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    IsStableLawWithIndex 1 (cauchyMeasure x₀ γ) := by
  refine isStableLawWithIndex_iff_charFun.2 ⟨inferInstance, fun h ↦ ?_, fun n _ ↦ ⟨0, fun t ↦ ?_⟩⟩
  · have h1 := h.norm_charFun_eq_one 1
    rw [Probability.charFun_cauchyMeasure, Complex.norm_exp] at h1
    exact hγ (by simpa using h1)
  · rw [Probability.charFun_cauchyMeasure, Probability.charFun_cauchyMeasure,
      ← Complex.exp_natCast_mul, inv_one, Real.rpow_one, abs_mul, Nat.abs_cast]
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    congr 1
    push_cast
    ring

end TauCeti
