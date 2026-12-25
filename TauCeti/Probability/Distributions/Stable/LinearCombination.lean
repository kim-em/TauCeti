/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.HasLaw
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear combinations of independent symmetric stable variables

Let $`0 < \alpha \le 2` and let $`X(i)` be independent random variables with centered symmetric
stable laws $`\operatorname{stableMeasure}(\alpha, 0, \sigma(i), 0)`. Then a real linear combination
$`\sum_{i \in s} a(i) \cdot X(i)` has the centered symmetric stable law of scale
$`\left(\sum_{i \in s} (|a(i)| \cdot \sigma(i))^{\alpha}\right)^{1/\alpha}`
({forward}`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_stableMeasure`): the characteristic function
of the combination is
$`\prod_{i \in s} \exp(-|a(i) \sigma(i) t|^{\alpha}) = \exp\left(-\sum_{i \in s} (|a(i)| \sigma(i))^{\alpha} |t|^{\alpha}\right)`.

Consequently, for every exponent $`p`, the $`L^p` norm of the combination is that scale times the
$`L^p` norm $`c` of the standard law
{forward_lean (ns := TauCeti.Probability)}`stableMeasure α 0 1 0`. For $`1 \le \alpha \le 2` this is
$`c` times the $`\mathcal{l}^{\alpha}` norm of the coefficient family
$`i \mapsto |a(i)| \cdot \sigma(i)`. For $`0 < p < \alpha` the constant $`c` is finite and positive,
with the explicit value of
{name (scope := "TauCeti.Probability.Distributions.Stable.Moments")}`TauCeti.Probability.eLpNorm_id_stableMeasure`.
With equal scales this is the identity behind the isometric embeddings of $`\mathcal{l}^{\alpha}`
into $`L^p`, $`1 \le p < \alpha < 2`. With the scales $`\sigma(i) = \lambda(A(i))^{1/\alpha}` of
disjoint sets $`A(i)`, the factor
$`\left(\sum_{i} (|a(i)| \cdot \sigma(i))^{\alpha}\right)^{1/\alpha}` is the $`L^{\alpha}(\lambda)`
norm of the step function $`\sum_{i} a(i) \cdot \mathbb{1}_{A(i)}`, which is the identity behind the
isometric embeddings of $`L^{\alpha}` into $`L^p`. At $`\alpha = 2` the laws are centered Gaussians.

## Main results

* {forward}`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_stableMeasure`: the law of a linear
  combination of independent centered symmetric stable variables.
* {forward}`ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_stableMeasure`: its $`L^p` norm, for every
  $`p`.
* {forward}`TauCeti.Probability.norm_sum_smul_stableMeasure`: the same identity for finite
  combinations of elements of $`L^p`.

## References

* G. Samorodnitsky, M. S. Taqqu, _Stable Non-Gaussian Random Processes_, Chapman & Hall, 1994,
  section 1.2 (Properties 1.2.1 and 1.2.3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} {α : ℝ}
  {X : ι → Ω → ℝ} {σ : ι → ℝ≥0}

/-- *Linear combinations of independent symmetric stable variables.* If the variables indexed by
{lean}`s` are independent with centered symmetric stable laws
$`\operatorname{stableMeasure}(\alpha, 0, \sigma(i), 0)`, then $`\sum_{i \in s} a(i) \cdot X(i)` has
the centered symmetric stable law of scale {lean}`(∑ i ∈ s, (|a i| * σ i) ^ α) ^ (1 / α)`. -/
theorem hasLaw_sum_mul_stableMeasure (hα : α ∈ Ioc 0 2) (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (stableMeasure α 0 (σ i) 0) P) (a : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      (stableMeasure α 0 ((∑ i ∈ s, (‖a i‖₊ * σ i) ^ α) ^ α⁻¹) 0) P := by
  have := hInd.isProbabilityMeasure
  -- Each summand is a centered symmetric stable variable of scale `|a i| * σ i`.
  have hY (i : ι) (hi : i ∈ s) :
      HasLaw (fun ω ↦ a i * X i ω) (stableMeasure α 0 (‖a i‖₊ * σ i) 0) P := by
    simpa using hasLaw_affine_stableMeasure 0 (a i) (Or.inr ⟨hα, by simp⟩) (hLaw i hi)
  have hYInd : iIndepFun (s.restrict fun i ω ↦ a i * X i ω) P :=
    hInd.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const_mul _
  refine ⟨Finset.aemeasurable_fun_sum s fun i hi ↦ (hY i hi).aemeasurable,
    Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hYInd.charFun_map_fun_finsetSum_eq_prod fun i hi ↦ (hY i hi).aemeasurable,
    Finset.prod_apply, Finset.prod_congr rfl fun i hi ↦ by
      rw [(hY i hi).map_eq, charFun_stableMeasure_zero_skew_zero_location hα],
    charFun_stableMeasure_zero_skew_zero_location hα, ← Complex.ofReal_prod, ← Real.exp_sum]
  -- Both exponents are `-(∑ i ∈ s, (|a i| * σ i) ^ α) * |t| ^ α`.
  congr 2
  rw [Finset.sum_neg_distrib, neg_inj]
  have hsum : 0 ≤ ∑ i ∈ s, ((‖a i‖₊ * σ i : ℝ≥0) : ℝ) ^ α :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  simp only [abs_mul, NNReal.abs_eq, NNReal.coe_rpow, NNReal.coe_sum,
    Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg t), ← Finset.sum_mul]
  rw [abs_of_nonneg (Real.rpow_nonneg hsum _), Real.mul_rpow (by positivity) (abs_nonneg t),
    Real.rpow_inv_rpow hsum hα.1.ne']

/-- The $`L^p` norm, for every exponent, of a linear combination of independent centered symmetric
stable variables with laws $`\operatorname{stableMeasure}(\alpha, 0, \sigma(i), 0)` is
{lean}`(∑ i ∈ s, (|a i| * σ i) ^ α) ^ (1 / α)` times the $`L^p` norm of the standard law
{lean}`stableMeasure α 0 1 0`. -/
theorem eLpNorm_sum_mul_stableMeasure (hα : α ∈ Ioc 0 2) (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (stableMeasure α 0 (σ i) 0) P) (a : ι → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i * X i ω) p P =
      ((∑ i ∈ s, (‖a i‖₊ * σ i) ^ α) ^ α⁻¹ : ℝ≥0) * eLpNorm id p (stableMeasure α 0 1 0) := by
  have h := hInd.hasLaw_sum_mul_stableMeasure hα hLaw a
  rw [← stableMeasure_one_zero_map_affine] at h
  simp only [zero_add] at h
  rw [h.eLpNorm_eq_enorm_mul_of_map_mul, Real.eNorm_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {α : ℝ}

/-- In $`L^p`, a linear combination of independent centered symmetric stable variables with laws
$`\operatorname{stableMeasure}(\alpha, 0, \sigma(i), 0)` has norm $`c` times
{lean}`(∑ i ∈ s, (|a i| * σ i) ^ α) ^ (1 / α)`, where $`c` is the $`L^p` norm of the standard law
{lean}`stableMeasure α 0 1 0`. -/
theorem norm_sum_smul_stableMeasure (hα : α ∈ Ioc 0 2) {σ : ι → ℝ≥0} (g : ι → Lp ℝ p P)
    (hInd : iIndepFun (fun i ↦ (g i : Ω → ℝ)) P)
    (hLaw : ∀ i, HasLaw (g i) (stableMeasure α 0 (σ i) 0) P) (s : Finset ι) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • g i‖ = (eLpNorm id p (stableMeasure α 0 1 0)).toReal *
      (∑ i ∈ s, (|a i| * σ i) ^ α) ^ α⁻¹ := by
  rw [Lp.norm_sum_smul_eq_toReal_eLpNorm]
  simp only [smul_eq_mul]
  rw [(hInd.restrict s).eLpNorm_sum_mul_stableMeasure hα (fun i _ ↦ hLaw i) a p,
    ENNReal.toReal_mul, ENNReal.coe_toReal, mul_comm]
  simp [NNReal.coe_rpow, NNReal.coe_sum]

end TauCeti.Probability
