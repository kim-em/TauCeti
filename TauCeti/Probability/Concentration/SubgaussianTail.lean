/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.SubGaussian.LinearForms
import scripts.DocRoles

set_option doc.verso true

/-!
# Two-sided sub-Gaussian tails

A random variable $`X` that is sub-Gaussian with variance proxy $`c` satisfies the two-sided
Chernoff bound $`P(\varepsilon \le |X|) \le 2 \exp (-\varepsilon^2 / (2c))` for
$`\varepsilon \ge 0`, the sum of Mathlib's upper-tail bound for $`X` and for $`-X`. At the level
$`\sqrt{2cb}` the strict exceedance has probability at most $`2 \exp (-b)` for every real $`b`,
including the degenerate proxy $`c = 0`.

*Maximal inequality.* If $`Z_j`, for $`j` in a nonempty finite set $`s` of $`N` indices, each have
variance proxy $`c`, then, with no independence assumed,
$`\mu\{\sqrt{2c(\log N + t)} < \max_j |Z_j|\} \le 2 \exp (-t)` for every real $`t`. For a confidence
level $`0 < \delta \le 1`, take $`t = \log (2 / \delta)`: outside an event of measure at most
$`\delta`, all the $`|Z_j|` are at most $`\sqrt{2c(\log N + \log (2 / \delta))}` simultaneously. The
measure $`\mu` need not be normalized; the sub-Gaussian bound forces
$`\mu(\operatorname{univ}) \le 1`.

If $`g - c` is sub-Gaussian with variance proxy $`\sigma` and the center $`c` is within
$`\varepsilon / 2` of a target $`t`, then $`g` deviates from $`t` by at least $`\varepsilon` with
probability at most $`2 \exp (-(\varepsilon / 2)^2 / (2\sigma))`. This is how a concentration bound
centered at the mean transfers to a nearby target value.

*Linear forms of independent coordinates.* For independent $`X_i` with variance proxies $`c_i`, the
linear combination $`\sum_i a_i X_i` has the two-sided tail $`2 \exp (-t^2 / (2 \sum_i a_i^2 c_i))`;
its variance proxy is {name}`ProbabilityTheory.iIndepFun.hasSubgaussianMGF_dotProduct` from
{module}`TauCeti.Probability.Moments.SubGaussian.LinearForms`. For the $`r` rows of a real matrix
whose rows have squared norm at most $`v` and coordinates with a common proxy $`c`, the union bound
gives probability at most $`r \cdot 2 \exp (-t^2 / (2cv))` that some row sum is at least $`t` in
absolute value.

## Main results

* {forward}`ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_ge_le`
* {forward}`ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_gt_sqrt_le`
* {forward}`TauCeti.measure_max_abs_gt_le`
* {forward}`ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_ge_le_of_iIndepFun`,
  {forward}`ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const`
* {forward}`ProbabilityTheory.iIndepFun.measureReal_exists_abs_sum_mul_ge_le_of_sum_sq_le`
* {forward}`TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF`

## References

* C. Freer, [cameronfreer/graphon](https://github.com/cameronfreer/graphon) at commit
  6eccca5bbe5c9df46d7129bf59575b8b9b1d6699, Apache-2.0,
  [Graphon/SampleExposure.lean](https://github.com/cameronfreer/graphon/blob/6eccca5bbe5c9df46d7129bf59575b8b9b1d6699/Graphon/SampleExposure.lean).
  The two-tail calculation is adapted from that file; here it is stated for an arbitrary measure and
  a general sub-Gaussian variable rather than for the graphon sampling law.
* M. J. Wainwright, _High-Dimensional Statistics_ (2019), Chapter 2 (maximal inequality).
-/

public section

open MeasureTheory ProbabilityTheory Real Set

open scoped NNReal

namespace ProbabilityTheory.HasSubgaussianMGF

/-- *Two-sided Chernoff bound* for a sub-Gaussian random variable: if {lean}`X` is sub-Gaussian with
variance proxy {lean}`c`, then $`|X| \ge \varepsilon` has probability at most
$`2 \exp (-\varepsilon^2 / (2c))` for $`\varepsilon \ge 0`. -/
theorem measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * c)) :=
  calc μ.real {ω | ε ≤ |X ω|} ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ -X ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-ε ^ 2 / (2 * c)) + Real.exp (-ε ^ 2 / (2 * c)) :=
        add_le_add (h.measure_ge_le hε) (h.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * c)) := by ring

/-- *Strict two-sided tail at a square-root level*: if {lean}`X` is sub-Gaussian with variance proxy
{lean}`c`, then $`|X|` strictly exceeds $`\sqrt{2 \cdot c \cdot b}` with measure at most
$`2 \exp (-b)`, for every real {lean}`b`. Because the exceedance is strict, this also holds for
$`c = 0`, where {lean}`X` vanishes almost everywhere; for $`b < 0` the right side exceeds $`1`. -/
theorem measureReal_abs_gt_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (b : ℝ) :
    μ.real {ω | √(2 * c * b) < |X ω|} ≤ 2 * Real.exp (-b) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  rcases lt_or_ge b 0 with hb | hb
  · have hexp : 1 ≤ Real.exp (-b) := Real.one_le_exp (by linarith)
    exact (measureReal_mono (Set.subset_univ _)).trans (by linarith [h.measureReal_univ_le_one])
  rcases eq_or_ne c 0 with rfl | hc0
  · have hnull : μ.real {ω | √(2 * ((0 : ℝ≥0) : ℝ) * b) < |X ω|} = 0 := by
      refine (measureReal_eq_zero_iff (by finiteness)).2 (measure_mono_null (fun ω hω ↦ ?_)
        (ae_iff.1 h.ae_eq_zero_of_hasSubgaussianMGF_zero))
      simpa using hω
    rw [hnull]
    positivity
  calc μ.real {ω | √(2 * c * b) < |X ω|}
      ≤ μ.real {ω | √(2 * c * b) ≤ |X ω|} := measureReal_mono fun ω (hω : _ < _) ↦ hω.le
    _ ≤ 2 * Real.exp (-√(2 * c * b) ^ 2 / (2 * c)) := h.measureReal_abs_ge_le (Real.sqrt_nonneg _)
    _ = 2 * Real.exp (-b) := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp [NNReal.coe_ne_zero.2 hc0]

end ProbabilityTheory.HasSubgaussianMGF

namespace TauCeti.Probability

/-- Two-sided sub-Gaussian tail around a shifted center: if $`g - c` is sub-Gaussian with variance
proxy {lean}`σ` and the center {lean}`c` is within $`\varepsilon / 2` of the target {lean}`t`, then
{lean}`g` deviates from {lean}`t` by at least {lean}`ε` with probability at most
$`2 \exp (-(\varepsilon / 2)^2 / (2\sigma))`. -/
theorem measureReal_abs_sub_ge_le_of_hasSubgaussianMGF {α : Type*} [MeasurableSpace α]
    {P : Measure α} {g : α → ℝ} {c t ε : ℝ} {σ : ℝ≥0}
    (h : ProbabilityTheory.HasSubgaussianMGF (fun x => g x - c) σ P) (hct : |c - t| ≤ ε / 2) :
    P.real {x | ε ≤ |g x - t|} ≤ 2 * Real.exp (-(ε / 2) ^ 2 / (2 * (σ : ℝ))) := by
  have hε : 0 ≤ ε := by linarith [abs_nonneg (c - t)]
  have : IsFiniteMeasure P := h.isFiniteMeasure
  have hincl : {x | ε ≤ |g x - t|} ⊆ {x | ε / 2 ≤ |g x - c|} := fun x hx => by
    rw [Set.mem_ofPred_eq] at hx ⊢
    have htri : |g x - t| ≤ |g x - c| + |c - t| := abs_sub_le _ _ _
    linarith
  exact (measureReal_mono hincl).trans (h.measureReal_abs_ge_le (by positivity))

end TauCeti.Probability

namespace TauCeti

/-- *Maximal inequality* for finitely many sub-Gaussian variables, without independence: if $`Z_j`
has variance proxy {lean}`c` for each $`j` in a nonempty finite set {lean}`s` of $`N` indices, then
the event that the maximum over {lean}`s` of the $`|Z_j|` strictly exceeds $`\sqrt{2c(\log N + t)}`
has {lean}`μ`-measure at most {lean}`2 * Real.exp (-t)`. The measure {lean}`μ` need not be
normalized, and the bound is trivial for $`t < 0`, so no sign condition on {lean}`t` is needed. -/
theorem measure_max_abs_gt_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι}
    (hs : s.Nonempty) {Z : ι → Ω → ℝ} {c : ℝ≥0} (hZ : ∀ j ∈ s, HasSubgaussianMGF (Z j) c μ)
    (t : ℝ) :
    μ.real {ω | √(2 * c * (Real.log s.card + t)) < s.sup' hs (fun j ↦ |Z j ω|)} ≤
      2 * exp (-t) := by
  have : IsFiniteMeasure μ := (hZ _ hs.choose_spec).isFiniteMeasure
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  -- Each of the `s.card` terms of the union bound is `2 exp (-t) / s.card`.
  have hexp : exp (-(Real.log s.card + t)) = exp (-t) / s.card := by
    rw [neg_add_rev, ← sub_eq_add_neg, Real.exp_sub, Real.exp_log hN]
  set r := √(2 * c * (Real.log s.card + t))
  have hset : {ω | r < s.sup' hs (fun j ↦ |Z j ω|)} = ⋃ j ∈ s, {ω | r < |Z j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact Finset.lt_sup'_iff _
  calc μ.real {ω | r < s.sup' hs (fun j ↦ |Z j ω|)}
      ≤ ∑ j ∈ s, μ.real {ω | r < |Z j ω|} := by
        rw [hset]
        exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ s, 2 * exp (-(Real.log s.card + t)) :=
        Finset.sum_le_sum fun j hj ↦ (hZ j hj).measureReal_abs_gt_sqrt_le _
    _ = 2 * exp (-t) := by
        rw [Finset.sum_const, nsmul_eq_mul, hexp]
        field_simp

end TauCeti

namespace ProbabilityTheory.iIndepFun

open scoped Matrix

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- Two-sided sub-Gaussian tail bound for a linear combination of independent coordinates. -/
theorem measureReal_abs_sum_mul_ge_le_of_iIndepFun
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ) (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, a i * X i ω|} ≤
      2 * Real.exp
        (-t ^ 2 / (2 * ∑ i, (a i) ^ 2 * (c i : ℝ))) := by
  have hS := h_indep.hasSubgaussianMGF_dotProduct hX a
  have hdot : (fun ω ↦ (fun i ↦ X i ω) ⬝ᵥ a) = fun ω ↦ ∑ i, a i * X i ω :=
    funext fun _ ↦ by simp only [dotProduct, mul_comm]
  have hproxy : ((∑ i, ‖a i‖₊ ^ 2 * c i : ℝ≥0) : ℝ) = ∑ i, a i ^ 2 * (c i : ℝ) := by
    simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_nnNorm_sq]
  rw [hdot] at hS
  simpa only [hproxy] using hS.measureReal_abs_ge_le ht

/-- The linear-form tail bound when all coordinates have the same variance proxy. -/
theorem measureReal_abs_sum_mul_ge_le_of_iIndepFun_const
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) c μ) (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, a i * X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((c : ℝ) * ∑ i, (a i) ^ 2))) := by
  simpa only [Finset.mul_sum, mul_comm] using
    h_indep.measureReal_abs_sum_mul_ge_le_of_iIndepFun hX a ht

/-- *Union bound for the rows of a linear map* applied to independent sub-Gaussian coordinates: if
the $`X_j` are independent, each with variance proxy {lean}`c`, and every row of the real matrix
{lean}`A` has squared Euclidean norm at most {lean}`v`, then the probability that some row sum
$`\sum_j A_{ij} X_j` is at least $`t \ge 0` in absolute value is at most
$`r \cdot 2 \exp (-t^2 / (2cv))`, where $`r` is the number of rows. -/
theorem measureReal_exists_abs_sum_mul_ge_le_of_sum_sq_le {κ : Type*} [Fintype κ]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ℝ≥0}
    (hX : ∀ j, HasSubgaussianMGF (X j) c μ) {A : Matrix κ ι ℝ} {v : ℝ≥0}
    (hA : ∀ i, ∑ j, A i j ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ i, t ≤ |∑ j, A i j * X j ω|} ≤
      Fintype.card κ * (2 * Real.exp (-t ^ 2 / (2 * (c * v)))) := by
  rw [Set.ofPred_exists]
  refine μ.measureReal_iUnion_fintype_le_card_mul fun i ↦ ?_
  have hS := h_indep.hasSubgaussianMGF_dotProduct (K := fun _ ↦ c) hX (A i)
  have hdot : (fun ω ↦ (fun j ↦ X j ω) ⬝ᵥ A i) = fun ω ↦ ∑ j, A i j * X j ω :=
    funext fun _ ↦ by simp only [dotProduct, mul_comm]
  -- The proxy `∑ⱼ Aᵢⱼ² c` of row `i` is at most `c v`.
  have hproxy : ∑ j, ‖A i j‖₊ ^ 2 * c ≤ c * v := by
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_nnNorm_sq, ← Finset.sum_mul,
      mul_comm _ (c : ℝ)]
    gcongr
    exact hA i
  rw [hdot] at hS
  exact_mod_cast (hS.mono hproxy).measureReal_abs_ge_le ht

end ProbabilityTheory.iIndepFun
