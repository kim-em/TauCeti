/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TotalVariation
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Topology.MetricSpace.Betweenness
import scripts.DocRoles

set_option doc.verso true

/-!
# Path coupling

Let $`\kappa` be a Markov kernel on a finite metric space $`S`, and let $`E` be a relation on $`S`
such that every pair of distinct points satisfies $`E` or has a third point $`z` between them,
$`\operatorname{dist}(x, z) + \operatorname{dist}(z, y) = \operatorname{dist}(x, y)`; for instance,
the edges of a connected graph with its path metric. *Path coupling* (Bubley and Dyer) says that a
contraction of the Wasserstein distance by a factor $`c` checked only on the pairs of $`E`,

```
W_p (κ x, κ y) ≤ c * edist x y    for E x y,
```

holds for all pairs, by the triangle inequality along a chain of $`E`-pairs, and then for all
initial laws: $`W_p(\kappa \circ_m \mu, \kappa \circ_m \nu) \le c \cdot W_p(\mu, \nu)`. Iterating,
$`W_p` contracts by $`c^t` in $`t` steps
({name}`ProbabilityTheory.Kernel.wassersteinEDist_pow_comp_le`).

On a space whose distinct points are at distance at least $`1`, the $`1`-Wasserstein distance bounds
the total variation distance. Comparing the chain started at $`x` with the stationary chain gives
$`d(t) \le c^t \cdot \operatorname{diam} S` for the distance to an invariant probability measure,
and hence, for $`c \le \exp (-\alpha)`, the mixing time bound
$`t_{\operatorname{mix}}(\varepsilon) \le \lceil (\log(\operatorname{diam} S) - \log \varepsilon) / \alpha \rceil`.

The bounds on $`d(t)` and $`t_{\operatorname{mix}}(\varepsilon)` hold on every bounded, separable
pseudometric space with a standard Borel measurable structure containing the open sets; only the
extension from $`E` to all pairs uses finiteness.

## Main statements

* {forward}`ProbabilityTheory.Kernel.wassersteinEDist_apply_le_mul_edist`: a Wasserstein contraction
  of the rows checked on $`E` holds for all pairs of rows.
* {forward}`ProbabilityTheory.Kernel.wassersteinEDist_comp_le`: *path coupling*,
  $`W_p(\kappa \circ_m \mu, \kappa \circ_m \nu) \le c \cdot W_p(\mu, \nu)`.
* {forward}`ProbabilityTheory.Kernel.tvToStationary_le_pow_mul_diam`:
  $`d(t) \le c^t \cdot \operatorname{diam} S` when distinct points are at distance at least $`1`.
* {forward}`ProbabilityTheory.Kernel.mixingTime_le_ceil_log_diam_sub_log_div`: for
  $`c \le \exp (-\alpha)`,
  $`t_{\operatorname{mix}}(\varepsilon) \le \lceil (\log(\operatorname{diam} S) - \log \varepsilon) / \alpha \rceil`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, _Markov Chains and Mixing Times_,
  second edition, American Mathematical Society, 2017, Theorem 14.6 and Corollary 14.8.
* R. Bubley and M. Dyer, _Path coupling: a technique for proving rapid mixing in Markov chains_,
  Proceedings of the 38th Annual Symposium on Foundations of Computer Science, 1997, 223–231.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {p : ℝ≥0∞} {c : ℝ≥0}

section Finite

variable [MetricSpace S] [MeasurableSingletonClass S] [Finite S]

/-- *Path coupling, for the rows.* On a finite metric space, let every pair of distinct points
satisfy {lean}`E` or have a point between them distinct from both. If the rows of a finite kernel
{lean}`κ` satisfy $`W_p(\kappa(x), \kappa(y)) \le c \cdot \operatorname{edist}(x, y)` for the pairs
of {lean}`E`, with $`1 \le p`, then they satisfy it for all pairs. -/
theorem wassersteinEDist_apply_le_mul_edist (κ : Kernel S S) [IsFiniteKernel κ] (hp : 1 ≤ p)
    {E : S → S → Prop}
    (hE : ∀ x y, x ≠ y → E x y ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y)
    (hc : ∀ x y, E x y → wassersteinEDist p (κ x) (κ y) ≤ c * edist x y) (x y : S) :
    wassersteinEDist p (κ x) (κ y) ≤ c * edist x y := by
  refine induction_on_dist_add_dist_eq x y hE (fun x ↦ by simp [wassersteinEDist_self]) hc
    (fun x y z _ _ hz hxz hzy ↦ ?_)
  -- Split at the point `z` between `x` and `y` with the triangle inequality.
  calc wassersteinEDist p (κ x) (κ y)
      ≤ wassersteinEDist p (κ x) (κ z) + wassersteinEDist p (κ z) (κ y) :=
        wassersteinEDist_triangle .of_discrete hp _ _ _
    _ ≤ c * edist x z + c * edist z y := add_le_add hxz hzy
    _ = c * edist x y := by
        rw [← mul_add, edist_dist, edist_dist, edist_dist,
          ← ENNReal.ofReal_add dist_nonneg dist_nonneg, hz]

/-- *Path coupling* (Bubley and Dyer). On a finite metric space, let every pair of distinct points
satisfy {lean}`E` or have a point between them distinct from both. If the rows of a Markov kernel
{lean}`κ` satisfy $`W_p(\kappa(x), \kappa(y)) \le c \cdot \operatorname{edist}(x, y)` for the pairs
of {lean}`E`, with $`1 \le p < \infty`, then
$`W_p(\kappa \circ_m \mu, \kappa \circ_m \nu) \le c \cdot W_p(\mu, \nu)` for all probability
measures {lean}`μ` and {lean}`ν`. -/
theorem wassersteinEDist_comp_le (κ : Kernel S S) [IsMarkovKernel κ] (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {E : S → S → Prop}
    (hE : ∀ x y, x ≠ y → E x y ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y)
    (hc : ∀ x y, E x y → wassersteinEDist p (κ x) (κ y) ≤ c * edist x y)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ c * wassersteinEDist p μ ν := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  exact wassersteinEDist_comp_le_mul hp1 hp (hasFiniteMoment_of_boundedSpace _)
    (hasFiniteMoment_of_boundedSpace _) (κ.wassersteinEDist_apply_le_mul_edist hp1 hE hc)

end Finite

section Bounded

variable [PseudoMetricSpace S] [OpensMeasurableSpace S] [TopologicalSpace.SeparableSpace S]
  [StandardBorelSpace S] [BoundedSpace S]

/-- *Distance to stationarity under a Wasserstein contraction.* On a bounded separable pseudometric
space with a standard Borel measurable structure containing the open sets, whose distinct points are
at distance at least $`1`, if the rows of a Markov kernel {lean}`κ` satisfy
$`W_1(\kappa(x), \kappa(y)) \le c \cdot \operatorname{edist}(x, y)` for all pairs, then the distance
to an invariant probability measure {lean}`π` after {lean}`t` steps is at most $`c^t` times the
diameter of the space. -/
theorem tvToStationary_le_pow_mul_diam (κ : Kernel S S) [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hone : ∀ x y : S, x ≠ y → 1 ≤ dist x y)
    (hκ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ c * edist x y) (t : ℕ) :
    κ.tvToStationary π t ≤ (c : ℝ) ^ t * Metric.diam (univ : Set S) := by
  have hD : Metric.ediam (univ : Set S) ≠ ∞ :=
    Metric.isBounded_iff_ediam_ne_top.1 (Bornology.isBounded_univ.2 ‹_›)
  rw [tvToStationary_def]
  refine Real.iSup_le (fun x ↦ ?_) (by positivity)
  -- Compare the chain started at `x` with the stationary chain started from `π`; a Dirac law is at
  -- `W₁`-distance at most the diameter from `π`.
  have hW : wassersteinEDist 1 ((κ ^ t) x) π ≤ c ^ t * Metric.ediam (univ : Set S) := by
    have h := κ.wassersteinEDist_pow_comp_le le_rfl ENNReal.one_ne_top hκ t (Measure.dirac x) π
    rw [Measure.dirac_bind (κ ^ t).measurable, hπ.pow_comp] at h
    exact h.trans (by gcongr; exact wassersteinEDist_le_ediam measurable_edist 1 _ _)
  -- Distinct points are at distance at least `1`, so `W₁` bounds the total variation distance.
  have hTV := mul_etvDist_le_two_mul_wassersteinEDist_one (μ := (κ ^ t) x) (ν := π) (r := 1)
    fun x y hxy ↦ by
      rw [edist_dist]
      exact ENNReal.one_le_ofReal.2 (hone x y hxy)
  rw [one_mul] at hTV
  have h2 : 2 * wassersteinEDist 1 ((κ ^ t) x) π ≤ 2 * (c ^ t * Metric.ediam (univ : Set S)) := by
    gcongr
  -- By definition, `tvDist` and `diam` are the `toReal` of `etvDist` and `ediam`, so applying
  -- `toReal` to `etvDist ≤ 2 * (c ^ t * ediam)` gives the bound.
  have htv : tvDist ((κ ^ t) x) π = (etvDist ((κ ^ t) x) π).toReal := rfl
  have hdiam : Metric.diam (univ : Set S) = (Metric.ediam (univ : Set S)).toReal := rfl
  have h := ENNReal.toReal_mono (by finiteness) (hTV.trans h2)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_ofNat,
    ← htv, ← hdiam] at h
  rwa [div_le_iff₀' two_pos]

/-- *Mixing time under a Wasserstein contraction.* Under the hypotheses of
{name}`ProbabilityTheory.Kernel.tvToStationary_le_pow_mul_diam`, if $`c \le \exp (-\alpha)` with
$`0 < \alpha`, then for $`0 < \varepsilon` the mixing time is at most
$`\lceil(\log(\operatorname{diam} S) - \log \varepsilon) / \alpha\rceil`. -/
theorem mixingTime_le_ceil_log_diam_sub_log_div (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hone : ∀ x y : S, x ≠ y → 1 ≤ dist x y)
    (hκ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ c * edist x y) {α ε : ℝ} (hα : 0 < α)
    (hcα : (c : ℝ) ≤ Real.exp (-α)) (hε : 0 < ε) :
    κ.mixingTime π ε ≤ ⌈(Real.log (Metric.diam (univ : Set S)) - Real.log ε) / α⌉₊ := by
  refine mixingTime_le_of_tvToStationary_le
    ((κ.tvToStationary_le_pow_mul_diam hπ hone hκ _).trans ?_)
  set D := Metric.diam (univ : Set S)
  set t := ⌈(Real.log D - Real.log ε) / α⌉₊
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  rcases hD0.eq_or_lt with hD | hD
  · rw [← hD, mul_zero]
    exact hε.le
  -- After `t` steps, `exp (-α t) ≤ ε / D`.
  have ht : Real.log D - Real.log ε ≤ α * t := (div_le_iff₀' hα).1 (Nat.le_ceil _)
  calc (c : ℝ) ^ t * D ≤ Real.exp (-α) ^ t * D := by gcongr
    _ = Real.exp (-(α * t)) * D := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-(Real.log D - Real.log ε)) * D := by gcongr
    _ = ε := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hε, Real.exp_log hD]
        field_simp

end Bounded

end ProbabilityTheory.Kernel
