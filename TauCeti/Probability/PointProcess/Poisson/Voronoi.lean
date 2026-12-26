/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Geometry.Euclidean.Voronoi.Flower
public import TauCeti.Probability.PointProcess.Poisson.Laplace
import scripts.DocRoles

set_option doc.verso true

/-!
# Containment probabilities of the Poisson–Voronoi tessellation

Let $`N` be a Poisson random measure on a normed group $`E` with σ-finite intensity $`\Lambda`, and
consider the Voronoi tessellation of its atoms together with the origin. A set $`K` lies in the
Voronoi cell of the origin exactly when no atom of $`N` lies in the Voronoi flower
$`D(K) = \bigcup_{x \in K} B^\circ(x, \|x\|)` of $`K`, so by the void probability of a Poisson
random measure this happens with probability $`\exp(-\Lambda(D(K)))`. No compactness of $`K` is
needed; when $`\Lambda(D(K)) = \infty` the probability is $`0`.

For the intensity $`\gamma \mu` with $`\gamma \ge 0` and a σ-finite measure $`\mu`, a set $`K` with
$`\mu(D(K)) < \infty`, for instance a bounded set when $`\mu` is finite on compact sets of a proper
space, lies in the cell of the origin with probability $`\exp(-\gamma \mu(D(K)))`. In a nontrivial
finite-dimensional real inner product space with Lebesgue measure, the flower of the closed ball
$`B(0, r)`, $`r \ge 0`, is the punctured open ball of radius $`2r`, and the inball probability is
$`\exp(-\gamma \kappa_d (2r)^d)` with $`\kappa_d = \pi^{d/2} / \Gamma(d/2 + 1)` the volume of the
unit ball.

## Main results

* {forward}`TauCeti.Probability.IsPoissonRandomMeasure.measure_setOf_subset_voronoiCellSet`: $`K`
  lies in the Voronoi cell of the origin with probability $`\exp(-\Lambda(D(K)))`.
* {forward}`TauCeti.poissonVoronoi_containment`: for the intensity $`\gamma \mu`, a set $`K` with
  $`\mu(D(K)) < \infty` lies in the cell of the origin with probability $`\exp(-\gamma \mu(D(K)))`.
* {forward}`TauCeti.poissonVoronoi_inball`: the inball probability $`\exp(-\gamma \kappa_d (2r)^d)`.

## References

* D. Coupier (ed.), _Stochastic Geometry: Modern Research Frontiers_, Lecture Notes in
  Mathematics 2237, Springer, 2019, Chapter 1 (P. Calka, *Some classical problems in random
  geometry*), §1.3.4.3, pp. 18–19.
* W. S. Kendall, I. Molchanov (eds.), _New Perspectives in Stochastic Geometry_, Oxford
  University Press, 2010, Chapter 5 (P. Calka, _Tessellations_), §5.1.2.4, p. 149.
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti.Probability Module
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

namespace Probability

/-- *Containment in the cell of the origin.* On a standard Borel normed group, for a Poisson random
measure {lean}`N` with σ-finite intensity {lean}`Λ` and any set {lean}`K`, the probability that
{lean}`K` lies in the Voronoi cell of the origin with respect to the atoms of {lean}`N` together
with the origin is $`\exp(-\Lambda(D(K)))`, where $`D(K)` is the Voronoi flower of {lean}`K`. -/
theorem IsPoissonRandomMeasure.measure_setOf_subset_voronoiCellSet [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [StandardBorelSpace E] {N : Ω → Measure E}
    {Λ : Measure E} [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) (K : Set E) :
    P {ω | K ⊆ voronoiCellSet (insert 0 (N ω).positiveSingletons) 0} =
      ENNReal.expNeg (Λ (voronoiFlower K)) := by
  simp_rw [subset_voronoiCellSet_insert_zero_iff_disjoint]
  exact h.measure_setOf_disjoint_positiveSingletons (isOpen_voronoiFlower K).measurableSet

end Probability

/-- *Poisson–Voronoi containment.* Let {lean}`μ` be a σ-finite measure on a standard Borel normed
group and {lean}`N` a Poisson random measure with intensity $`\gamma \mu`, $`\gamma \ge 0`. A set
{lean}`K` whose Voronoi flower $`D(K)` has finite {lean}`μ`-measure lies in the Voronoi cell of the
origin with respect to the atoms of {lean}`N` together with the origin with probability
$`\exp(-\gamma \mu(D(K)))`. In a proper space with {lean}`μ` finite on compact sets, every bounded
{lean}`K` qualifies, by {name}`isBounded_voronoiFlower`. -/
theorem poissonVoronoi_containment [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [StandardBorelSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure E} {γ : ℝ} (hγ : 0 ≤ γ)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal γ • μ)) {K : Set E}
    (hK : μ (voronoiFlower K) ≠ ∞) :
    P {ω | K ⊆ voronoiCellSet (insert 0 (N ω).positiveSingletons) 0} =
      ENNReal.ofReal (Real.exp (-(γ * μ.real (voronoiFlower K)))) := by
  have : SigmaFinite (ENNReal.ofReal γ • μ) := SMul.sigmaFinite γ.toNNReal
  lift μ (voronoiFlower K) to ℝ≥0 using hK with m hm
  rw [hN.measure_setOf_subset_voronoiCellSet, smul_apply, ← hm, smul_eq_mul,
    ENNReal.ofReal_eq_coe_nnreal hγ, ← ENNReal.coe_mul, ENNReal.expNeg_coe, measureReal_def,
    ← hm, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_mk, ENNReal.ofNNReal_toNNReal]

/-- *Poisson–Voronoi inball.* In a nontrivial finite-dimensional real inner product space {lean}`E`
of dimension $`d` with Lebesgue measure, let {lean}`N` be a Poisson random measure with intensity
{lean}`ENNReal.ofReal γ • (volume : Measure E)`, $`\gamma \ge 0`. For $`r \ge 0` the closed ball
$`B(0, r)` lies in the Voronoi cell of the origin with respect to the atoms of {lean}`N` together
with the origin with probability $`\exp(-\gamma \kappa_d (2r)^d)`, where
$`\kappa_d = \sqrt{\pi}^d / \Gamma(d/2 + 1)` is the volume of the unit ball. -/
theorem poissonVoronoi_inball [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {N : Ω → Measure E} {γ : ℝ} (hγ : 0 ≤ γ)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal γ • volume)) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | closedBall 0 r ⊆ voronoiCellSet (insert 0 (N ω).positiveSingletons) 0} =
      ENNReal.ofReal (Real.exp (-(γ * ((2 * r) ^ finrank ℝ E *
        (√Real.pi ^ finrank ℝ E / Real.Gamma (finrank ℝ E / 2 + 1)))))) := by
  rw [poissonVoronoi_containment hγ hN
    (isBounded_voronoiFlower isBounded_closedBall).measure_lt_top.ne, measureReal_def,
    measure_voronoiFlower_closedBall (measure_singleton 0), InnerProductSpace.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

end TauCeti
