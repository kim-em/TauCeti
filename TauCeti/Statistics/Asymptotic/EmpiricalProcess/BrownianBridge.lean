/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.MeasureTheory.Measure.BoundedFn
import scripts.DocRoles

set_option doc.verso true

/-!
# Brownian bridge laws on $`\mathcal{l}^{\infty}(T)`

Let $`P` be a probability measure on $`X` and $`f : T \to X \to \mathbb{R}` a class of
square-integrable functions indexed by $`T`. The $`P`-Brownian bridge of the class is the centred
Gaussian process indexed by $`T` with the covariance $`\operatorname{cov}[f(s), f(t); P]` of the
class under $`P`. Its law, as a tight Borel law on the space $`\mathcal{l}^{\infty}(T)` of bounded
functions on $`T`, is the form in which the Brownian bridge enters the central limit theorem for
empirical processes: the weak limit of the empirical process of a Donsker class of square-integrable
functions is a Brownian bridge law
({name (scope := "TauCeti.Statistics.Asymptotic.EmpiricalProcess.Donsker")}`TauCeti.IsDonsker.isBrownianBridgeLaw`).

## Main definitions

* {forward}`TauCeti.IsBrownianBridgeLaw` $`P`, $`f`, $`L`: $`L` is a tight Borel probability measure
  on $`\mathcal{l}^{\infty}(T)` whose marginal at any finitely many points $`t_1, \ldots, t_m` is
  the centred Gaussian law with covariance matrix $`(\operatorname{cov}[f(t_a), f(t_b); P])_{a, b}`.

## Main results

* {forward}`TauCeti.IsBrownianBridgeLaw.unique`: a class has at most one Brownian bridge law, since
  tight laws on $`\mathcal{l}^{\infty}(T)` are determined by their finite-dimensional marginals.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, §19.2, p. 269.
* A. W. van der Vaart and J. A. Wellner, _Weak Convergence and Empirical Processes_, 2nd ed.,
  Springer, 2023, §2.1, (2.1.2), and Lemma 1.5.3.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {X T : Type*} [MeasurableSpace X]

/-- {lean}`L` is the {lean}`P`-Brownian bridge law of the class $`f : T \to X \to \mathbb{R}`: a
tight Borel probability measure on $`\mathcal{l}^{\infty}(T)` whose marginal at any points
$`t_1, \ldots, t_m` is the centred Gaussian law with covariance matrix
$`(\operatorname{cov}[f(t_a), f(t_b); P])_{a, b}`. For square-integrable $`f(t)` the covariance is
$`P(f(s) \cdot f(t)) - P(f(s)) \cdot P(f(t))`. -/
structure IsBrownianBridgeLaw (P : Measure X) (f : T → X → ℝ) (L : Measure (BoundedFn T)) :
    Prop where
  /-- A Brownian bridge law is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure L
  /-- A Brownian bridge law is tight. -/
  isTightMeasureSet : IsTightMeasureSet {L}
  /-- The marginals of a Brownian bridge law are centred Gaussian laws with the covariance of the
  class. -/
  map_marginal (m : ℕ) (t : Fin m → T) :
    L.map (BoundedFn.marginal t) =
      multivariateGaussian 0 (Matrix.of fun a b ↦ cov[f (t a), f (t b); P])

/-- *Uniqueness of the Brownian bridge law*: a class has at most one Brownian bridge law. -/
theorem IsBrownianBridgeLaw.unique {P : Measure X} {f : T → X → ℝ} {L L' : Measure (BoundedFn T)}
    (h : IsBrownianBridgeLaw P f L) (h' : IsBrownianBridgeLaw P f L') : L = L' :=
  have := h.isProbabilityMeasure
  BoundedFn.ext_of_marginal h.isTightMeasureSet h'.isTightMeasureSet fun m t ↦ by
    rw [h.map_marginal, h'.map_marginal]

end TauCeti
