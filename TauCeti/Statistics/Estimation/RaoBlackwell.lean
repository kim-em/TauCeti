/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Statistics.Completeness.Basic
public import TauCeti.Statistics.Estimation.Unbiased
public import TauCeti.Statistics.Sufficiency.Basic

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Disintegration.Jensen
import TauCeti.Probability.Kernel.Disintegration.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The Rao–Blackwell and Lehmann–Scheffé theorems

Let $`T : X \to S` be a sufficient statistic for a family of finite measures
$`P : \Theta \to \operatorname{Measure}(X)`, with a parameter-free Markov kernel
$`K : \operatorname{Kernel}(S, X)` disintegrating every joint law of $`(T, \operatorname{id})`. The
*Rao–Blackwellization* of an estimator $`\delta : X \to \mathbb{R}` is its conditional mean given
$`T`, the function $`x \mapsto \int \delta(y) \, \partial K(T(x))`. Since $`K` does not depend on
the parameter, it is a function $`r \circ T` of the statistic alone with the same mean as $`\delta`
under every $`P \theta`, and Jensen's inequality for the disintegrating kernel shows that its risk
is at most that of $`\delta` for every convex loss.

If $`T` is moreover complete, unbiased functions of $`T` for the same $`g` agree almost everywhere.
Hence an unbiased function $`r \circ T` of a complete sufficient statistic is the
Rao–Blackwellization of every unbiased estimator, along every disintegrating kernel, and when it is
square-integrable it is a uniformly minimum variance unbiased estimator: this is the
*Lehmann–Scheffé theorem*.

## Main results

* {forward}`TauCeti.exists_rao_blackwell_estimator`: the Rao–Blackwell theorem, with one rule for
  every convex loss and every parameter.
* {forward}`TauCeti.ae_eq_of_isCompleteStatistic_of_isUnbiasedEstimator`: unbiased functions of a
  complete statistic agree almost everywhere.
* {forward}`TauCeti.IsCompleteStatistic.ae_eq_integral_kernel_of_isUnbiasedEstimator`: an unbiased
  function of a complete statistic is the Rao–Blackwellization of every unbiased estimator.
* {forward}`TauCeti.isMinimumVarianceUnbiasedEstimator_of_isCompleteStatistic`: the Lehmann–Scheffé
  theorem.

## References

* J. Pfanzagl, _Parametric Statistical Theory_, de Gruyter (1994), Theorems 3.2.1 (p. 105) and
  3.2.5 (pp. 106–107).
* M. J. Schervish, _Theory of Statistics_, Springer (1995), Theorems 3.22 (pp. 152–153) and 5.5
  (p. 298).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Θ X S : Type*} [MeasurableSpace X] [MeasurableSpace S] {P : Θ → Measure X} {T : X → S}
  {K : Kernel S X} {δ : X → ℝ} {g : Θ → ℝ}

/-- *Rao–Blackwellization preserves unbiasedness.* If the kernel {lean}`K` disintegrates every joint
law of $`(T, \operatorname{id})` and {lean}`δ` is an unbiased estimator of {lean}`g`, then its
conditional mean $`x \mapsto \int \delta(y) \, \partial K(T(x))` given {lean}`T` is an unbiased
estimator of {lean}`g`. -/
theorem IsUnbiasedEstimator.integral_kernel [IsSFiniteKernel K] (hδ : IsUnbiasedEstimator P δ g)
    (hT : Measurable T)
    (hK : ∀ θ, (P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K) :
    IsUnbiasedEstimator P (fun x ↦ ∫ y, δ y ∂K (T x)) g := by
  refine .mk ((hδ.measurable.stronglyMeasurable.integral_kernel).measurable.comp hT)
    (fun θ ↦ integrable_integral_of_map_prodMk_eq_compProd hT (hK θ) (hδ.integrable θ))
    fun θ ↦ ?_
  rw [← hδ.integral_eq θ]
  exact (integral_eq_integral_integral_of_map_prodMk_eq_compProd (f := fun p ↦ δ p.2) hT (hK θ)
    (hδ.measurable.comp measurable_snd).aestronglyMeasurable (hδ.integrable θ)).symm

/-- *Rao–Blackwell theorem.* Let {lean}`T` be a sufficient statistic for a family of finite measures
{lean}`P` and let {lean}`δ` be measurable and integrable under every $`P \theta`. Then there is one
measurable rule $`r`, not depending on the parameter, such that under every $`P \theta` the
estimator $`r \circ T` is integrable with the same mean as {lean}`δ`, and for every convex loss $`L`
with $`L \circ \delta` integrable, $`L \circ r \circ T` is integrable with
$`\int L(r(T(x))) \le \int L(\delta(x))`. Since $`r` does not depend on $`\theta`, the loss may. The
rule is $`r(s) = \int \delta(y) \, \partial K(s)` for the common disintegrating kernel $`K`. -/
theorem exists_rao_blackwell_estimator [∀ θ, IsFiniteMeasure (P θ)]
    (hT : IsSufficientStatistic P T) (hδ : Measurable δ) (hint : ∀ θ, Integrable δ (P θ)) :
    ∃ r : S → ℝ, Measurable r ∧ ∀ θ,
      Integrable (r ∘ T) (P θ) ∧ ∫ x, r (T x) ∂P θ = ∫ x, δ x ∂P θ ∧
      ∀ L : ℝ → ℝ, ConvexOn ℝ univ L → Integrable (fun x ↦ L (δ x)) (P θ) →
        Integrable (fun x ↦ L (r (T x))) (P θ) ∧
          ∫ x, L (r (T x)) ∂P θ ≤ ∫ x, L (δ x) ∂P θ := by
  obtain ⟨K, _, hK⟩ := hT.exists_kernel
  have hTm := hT.measurable
  have hu : IsUnbiasedEstimator P δ (fun θ ↦ ∫ x, δ x ∂P θ) := .mk hδ hint fun _ ↦ rfl
  have hr := hu.integral_kernel hTm hK
  refine ⟨fun s ↦ ∫ y, δ y ∂K s, hδ.stronglyMeasurable.integral_kernel.measurable,
    fun θ ↦ ⟨hr.integrable θ, hr.integral_eq θ, fun L hL hLδ ↦ ⟨?_, ?_⟩⟩⟩
  · exact hL.integrable_comp_integral_of_map_prodMk_eq_compProd hTm (hK θ) (hint θ) hLδ
  · exact hL.integral_comp_integral_le_of_map_prodMk_eq_compProd hTm (hK θ) (hint θ) hLδ

/-- *Lehmann–Scheffé, uniqueness.* Two unbiased estimators of the same {lean}`g` that are measurable
functions of a complete statistic agree almost everywhere under every {lean}`P θ`. -/
theorem ae_eq_of_isCompleteStatistic_of_isUnbiasedEstimator (hc : IsCompleteStatistic P T)
    {r r' : S → ℝ} (hr : Measurable r) (hr' : Measurable r') (hu : IsUnbiasedEstimator P (r ∘ T) g)
    (hu' : IsUnbiasedEstimator P (r' ∘ T) g) (θ : Θ) : r ∘ T =ᵐ[P θ] r' ∘ T := by
  have hsub := hu.sub hu'
  filter_upwards [hc.ae_eq_zero (g := fun s ↦ r s - r' s) (hr.sub hr') hsub.integrable
    (fun θ ↦ by simpa using hsub.integral_eq θ) θ] with x hx
  exact sub_eq_zero.mp hx

/-- *Lehmann–Scheffé, Rao–Blackwellization.* An unbiased estimator $`r \circ T` of {lean}`g` that is
a measurable function of a complete statistic {lean}`T` is the Rao–Blackwellization of every
unbiased estimator {lean}`δ` of {lean}`g`: for every s-finite kernel {lean}`K` disintegrating the
joint laws of $`(T, \operatorname{id})`, $`r(T(x)) = \int \delta(y) \, \partial K(T(x))` for
{lean}`P θ`-almost every $`x`. -/
theorem IsCompleteStatistic.ae_eq_integral_kernel_of_isUnbiasedEstimator [IsSFiniteKernel K]
    (hc : IsCompleteStatistic P T) (hT : Measurable T)
    (hK : ∀ θ, (P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K)
    {r : S → ℝ} (hr : Measurable r) (hu : IsUnbiasedEstimator P (r ∘ T) g)
    (hδ : IsUnbiasedEstimator P δ g) (θ : Θ) :
    ∀ᵐ x ∂P θ, r (T x) = ∫ y, δ y ∂K (T x) :=
  ae_eq_of_isCompleteStatistic_of_isUnbiasedEstimator hc hr
    hδ.measurable.stronglyMeasurable.integral_kernel.measurable hu (hδ.integral_kernel hT hK) θ

/-- *Lehmann–Scheffé theorem.* Let {lean}`T` be a complete sufficient statistic for a family of
probability measures {lean}`P`, and let $`r \circ T` be a square-integrable unbiased estimator of
{lean}`g`, for a measurable {lean}`r`. Then $`r \circ T` is a uniformly minimum variance unbiased
estimator of {lean}`g`.

By {name}`TauCeti.IsCompleteStatistic.ae_eq_integral_kernel_of_isUnbiasedEstimator`, $`r \circ T` is
moreover the Rao–Blackwellization of every unbiased estimator of {lean}`g`, along every
disintegrating kernel. -/
theorem isMinimumVarianceUnbiasedEstimator_of_isCompleteStatistic
    [∀ θ, IsProbabilityMeasure (P θ)] (hs : IsSufficientStatistic P T)
    (hc : IsCompleteStatistic P T) {r : S → ℝ} (hr : Measurable r)
    (hu : IsUnbiasedEstimator P (r ∘ T) g) (h2 : ∀ θ, MemLp (r ∘ T) 2 (P θ)) :
    IsMinimumVarianceUnbiasedEstimator P (r ∘ T) g := by
  obtain ⟨K, _, hK⟩ := hs.exists_kernel
  refine .mk hu h2 fun δ hδ hδ2 θ ↦ ?_
  -- `r ∘ T` is a.e. the Rao–Blackwellization of `δ`, whose variance is at most that of `δ`.
  exact (variance_congr (hc.ae_eq_integral_kernel_of_isUnbiasedEstimator hs.measurable hK hr hu
    hδ θ)).trans_le (variance_integral_le_of_map_prodMk_eq_compProd hs.measurable (hK θ) (hδ2 θ))

end TauCeti
