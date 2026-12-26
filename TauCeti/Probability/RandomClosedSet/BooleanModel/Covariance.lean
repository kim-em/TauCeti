/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Covariance and contact distribution of the Boolean model

For a Boolean model $`\Xi` in $`\mathbb{R}^d` with intensity $`\gamma` and grain law $`Q`, write
$`p = 1 - \exp\left(-\gamma \int \lambda_d(K) \, dQ\right)` for its volume fraction. This file
computes

* the *covariance*, the probability that two points lie in $`\Xi`:
  $`P(x \in \Xi, y \in \Xi) = 2p - 1 + (1 - p)^2 \exp\left(\gamma \int \lambda_d(K \cap (K + x - y)) \, dQ\right)`;
* the *contact distribution* for a compact structuring element $`B`: for every real $`r`, $`p < 1`
  and
  $`1 - P(0 \notin \Xi + r B) / P(0 \notin \Xi) = 1 - \exp\left(-\gamma \left[\int \lambda_d(K + r B) \, dQ - \int \lambda_d(K) \, dQ\right]\right)`.

Both follow from the probability $`\exp\left(-\gamma \int \lambda_d(K - C) \, dQ\right)` that $`\Xi`
misses a compact set $`C` ({name}`TauCeti.IsBooleanModel.measureReal_setOf_disjoint`), with
$`C = \{x, y\}` and $`C = -r B`.

## Main results

* {forward}`TauCeti.IsBooleanModel.covariance`: the covariance of the Boolean model.
* {forward}`TauCeti.IsBooleanModel.contactDistribution`: the contact distribution of the Boolean
  model.

## References

* G. Last and M. Penrose, _Lectures on the Poisson Process_, IMS Textbooks 7, Cambridge
  University Press, 2018, Theorem 17.8 and (17.13), p. 183.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its
  Applications*, 3rd ed., Wiley, 2013, (3.18), p. 74, and (3.28)–(3.30), pp. 77–78.
* R. Schneider and W. Weil, _Stochastic and Integral Geometry_, Springer, 2008, Theorem 9.1.1
  and (9.5), p. 380.

The covariance and the contact distribution are adapted from B. Braams,
[lean-MSSS](https://github.com/bjbraams/lean-MSSS), the file
MSSS/StochasticGeometry/RandomClosedSets.lean ({url}`https://github.com/bjbraams/lean-MSSS`), where
the grains are closed sets with the Fell σ-algebra.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Pointwise

attribute [local instance] TauCeti.compactsMeasurableSpace

namespace TauCeti.IsBooleanModel

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

/-- *Covariance of a Boolean model.* With
$`p = 1 - \exp\left(-\gamma \int \lambda_d(K) \, dQ\right)` the volume fraction, two points
{lean}`x` and {lean}`y` both lie in the closed union set with probability
$`2p - 1 + (1 - p)^2 \exp\left(\gamma \int \lambda_d(K \cap (K + x - y)) \, dQ\right)`. -/
theorem covariance (h : IsBooleanModel P κ X G γ Q) (x y : EuclideanSpace ℝ (Fin d)) :
    (P {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        y ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal =
      2 * (1 - Real.exp (-(γ * (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal))) -
          1 +
        Real.exp (-(γ * (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal)) ^ 2 *
          Real.exp (γ * (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) ∩
            ((x - y) +ᵥ (K : Set (EuclideanSpace ℝ (Fin d))))) ∂Q).toReal) := by
  set A := {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}
  set B := {ω | y ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}
  have hB : NullMeasurableSet B P := h.nullMeasurableSet_setOf_mem y
  have hAB : (A ∪ B)ᶜ =
      {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) {x, y}} := by
    ext ω
    simp [A, B, Set.disjoint_insert_right, Set.disjoint_singleton_right]
  have hunion : P.real (A ∪ B) = 1 - Real.exp (-(γ * (∫⁻ K, volume
      ((K : Set (EuclideanSpace ℝ (Fin d))) - {x, y}) ∂Q).toReal)) := by
    have hxy : IsCompact ({x, y} : Set (EuclideanSpace ℝ (Fin d))) :=
      isCompact_singleton.insert x
    rw [← h.measureReal_setOf_disjoint hxy, ← hAB, probReal_compl_eq_one_sub₀ (by
        rw [← NullMeasurableSet.compl_iff, hAB]
        exact h.nullMeasurableSet_setOf_disjoint hxy.isClosed), sub_sub_cancel]
  have hsplit := measureReal_union_add_inter₀ (s := A) hB (measure_ne_top P A) (measure_ne_top P B)
  have hA' := h.volumeFraction x
  have hB' := h.volumeFraction y
  rw [← measureReal_def] at hA' hB'
  rw [hunion, hA', hB'] at hsplit
  have hexp : Real.exp (-(γ * (∫⁻ K, volume
      ((K : Set (EuclideanSpace ℝ (Fin d))) - {x, y}) ∂Q).toReal)) =
      Real.exp (-(γ * (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal)) ^ 2 *
        Real.exp (γ * (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) ∩
          ((x - y) +ᵥ (K : Set (EuclideanSpace ℝ (Fin d))))) ∂Q).toReal) := by
    have hfin := h.meanVolume_lt_top {0} isCompact_singleton
    simp only [add_singleton, add_zero, image_id'] at hfin
    rw [sq, ← Real.exp_add, ← Real.exp_add, Measure.toReal_lintegral_measure_sub_pair volume Q
      hfin.ne x y (measurableSet_setOf_vadd_inter_nonempty
        ((isCompact_singleton (x := y)).insert x).isClosed)]
    congr 1
    ring
  rw [← measureReal_def, ofPred_and]
  linarith

/-- *Contact distribution of a Boolean model.* For a compact set {lean}`B` and every real {lean}`r`,
the volume fraction is below $`1`, and
$`1 - P(0 \notin \Xi + r B) / P(0 \notin \Xi) = 1 - \exp\left(-\gamma \left[\int \lambda_d(K + r B) \, dQ - \int \lambda_d(K) \, dQ\right]\right)`.
For {lean}`B` convex with $`0 \in B` and $`r \ge 0` this is the contact distribution function
$`H_B(r)`; for $`B = \emptyset` the left side is not a probability. -/
theorem contactDistribution (h : IsBooleanModel P κ X G γ Q)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCompact B) (r : ℝ) :
    (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∈
        (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal < 1 ∧
      1 - (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
          (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) + r • B}).toReal /
          (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
            (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal =
        1 - Real.exp (-(γ *
          ((∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + r • B) ∂Q).toReal -
            (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal))) := by
  have hmiss0 : {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
      (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))} =
      {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) {0}} := by
    ext ω
    simp only [mem_ofPred_eq, Set.disjoint_singleton_right]
  have hmissB : {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
      (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) + r • B} =
      {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) (-(r • B))} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← sub_neg_eq_add, Set.zero_notMem_sub_iff]
  rw [h.volumeFraction 0, hmiss0, hmissB, ← measureReal_def, ← measureReal_def,
    h.measureReal_setOf_disjoint isCompact_singleton,
    h.measureReal_setOf_disjoint (hB.smul r).neg, ← Real.exp_sub]
  simp_rw [sub_neg_eq_add, sub_singleton, sub_zero, image_id']
  refine ⟨sub_lt_self _ (Real.exp_pos _), ?_⟩
  congr 3
  ring

end TauCeti.IsBooleanModel
