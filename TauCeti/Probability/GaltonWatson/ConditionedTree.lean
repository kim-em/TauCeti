/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.TiltedLaw
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated
public import Mathlib.Probability.Distributions.Geometric
import scripts.DocRoles

set_option doc.verso true

/-!
# Size-conditioned Bienaymé–Galton–Watson trees

For an offspring law $`\nu` on $`\mathbb{N}`, the Bienaymé–Galton–Watson (BGW) tree conditioned to
have $`n` vertices gives each plane tree $`t` with $`n` vertices the mass
$`\prod_v \nu\{k_v(t)\} / Z_n`, where $`k_v(t)` is the number of children of the vertex $`v` and
$`Z_n` is the sum of these products over the trees with $`n` vertices (Janson, (2.3)–(2.6)). This is
the simply generated law of the weights $`k \mapsto \nu\{k\}`. It is the zero measure when $`Z_n` is
$`0` or $`\infty`. When $`\nu` is a probability measure, $`Z_n` is the probability that the BGW tree
with offspring law $`\nu` has $`n` vertices (Janson, (2.6)); when it is positive, this law is the
law of that tree conditioned on having $`n` vertices.

## Main definitions

* {forward_lean}`MeasureTheory.Measure.sizeConditionedLaw ν n`: the size-conditioned law on plane
  trees.

## Main results

* {forward}`MeasureTheory.Measure.sizeConditionedLaw_singleton`: its mass at a tree.
* {forward}`MeasureTheory.Measure.map_mirror_sizeConditionedLaw`: invariance under mirroring.
* {forward}`TauCeti.Probability.sizeConditionedLaw_tiltedLaw`: for $`t \ne 0` and
  $`0 < \Phi(t) < \infty`, the tilted law of a weight sequence $`w` is a probability measure whose
  size-conditioned laws are the simply generated laws of $`w`, and whose mean is
  $`\sum_k k w_k t^k / \Phi(t)` (Janson, Lemmas 4.1 and 4.2).
* {forward}`TauCeti.Probability.sizeConditionedLaw_geometric`: with geometric offspring of parameter
  $`0 < p < 1`, every plane tree with $`n` vertices has mass {forward_lean}`1 / catalan (n - 1)`;
  for $`n \ge 1` these are the {forward_lean}`catalan (n - 1)` plane trees with $`n` vertices, and
  the law is uniform on them (Janson, Example 9.1).

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), (2.3)–(2.6), p. 6, Lemmas 4.1 and 4.2, p. 10, (4.9),
  p. 11, and Example 9.1, p. 26.
* I. Kortchemski, _random-trees-lean_ v1.0.1: an earlier Lean formalization of these results for the
  BGW law on locally finite trees, in the modules BGW.LocallyFinite.SizeConditioning,
  BGW.LocallyFinite.SimplyGenerated, BGW.LocallyFinite.Tilting and BGW.LocallyFinite.Geometric
  (theorems the source's theorem identifying the image of the simply generated PMF with the BGW law
  conditioned on the size event, the source's theorem on conditioning a tilted BGW law on the size
  event and the source's theorem that the geometric BGW law conditioned on the size event is
  uniform).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace MeasureTheory.Measure

/-- The simply generated law of the weights $`k \mapsto \nu\{k\}` on the plane trees with {lean}`n`
vertices. For an offspring law {lean}`ν` under which the BGW tree has {lean}`n` vertices with
positive probability, it is the law of that tree conditioned to have {lean}`n` vertices (Janson,
(2.6)). It is the zero measure when the normalizer
{lean}`TauCeti.PlaneTree.partitionFunction (fun k ↦ ν {k}) n` is $`0` or $`\infty`. -/
def sizeConditionedLaw (ν : Measure ℕ) (n : ℕ) : Measure (TauCeti.PlaneTree Unit) :=
  TauCeti.PlaneTree.simplyGeneratedLaw (fun k ↦ ν {k}) n

/-- The defining formula of {name}`sizeConditionedLaw`. -/
theorem sizeConditionedLaw_def (ν : Measure ℕ) (n : ℕ) :
    ν.sizeConditionedLaw n = TauCeti.PlaneTree.simplyGeneratedLaw (fun k ↦ ν {k}) n := (rfl)

/-- The mass of a size-conditioned law at a tree is the normalized product weight when the tree
has the conditioned size, and is zero otherwise. -/
@[simp] theorem sizeConditionedLaw_singleton (ν : Measure ℕ) (n : ℕ)
    (t : TauCeti.PlaneTree Unit) :
    ν.sizeConditionedLaw n {t} = if t.size = n then
      t.weight (fun k ↦ ν {k}) / TauCeti.PlaneTree.partitionFunction (fun k ↦ ν {k}) n else 0 := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.simplyGeneratedLaw_singleton]

/-- Every size-conditioned law is either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_sizeConditionedLaw (ν : Measure ℕ) (n : ℕ) :
    IsZeroOrProbabilityMeasure (ν.sizeConditionedLaw n) := by
  rw [sizeConditionedLaw_def]
  infer_instance

/-- There are no plane trees with zero vertices, so the size-conditioned law at size zero is
zero. -/
@[simp] theorem sizeConditionedLaw_zero (ν : Measure ℕ) : ν.sizeConditionedLaw 0 = 0 := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.simplyGeneratedLaw_zero]

/-- Every size-conditioned law is invariant under mirroring. -/
@[simp] theorem map_mirror_sizeConditionedLaw (ν : Measure ℕ) (n : ℕ) :
    (ν.sizeConditionedLaw n).map TauCeti.PlaneTree.mirror = ν.sizeConditionedLaw n := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.map_mirror_simplyGeneratedLaw]

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- For $`t \ne 0` with $`0 < \Phi(t) < \infty`, where $`\Phi(t) = \sum_k w_k t^k`, the tilted law
of {lean}`w` at {lean}`t` is a probability measure whose size-conditioned law at every size
{lean}`n` is the simply generated law of {lean}`w`, and whose mean is the series
$`\sum_k k w_k t^k / \Phi(t)` in $`[0, \infty]` (Janson, Lemmas 4.1 and 4.2). The value
$`t = \infty` is allowed: then $`\Phi(\infty) < \infty` forces $`w_k = 0` for every $`k \ge 1`, and
the tilted law at $`\infty` is the one at $`1`. -/
theorem sizeConditionedLaw_tiltedLaw (w : ℕ → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0)
    (hΦ : ∑' k, w k * t ^ k ≠ 0) (hΦ' : ∑' k, w k * t ^ k ≠ ⊤) (n : ℕ) :
    IsProbabilityMeasure (tiltedLaw w t) ∧
      (tiltedLaw w t).sizeConditionedLaw n = PlaneTree.simplyGeneratedLaw w n ∧
      (tiltedLaw w t).offspringMean = (∑' k, k * w k * t ^ k) / ∑' k, w k * t ^ k := by
  have finite_case (u : ℝ≥0∞) (hu : u ≠ 0) (hu' : u ≠ ⊤)
      (hΦu : ∑' k, w k * u ^ k ≠ 0) (hΦu' : ∑' k, w k * u ^ k ≠ ⊤) :
      (tiltedLaw w u).sizeConditionedLaw n = PlaneTree.simplyGeneratedLaw w n := by
    rw [Measure.sizeConditionedLaw_def]
    have ha : (∑' k, w k * u ^ k)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hΦu'
    have ha' : (∑' k, w k * u ^ k)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hΦu
    have hw : (fun k ↦ (tiltedLaw w u) {k}) =
        fun k ↦ (∑' j, w j * u ^ j)⁻¹ * u ^ k * w k := by
      funext k
      rw [tiltedLaw_singleton, ENNReal.div_eq_inv_mul]
      ac_rfl
    rw [hw]
    exact PlaneTree.simplyGeneratedLaw_tilt w ha ha' hu hu' n
  refine ⟨isProbabilityMeasure_tiltedLaw w hΦ hΦ', ?_, offspringMean_tiltedLaw w t⟩
  by_cases ht' : t = ⊤
  · subst t
    have hterm (k : ℕ) : w k * (⊤ : ℝ≥0∞) ^ k = w k * (1 : ℝ≥0∞) ^ k := by
      by_cases hk : k = 0
      · simp [hk]
      · have hw : w k = 0 := by
          by_contra hw
          exact ne_top_of_tsum_ne_top hΦ' k (by simp [hk, hw])
        simp [hk, hw]
    have hseries : (∑' k, w k * (⊤ : ℝ≥0∞) ^ k) = ∑' k, w k * (1 : ℝ≥0∞) ^ k :=
      tsum_congr hterm
    have htilt : tiltedLaw w ⊤ = tiltedLaw w 1 := by
      apply Measure.ext_of_singleton
      intro k
      rw [tiltedLaw_singleton, tiltedLaw_singleton, hterm k, hseries]
    have hΦ1 : ∑' k, w k * (1 : ℝ≥0∞) ^ k ≠ 0 := hseries ▸ hΦ
    have hΦ1' : ∑' k, w k * (1 : ℝ≥0∞) ^ k ≠ ⊤ := hseries ▸ hΦ'
    rw [htilt]
    exact finite_case 1 one_ne_zero ENNReal.one_ne_top hΦ1 hΦ1'
  · exact finite_case t ht ht' hΦ hΦ'

/-- With geometric offspring of parameter $`0 < p < 1`, the size-conditioned law at size {lean}`n`
gives every plane tree with {lean}`n` vertices the mass {lean}`1 / catalan (n - 1)`. For $`n \ge 1`
there are {lean}`catalan (n - 1)` such trees, so the law is uniform on them (Janson, Example 9.1);
for $`n = 0` there is no tree and the statement is vacuous, so no hypothesis $`1 \le n` is needed.
-/
theorem sizeConditionedLaw_geometric {p : unitInterval} (hp : p ≠ 0) (hp' : p ≠ 1)
    {n : ℕ} {t : TauCeti.PlaneTree Unit} (ht : t.size = n) :
    (geometricMeasure p).sizeConditionedLaw n {t} = ((catalan (n - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Measure.sizeConditionedLaw_def]
  have hp_pos : 0 < (p : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hq_pos : 0 < 1 - (p : ℝ) :=
    sub_pos.mpr (unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hp'))
  have ha : ENNReal.ofReal (p : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hb : ENNReal.ofReal (1 - (p : ℝ)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq_pos
  have hw : (fun k ↦ geometricMeasure p {k}) =
      fun k ↦ ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (1 - (p : ℝ)) ^ k * 1 := by
    funext k
    rw [geometricMeasure_singleton hp, ENNReal.ofReal_mul (pow_nonneg hq_pos.le k),
      ENNReal.ofReal_pow hq_pos.le]
    simp only [mul_one]
    ac_rfl
  rw [hw, PlaneTree.simplyGeneratedLaw_tilt (fun _ ↦ 1) ha ENNReal.ofReal_ne_top hb
    ENNReal.ofReal_ne_top n]
  exact PlaneTree.simplyGeneratedLaw_one_singleton t ht

end TauCeti.Probability
