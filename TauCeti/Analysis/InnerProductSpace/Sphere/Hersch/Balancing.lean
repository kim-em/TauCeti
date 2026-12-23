/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Sphere.Hersch.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Hersch's conformal balancing lemma

Adapted from Giada Franz's local formalization of Hersch's balancing lemma.

Let $`(X, \mu)` be a finite measure space and $`\Phi : X \to E` an almost everywhere strongly
measurable map into a finite-dimensional real inner product space, taking values almost everywhere
on the unit sphere, whose fibres over its points are null. Then some conformal map $`T_a` of Hersch
({name}`TauCeti.herschMap`), $`\|a\| < 1`, balances $`\Phi`: $`\int T_a \circ \Phi \, d\mu = 0`.

For $`\mu = 0`, take $`a = 0`. Otherwise the proof follows Hersch. The barycentre
$`G(a) = \int T_a \circ \Phi \, d\mu` is continuous on the closed unit ball by dominated
convergence: $`\|T_a\| \le 1` there, and $`a \mapsto T_a(\Phi q)` is continuous at $`a_0` unless
$`\langle a_0, \Phi(q) \rangle = -1`, which happens only for $`\|a_0\| = 1` and $`\Phi q = -a_0`, on
a null set. On the unit sphere $`T_v(x) = v` for almost every $`x = \Phi q`, so $`G(v) = \mu(X) v`.
Applying {name}`ContinuousOn.exists_mem_ball_eq_zero_of_not_sameRay` to $`-G` gives a zero in the
open ball.

For a nonconstant holomorphic map of a compact Riemann surface to the sphere the fibres are
finite, so the hypothesis holds for its area measure.

## Main result

* {forward}`TauCeti.exists_integral_herschMap_eq_zero`: Hersch's balancing lemma.

## References

* J. Hersch, _Quatre propriétés isopérimétriques de membranes sphériques homogènes_,
  C. R. Acad. Sci. Paris Sér. A-B 270 (1970), A1645–A1648.
* P. C. Yang and S.-T. Yau, *Eigenvalues of the Laplacian of compact Riemann surfaces and
  minimal submanifolds*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 7 (1980), 55–63, p. 59.
* O. Chodosh, _Lecture notes on minimal surfaces_, proof of Theorem 34.5.
-/

public section

open Filter Metric MeasureTheory Set Topology RealInnerProductSpace

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace X] {μ : Measure X} {Φ : X → E}

/-- For each fixed {lean}`a` in the closed unit ball, $`\langle a, \Phi(q) \rangle \ne -1` almost
everywhere. -/
private theorem ae_inner_ne_neg_one (hΦ : ∀ᵐ q ∂μ, Φ q ∈ sphere (0 : E) 1)
    (hfib : ∀ v ∈ sphere (0 : E) 1, μ (Φ ⁻¹' {v}) = 0) {a : E} (ha : ‖a‖ ≤ 1) :
    ∀ᵐ q ∂μ, ⟪a, Φ q⟫ ≠ -1 := by
  rcases ha.lt_or_eq with ha | ha
  · exact hΦ.mono fun q hq ↦ inner_ne_neg_one ha (mem_sphere_zero_iff_norm.1 hq).le
  · have hnull : ∀ᵐ q ∂μ, Φ q ≠ -a := by
      rw [ae_iff]
      simpa only [not_not, Set.preimage, mem_singleton_iff] using hfib (-a) (by simp [ha])
    filter_upwards [hΦ, hnull] with q hq hne
    intro hinner
    exact hne ((inner_eq_neg_one_iff_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hq) ha).1
      (by rwa [real_inner_comm]))

/-- On the unit sphere, $`\int T_v \circ \Phi \, d\mu = \mu(X) v`. -/
private theorem integral_herschMap_of_norm_eq_one [CompleteSpace E]
    (hΦ : ∀ᵐ q ∂μ, Φ q ∈ sphere (0 : E) 1)
    (hfib : ∀ v ∈ sphere (0 : E) 1, μ (Φ ⁻¹' {v}) = 0) {v : E} (hv : ‖v‖ = 1) :
    ∫ q, herschMap v (Φ q) ∂μ = μ.real univ • v := by
  rw [← integral_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_inner_ne_neg_one hΦ hfib hv.le] with q hq
  exact herschMap_of_norm_eq_one hv hq

variable [FiniteDimensional ℝ E]

/-- The barycentre $`a \mapsto \int T_a \circ \Phi \, d\mu` is continuous on the closed unit ball.
-/
private theorem continuousOn_integral_herschMap [IsFiniteMeasure μ] (hΦm : AEStronglyMeasurable Φ μ)
    (hΦ : ∀ᵐ q ∂μ, Φ q ∈ sphere (0 : E) 1) (hfib : ∀ v ∈ sphere (0 : E) 1, μ (Φ ⁻¹' {v}) = 0) :
    ContinuousOn (fun a ↦ ∫ q, herschMap a (Φ q) ∂μ) (closedBall (0 : E) 1) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro a ha
  rw [mem_closedBall_zero_iff] at ha
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ 1)
    (Eventually.of_forall fun b ↦
      ((measurable_herschMap b).comp_aemeasurable hΦm.aemeasurable).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun b hb ↦ hΦ.mono fun q hq ↦
      norm_herschMap_le_one (mem_closedBall_zero_iff.1 hb) (mem_sphere_zero_iff_norm.1 hq))
    (integrable_const 1) ?_
  filter_upwards [ae_inner_ne_neg_one hΦ hfib ha] with q hq
  exact (continuousAt_herschMap_left hq).continuousWithinAt

/-- *Hersch's balancing lemma.* Let {lean}`μ` be a finite measure and {lean}`Φ` an almost everywhere
strongly measurable map into a finite-dimensional real inner product space, taking values on the
unit sphere almost everywhere, whose fibres over its points are null. Then there is $`a` with
$`\|a\| < 1` such that the composition of {lean}`Φ` with Hersch's conformal map $`T_a` has
barycentre zero: $`\int T_a \circ \Phi \, d\mu = 0`. -/
theorem exists_integral_herschMap_eq_zero [IsFiniteMeasure μ]
    (hΦm : AEStronglyMeasurable Φ μ) (hΦ : ∀ᵐ q ∂μ, Φ q ∈ sphere (0 : E) 1)
    (hfib : ∀ v ∈ sphere (0 : E) 1, μ (Φ ⁻¹' {v}) = 0) :
    ∃ a ∈ ball (0 : E) 1, ∫ q, herschMap a (Φ q) ∂μ = 0 := by
  by_cases hμ : μ = 0
  · subst μ
    exact ⟨0, by simp, by simp⟩
  set G : E → E := fun a ↦ ∫ q, herschMap a (Φ q) ∂μ with hG
  have hc : 0 < μ.real univ := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨Measure.measure_univ_pos.2 hμ, measure_lt_top μ univ⟩
  have hbd (a : E) (ha : a ∈ sphere (0 : E) 1) : ¬ SameRay ℝ (a - 0) (-G a) := by
    simp only [sub_zero, hG]
    rw [integral_herschMap_of_norm_eq_one hΦ hfib
      (mem_sphere_zero_iff_norm.1 ha), ← neg_smul, sameRay_smul_right_iff]
    exact not_or.2 ⟨not_le.2 (neg_lt_zero.2 hc), ne_of_mem_sphere ha one_ne_zero⟩
  obtain ⟨a, ha, hzero⟩ := (continuousOn_integral_herschMap hΦm hΦ hfib).neg
    |>.exists_mem_ball_eq_zero_of_not_sameRay zero_le_one hbd
  exact ⟨a, ha, neg_eq_zero.1 hzero⟩

end TauCeti
