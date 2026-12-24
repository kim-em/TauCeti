/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.SphereChart
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Boundary charts of an annulus

Let $`y` be a point of
$`\mathbb{R}^{n+1} = \operatorname{EuclideanSpace}(\mathbb{R}, \operatorname{Fin}(n + 1))` and
$`0 < r < R`. This file shows that the annulus
$`A = \operatorname{ball}(y, R) \cap (\operatorname{closedBall}(y, r))^c` has $`C^{1,\alpha}`
boundary in the form that the $`C^{1,\beta}` estimates up to the boundary take as input
({name (scope := "TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain")}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded`
and its Morrey-datum version): at every frontier point $`x` of $`A` there are rigid coordinates
$`e : \mathbb{R}^{n+1} \simeq \mathbb{R} \times \mathbb{R}^n` with $`e(x) = 0` in which, inside a
small cylinder, $`A` is the region strictly above the graph of a $`C^1` function
$`\gamma : \mathbb{R}^n \to \mathbb{R}` with $`\gamma 0 = 0` and $`\alpha`-Hölder derivative, for
every $`\alpha \le 1` ({forward}`TauCeti.exists_affineIsometryEquiv_graph_of_mem_frontier_annulus`).

The frontier of $`A` lies on its two spheres. On the outer sphere the chart is that of the ball of
radius $`R` ({name}`TauCeti.exists_affineIsometryEquiv_graph_ball`), and on the inner sphere that of
the exterior of the closed ball of radius $`r`
({name}`TauCeti.exists_affineIsometryEquiv_graph_compl_closedBall`), both with the fixed base
$`\mathbb{R}^n` that those estimates require. A cylinder of half-height and radius at most
$`(R - r) / 2` about the chart centre does not meet the other sphere, so inside it $`A` agrees with
the ball, respectively with the exterior.

Annuli are the comparison domains of barrier arguments at a boundary point, as in the proof of
Hopf's boundary-point lemma for divergence-form equations.

## References

* L. Rosales, _Generalizing Hopf's boundary point lemma_, Canad. Math. Bull. *62* (2019),
  arXiv:1806.07003, Lemma 3.1 (the $`C^{1,\alpha}` estimate on the annulus
  $`B_1 \setminus \operatorname{closedBall}(0, 1/2)`).
-/

public section

noncomputable section

open Metric Set
open scoped NNReal

namespace TauCeti

variable {n : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (n + 1))

/-- The conclusion of {forward}`exists_affineIsometryEquiv_graph_of_mem_frontier_annulus` at a point
{lean}`x` for a set {lean}`A`. -/
private def HasGraphChart (A : Set F) (x : F) (α : ℝ≥0) : Prop :=
  ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (h₀ r₀ : ℝ) (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
      HolderWith Kγ α (fderiv ℝ γ) ∧ ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ A ↔ γ z.snd < z.fst)

/-- On the outer sphere the annulus is, near {lean}`x`, the ball of radius {lean}`R`. -/
private theorem hasGraphChart_of_mem_sphere_outer {y x : F} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hx : x ∈ sphere y R) {α : ℝ≥0} (hα : α ≤ 1) :
    HasGraphChart (ball y R ∩ (closedBall y r)ᶜ) x α := by
  have : Fact (Module.finrank ℝ F = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hR : 0 < R := hr.trans hrR
  obtain ⟨e, γ, K, he, h0, hγ, hK, H⟩ := exists_affineIsometryEquiv_graph_ball (n := n) hR hx hα
  set h := min (R / 4) ((R - r) / 2)
  have hh : 0 < h := lt_min (by positivity) (by linarith)
  refine ⟨e, γ, h, h, K, he, hh, hh, h0, hγ, hK, fun z hz => ?_⟩
  have hd : dist (e.symm z) x < h + h := by
    rw [← e.dist_map, e.apply_symm_apply, he, dist_zero_right]
    exact mem_ball_zero_iff.1 (normalCylinder_subset_ball h h hz)
  have hout : e.symm z ∈ (closedBall y r)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, not_le]
    linarith [dist_triangle_left x y (e.symm z), mem_sphere.1 hx,
      min_le_right (R / 4) ((R - r) / 2)]
  rw [mem_inter_iff, and_iff_left hout]
  exact H z (normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz)

/-- On the inner sphere the annulus is, near {lean}`x`, the exterior of the closed ball of radius
{lean}`r`. -/
private theorem hasGraphChart_of_mem_sphere_inner {y x : F} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hx : x ∈ sphere y r) {α : ℝ≥0} (hα : α ≤ 1) :
    HasGraphChart (ball y R ∩ (closedBall y r)ᶜ) x α := by
  have : Fact (Module.finrank ℝ F = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, γ, K, he, h0, hγ, hK, H⟩ :=
    exists_affineIsometryEquiv_graph_compl_closedBall (n := n) hr hx hα
  set h := min (r / 4) ((R - r) / 2)
  have hh : 0 < h := lt_min (by positivity) (by linarith)
  refine ⟨e, γ, h, h, K, he, hh, hh, h0, hγ, hK, fun z hz => ?_⟩
  have hd : dist (e.symm z) x < h + h := by
    rw [← e.dist_map, e.apply_symm_apply, he, dist_zero_right]
    exact mem_ball_zero_iff.1 (normalCylinder_subset_ball h h hz)
  have hin : e.symm z ∈ ball y R := by
    rw [mem_ball]
    linarith [dist_triangle (e.symm z) x y, mem_sphere.1 hx, min_le_right (r / 4) ((R - r) / 2)]
  rw [mem_inter_iff, and_iff_right hin]
  exact H z (normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz)

/-- *$`C^{1,\alpha}` boundary charts of an annulus.* Let $`0 < r < R` and let {lean}`x` be a
frontier point of the annulus
$`A = \operatorname{ball}(y, R) \cap (\operatorname{closedBall}(y, r))^c` of $`\mathbb{R}^{n+1}`.
There are rigid coordinates $`e : \mathbb{R}^{n+1} \simeq \mathbb{R} \times \mathbb{R}^n` with
$`e(x) = 0` and a $`C^1` function $`\gamma : \mathbb{R}^n \to \mathbb{R}` with $`\gamma 0 = 0` whose
derivative is {lean}`α`-Hölder, $`\alpha \le 1`, such that inside the normal cylinder of half-height
$`h_0` and radius $`r_0` about the origin, $`A` is the region strictly above the graph of $`\gamma`.
-/
theorem exists_affineIsometryEquiv_graph_of_mem_frontier_annulus {y x : F} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hx : x ∈ frontier (ball y R ∩ (closedBall y r)ᶜ)) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
      (h₀ r₀ : ℝ) (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀,
          (e.symm z ∈ ball y R ∩ (closedBall y r)ᶜ ↔ γ z.snd < z.fst) :=
  (frontier_ball_inter_compl_closedBall_subset y r R hx).elim
    (hasGraphChart_of_mem_sphere_outer hr hrR · hα) (hasGraphChart_of_mem_sphere_inner hr hrR · hα)

end TauCeti
