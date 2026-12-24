/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Gradient
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Morse.Trajectory
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# The space of trajectories of $`\cos \theta` on the Klein bottle is the connected double cover

On the Klein bottle $`K = (\mathbb{R} \times S^1) / ((t + 1, z) \sim (t, \operatorname{conj}(z)))`
({name}`TauCeti.KleinBottle`), write $`[t, \theta]` for the point $`[t, e^{i\theta}]`
({name}`TauCeti.KleinBottle.mkAngle`). The height $`[t, \theta] \mapsto \cos \theta`
({name}`TauCeti.KleinBottle.height`) is Morse–Bott, with the maximum circle $`C_1 = \{\theta = 0\}`,
whose negative normal line is the Möbius line, and the minimum circle $`C_0 = \{\theta = \pi\}`.
Equip $`K` with the product metric $`h(\theta) \, d\theta^2 + dt^2`
({name}`TauCeti.KleinBottle.productRiemannianMetric`) for a $`C^n` profile $`h > 0`, even and
$`2\pi`-periodic, with $`n \ge 1`. This file identifies the space $`\mathcal{M}(C_1, C_0)` of
unparametrized negative gradient trajectories from $`C_1` to $`C_0` with the circle
$`\mathbb{R} / 2\mathbb{Z}`, and both of its endpoint maps with the connected double cover
$`\mathbb{R} / 2\mathbb{Z} \to \mathbb{R} / \mathbb{Z}` of the critical circles.

*The flow.* $`K` is compact, so the negative gradient of the height generates a global flow
({forward}`TauCeti.KleinBottle.heightFlow`). Its flow lines are the images under the angular cover
$`(\theta, t) \mapsto [t, \theta]` of the integral curves of
$`(\sin \theta / h(\theta)) \, \partial_\theta` on the plane
({forward}`TauCeti.KleinBottle.heightFlow_angleCover`), described in
{module}`TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Gradient`.

*The connecting set.* The points on trajectories from $`C_1` to $`C_0` form the set
$`W^u(C_1) \cap W^s(C_0)` ({forward}`TauCeti.KleinBottle.connectingSet`). It is exactly the
complement of the two critical circles, the set where the height lies strictly between $`-1` and
$`1` ({forward}`TauCeti.KleinBottle.connectingSet_eq`): off the critical circles every trajectory
runs from $`C_1` to $`C_0`, while on them the flow is stationary and a point cannot lie on both
circles.

*The trajectory space.* Along each such trajectory the angle $`\theta` increases strictly in
$`(0, \pi)`, so the height decreases strictly
({forward}`TauCeti.KleinBottle.strictAnti_height_heightFlow`) and crosses the level $`0` exactly
once. That level is the circle $`\mathbb{R} / 2\mathbb{Z}`, embedded by
{name}`TauCeti.KleinBottle.levelSlice`, $`[s] \mapsto [s, \pi / 2]`. Since the quotient of an
invariant set by time translation is homeomorphic to any level slice
({name}`Flow.orbitQuotientHomeomorphLevelSlice`), $`\mathcal{M}(C_1, C_0)` is homeomorphic to
$`\mathbb{R} / 2\mathbb{Z}` ({forward}`TauCeti.KleinBottle.trajectoryHomeomorph`), the trajectory
through $`[s, \pi / 2]` corresponding to $`[s]`. In particular it is connected
({forward}`TauCeti.KleinBottle.connectedSpace_quotient_orbitRelOn_connectingSet`).

*The endpoint maps.* The trajectory corresponding to $`[s] \in \mathbb{R} / 2\mathbb{Z}` runs from
the point $`[s]` of $`C_1 \cong \mathbb{R} / \mathbb{Z}` to the point $`[s]` of
$`C_0 \cong \mathbb{R} / \mathbb{Z}`, the critical circles being parametrized by
{name}`TauCeti.KleinBottle.criticalCircle`
({forward}`TauCeti.KleinBottle.tendsto_heightFlow_of_trajectoryHomeomorph_eq`). So both endpoint
maps are the same covering $`\mathbb{R} / 2\mathbb{Z} \to \mathbb{R} / \mathbb{Z}`,
$`[s] \mapsto [s]`, of degree two: over each point $`[s]` of a critical circle lie the two
trajectories $`[s]` and $`[s + 1]`.

The identification is a homeomorphism; the signs of the two sheets over a base arc, which make the
trajectory correspondence $`C_*(C_1; o(\nu^-)) \to C_*(C_0)` vanish, are discussed in
{module}`TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Trajectory` but not formalized.

## Main definitions

* {forward}`TauCeti.KleinBottle.heightFlow`: the negative gradient flow of the height for the
  product metric.
* {forward}`TauCeti.KleinBottle.connectingSet`: the points on trajectories from $`C_1` to $`C_0`.
* {forward}`TauCeti.KleinBottle.trajectoryHomeomorph`: the homeomorphism from
  $`\mathcal{M}(C_1, C_0)` to $`\mathbb{R} / 2\mathbb{Z}`.

## Main results

* {forward}`TauCeti.KleinBottle.connectingSet_eq`: the connecting set is the complement of the
  critical circles.
* {forward}`TauCeti.KleinBottle.connectingSet_inter_eq_range_levelSlice`: its level slice is
  $`\mathbb{R} / 2\mathbb{Z}`.
* {forward}`TauCeti.KleinBottle.trajectoryHomeomorph_symm_apply`: the trajectory corresponding to a
  point of $`\mathbb{R} / 2\mathbb{Z}`.
* {forward}`TauCeti.KleinBottle.tendsto_heightFlow_of_trajectoryHomeomorph_eq`: both endpoint maps
  are the double cover $`\mathbb{R} / 2\mathbb{Z} \to \mathbb{R} / \mathbb{Z}`.

## Implementation notes

The construction of the trajectory space (connecting set, level slice, orbit quotient) follows
{module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Trajectory.Space`,
whose
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Trajectory.Space")}`TauCeti.sphereCircleTrajectoryHomeomorph`
is built from {name}`Flow.orbitQuotientHomeomorphLevelSlice` in the same way, there with the Klein
bottle as the trajectory space.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology and its orientation local systems).
* A. Banyaga and D. Hurtubise, _Lectures on Morse homology_, Kluwer Texts in the Mathematical
  Sciences 29, Springer, 2004, Chapter 6 (trajectory spaces between critical submanifolds).
-/

public section

noncomputable section

open Real Set Filter Topology Function Bundle
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold

namespace KleinBottle

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) (hpos : ∀ θ, 0 < h θ) (heven : h.Even)
  (hhp : Periodic h (2 * π)) (hn : 1 ≤ n)

/-! ### The negative gradient flow -/

/-- *The negative gradient flow* of the height $`[t, \theta] \mapsto \cos \theta` on the Klein
bottle, for the product metric $`h(\theta) \, d\theta^2 + dt^2` of a $`C^n` profile with $`n \ge 1`.
It is defined for all times since the Klein bottle is compact. -/
def heightFlow : Flow ℝ KleinBottle :=
  letI := productRiemannianBundle hh hpos heven hhp
  globalFlow _ (contMDiff_neg_mgradient_height hh hpos heven hhp hn)
    (isCompleteVectorField_of_compactSpace
      (contMDiff_neg_mgradient_height hh hpos heven hhp hn))

/-- The flow lines of {name}`TauCeti.KleinBottle.heightFlow` are negative gradient trajectories of
the height. -/
theorem isMIntegralCurve_heightFlow (x : KleinBottle) :
    letI := productRiemannianBundle hh hpos heven hhp
    IsMIntegralCurve (fun σ ↦ heightFlow hh hpos heven hhp hn σ x)
      (-mgradient (𝓘(ℝ).prod (𝓡 1)) height) := by
  let := productRiemannianBundle hh hpos heven hhp
  exact isMIntegralCurve_globalFlow _ _ x

/-- *Flow lines are read off the plane.* If {lean}`γ` is an integral curve of
$`(\sin \theta / h(\theta)) \, \partial_\theta` on the plane of angular coordinates, the flow moves
{lean}`[γ 0]` along $`\sigma \mapsto [\gamma \sigma]`. -/
theorem heightFlow_angleCover {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (σ : ℝ) :
    heightFlow hh hpos heven hhp hn σ (angleCover (γ 0)) = angleCover (γ σ) := by
  let := productRiemannianBundle hh hpos heven hhp
  exact globalFlow_eq_of_isMIntegralCurve _ _
    (isMIntegralCurve_angleCover_comp_of_hasDerivAt_shearedTorusField hh hpos heven hhp hγ) σ

/-! ### The connecting set -/

/-- The points of the Klein bottle on negative gradient trajectories of the height from the maximum
circle $`C_1 = \{\theta = 0\}` to the minimum circle $`C_0 = \{\theta = \pi\}`: the intersection
$`W^u(C_1) \cap W^s(C_0)` of the unstable set of $`C_1` and the stable set of $`C_0` for
{name}`TauCeti.KleinBottle.heightFlow`. Its quotient by time translation is the space
$`\mathcal{M}(C_1, C_0)` of unparametrized trajectories from $`C_1` to $`C_0`. -/
def connectingSet : Set KleinBottle :=
  (⋃ x ∈ range (criticalCircle 1 (.inl rfl)), (heightFlow hh hpos heven hhp hn).unstableSet x) ∩
    ⋃ y ∈ range (criticalCircle (-1) (.inr rfl)), (heightFlow hh hpos heven hhp hn).stableSet y

/-- The set of points on trajectories from $`C_1` to $`C_0` is invariant under the flow. -/
theorem isInvariant_connectingSet :
    IsInvariant (heightFlow hh hpos heven hhp hn) (connectingSet hh hpos heven hhp hn) :=
  Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ _ _

/-- *The connecting set is the complement of the critical circles.* A point of the Klein bottle
lies on a trajectory from $`C_1` to $`C_0` exactly when its height lies strictly between $`-1` and
$`1`. -/
theorem connectingSet_eq : connectingSet hh hpos heven hhp hn = height ⁻¹' Ioo (-1) 1 := by
  let := productRiemannianBundle hh hpos heven hhp
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := mem_iUnion₂.1 hx.1
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := mem_iUnion₂.1 hx.2
    rw [Flow.mem_unstableSet] at ha
    rw [Flow.mem_stableSet] at hb
    obtain ⟨t, θ, -, rfl⟩ := exists_mkAngle_eq x
    rw [mem_preimage, height_mkAngle]
    by_contra hcos
    -- On a critical circle the flow is stationary, so both limits are the point itself.
    have hsin : sin θ = 0 := by
      have hsq : cos θ ^ 2 = 1 := by
        rcases not_and_or.1 hcos with hc | hc <;> push Not at hc <;>
          nlinarith [neg_one_le_cos θ, cos_le_one θ]
      exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sin_sq_add_cos_sq θ])
    have hconst := eq_const_of_isMIntegralCurve_of_sin_eq_zero hh hpos heven hhp hn
      (isMIntegralCurve_heightFlow hh hpos heven hhp hn (mkAngle t θ)) (x := (θ, t)) hsin
      (by rw [Flow.map_zero_apply, angleCover_apply])
    rw [hconst] at ha hb
    have heq := (tendsto_nhds_unique tendsto_const_nhds ha).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hb)
    have := congrArg height heq
    norm_num [height_criticalCircle] at this
  · obtain ⟨t, hbot, htop, -⟩ := exists_tendsto_of_isMIntegralCurve_of_height_mem_Ioo hh hpos
      heven hhp hn (isMIntegralCurve_heightFlow hh hpos heven hhp hn x)
      (by rwa [Flow.map_zero_apply])
    exact ⟨mem_iUnion₂.2 ⟨_, mem_range_self _, Flow.mem_unstableSet.2 hbot⟩,
      mem_iUnion₂.2 ⟨_, mem_range_self _, Flow.mem_stableSet.2 htop⟩⟩

/-- *The height decreases strictly along the trajectories from $`C_1` to $`C_0`.* -/
theorem strictAnti_height_heightFlow {x : KleinBottle} (hx : height x ∈ Ioo (-1) 1) :
    StrictAnti fun σ ↦ height (heightFlow hh hpos heven hhp hn σ x) := by
  let := productRiemannianBundle hh hpos heven hhp
  have := isContMDiffRiemannianBundle_one_productRiemannianBundle hh hpos heven hhp hn
  refine IsMIntegralCurve.strictAnti_comp_neg_mgradient
    (isMIntegralCurve_heightFlow hh hpos heven hhp hn x) (contMDiff_height.of_le (by simp)) ?_
  rw [Flow.map_zero_apply, criticalPoints_height]
  rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> norm_num [height_criticalCircle] at hx

/-- *Every trajectory from $`C_1` to $`C_0` crosses the level $`\{\operatorname{height} = 0\}`.* -/
theorem exists_height_heightFlow_eq_zero {x : KleinBottle} (hx : height x ∈ Ioo (-1) 1) :
    ∃ σ, height (heightFlow hh hpos heven hhp hn σ x) = 0 := by
  let := productRiemannianBundle hh hpos heven hhp
  obtain ⟨t, hbot, htop, -⟩ := exists_tendsto_of_isMIntegralCurve_of_height_mem_Ioo hh hpos
    heven hhp hn (isMIntegralCurve_heightFlow hh hpos heven hhp hn x)
    (by rwa [Flow.map_zero_apply])
  have hcont := contMDiff_height.continuous
  exact Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hcont.comp ((heightFlow hh hpos heven hhp hn).continuous continuous_id continuous_const))
    hcont.continuousAt hcont.continuousAt ⟨Flow.mem_unstableSet.2 hbot, Flow.mem_stableSet.2 htop⟩
    (by norm_num [height_criticalCircle])

/-! ### The trajectory space -/

/-- *The level slice of the trajectories from $`C_1` to $`C_0` is the circle
$`\mathbb{R} / 2\mathbb{Z}`.* The points on trajectories from $`C_1` to $`C_0` at height $`0` are
the points $`[s, \pi / 2]` of the image of {name}`TauCeti.KleinBottle.levelSlice`. -/
theorem connectingSet_inter_eq_range_levelSlice :
    connectingSet hh hpos heven hhp hn ∩ {x | height x = 0} = range levelSlice := by
  rw [connectingSet_eq, range_levelSlice]
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨And.right, fun hx ↦ ⟨?_, hx⟩⟩
  rw [hx]
  norm_num

/-- Every point $`[s, \pi / 2]` of the level slice lies on a trajectory from $`C_1` to $`C_0`. -/
theorem levelSlice_mem_connectingSet (s : AddCircle (2 : ℝ)) :
    levelSlice s ∈ connectingSet hh hpos heven hhp hn :=
  (connectingSet_inter_eq_range_levelSlice hh hpos heven hhp hn ▸ mem_range_self s).1

/-- *The space of trajectories from $`C_1` to $`C_0` is the circle $`\mathbb{R} / 2\mathbb{Z}`.* The
quotient $`\mathcal{M}(C_1, C_0)` of the set of points on negative gradient trajectories of the
height from the maximum circle $`C_1` to the minimum circle $`C_0` by time translation is
homeomorphic to $`\mathbb{R} / 2\mathbb{Z}`. The trajectory through $`[s, \pi / 2]` corresponds to
$`[s]` ({forward}`TauCeti.KleinBottle.trajectoryHomeomorph_symm_apply`). -/
def trajectoryHomeomorph :
    Quotient ((heightFlow hh hpos heven hhp hn).orbitRelOn (connectingSet hh hpos heven hhp hn)) ≃ₜ
      AddCircle (2 : ℝ) :=
  (Flow.orbitQuotientHomeomorphLevelSlice (c := 0) (isInvariant_connectingSet hh hpos heven hhp hn)
      contMDiff_height.continuous.continuousOn
      (fun _ hx ↦ strictAnti_height_heightFlow hh hpos heven hhp hn
        ((connectingSet_eq hh hpos heven hhp hn).le hx))
      (fun _ hx ↦ exists_height_heightFlow_eq_zero hh hpos heven hhp hn
        ((connectingSet_eq hh hpos heven hhp hn).le hx))).trans
    ((Homeomorph.setCongr (connectingSet_inter_eq_range_levelSlice hh hpos heven hhp hn)).trans
      isClosedEmbedding_levelSlice.isEmbedding.toHomeomorph.symm)

/-- The point $`[s]` of $`\mathbb{R} / 2\mathbb{Z}` corresponds to the trajectory through
$`[s, \pi / 2]`. -/
@[simp]
theorem trajectoryHomeomorph_symm_apply (s : AddCircle (2 : ℝ)) :
    (trajectoryHomeomorph hh hpos heven hhp hn).symm s =
      Quotient.mk _ ⟨levelSlice s, levelSlice_mem_connectingSet hh hpos heven hhp hn s⟩ := by
  rw [trajectoryHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm, Flow.orbitQuotientHomeomorphLevelSlice_symm_apply]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  simp [Homeomorph.setCongr_symm_apply]

/-- A trajectory from $`C_1` to $`C_0` corresponds to $`[s]` exactly when it passes through
$`[s, \pi / 2]`. -/
theorem trajectoryHomeomorph_mk_eq_iff (x : connectingSet hh hpos heven hhp hn)
    (s : AddCircle (2 : ℝ)) :
    trajectoryHomeomorph hh hpos heven hhp hn (Quotient.mk _ x) = s ↔
      ∃ τ, heightFlow hh hpos heven hhp hn τ (levelSlice s) = x := by
  rw [← Homeomorph.eq_symm_apply, trajectoryHomeomorph_symm_apply, Quotient.eq,
    Flow.orbitRelOn_apply]

/-- *The space of trajectories from $`C_1` to $`C_0` is connected*, as a circle. -/
theorem connectedSpace_quotient_orbitRelOn_connectingSet :
    ConnectedSpace
      (Quotient ((heightFlow hh hpos heven hhp hn).orbitRelOn
        (connectingSet hh hpos heven hhp hn))) :=
  (trajectoryHomeomorph hh hpos heven hhp hn).symm.surjective.connectedSpace
    (trajectoryHomeomorph hh hpos heven hhp hn).symm.continuous

/-! ### The endpoint maps -/

/-- *The endpoints of the trajectory through $`[s, \pi / 2]`* are the point $`[s]` of the maximum
circle $`C_1 \cong \mathbb{R} / \mathbb{Z}` (source) and the point $`[s]` of the minimum circle
$`C_0 \cong \mathbb{R} / \mathbb{Z}` (target). -/
theorem tendsto_heightFlow_levelSlice (s : ℝ) :
    Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ (levelSlice s)) atBot
        (𝓝 (criticalCircle 1 (.inl rfl) s)) ∧
      Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ (levelSlice s)) atTop
        (𝓝 (criticalCircle (-1) (.inr rfl) s)) := by
  let := productRiemannianBundle hh hpos heven hhp
  exact tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi hh hpos heven hhp hn
    (isMIntegralCurve_heightFlow hh hpos heven hhp hn _) (θ := π / 2)
    ⟨pi_div_two_pos, half_lt_self pi_pos⟩ (by rw [Flow.map_zero_apply, levelSlice_coe])

/-- *Both endpoint maps are the double cover.* A trajectory from $`C_1` to $`C_0` corresponding to
the point $`[s]` of $`\mathbb{R} / 2\mathbb{Z}` starts at the point $`[s]` of
$`C_1 \cong \mathbb{R} / \mathbb{Z}` and ends at the point $`[s]` of
$`C_0 \cong \mathbb{R} / \mathbb{Z}`. So the source map $`\mathcal{M}(C_1, C_0) \to C_1` and the
target map $`\mathcal{M}(C_1, C_0) \to C_0` are the same covering
$`\mathbb{R} / 2\mathbb{Z} \to \mathbb{R} / \mathbb{Z}`, $`[s] \mapsto [s]`. -/
theorem tendsto_heightFlow_of_trajectoryHomeomorph_eq
    (x : connectingSet hh hpos heven hhp hn) {s : ℝ}
    (hs : trajectoryHomeomorph hh hpos heven hhp hn (Quotient.mk _ x) = s) :
    Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ x) atBot
        (𝓝 (criticalCircle 1 (.inl rfl) s)) ∧
      Tendsto (fun σ ↦ heightFlow hh hpos heven hhp hn σ x) atTop
        (𝓝 (criticalCircle (-1) (.inr rfl) s)) := by
  obtain ⟨τ, hτ⟩ := (trajectoryHomeomorph_mk_eq_iff hh hpos heven hhp hn x s).1 hs
  simp only [← hτ, ← Flow.map_add]
  obtain ⟨hbot, htop⟩ := tendsto_heightFlow_levelSlice hh hpos heven hhp hn s
  exact ⟨hbot.comp (tendsto_atBot_add_const_right _ τ tendsto_id),
    htop.comp (tendsto_atTop_add_const_right _ τ tendsto_id)⟩

end KleinBottle

end TauCeti
