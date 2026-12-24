/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Dynamics.Billiard.ConvexTable.TwistLift
import TauCeti.Dynamics.TwistMap.OpenStrip.OfClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard lift of a convex table is a monotone twist map of the open strip

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, of class $`C^k`, with billiard lift
$`F(s, \delta) = (s_1, \delta_1)` ({name}`TauCeti.ConvexTable.billiardLift`). On the open strip
$`\mathbb{R} \times (0, \pi)` the lift is a homeomorphism onto the strip, the open partial
homeomorphism underlying {name}`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph`, and:

* for every table it is a positive twist lift of the open strip
  ({forward}`TauCeti.ConvexTable.isOpenStripTwistLift_billiardLiftPartialDiffeomorph`): it commutes
  with the deck translation, its exit parameter $`s_1(s, \cdot)` is strictly increasing, and
  $`\delta_1 \to 0` as $`\delta \to 0`, $`\delta_1 \to \pi` as $`\delta \to \pi`, uniformly in $`s`.
  This is the twist lift of the closed strip
  ({name}`TauCeti.ConvexTable.isTwistLift_closedBilliardLift`) read on the open strip
  ({name}`TauCeti.IsTwistLift.isOpenStripTwistLift`).
* for $`k \ge 2` it is a monotone twist map of the open strip in the coordinates $`(s, \delta)`
  ({forward}`TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftPartialDiffeomorph`): a $`C^1`
  diffeomorphism of the strip with $`\partial s_1/\partial\delta > 0`
  ({name}`TauCeti.ConvexTable.deriv_exitParam_pos`).

## References

* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- *The billiard lift is a twist lift of the open strip.* For every convex table the billiard lift,
as the open partial homeomorphism underlying
{name}`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph` (for any admissible smoothness
{lean}`n`), is a positive twist lift with period {lean}`ℓ` on the open strip
$`\mathbb{R} \times (0, \pi)`: it commutes with the deck translation, the exit parameter
$`s_1(s, \cdot)` is strictly increasing, and $`\delta_1` tends to $`0` as $`\delta` does and to
$`\pi` as $`\delta` does, uniformly in $`s`. -/
theorem isOpenStripTwistLift_billiardLiftPartialDiffeomorph {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    IsOpenStripTwistLift ℓ (Ioo 0 Real.pi)
      (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph :=
  T.isTwistLift_closedBilliardLift.isOpenStripTwistLift Fact.out Real.pi_pos
    (T.billiardLiftPartialDiffeomorph_source hn) (T.billiardLiftPartialDiffeomorph_target hn)
    fun x _ hy => by
      rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph]
      exact T.closedBilliardLift_of_mem_Ioo x hy

/-- On the strip, the derivative of the billiard lift in the direction $`(0, 1)` has first
component $`\partial s_1/\partial\delta`, for a table of class $`C^2`. -/
theorem fderiv_billiardLift_apply_zero_one_fst (hk : 2 ≤ k) {s δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) :
    (fderiv ℝ T.billiardLift (s, δ) (0, 1)).1 = deriv (T.exitParam s) δ := by
  have hd : DifferentiableAt ℝ T.billiardLift (s, δ) := by
    refine ((T.contDiffOn_billiardLift (n := 1)
      (by simpa [one_add_one_eq_two] using WithTop.coe_le_coe.2 hk)).differentiableOn
      one_ne_zero).differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hδ⟩)
  have h : HasDerivAt (fun δ' => (T.billiardLift (s, δ')).1)
      (fderiv ℝ T.billiardLift (s, δ) (0, 1)).1 δ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_slice_right hd)
  have he : (fun δ' => (T.billiardLift (s, δ')).1) =ᶠ[𝓝 δ] T.exitParam s := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with δ' hδ'
    exact T.billiardLift_fst hδ'
  exact (h.congr_of_eventuallyEq he.symm).deriv.symm

/-- *The billiard map is a monotone twist map.* For a convex table of class $`C^k`, $`k \ge 2`, the
billiard lift, as the open partial homeomorphism underlying
{name}`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph` (for any admissible smoothness
{lean}`n`), is a monotone twist map with period {lean}`ℓ` of the open strip
$`\mathbb{R} \times (0, \pi)` in the coordinates $`(s, \delta)`: a $`C^1` diffeomorphism of the
strip, a positive twist lift preserving both ends, with $`\partial s_1/\partial\delta > 0`
everywhere (Katok–Hasselblatt, Section 9.2). -/
theorem isMonotoneTwistMap_billiardLiftPartialDiffeomorph (hk : 2 ≤ k) {n : WithTop ℕ∞}
    (hn : n + 1 ≤ k) :
    IsMonotoneTwistMap ℓ (Ioo 0 Real.pi)
      (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph where
  toIsOpenStripTwistLift := T.isOpenStripTwistLift_billiardLiftPartialDiffeomorph hn
  contDiffOn := by
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph]
    exact T.contDiffOn_billiardLift (n := 1)
      (by simpa [one_add_one_eq_two] using WithTop.coe_le_coe.2 hk)
  contDiffOn_symm := (T.contDiffOn_billiardLiftInv (n := 1)
    (by simpa [one_add_one_eq_two] using WithTop.coe_le_coe.2 hk)).congr
    fun p _ => T.billiardLiftPartialDiffeomorph_symm_apply hn p
  fderiv_fst_pos p hp := by
    obtain ⟨s, δ⟩ := p
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph,
      T.fderiv_billiardLift_apply_zero_one_fst hk hp.2]
    exact T.deriv_exitParam_pos hp.2

end ConvexTable

end TauCeti
