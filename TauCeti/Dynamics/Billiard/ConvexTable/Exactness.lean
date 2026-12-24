/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of the billiard ball map of a convex table

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, with billiard lift
$`F(s, \delta) = (s_1, \delta_1)` ({name}`TauCeti.ConvexTable.billiardLift`) and chord length
$`L(s, s_1) = |\gamma(s_1) - \gamma(s)|` ({name}`TauCeti.ConvexTable.chordLength`). Along the graph
of the lift, the chord length is a primitive of $`\cos \delta_1 ds_1 - \cos \delta ds`:

* $`dL = \cos \delta_1 \, ds_1 - \cos \delta \, ds` at $`(s, F_1(s, \delta))`
  ({forward}`TauCeti.ConvexTable.hasFDerivAt_chordLength_billiardLift`), for every table of class
  $`C^1`;
* $`\partial_\delta (L(s, F_1(s, \delta))) = \cos \delta_1 \, \partial_\delta F_1`
  ({forward}`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam`), for every table of class
  $`C^1`;
* $`\partial_s (L(s, F_1(s, \delta))) = \cos \delta_1 \, \partial_s F_1 - \cos \delta` whenever
  $`F_1(\cdot, \delta)` is differentiable at $`s`
  ({forward}`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam_left`). For a table of class
  $`C^2` it is differentiable there, with
  $`\partial_s F_1 = (\kappa(s) L - \sin \delta) / \sin \delta_1`
  ({name}`TauCeti.ConvexTable.hasDerivAt_exitParam_left`), which gives
  $`\partial_s (L(s, F_1(s, \delta))) = \cos \delta_1 (\kappa(s) L - \sin \delta) / \sin \delta_1 - \cos \delta`
  ({forward}`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam_left_of_two_le`).

Here $`F_1(s, \delta)` is the exit parameter
{name}`TauCeti.ConvexTable.exitParam` evaluated at $`(s, \delta)`, which is the first coordinate
of the lift on the strip $`0 < \delta < \pi`
({name}`TauCeti.ConvexTable.billiardLift_fst`): the generating function of the billiard map is
$`-L`. For tables of class $`C^2`, the same identity in the coordinates $`(s, v)`,
$`v = \cos \delta`, as the differential of the chord length of a state and as
$`B^*(v \, ds) - v \, ds = d\ell`, is
{name (scope := "TauCeti.Dynamics.Billiard.Symplectic")}`TauCeti.StrictConvexBilliardTable.hasFDerivAt_chordLength`
and
{name (scope := "TauCeti.Dynamics.Billiard.Symplectic")}`TauCeti.StrictConvexBilliardTable.realPlaneYDx_compContinuousLinearMap_fderiv_nextCollision_sub`.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- *The differential of the chord length along the graph of the lift*:
$`dL = \cos \delta_1 \, ds_1 - \cos \delta \, ds` at $`(s, F_1(s, \delta))` on the strip
$`0 < \delta < \pi`, for every table of class $`C^1`. -/
theorem hasFDerivAt_chordLength_billiardLift {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasFDerivAt (fun q : ℝ × ℝ => T.chordLength q.1 q.2)
      (Real.cos (T.billiardLift (s, δ)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ -
        Real.cos δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, (T.billiardLift (s, δ)).1) := by
  set s₁ := (T.billiardLift (s, δ)).1
  have hL := (T.differentiableAt_chordLength (p := (s, s₁))
    (T.billiardLift_fst_mem_Ioo hδ)).hasFDerivAt
  set L' := fderiv ℝ (fun q : ℝ × ℝ => T.chordLength q.1 q.2) (s, s₁)
  -- The partial derivatives of `L` at `(s, s₁)` are `−cos δ` and `cos δ₁`.
  have h₁ : L' (1, 0) = -Real.cos δ := by
    have h := hL.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s s₁))
    exact h.unique (T.hasDerivAt_chordLength_left (s := s) hδ)
  have h₂ : L' (0, 1) = Real.cos (T.billiardLift (s, δ)).2 := by
    have h := hL.comp_hasDerivAt s₁ ((hasDerivAt_const s₁ s).prodMk (hasDerivAt_id s₁))
    exact h.unique (T.hasDerivAt_chordLength_right (s := s) hδ)
  convert hL using 1
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
  have hv : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hv]
  simp only [map_add, map_smul, h₁, h₂]
  simp

/-- *Exactness in the angle.*
$`\partial_\delta (L(s, F_1(s, \delta))) = \cos \delta_1 \, \partial_\delta F_1` on the strip
$`0 < \delta < \pi`, for every table of class $`C^1`, where
$`\partial_\delta F_1 = |\gamma(s_1) - \gamma(s)| / \sin \delta_1`
({name}`TauCeti.ConvexTable.hasDerivAt_exitParam`). -/
theorem hasDerivAt_chordLength_exitParam {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun δ' => T.chordLength s (T.exitParam s δ'))
      (Real.cos (T.billiardLift (s, δ)).2 *
        (‖T (T.billiardLift (s, δ)).1 - T s‖ / Real.sin (T.billiardLift (s, δ)).2)) δ := by
  have hL := T.hasDerivAt_chordLength_right (s := s) hδ
  rw [T.billiardLift_fst hδ] at hL
  exact hL.comp δ (T.hasDerivAt_exitParam hδ)

/-- *Exactness in the base point.* If the exit parameter $`F_1(\cdot, \delta)` has derivative
{lean}`d` at {lean}`s`, then
$`\partial_s (L(s, F_1(s, \delta))) = \cos \delta_1 \, d - \cos \delta`. -/
theorem hasDerivAt_chordLength_exitParam_left {s δ d : ℝ} (hδ : δ ∈ Ioo 0 Real.pi)
    (hd : HasDerivAt (fun s' => T.exitParam s' δ) d s) :
    HasDerivAt (fun s' => T.chordLength s' (T.exitParam s' δ))
      (Real.cos (T.billiardLift (s, δ)).2 * d - Real.cos δ) s := by
  have hL := T.hasFDerivAt_chordLength_billiardLift (s := s) hδ
  rw [T.billiardLift_fst hδ] at hL
  have h := hL.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hd)
  rw [show (Real.cos (T.billiardLift (s, δ)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ -
    Real.cos δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, d) =
      Real.cos (T.billiardLift (s, δ)).2 * d - Real.cos δ by simp] at h
  exact h

/-- *Exactness in the base point for tables of class $`C^2`.* On the strip $`0 < \delta < \pi`,
$`\partial_s (L(s, F_1(s, \delta))) = \cos \delta_1 (\kappa(s) L - \sin \delta) / \sin \delta_1 - \cos \delta`,
where $`\kappa` is the curvature, $`L = |\gamma(s_1) - \gamma(s)|` and $`(s_1, \delta_1)` the
billiard lift of $`(s, \delta)`. -/
theorem hasDerivAt_chordLength_exitParam_left_of_two_le (hk : 2 ≤ k) {s δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => T.chordLength s' (T.exitParam s' δ))
      (Real.cos (T.billiardLift (s, δ)).2 *
          ((T.curvature s * ‖T (T.billiardLift (s, δ)).1 - T s‖ - Real.sin δ) /
            Real.sin (T.billiardLift (s, δ)).2) - Real.cos δ) s :=
  T.hasDerivAt_chordLength_exitParam_left hδ (T.hasDerivAt_exitParam_left hk hδ)

end ConvexTable

end TauCeti
