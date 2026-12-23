/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
-- Proof-only: the interior branch closes through `not_isLocalMax_of_laplacian_add_fderiv_pos` and
-- `laplacian_add_fderiv_add_const_smul`. Neither occurs in the statement below, so this import is
-- not public and importing this module does not pull in the drift maximum principle.
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximizer step of the lower-order weak maximum principle

The lower-order weak maximum principle for $`-\Delta - b\cdot\nabla + c` in
{module -checked}`TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple` perturbs
a subsolution by a barrier, takes a maximizer of the perturbation over the compact set, and then
argues that the frontier bound already holds at that maximizer. This module holds that last step,
stated once for the operator $`\Delta + b\cdot\nabla` with an arbitrary barrier. The $`-\Delta + c`
principle of
{module -checked}`TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple` is its
special case $`b = 0`.

It is a support module: {forward}`TauCeti.le_of_isMaxOn_add_smul` is support API for the proof of
the lower-order principle, which imports this module non-publicly, so it does not re-export it and
nothing downstream sees the step in its interface.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *The maximizer step of the lower-order weak maximum principles.* Let {lean}`z` be a maximizer of
$`f + \varepsilon \cdot w` over {lean}`K`. If {lean}`f z ≤ m` whenever {lean}`z` is a frontier
point, and, whenever {lean}`z` is interior and {lean}`f z` exceeds {lean}`m`, the operator
$`\Delta + \nabla_v` is nonnegative on {lean}`f` at {lean}`z` while the barrier {lean}`w` is $`C^2`
and strictly positive under that operator at {lean}`z`, then {lean}`f z ≤ m`.

The direction is a single vector {lean}`v`, and the regularity and operator-sign hypotheses
{lean}`hcd`, {lean}`hLf0`, {lean}`hwcd`, {lean}`hwpos` are asked for at {lean}`z` alone and only
when {lean}`z` is interior. A caller holding the usual $`\forall x \in \operatorname{interior} K`
form instantiates it at {lean}`z`, as {lean}`fun h => hcd h`; a caller with a drift field $`b`
passes $`b(z)`. -/
theorem le_of_isMaxOn_add_smul {K : Set E} {f w : E → ℝ} {v : E} {m ε : ℝ} {z : E}
    (hε : 0 < ε) (hcd : z ∈ interior K → ContDiffAt ℝ 2 f z)
    (hLf0 : z ∈ interior K → m < f z → 0 ≤ Δ f z + fderiv ℝ f z v)
    (hbdry : z ∈ frontier K → f z ≤ m) (hzK : z ∈ K)
    (hwcd : z ∈ interior K → ContDiffAt ℝ 2 w z)
    (hwpos : z ∈ interior K → 0 < Δ w z + fderiv ℝ w z v)
    (hzmax : IsMaxOn (fun y => f y + ε • w y) K z) :
    f z ≤ m := by
  by_cases hzint : z ∈ interior K
  · -- Interior: the operator is nonnegative on `f` at `z`, so the perturbed sum is strictly
    -- positive there and `z` cannot be a local maximum.
    by_contra hn
    have hpos : 0 < Δ (fun y => f y + ε • w y) z +
        fderiv ℝ (fun y => f y + ε • w y) z v := by
      rw [laplacian_add_fderiv_add_const_smul f w v ε z (hcd hzint) (hwcd hzint)]
      nlinarith [mul_pos hε (hwpos hzint), hLf0 hzint (not_le.mp hn)]
    exact not_isLocalMax_of_laplacian_add_fderiv_pos
      ((hcd hzint).add ((hwcd hzint).const_smul ε)) hpos
      (hzmax.isLocalMax (mem_interior_iff_mem_nhds.mp hzint))
  · exact hbdry ⟨subset_closure hzK, hzint⟩

end TauCeti

end

end
