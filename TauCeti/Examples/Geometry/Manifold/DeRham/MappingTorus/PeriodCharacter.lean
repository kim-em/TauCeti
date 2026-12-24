/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod
public import TauCeti.Examples.Geometry.Manifold.DeRham.MappingTorus.FluxTransgression
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.PeriodCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the period character on the torus

The period character of loops of seamed paths ({name}`TauCeti.SmoothMappingTorus.periodCharacter`)
is evaluated here for the identity of the torus $`T^2 = \mathbb{R}^2 / \mathbb{Z}^2` with its area
form $`dx \land dy` ({name}`TauCeti.Examples.SeamedArea.areaForm`), on the torus class $`A` swept
out by the loop of loops $`\gamma_s(t) = ([t], [s])`
({name}`TauCeti.Examples.SeamedArea.horizontalLoop`), which projects onto $`T^2` by the identity in
the orientation $`dt \land ds`.

* Without a vector field, $`X = 0`, the period character is
  $`P_0(A) = -\langle[dx \land dy], A\rangle = -1`, so the Novikov character $`N_0 = -P_0` is
  positive on $`A` ({forward}`TauCeti.Examples.SeamedPeriod.periodCharacter_zero_horizontalLoop`).
* For the constant symplectic vector field $`X = \partial_x`, with flux form
  $`\theta_X = \iota_X (dx \land dy) = dy`, the flux of the loop of start points
  $`s \mapsto ([0], [s])` cancels the area, and $`P_X(A) = 0`
  ({forward}`TauCeti.Examples.SeamedPeriod.periodCharacter_dy_horizontalLoop`). Here every path
  $`\gamma_s` is a periodic orbit of $`X`, so the action one-form vanishes along the loop, and its
  period must vanish too.
-/

public section

noncomputable section

open Set Function TauCeti TauCeti.Examples.SeamedArea
open scoped Manifold ContDiff

namespace TauCeti.Examples.SeamedPeriod

/-- *The period character of the horizontal loop of the torus without a vector field is $`-1`.* For
the identity of $`T^2` with its area form $`dx \land dy`, the loop of seamed paths
$`\gamma_s(t) = ([t], [s])` sweeps out a torus $`A` with
$`P_0(A) = -\langle[dx \land dy], A\rangle = -1`, so the Novikov character $`N_0 = -P_0` takes the
value $`1 > 0` on $`A`. -/
theorem periodCharacter_zero_horizontalLoop :
    SmoothMappingTorus.periodCharacter (SmoothForm.mpullback_refl areaForm) isClosed_areaForm 0
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ horizontalLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = -1 := by
  -- The class is stated in the homology of the singular chains, the domain of `periodCharacter`
  -- only up to unfolding `singularHomologyFunctor`, so `periodCharacter_zero` is applied to the
  -- homomorphism before evaluating.
  refine (DFunLike.congr_fun (SmoothMappingTorus.periodCharacter_zero _ _) _).trans ?_
  exact congrArg Neg.neg areaTransgression_horizontalLoop

/-- *The period character of the horizontal loop of the torus for $`X = \partial_x` vanishes.* For
the identity of $`T^2` with its area form $`dx \land dy` and the flux form
$`dy = \iota_{\partial_x} (dx \land dy)` of the symplectic vector field $`\partial_x`, the loop of
seamed paths $`\gamma_s(t) = ([t], [s])`, each a periodic orbit of $`\partial_x`, has period
character $`-1 + 1 = 0`: the flux of its loop of start points cancels the area of the torus it
sweeps out. -/
theorem periodCharacter_dy_horizontalLoop :
    SmoothMappingTorus.periodCharacter (SmoothForm.mpullback_refl areaForm) isClosed_areaForm
      SeamedFlux.dy.val
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ horizontalLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = 0 := by
  -- As above, `rw [periodCharacter_apply]` would not match the class, so the defining equation is
  -- applied by `trans`.
  refine (SmoothMappingTorus.periodCharacter_apply _ _ _ _).trans ?_
  rw [areaTransgression_horizontalLoop,
    MappingTorus.fluxTransgression_singularHomologyMap_sectionFamily _
      (SeamedFlux.dy.isSmoothForm.of_le (by simp))
      ((SmoothForm.isClosed_def _).1 SeamedFlux.isClosed_dy) horizontalLoop 0
      (c := fun s : ℝ ↦ (((0 : ℝ) : UnitAddCircle), (s : UnitAddCircle)))
      (contMDiff_const.prodMk (AddCircle.contMDiff_coe 1 1))
      (fun s ↦ (horizontalLoop_apply _ 0).trans (by simp)),
    SeamedFlux.pathIntegral_dy_verticalCircle, neg_add_cancel]

end TauCeti.Examples.SeamedPeriod
