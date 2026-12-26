/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Reversing the loops of a double loop

A double loop $`\beta`, a loop at the constant loop in the loop space $`\Omega X x`, represents an
element of $`\pi_2(X, x)` through {name}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`: the class
of its square $`(s, t) \mapsto \beta s t`. Reversing each loop of $`\beta`,
$`s \mapsto \operatorname{symm}(\beta s)`, is again a double loop, because the reverse of the
constant loop is the constant loop. Its square is $`(s, t) \mapsto \beta s (1 - t)`, the square of
$`\beta` run backwards in the loop direction, so its class is the inverse
({forward}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm`): pointwise
reversal of loops acts on $`\pi_2(X, x)` as inversion. This is the sign by which reversing the
boundary loop of a disc changes the spheres glued to it.

## Main results

* {forward}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm`: reversing each
  loop of a double loop inverts its class in $`\pi_2(X, x)`.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter III (the group
  structure of $`\pi_n` in any cube direction).
-/

public section

open scoped unitInterval Topology Topology.Homotopy

namespace HomotopyGroup

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- *Reversing the loops of a double loop inverts its class in $`\pi_2(X, x)`.* For a double loop
{lean}`β`, a loop at the constant loop in {lean}`Ω X x`, the double loop
$`s \mapsto \operatorname{symm}(\beta s)` of reversed loops, which is again based at the constant
loop, has square $`(s, t) \mapsto \beta s (1 - t)`, the reversal of the square of {lean}`β` in its
second coordinate.
-/
theorem fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm (β : Ω (Ω X x) (Path.refl x)) :
    fundamentalGroupLoopSpaceMulEquiv
        (FundamentalGroup.fromPath
          (.mk ((β.map Path.continuous_symm).cast Path.refl_symm.symm Path.refl_symm.symm))) =
      (fundamentalGroupLoopSpaceMulEquiv (FundamentalGroup.fromPath (.mk β)))⁻¹ := by
  rw [fundamentalGroupLoopSpaceMulEquiv_fromPath_mk, fundamentalGroupLoopSpaceMulEquiv_fromPath_mk,
    inv_spec (i := 1)]
  refine congrArg _ (GenLoop.ext _ _ fun z => ?_)
  rw [GenLoop.fromDoubleLoop_apply, GenLoop.symmAt_apply, GenLoop.fromDoubleLoop_apply,
    Path.cast_coe, Path.map_coe]
  simp

end HomotopyGroup
