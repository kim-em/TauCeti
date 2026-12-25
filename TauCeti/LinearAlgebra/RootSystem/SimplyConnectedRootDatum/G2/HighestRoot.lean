/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Positive
import scripts.DocRoles

set_option doc.verso true

/-!
# The height of the highest root of type $`G_2`

The heights of the roots of the pinned $`G_2` datum are given by the functional $`(3, 5)` on their
fundamental-weight coordinates ({name}`TauCeti.DynkinType.height_g2SimplyConnectedBase`). The
largest of them is $`5`, the height of the highest root $`3\alpha_1 + 2\alpha_2`, which sits at
index $`5` of the root table.

## Main results

* {forward}`TauCeti.DynkinType.height_highestRoot_g2SimplyConnectedBase`: the highest root of the
  pinned $`G_2` datum has height $`5`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate IX.
-/

public section

namespace TauCeti.DynkinType

/-- *The highest root of $`G_2` has height $`5`.* -/
theorem height_highestRoot_g2SimplyConnectedBase :
    g2SimplyConnectedBase.height g2SimplyConnectedBase.highestRoot = 5 := by
  refine le_antisymm ?_ ?_
  · rw [height_g2SimplyConnectedBase, g2Root_apply]
    generalize g2SimplyConnectedBase.highestRoot = i
    revert i
    decide
  · simpa [g2Root_apply] using g2SimplyConnectedBase.height_le_height_highestRoot 5

end TauCeti.DynkinType

end
