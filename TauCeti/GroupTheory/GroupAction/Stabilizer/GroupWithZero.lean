/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.GroupWithZero.Action.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizers of nonzero scalar multiples

If the action of a group $`G` on $`\beta` commutes with an action of a group with zero $`\alpha`,
then scaling a point by a nonzero element of $`\alpha` does not change its stabilizer in $`G`. For a
linear representation of $`G` on a vector space this says that $`G_{t v} = G_v` for every nonzero
scalar $`t`, so the orbit types of a representation are invariant under nonzero scaling.

This is the analogue for groups with zero of Mathlib's {name}`MulAction.stabilizer_smul_eq_right`,
in the same way as {name}`inv_smul_smul₀` is that of {name}`inv_smul_smul`.

## Main declarations

* {forward}`MulAction.stabilizer_smul_eq_right₀`: $`G_{a \cdot b} = G_b` for $`a \ne 0`.
-/

public section

namespace MulAction

variable {G α β : Type*} [Group G] [GroupWithZero α] [MulAction G β] [MulAction α β]
  [SMulCommClass G α β]

/-- If the action of a group {lean}`G` commutes with that of a group with zero {lean}`α`, scaling by
a nonzero element of {lean}`α` does not change the stabilizer: $`G_{a \cdot b} = G_b` for
$`a \ne 0`. -/
@[simp]
theorem stabilizer_smul_eq_right₀ {a : α} (ha : a ≠ 0) (b : β) :
    stabilizer G (a • b) = stabilizer G b :=
  (le_stabilizer_smul_right _ _).antisymm' <| (le_stabilizer_smul_right a⁻¹ _).trans_eq <| by
    rw [inv_smul_smul₀ ha]

end MulAction
