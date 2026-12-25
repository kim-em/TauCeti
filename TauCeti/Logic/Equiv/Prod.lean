/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates of the inverse of {name}`Equiv.piSplitAt`

{name}`Equiv.piSplitAt` (at index $`i`, for the family $`\beta`) splits a dependent function
$`f : \forall j, \beta(j)` into its value at $`i` and its restriction to the other indices.
Its inverse rebuilds a function from a pair $`(a, b)`: the rebuilt function is
$`a` at $`i` and $`b(k)` at every other index $`k`. These lemmas are not {attr}`@[simp]`: Mathlib's
simp lemma {name}`Equiv.piSplitAt_symm_apply` already rewrites their left-hand sides.

## Main results

* {forward}`Equiv.piSplitAt_symm_apply_self`: the value at $`i` of the rebuilt function is $`a`.
* {forward}`Equiv.piSplitAt_symm_apply_val`: its value at an index $`k \ne i` is $`b(k)`.
-/

public section

namespace Equiv

variable {α : Type*} [DecidableEq α] (i : α) (β : α → Type*) (a : β i)
  (b : ∀ j : {j // j ≠ i}, β j)

/-- The function rebuilt by the inverse of {lean}`Equiv.piSplitAt i β` from $`(a, b)` is {lean}`a`
at {lean}`i`. -/
theorem piSplitAt_symm_apply_self : (piSplitAt i β).symm (a, b) i = a := by
  simp

/-- The function rebuilt by the inverse of {lean}`Equiv.piSplitAt i β` from $`(a, b)` is {lean}`b k`
at an index $`k \ne i`. -/
theorem piSplitAt_symm_apply_val (k : {j // j ≠ i}) : (piSplitAt i β).symm (a, b) k = b k := by
  simp [k.property]

end Equiv
