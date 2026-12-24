/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Invertible.Defs
public import Mathlib.Data.ZMod.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# $`2` is invertible modulo $`3`

In {lean}`ZMod 3` we have $`2 \cdot 2 = 4 = 1`, so $`2` is invertible with inverse $`2`. This
instance lets constructions requiring an instance {name}`Invertible` of $`2` in $`R`, such as the
reduction of the Hurwitz order, apply to {forward_lean}`R = ZMod 3`.

## Main definitions

* {forward}`ZMod.invertibleTwoThree`: the instance {lean}`Invertible (2 : ZMod 3)`, with
  {forward_lean}`(⅟2 : ZMod 3) = 2`.
-/

public section

namespace ZMod

/-- $`2` is invertible in {lean}`ZMod 3`, with inverse $`2`. -/
instance invertibleTwoThree : Invertible (2 : ZMod 3) :=
  ⟨2, by decide, by decide⟩

end ZMod
