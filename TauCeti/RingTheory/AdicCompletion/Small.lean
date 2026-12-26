/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Universe smallness of adic completions

The $`I`-adic completion {name}`AdicCompletion` for $`I` and $`M` is a subtype of
$`\prod_{n \in \mathbb{N}} M / (I^n \cdot \top)`, so whenever $`M` is $`v`-small, its quotients,
their countable product, and hence {name}`AdicCompletion` for $`I` and $`M` are $`v`-small as well
({forward}`AdicCompletion.small`).

## Main declarations

* {forward}`AdicCompletion.small`: the $`I`-adic completion of a $`v`-small module is $`v`-small.
-/

public section

namespace AdicCompletion

universe v

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- The {lean}`I`-adic completion of a $`v`-small module is $`v`-small. -/
instance small [Small.{v} M] : Small.{v} (AdicCompletion I M) :=
  small_of_injective Subtype.val_injective

end AdicCompletion
