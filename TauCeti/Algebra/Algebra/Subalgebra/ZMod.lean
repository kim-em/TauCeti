/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Subrings of a {forward_lean}`ZMod n`-algebra are subalgebras

Every element of {forward_lean}`ZMod n` is the image of an integer, so in a
{forward_lean}`ZMod n`-algebra $`A` the image of {forward_lean}`ZMod n` consists of integer
multiples of $`1`, and every subring of $`A` is a {forward_lean}`ZMod n`-subalgebra. This is the
analogue for {forward_lean}`ZMod n` of Mathlib's {name}`subalgebraOfSubring`, which treats
$`\mathbb{Z}`.

## Main definitions

* {forward}`Subring.toZModSubalgebra`: a subring of a {forward_lean}`ZMod n`-algebra, as a
  {forward_lean}`ZMod n`-subalgebra.

## Main results

* {forward}`Subring.toSubring_toZModSubalgebra`: its underlying subring is the original subring.
* {forward}`Subring.mem_toZModSubalgebra`: it has the same elements.
-/

public section

namespace Subring

variable {n : ℕ} {A : Type*} [Ring A] [Algebra (ZMod n) A]

variable (n) in
/-- A subring of a {lean}`ZMod n`-algebra, as a {lean}`ZMod n`-subalgebra: it contains the image of
every integer, hence of every element of {lean}`ZMod n`. -/
def toZModSubalgebra (S : Subring A) : Subalgebra (ZMod n) A :=
  { S with
    algebraMap_mem' r := by
      rw [← ZMod.intCast_zmod_cast r, map_intCast]
      exact intCast_mem S _ }

@[simp]
theorem toSubring_toZModSubalgebra (S : Subring A) : (S.toZModSubalgebra n).toSubring = S :=
  (rfl)

@[simp]
theorem mem_toZModSubalgebra {S : Subring A} {x : A} : x ∈ S.toZModSubalgebra n ↔ x ∈ S :=
  (Iff.rfl)

end Subring
