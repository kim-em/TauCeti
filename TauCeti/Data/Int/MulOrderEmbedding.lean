/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a positive integer as an order embedding of $`\mathbb{Z}`

Mathlib's {name (scope := "Mathlib.Algebra.Order.Monoid.Basic")}`OrderEmbedding.mulLeft` needs
strict monotonicity of multiplication on the left in every factor, which $`\mathbb{Z}` lacks because
of $`0` and the negative integers. Multiplication by a positive integer $`d` is still strictly
monotone, so it is an order embedding of $`\mathbb{Z}`.

## Main definitions

* {forward_lean}`Int.mulOrderEmbedding d`: the order embedding $`k \mapsto d \cdot k` of
  $`\mathbb{Z}` for $`d : \mathbb{N}+`.
-/

public section

namespace Int

/-- Multiplication by a positive integer as an order embedding of $`\mathbb{Z}`. -/
def mulOrderEmbedding (d : ℕ+) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun k ↦ (d : ℤ) * k)
    (strictMono_mul_left_of_pos (by exact_mod_cast d.pos))

/-- {lean}`Int.mulOrderEmbedding d` sends {lean}`k` to $`d \cdot k`. -/
@[simp]
theorem mulOrderEmbedding_apply (d : ℕ+) (k : ℤ) : mulOrderEmbedding d k = d * k :=
  (rfl)

end Int
