/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.WithZero
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential $`M \to M^{m0}` turns finite sums into finite products

Mathlib's {forward_lean}`(WithZero.exp : M → WithZero (Multiplicative M))` is
{name}`Multiplicative.ofAdd` followed by the coercion into {name}`WithZero`, so it is
additive-to-multiplicative ({name}`WithZero.exp_add`). This file records the corresponding
statement for finite sums.

## Main results

* {forward}`WithZero.exp_sum`:
  $`\operatorname{exp}(\sum_{i \in s} f(i)) = \prod_{i \in s} \operatorname{exp}(f(i))`.
-/

public section

namespace WithZero

variable {ι M : Type*} [AddCommMonoid M]

/-- {name}`WithZero.exp` turns a finite sum into the product of the exponentials. -/
theorem exp_sum (s : Finset ι) (f : ι → M) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  simp only [exp_eq_coe_ofAdd, ofAdd_sum]
  exact map_prod (coeMonoidHom (α := Multiplicative M)) _ s

end WithZero
