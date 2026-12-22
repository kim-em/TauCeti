/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.NeZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonzero finite products

In a nontrivial commutative monoid with zero without zero divisors, a finite product of nonzero
factors is nonzero ({name}`Finset.prod_ne_zero_iff`). This file records that fact as a
{name}`NeZero` instance, the product counterpart of Mathlib's {name}`NeZero.mul` and
{name}`NeZero.pow`, so that for example $`\operatorname{ZMod}(\prod_i q(i))` is known to be finite
as soon as every modulus $`q(i)` is.

## Main results

* {forward}`NeZero.finsetProd`: $`\operatorname{NeZero}(\prod_{i \in s} f(i))` whenever
  $`\operatorname{NeZero}(f(i))` for every $`i`.
-/

public section

namespace NeZero

/-- A finite product of nonzero factors in a nontrivial commutative monoid with zero without zero
divisors is nonzero. -/
instance finsetProd {ι M₀ : Type*} [CommMonoidWithZero M₀] [Nontrivial M₀] [NoZeroDivisors M₀]
    {f : ι → M₀} [∀ i, NeZero (f i)] {s : Finset ι} : NeZero (∏ i ∈ s, f i) :=
  ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (f i)⟩

end NeZero
