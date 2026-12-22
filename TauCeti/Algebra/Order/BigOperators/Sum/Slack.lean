/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# A term-by-term lower bound, summed with an error budget

If every term of a family $`a` is within $`\eta'` below its counterpart in $`d`, then summing over a
finite set accumulates that slack at most once per index, so the sum of $`a` falls short of the sum
of $`d` by at most $`\#s \bullet \eta'`.

Stating the conclusion with an arbitrary $`\eta` dominating $`\#s \bullet \eta'`, rather than with
$`\#s \bullet \eta'` itself, lets a caller fix an error budget first and choose $`\eta'` afterwards
— which is how the bound is used when $`\eta` is a prescribed $`\varepsilon` and $`\eta'` is solved
for.

## Main results

* {forward}`Finset.sum_sub_le_sum_of_forall_sub_le`: the summed form of a term-by-term lower bound.
-/

public section

namespace Finset

/-- *A term-by-term lower bound, summed.* If every $`a(i)` is within {lean}`η'` below $`d(i)` on
{lean}`s`, and {lean}`η` dominates the accumulated slack {lean}`#s • η'`, then
$`\sum d - \eta \le \sum a`.

Purely additive: no multiplication, no linearity, no antisymmetry and no strict monotonicity are
used, so this lives in a preordered additive group rather than an ordered ring. A caller working in
a ring rewrites the {name (full := NSMul.nsmul)}`nsmul` with
{name (scope := "Mathlib.Algebra.Ring.Defs")}`nsmul_eq_mul`. -/
theorem sum_sub_le_sum_of_forall_sub_le {ι M : Type*} [AddCommGroup M] [Preorder M]
    [IsOrderedAddMonoid M] {s : Finset ι} {d a : ι → M} {η η' : M}
    (ha : ∀ i ∈ s, d i - η' ≤ a i) (hη : #s • η' ≤ η) :
    (∑ i ∈ s, d i) - η ≤ ∑ i ∈ s, a i :=
  (sub_le_sub_left hη _).trans <| by simpa [sum_sub_distrib] using sum_le_sum ha

end Finset
