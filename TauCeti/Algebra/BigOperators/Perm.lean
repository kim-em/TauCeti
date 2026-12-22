/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and sums over all permutations evaluated at a point

For $`f : \alpha \to M` with $`\alpha` finite, the product
$`\prod_{\sigma \in \operatorname{Perm}(\alpha)} f(\sigma(a))` over all permutations does not depend
on the point $`a` ({forward}`Equiv.Perm.prod_apply_eq_prod_apply`), and the product of these
products over all points $`a` is $`\left(\prod_a f(a)\right)^{|\operatorname{Perm}(\alpha)|}`
({forward}`Equiv.Perm.prod_prod_apply`). The additive versions say that the coordinates of the
symmetrization $`\sum_\sigma f \circ \sigma` are all equal, with sum
$`|\operatorname{Perm}(\alpha)| \bullet \sum_a f(a)`.

## Main results

* {forward}`Equiv.Perm.prod_apply_eq_prod_apply`, {forward}`Equiv.Perm.sum_apply_eq_sum_apply`:
  $`\prod_\sigma f(\sigma(a)) = \prod_\sigma f(\sigma(b))`.
* {forward}`Equiv.Perm.prod_prod_apply`, {forward}`Equiv.Perm.sum_sum_apply`:
  $`\prod_a \prod_\sigma f(\sigma(a)) = \left(\prod_a f(a)\right)^{|\operatorname{Perm}(\alpha)|}`.
* {forward}`Equiv.Perm.eq_of_forall_apply_mul_eq`, {forward}`Equiv.Perm.eq_of_forall_apply_add_eq`:
  if $`f(\sigma(a)) + f(a) = c` and $`f(\tau(a)) + f(a) = d` for all $`a`, then $`c = d`, in a
  codomain with unique roots ({name}`HasUniqueRoots`) or unique division ({name}`HasUniqueDiv`).
-/

public section

namespace Equiv.Perm

variable {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]

omit [DecidableEq α] in
/-- Pairing each factor of square one with its image under a permutation gives total product
one. -/
@[to_additive /-- If every term added to itself is zero, the sum of the terms paired with their
images under a permutation is zero. -/]
theorem prod_mul_eq_one_of_mul_self_eq_one (e : Perm α) (f : α → M)
    (hf : ∀ i, f i * f i = 1) : ∏ i, (f i * f (e i)) = 1 := by
  rw [Finset.prod_mul_distrib, Equiv.prod_comp e f, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ hf i

/-- The product {lean}`∏ σ : Perm α, f (σ a)` over all permutations $`\sigma` does not depend on the
point {lean}`a`. -/
@[to_additive /-- The sum $`\sum_\sigma f(\sigma(a))` over all permutations $`\sigma` does not
depend on the point {lean}`a`. -/]
theorem prod_apply_eq_prod_apply (f : α → M) (a b : α) :
    ∏ σ : Perm α, f (σ a) = ∏ σ : Perm α, f (σ b) :=
  Fintype.prod_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun σ ↦ by simp [mul_apply]

/-- The products $`\prod_\sigma f(\sigma(a))` over all permutations $`\sigma` multiply, over all
points $`a`, to $`\left(\prod_a f(a)\right)^{|\operatorname{Perm}(\alpha)|}`. -/
@[to_additive /-- The sums $`\sum_\sigma f(\sigma(a))` over all permutations $`\sigma` add up, over
all points $`a`, to $`|\operatorname{Perm}(\alpha)| \bullet \sum_a f(a)`. -/]
theorem prod_prod_apply (f : α → M) :
    ∏ a, ∏ σ : Perm α, f (σ a) = (∏ a, f a) ^ Fintype.card (Perm α) := by
  rw [Finset.prod_comm]
  simp [Equiv.prod_comp]

omit [Fintype α] [DecidableEq α] in
/-- If $`f(\sigma(a)) \cdot f(a) = c` and $`f(\tau(a)) \cdot f(a) = d` for all $`a`, for two
permutations {lean}`σ` and {lean}`τ` of a nonempty finite type {lean}`α`, then $`c = d` in a monoid
{lean}`M` with unique roots. -/
@[to_additive /-- If $`f(\sigma(a)) + f(a) = c` and $`f(\tau(a)) + f(a) = d` for all $`a`, for two
permutations {lean}`σ` and {lean}`τ` of a nonempty finite type {lean}`α`, then $`c = d` in an
additive monoid {lean}`M` with unique division. -/]
theorem eq_of_forall_apply_mul_eq [Finite α] [Nonempty α] [HasUniqueRoots M] {f : α → M}
    {σ τ : Perm α} {c d : M} (hc : ∀ a, f (σ a) * f a = c) (hd : ∀ a, f (τ a) * f a = d) :
    c = d := by
  have := Fintype.ofFinite α
  -- Both `c ^ |α|` and `d ^ |α|` are `(∏ a, f a) ^ 2`, and `|α|`-th powers are injective.
  have key (π : Perm α) (e : M) (he : ∀ a, f (π a) * f a = e) :
      e ^ Fintype.card α = (∏ a, f a) ^ 2 := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_congr rfl fun a _ ↦ he a,
      Finset.prod_mul_distrib, Equiv.prod_comp, sq]
  exact pow_left_injective Fintype.card_ne_zero ((key σ c hc).trans (key τ d hd).symm)

end Equiv.Perm
