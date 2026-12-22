/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products over the {forward_lean (ns := Finset)}`attach` of an inserted finset

For $`a \notin s`, a product over {name}`Finset.attach` of $`\operatorname{insert}(a, s)`, with a
factor depending on the membership proof, splits into the factor at $`a` and the product over
{name}`Finset.attach` of $`s` ({forward}`Finset.prod_attach_insert`). When
{forward_lean (ns := Finset)}`(f : {x // x ∈ (s : Finset ι)} → M)` and
$`s = \operatorname{insert}(q, t)` with $`q \notin t` is only a hypothesis, $`s` cannot be rewritten
in $`\prod_{x \in \operatorname{attach}(s)} f(x)`, since the domain of $`f` depends on $`s`;
{forward}`Finset.prod_attach_eq_of_eq_insert` gives the same splitting in that situation. The
additive forms are {forward}`Finset.sum_attach_insert` and
{forward}`Finset.sum_attach_eq_of_eq_insert`.
-/

public section

namespace Finset

variable {ι M : Type*} [DecidableEq ι] [CommMonoid M]

/-- For $`a \notin s`, a product over {lean}`(insert a s).attach` splits into the factor at
{lean}`a` and the product over {lean}`s.attach`, for a factor depending on the membership proof. -/
@[to_additive /-- For $`a \notin s`, a sum over {lean}`(insert a s).attach` splits into the term at
{lean}`a` and the sum over {lean}`s.attach`, for a summand depending on the membership proof. -/]
theorem prod_attach_insert {s : Finset ι} {a : ι} (ha : a ∉ s)
    (f : {x // x ∈ insert a s} → M) :
    ∏ x ∈ (insert a s).attach, f x = f ⟨a, mem_insert_self a s⟩ *
      ∏ x ∈ s.attach, f ⟨x.val, mem_insert_of_mem x.property⟩ := by
  rw [attach_insert, prod_insert (by simpa using ha), prod_image]
  intro x _ y _ h
  exact Subtype.ext (by simpa using congrArg Subtype.val h)

/-- A product over the {name}`attach` of a finset {lean}`s = insert q t` with $`q \notin t` splits
into the factor at {lean}`q` and the product over the {name}`attach` of {lean}`t`, for a factor
depending on the membership proof. -/
@[to_additive /-- A sum over the {name}`attach` of a finset {lean}`s = insert q t` with
$`q \notin t` splits into the term at {lean}`q` and the sum over the {name}`attach` of {lean}`t`,
for a summand depending on the membership proof. -/]
theorem prod_attach_eq_of_eq_insert {s t : Finset ι} {q : ι} (hq : q ∉ t) (hs : s = insert q t)
    (f : {x // x ∈ s} → M) :
    ∏ x ∈ s.attach, f x = f ⟨q, hs ▸ mem_insert_self q t⟩ *
      ∏ x ∈ t.attach, f ⟨x.val, hs ▸ mem_insert_of_mem x.property⟩ := by
  subst hs
  exact prod_attach_insert hq f

end Finset
