/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of iterated pointwise products and of pointwise inverses

The $`n`-fold pointwise product $`s^n` of a finite set $`s` in a monoid is finite
({forward}`Set.Finite.pow`), and so is the $`n`-fold sumset $`n \cdot s` in an additive monoid
({forward}`Set.Finite.nsmul`). This complements Mathlib's {name}`Set.Finite.mul` and
{name}`Set.Finite.add`.

Mathlib proves that $`s^{-1}` is finite exactly when $`s` is ({name}`Set.finite_inv`, with additive
version {name}`Set.finite_neg`). The instances {forward}`Finite.Set.finite_inv` and
{forward}`Finite.Set.finite_neg` record this on the subtype, so that instance search recognises sets
built from finite sets by pointwise inversion or negation, ranges and unions as finite types, such
as the set $`\operatorname{range}(\alpha) \cup -\operatorname{range}(\alpha)` of the roots
$`\pm\alpha_i` of a finite family.
-/

public section

open scoped Pointwise

namespace Set

variable {α : Type*} [Monoid α] {s : Set α}

/-- The {lean}`n`-fold pointwise product of a finite set is finite. -/
@[to_additive /-- The {lean}`n`-fold sumset of a finite set is finite. -/]
theorem Finite.pow (hs : s.Finite) (n : ℕ) : (s ^ n).Finite := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul hs

end Set

namespace Finite.Set

variable {α : Type*} [InvolutiveInv α]

/-- The pointwise inverse of a finite set is finite. -/
@[to_additive /-- The pointwise negation of a finite set is finite. -/]
instance finite_inv (s : _root_.Set α) [Finite s] : Finite ↥s⁻¹ :=
  (_root_.Set.finite_inv.mpr (_root_.Set.toFinite s)).to_subtype

end Finite.Set
