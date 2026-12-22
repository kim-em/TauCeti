/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# Free abelian groups

The free abelian group {forward_lean}`FreeAddCommGroup α` is isomorphic to the group
{forward_lean}`α →₀ ℤ` of finitely supported integer-valued functions
({name}`FreeAddCommGroup.equivFinsupp`), so it has unique division: $`n \cdot a = n \cdot b` with
$`n \ne 0` forces $`a = b`. In particular it is torsion-free.

Mathlib identifies the free commutative group {forward_lean}`FreeCommGroup α` with
{forward_lean}`FreeAddCommGroup α` in two directions, by
{name}`FreeCommGroup.freeCommGroupEquivMultiplicative` and by the inverse of
{name}`FreeAddCommGroup.freeAddCommGroupEquivAdditive`; these two identifications agree.

## Main results
* {forward}`FreeCommGroup.equivFinsupp` identifies the multiplicative group with finitely supported
  integer functions. {forward}`FreeCommGroup.equivFinsupp_of` sends each generator to its unit
  vector.

* {forward}`FreeAddCommGroup.instHasUniqueDiv`: a free abelian group has unique division.
* {forward}`FreeAddCommGroup.freeAddCommGroupEquivAdditive_symm_ofMul`: the two identifications of
  {forward_lean}`FreeCommGroup α` with {forward_lean}`FreeAddCommGroup α` agree.
-/

public section

/-- A free abelian group has unique division: $`n \cdot a = n \cdot b` with $`n \ne 0` forces
$`a = b`. -/
instance FreeAddCommGroup.instHasUniqueDiv {α : Type*} : HasUniqueDiv (FreeAddCommGroup α) :=
  (FreeAddCommGroup.equivFinsupp α).injective.hasUniqueDiv
    (FreeAddCommGroup.equivFinsupp α).toAddMonoidHom

/-- The two identifications of the free commutative group {lean}`FreeCommGroup α` with the free
abelian group {lean}`FreeAddCommGroup α` agree: the inverse of
{name}`FreeAddCommGroup.freeAddCommGroupEquivAdditive` is
{name}`FreeCommGroup.freeCommGroupEquivMultiplicative` written additively. -/
theorem FreeAddCommGroup.freeAddCommGroupEquivAdditive_symm_ofMul {α : Type*}
    (x : FreeCommGroup α) :
    freeAddCommGroupEquivAdditive.symm (Additive.ofMul x) =
      (FreeCommGroup.freeCommGroupEquivMultiplicative x).toAdd := by
  induction x using FreeCommGroup.induction_on with
  | one => simp
  | of i => simp
  | inv i h => simp [h]
  | mul x y hx hy => simp [hx, hy]

namespace FreeCommGroup

/-- Equivalence between {lean}`FreeCommGroup ι` and {lean}`Multiplicative (ι →₀ ℤ)`. -/
noncomputable def equivFinsupp (ι : Type*) : FreeCommGroup ι ≃* Multiplicative (ι →₀ ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (AddEquiv.toMultiplicative (FreeAddCommGroup.equivFinsupp ι))

@[simp]
theorem equivFinsupp_of {ι : Type*} (i : ι) :
    equivFinsupp ι (FreeCommGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) := by
  simp [equivFinsupp]

end FreeCommGroup
