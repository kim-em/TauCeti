/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Length
public import TauCeti.CategoryTheory.Subobject.Length
import Mathlib.Algebra.Category.ModuleCat.Subobject
import scripts.DocRoles

set_option doc.verso true

/-!
# The length of a module as an object of {name}`ModuleCat`

The length {name}`CategoryTheory.length` $`M` of a module $`M` as an object of the abelian category
{name}`ModuleCat` $`A` is its length {name}`Module.length` $`A` $`M` as a module
({forward}`ModuleCat.length_eq`): both are the Krull dimension of the lattice of subobjects, which
is the lattice of submodules. Through it, the statements about lengths of objects of abelian
categories, such as the Harada–Sai lemma
({name (scope := "TauCeti.CategoryTheory.Abelian.HaradaSai")}`TauCeti.map_eq_zero_of_length_le`),
apply to modules.

## Main results

* {forward}`ModuleCat.length_eq`: {name}`CategoryTheory.length` $`M` equals {name}`Module.length`
  $`A` $`M`.

## Implementation notes

Mathlib's {name}`ModuleCat.subobjectModule` identifies the subobjects of $`M` with its submodules.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_,
  Cambridge University Press (1995), Chapter VI, Section 1.
-/

public section

open CategoryTheory

universe v u

/-- *The length of a module as an object of {lean}`ModuleCat A` is its length as a module.* -/
theorem ModuleCat.length_eq {A : Type u} [Ring A] (M : ModuleCat.{v} A) :
    length M = Module.length A M :=
  WithBot.coe_injective (by
    rw [coe_length, Module.coe_length, Order.krullDim_eq_of_orderIso (subobjectModule M)])
