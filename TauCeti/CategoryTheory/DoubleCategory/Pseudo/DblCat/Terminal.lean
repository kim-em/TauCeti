/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Terminal
import scripts.DocRoles

set_option doc.verso true

/-!
# The terminal universal property in DblCat

{forward (full := TauCeti.DblCat.terminal)}`DblCat.terminal` bundles the terminal pseudo double
category on {lean}`CategoryTheory.Discrete PUnit` with arbitrary loose-arrow and cell universes.
{forward (full := TauCeti.DblCat.terminalHomIso)}`DblCat.terminalHomIso` specializes
{name (full := TauCeti.PseudoDoubleFunctor.terminalHomIso)}`PseudoDoubleFunctor.terminalHomIso` to
hom-categories in {forward_lean (ns := TauCeti.DblCat)}`DblCat`, giving the nullary product
universal property in the strict 2-category of pseudo double categories.

## References

* M. Shulman, _Framed bicategories and monoidal fibrations_, Theory and Applications of Categories
  *20* (2008), no. 18, 650–738, §2 and Proposition 6.17.
-/

public section

universe u w x

namespace TauCeti

open CategoryTheory

namespace DblCat

/-- The terminal pseudo double category, bundled with arbitrary loose-arrow and cell universes. -/
-- Exposed to recover the tight and pseudo double category instances from the bundled object.
@[expose, implicit_reducible]
def terminal : DblCat.{u, u, w, x} := of (Discrete PUnit.{u + 1})

/-- The terminal universal property, including tight transformations, as an isomorphism of
hom-categories in {name}`DblCat`. -/
def terminalHomIso (D : DblCat.{u, u, w, x}) :
    IsoCat (D ⟶ terminal.{u, w, x}) (Discrete PUnit.{u + 1}) :=
  PseudoDoubleFunctor.terminalHomIso D

@[simp]
theorem terminalHomIso_functor (D : DblCat.{u, u, w, x}) :
    (terminalHomIso D).functor = Functor.star _ :=
  PseudoDoubleFunctor.terminalHomIso_functor D

@[simp]
theorem terminalHomIso_inverse (D : DblCat.{u, u, w, x}) :
    (terminalHomIso D).inverse = Functor.fromPUnit
      (StrictPseudoDoubleFunctor.toTerminal D).toPseudoDoubleFunctor :=
  PseudoDoubleFunctor.terminalHomIso_inverse D

end DblCat

end TauCeti
