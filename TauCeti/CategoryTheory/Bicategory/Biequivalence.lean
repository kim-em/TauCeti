/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import scripts.DocRoles

set_option doc.verso true

/-!
# Biequivalences of bicategories

A biequivalence between bicategories $`B` and $`C` consists of pseudofunctors from $`B` to $`C` and
from $`C` to $`B` whose two composites are equivalent to the identity pseudofunctors, as objects of
the bicategories of pseudofunctors, strong transformations and modifications. So the unit and the
counit are pseudonatural equivalences, invertible only up to invertible modifications.

## Main definitions

* {forward}`TauCeti.Biequivalence`: a biequivalence between two bicategories.

## References

* Niles Johnson and Donald Yau, _2-Dimensional Categories_, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): biequivalences.
-/

public section

namespace TauCeti

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Pseudofunctor.StrongTrans

/-- A biequivalence between bicategories {lean}`B` and {lean}`C`: pseudofunctors
{forward}`TauCeti.Biequivalence.functor` of type {lean}`B ⥤ᵖ C` and
{forward}`TauCeti.Biequivalence.inverse` of type {lean}`C ⥤ᵖ B` with adjoint equivalences
{lean}`fun (functor : B ⥤ᵖ C) (inverse : C ⥤ᵖ B) => Pseudofunctor.id B ≌ functor.comp inverse` and
{lean}`fun (functor : B ⥤ᵖ C) (inverse : C ⥤ᵖ B) => inverse.comp functor ≌ Pseudofunctor.id C` in
the bicategories of pseudofunctors, strong transformations and modifications. -/
structure Biequivalence (B : Type u₁) [Bicategory.{w₁, v₁} B] (C : Type u₂)
    [Bicategory.{w₂, v₂} C] where
  /-- The pseudofunctor from {lean}`B` to {lean}`C`. -/
  functor : B ⥤ᵖ C
  /-- The pseudofunctor from {lean}`C` to {lean}`B`. -/
  inverse : C ⥤ᵖ B
  /-- The unit: the identity of {lean}`B` is equivalent to
  {name (full := TauCeti.Biequivalence.functor)}`functor` followed by
  {name (full := TauCeti.Biequivalence.inverse)}`inverse`. -/
  unitEquiv : Pseudofunctor.id B ≌ functor.comp inverse
  /-- The counit: {name (full := TauCeti.Biequivalence.inverse)}`inverse` followed by
  {name (full := TauCeti.Biequivalence.functor)}`functor` is equivalent to the identity of
  {lean}`C`. -/
  counitEquiv : inverse.comp functor ≌ Pseudofunctor.id C

end TauCeti
