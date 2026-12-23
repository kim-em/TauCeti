/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudofunctors on schemes

Prestacks and stacks over the big category of schemes are phrased in terms of
{name (full := CategoryTheory.Cat)}`Cat`-valued pseudofunctors on
$`\operatorname{LocallyDiscrete}(\operatorname{Scheme}_u^{\mathrm{op}})`, in the sense of Mathlib's
{name (scope := "Mathlib.CategoryTheory.Sites.Descent.IsPrestack")}`CategoryTheory.Pseudofunctor.IsPrestack`
and
{name (scope := "Mathlib.CategoryTheory.Sites.Descent.IsStack")}`CategoryTheory.Pseudofunctor.IsStack`.
This file names their carrier type.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.SchPseudofunctor`:
  {name (full := CategoryTheory.Cat)}`Cat`-valued pseudofunctors on schemes.
-/

public section

open CategoryTheory Bicategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- {name}`Cat`-valued pseudofunctors on schemes, contravariant in the scheme. These are the
carriers of prestacks and stacks over the big category of schemes, in the sense of Mathlib's
{name (scope := "Mathlib.CategoryTheory.Sites.Descent.IsPrestack")}`CategoryTheory.Pseudofunctor.IsPrestack`
and
{name (scope := "Mathlib.CategoryTheory.Sites.Descent.IsStack")}`CategoryTheory.Pseudofunctor.IsStack`.
-/
abbrev SchPseudofunctor := Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}

end TauCeti.AlgebraicGeometry
