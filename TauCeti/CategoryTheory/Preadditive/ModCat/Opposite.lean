/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.Opposite

set_option doc.verso true

/-!
# Modules over the double opposite category

Restriction along the double-opposite equivalence transports modules between $`C` and $`C^{opop}`.
This identifies a left $`C`-module with a right $`C^{\mathrm{op}}`-module when reversing the factors
of a tensor product.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti.ModCat

/-- Restriction along {lean}`Cᵒᵖᵒᵖᵒᵖ ⥤ Cᵒᵖ` identifies modules over {lean}`C` and $`C^{opop}`,
with the same values at corresponding objects. -/
abbrev opOpEquiv (C : Type u) [Category.{v} C] [Preadditive C] :
    ModCat.{w} C ≌ ModCat.{w} Cᵒᵖᵒᵖ :=
  (opOpEquivalence Cᵒᵖ).symm.additiveCongrLeft

end TauCeti.ModCat
