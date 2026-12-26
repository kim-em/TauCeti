/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of one-dimensional representations

The base change of the line {name}`Representation.ofLinearCharacter` χ of a linear character
{forward_lean}`fun (G k : Type) [Monoid G] [Field k] (χ : G →* kˣ) => χ` along a field extension
$`L / k` is again a line, so it stays irreducible.

## Main results

* {forward}`Representation.isIrreducible_baseChange_ofLinearCharacter`: the base change of the line
  of a linear character to any field extension is irreducible.
-/

public section

namespace Representation

/-- The base change of the line of a linear character to any field extension is still a line,
hence irreducible. -/
instance isIrreducible_baseChange_ofLinearCharacter {G k L : Type*} [Monoid G] [Field k] [Field L]
    [Algebra k L] (χ : G →* kˣ) :
    ((ofLinearCharacter χ).baseChange L).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (by simp)

end Representation
