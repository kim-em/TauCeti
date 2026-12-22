/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.CategoryTheory.Limits.Replete
import scripts.DocRoles

set_option doc.verso true

/-!
# Categories of modules are replete

The category $`\operatorname{ModuleCat}(R)` of modules over a ring $`R` is replete
({name}`TauCeti.IsReplete`) for every universe $`v`: the forgetful functor to {forward_lean}`Type v`
is faithful, preserves limits and preserves epimorphisms, and {forward_lean}`Type v` is replete.
Consequently countable products of modules are exact ({name}`TauCeti.IsReplete.countableAB4Star`),
in every universe.

## Main declarations

* {forward}`TauCeti.isReplete_moduleCat`: $`\operatorname{ModuleCat}(R)` is replete.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u

/-- *The category of modules over a ring is replete*, in every universe: a sequential limit of
surjective linear maps has surjective projections, as for sets. -/
instance isReplete_moduleCat (R : Type u) [Ring R] : IsReplete (ModuleCat.{v} R) :=
  IsReplete.of_reflectsEpimorphisms (forget (ModuleCat.{v} R))

end TauCeti
