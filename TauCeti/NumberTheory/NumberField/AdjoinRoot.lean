/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

set_option doc.verso true

/-!
# Number fields obtained by adjoining a root
-/

public section

open Polynomial

namespace AdjoinRoot

variable {E : Type*} [Field E] {P : E[X]} [Fact (Irreducible P)]

/-- Adjoining a root of an irreducible polynomial to a number field gives a number field.
Adapted from the {lean}`NumberField (AdjoinRoot P)` instance in grh-lean
(https://github.com/lsernau/grh-lean), [src/Lib/General/NumberTheory/CMFields.lean][CMFields-75]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[CMFields-75]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/CMFields.lean#L75
-/
instance instNumberField [NumberField E] : NumberField (AdjoinRoot P) :=
  have : Module.Finite E (AdjoinRoot P) := (powerBasis (Fact.out : Irreducible P).ne_zero).finite
  .of_module_finite E (AdjoinRoot P)

end AdjoinRoot
