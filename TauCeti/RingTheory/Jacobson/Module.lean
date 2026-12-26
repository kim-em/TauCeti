/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Radical
public import Mathlib.RingTheory.Jacobson.Radical
import scripts.DocRoles

set_option doc.verso true

/-!
# The radical of a module is the radical of its submodule lattice

{name}`Module.jacobson` of the ring $`R` and the module $`M` is defined as the infimum of the
maximal submodules of $`M`, and {name}`Order.radical` of a lattice is defined as the infimum of its
coatoms. For the lattice {name}`Submodule` of the ring $`R` and the module $`M` these are the same
infimum, but Mathlib defines the two independently and states no lemma connecting them. This file
supplies that bridge, which makes the general {name}`Order.radical` API — notably
{name}`Order.radical_nongenerating` — available for {name}`Module.jacobson`.

## Main results

* {forward}`TauCeti.Module.jacobson_eq_radical`: {name}`Module.jacobson` of $`R` and $`M` equals
  {name}`Order.radical` of the lattice {name}`Submodule` of $`R` and $`M`.
-/

public section

namespace TauCeti

universe u v

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- The Jacobson radical of a module is the order radical of its submodule lattice: both are the
infimum of the coatoms. Mathlib defines the two independently and states no lemma connecting
them. -/
theorem Module.jacobson_eq_radical :
    Module.jacobson R M = Order.radical (Submodule R M) := by
  simp only [Module.jacobson, Order.radical]
  exact sInf_eq_iInf

end TauCeti
