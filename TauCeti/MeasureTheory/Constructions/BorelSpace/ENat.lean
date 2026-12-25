/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.ENat
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel σ-algebra of {lean}`ℕ∞`

On {lean}`ℕ∞`, the order topology is $`T_0` (in fact $`T_2`) and the type is countable, so its Borel
σ-algebra is the discrete σ-algebra {lean}`(⊤ : MeasurableSpace ℕ∞)`, which matches Mathlib's
{lean}`MeasurableSpace ℕ∞`.

## Main results

* {forward}`ENat.borelSpace`: {lean}`ℕ∞` is a Borel space.
-/

public section

open MeasureTheory

/-- The discrete σ-algebra on {lean}`ℕ∞` is the Borel σ-algebra of its order topology, since
{lean}`ℕ∞` is countable and $`T_0`. -/
instance ENat.borelSpace : BorelSpace ℕ∞ :=
  ⟨borel_eq_top_of_countable.symm⟩
