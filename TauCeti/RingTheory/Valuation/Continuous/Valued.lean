/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.RingTheory.Valuation.Continuous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical valuation of a valued ring is continuous

A $`\operatorname{Valued}(R, \Gamma_0)` structure carries the topology defined by its valuation, and
{name}`Valued.isOpen_ball` gives that every ball $`\{a \mid v(a) < \gamma\}` is open. In particular
the sets $`\{a \mid v(a) < v(b)\}` cut out by the _attained_ values are open, which is exactly
{name}`Valuation.IsContinuous` for {name}`Valued.v`. The same applies to
{name}`NormedField.valuation` on any ultrametric normed field via {name}`NormedField.toValued`.

## Main results

* {forward}`Valued.isContinuous_v` : the valuation of a {name}`Valued` ring is continuous.
* {forward}`TauCeti.isContinuous_normedField_valuation` : {name}`NormedField.valuation` on an
  ultrametric normed field is continuous.
-/

public section

namespace Valued

open Valuation

variable {R : Type*} [Ring R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀]

/-- The valuation of a {name}`Valued` ring is continuous for the topology it defines. -/
theorem isContinuous_v : (Valued.v : Valuation R Γ₀).IsContinuous :=
  isContinuous_def.mpr fun b ↦ by simpa using Valued.isOpen_ball R (Valued.v.restrict b)

end Valued

section NormedField

open scoped NNReal

/-- The norm-induced valuation {name}`NormedField.valuation` on an ultrametric normed field is
continuous. -/
theorem TauCeti.isContinuous_normedField_valuation {K : Type*} [NormedField K]
    [IsUltrametricDist K] :
    (NormedField.valuation (K := K)).IsContinuous := by
  let : Valued K ℝ≥0 := NormedField.toValued
  exact Valued.isContinuous_v (R := K) (Γ₀ := ℝ≥0)

end NormedField
