/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel σ-algebra on $`\operatorname{SL}(n, \mathbb{R})` and
$`\operatorname{PSL}(n, \mathbb{R})`

The special linear group $`\operatorname{SL}(n, \mathbb{R})` carries the topology induced from the
matrices. This file equips it with the Borel σ-algebra of that topology, so it is a Borel space by
definition. This is the measurable structure on which Haar measures of
$`\operatorname{SL}(n, \mathbb{R})` live.

The projective special linear group
$`\operatorname{PSL}(n, \mathbb{R}) = \operatorname{SL}(n, \mathbb{R}) / Z` is the quotient by the
centre $`Z` of $`\operatorname{SL}(n, \mathbb{R})`. It carries the quotient σ-algebra, which is its
Borel σ-algebra since $`\operatorname{SL}(n, \mathbb{R})` is Polish and $`Z` is closed.

## Main definitions

* {forward}`Matrix.SpecialLinearGroup.instMeasurableSpace`,
  {forward}`Matrix.SpecialLinearGroup.instBorelSpace`: the Borel measurable structure of
  $`\operatorname{SL}(n, \mathbb{R})`.

## Main results

* {forward}`Matrix.ProjectiveSpecialLinearGroup.instBorelSpace`: the quotient σ-algebra of
  $`\operatorname{PSL}(n, \mathbb{R})` is its Borel σ-algebra.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Borel measurable structure of $`\operatorname{SL}(n, \mathbb{R})`. -/
instance instMeasurableSpace : MeasurableSpace (SpecialLinearGroup n ℝ) := borel _

/-- $`\operatorname{SL}(n, \mathbb{R})` carries its Borel measurable structure. -/
instance instBorelSpace : BorelSpace (SpecialLinearGroup n ℝ) := ⟨rfl⟩

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The quotient σ-algebra of $`\operatorname{PSL}(n, \mathbb{R})` is its Borel σ-algebra:
$`\operatorname{SL}(n, \mathbb{R})` is Polish and its centre is closed. -/
instance instBorelSpace {n : Type*} [Fintype n] [DecidableEq n] :
    BorelSpace (ProjectiveSpecialLinearGroup n ℝ) :=
  QuotientGroup.borelSpace

end Matrix.ProjectiveSpecialLinearGroup
