/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real powers of commuting elements

The real power $`a^y = \operatorname{cfc}((x : \mathbb{R}_{\ge 0}) \mapsto x^y, a)` is an element of
the form $`\operatorname{cfc}(f, a)`, and every such element commutes with each element commuting
with $`a` ({name}`Commute.cfc_nnreal`). So $`a^y` commutes with every element commuting with $`a`:
this is the {name}`CFC.rpow` case of {name}`Commute.cfc_nnreal`.

## Main results

* {forward}`Commute.rpow_left`: if $`a` commutes with $`b`, so does $`a^y`.
* {forward}`Commute.rpow_right`: if $`a` commutes with $`b`, then $`a` commutes with $`b^y`.
-/

public section

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [IsTopologicalRing A] [T2Space A] {a b : A}

namespace Commute

/-- A real power of {lean}`a` commutes with every element commuting with {lean}`a`. -/
@[grind ←]
protected theorem rpow_left (h : Commute a b) (y : ℝ) : Commute (a ^ y) b := by
  rw [CFC.rpow_def]
  exact h.cfc_nnreal _

/-- Every element commuting with {lean}`b` commutes with a real power of {lean}`b`. -/
@[grind ←]
protected theorem rpow_right (h : Commute a b) (y : ℝ) : Commute a (b ^ y) :=
  (h.symm.rpow_left y).symm

end Commute
