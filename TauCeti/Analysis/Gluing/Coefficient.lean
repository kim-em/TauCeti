/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The glued coefficient

Gluing the positive end of a coefficient $`A_1 : \mathbb{R} \to X` to the negative end of
$`A_2 : \mathbb{R} \to X` along a neck of length $`2R` gives the coefficient
{forward_lean}`TauCeti.gluedCoeff A₁ A₂ R`, equal to $`A_1 (s + R)` for $`s < 0` and to
$`A_2 (s - R)` for $`s \ge 0`. With translation by $`a` meaning $`f \mapsto f (\cdot + a)`, it is
$`A_1` translated by $`R` on $`(-\infty, 0)` and $`A_2` translated by $`-R` on $`[0, \infty)`. It is
the coefficient of the glued operators in
{module -checked}`TauCeti.Analysis.ODE.TrajectoryOperator.Gluing` and
{module -checked}`TauCeti.Analysis.Sobolev.Strip.Glued.Basic`, whose right inverses are spliced with
the neck cutoffs
{name (scope := "TauCeti.Analysis.SpecialFunctions.SmoothTransition")}`TauCeti.neckCutoff`.

## Main declarations

* {forward}`TauCeti.gluedCoeff`: the coefficient of two operators glued along a neck of length
  $`2R`.
* {forward}`TauCeti.gluedCoeff_of_neg` and {forward}`TauCeti.gluedCoeff_of_nonneg`: its values on
  the two half-lines.
-/

public section

noncomputable section

namespace TauCeti

/-- *The glued coefficient.* The coefficient obtained by gluing the positive end of {lean}`A₁` to
the negative end of {lean}`A₂` along a neck of length $`2R`: it is {lean}`A₁` translated by
{lean}`R`, that is $`A_1 (\cdot + R)`, on $`(-\infty, 0)` and {lean}`A₂` translated by $`-R`, that
is $`A_2 (\cdot - R)`, on $`[0, \infty)`. -/
def gluedCoeff {X : Type*} (A₁ A₂ : ℝ → X) (R s : ℝ) : X :=
  if s < 0 then A₁ (s + R) else A₂ (s - R)

/-- The glued coefficient is {lean}`A₁` translated by {lean}`R` on $`(-\infty, 0)`. -/
theorem gluedCoeff_of_neg {X : Type*} (A₁ A₂ : ℝ → X) (R : ℝ) {s : ℝ} (hs : s < 0) :
    gluedCoeff A₁ A₂ R s = A₁ (s + R) := by
  simp [gluedCoeff, hs]

/-- The glued coefficient is {lean}`A₂` translated by $`-R` on $`[0, \infty)`. -/
theorem gluedCoeff_of_nonneg {X : Type*} (A₁ A₂ : ℝ → X) (R : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    gluedCoeff A₁ A₂ R s = A₂ (s - R) := by
  simp [gluedCoeff, not_lt.2 hs]

end TauCeti
