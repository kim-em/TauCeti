/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.FiberConj
public import TauCeti.Examples.Dynamics.TwistMap.OpenStrip.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the height coordinate of a twist map: checks

Checks for {name}`TauCeti.IsMonotoneTwistMap.openStripFiberConj`. The map
$`(x, y) \mapsto (x + \log y, y)` of the strip $`\mathbb{R} \times (0, \infty)`
({name}`TauCeti.logShear`) read in the height $`t = \log y`, that is conjugated by
$`(x, y) \mapsto (x, \log y)`, is the shear $`(x, t) \mapsto (x + t, t)` of the plane
({forward}`TauCeti.Examples.TwistMapFiberConj.openStripFiberConj_log_logShear`), and the general
theorem shows that it is a monotone twist map of the strip $`\mathbb{R} \times \mathbb{R}` for every
positive period; its twist is $`\partial F_1/\partial y \cdot \exp t = (1/y) \cdot y = 1`.
-/

public section

noncomputable section

open Set Real

namespace TauCeti.Examples.TwistMapFiberConj

/-- The logarithm, as an open partial homeomorphism from $`(0, \infty)` onto $`\mathbb{R}`. -/
abbrev logPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ :=
  Real.expPartialHomeomorph.symm

/-- Read in the height $`t = \log y`, the map $`(x, y) \mapsto (x + \log y, y)` is the shear
$`(x, t) \mapsto (x + t, t)`. -/
theorem openStripFiberConj_log_logShear (p : ℝ × ℝ) :
    openStripFiberConj logPartialHomeomorph logShear p = (p.1 + p.2, p.2) := by
  simp

/-- The conjugate of `(x, y) ↦ (x + log y, y)` by `(x, y) ↦ (x, log y)` is a monotone twist map
of the strip `ℝ × ℝ`. -/
example {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsMonotoneTwistMap ℓ univ (openStripFiberConj logPartialHomeomorph logShear) :=
  IsMonotoneTwistMap.openStripFiberConj (φ := logPartialHomeomorph)
    (isMonotoneTwistMap_logShear hℓ) (contDiffOn_log.mono fun _ hy => ne_of_gt hy)
    fun y hy => (Real.deriv_log y).symm ▸ inv_pos.2 hy

end TauCeti.Examples.TwistMapFiberConj
