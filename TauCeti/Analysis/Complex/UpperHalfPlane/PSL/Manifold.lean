/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The holomorphic and smooth projective actions on the upper half-plane

Every element of $`\operatorname{PSL}(2, \mathbb{R})` acts on the upper half-plane by a
biholomorphism, and every element of $`\operatorname{PSL}(2, R)` (for any commutative ring $`R`
equipped with an algebra map to $`\mathbb{R}`) acts by a real-analytic map for the real manifold
structure $`\mathcal{I}(\mathbb{R}, \mathbb{C})`. This file expresses both properties as
{name}`ContMDiffConstSMul` instances, so each transformation is packaged by the generic
{name}`Diffeomorph.constSmul` constructor. Subgroups inherit the same holomorphic or smooth action
through {name}`SetLike.contMDiffConstSMul`, which is the input needed to put complex or smooth
charts on their free orbit quotients.

## Main declarations

* {forward}`UpperHalfPlane.instContMDiffConstSMulPSL2`: the action of each element of
  $`\operatorname{PSL}(2, \mathbb{R})` is holomorphic ($`\mathcal{I}(\mathbb{C}, \mathbb{C})`).
* {forward}`TauCeti.UpperHalfPlane.instContMDiffConstSMulPSL2Real`: the action of each element of
  $`\operatorname{PSL}(2, R)` is real-analytic ($`\mathcal{I}(\mathbb{R}, \mathbb{C})`).
-/

public section

noncomputable section

open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

/-- The action of each element of $`\operatorname{PSL}(2, \mathbb{R})` on the upper half-plane is
holomorphic. -/
instance instContMDiffConstSMulPSL2 : ContMDiffConstSMul 𝓘(ℂ, ℂ) ∞ PSL(2, ℝ) ℍ where
  contMDiff_const_smul q := by
    refine QuotientGroup.induction_on q fun g ↦ ?_
    simpa only [pslMk_smul, Matrix.SpecialLinearGroup.toGL_smul] using
      UpperHalfPlane.contMDiff_smul (n := ∞)
        (g := Matrix.SpecialLinearGroup.toGL g) (by simp)

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

open _root_.UpperHalfPlane

/-- Every element of $`\operatorname{PSL}(2, R)` acts on $`\mathbb{H}` by a real-analytic map. -/
instance instContMDiffConstSMulPSL2Real {R : Type*} [CommRing R] [Algebra R ℝ] {n : ℕ∞ω} :
    ContMDiffConstSMul 𝓘(ℝ, ℂ) n PSL(2, R) ℍ where
  contMDiff_const_smul q := by
    refine QuotientGroup.induction_on q fun g ↦ ?_
    simpa only [pslMk_smul] using contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := n) g

end TauCeti.UpperHalfPlane

end
