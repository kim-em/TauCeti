/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GL2PlusCover

set_option doc.verso true

/-!
# The universal cover of $`\operatorname{GL}^+(2, \mathbb{R})`: checks

Checks for {name}`TauCeti.GL2PlusCover`:

* $`(1, \varphi \mapsto \varphi + 1)` is not an element:
  $`\exp(i\pi(\varphi + 1)) = -\exp(i\pi\varphi)` is not a positive multiple of
  $`\exp(i\pi\varphi)`, so $`\varphi \mapsto \varphi + 1` is not a phase lift of the identity.
* $`(-1, \varphi \mapsto \varphi + 1)` is an element: it is $`\operatorname{ofComplex}(-1)`, the
  image of $`\lambda = -1`.
-/

public section

noncomputable section

open Complex Real

namespace TauCeti.GL2PlusCoverExamples

/-- $`(1, \varphi \mapsto \varphi + 1)` is not an element of the cover:
$`\varphi \mapsto \varphi + 1` is not a phase lift of the identity. -/
theorem not_isPhaseLift_one_translate_one :
    ¬ IsPhaseLift (Matrix.GLPos.toComplexEnd 1)
      (CircleDeg1Lift.translate (Multiplicative.ofAdd 1)) := by
  rw [map_one, isPhaseLift_one_iff]
  rintro ⟨n, hn⟩
  have h0 : (1 : ℝ) = 2 * n := by simpa using congrArg (· 0) hn
  have h1 : (1 : ℤ) = 2 * n := by exact_mod_cast h0
  omega

/-- The matrix of $`\operatorname{ofComplex}(-1)` is $`-1`. -/
theorem proj_ofComplex_neg_one : (GL2PlusCover.ofComplex (-1)).proj = -1 := by
  refine Subtype.ext (Units.ext ?_)
  simp [Matrix.GLPos.coe_neg_GL, Matrix.GLPos.coe_ofComplexUnits]

/-- The phase map of $`\operatorname{ofComplex}(-1)` is $`\varphi \mapsto \varphi + 1`. -/
theorem phaseMap_ofComplex_neg_one :
    (GL2PlusCover.ofComplex (-1)).phaseMap = CircleDeg1Lift.translate (Multiplicative.ofAdd 1) :=
  CircleDeg1Lift.ext fun φ ↦ by simp [add_comm]

/-- $`(-1, \varphi \mapsto \varphi + 1)` is an element of the cover ({name}`proj_ofComplex_neg_one`,
{name}`phaseMap_ofComplex_neg_one`). -/
theorem exists_proj_eq_neg_one_phaseMap_eq_translate_one :
    ∃ g : GL2PlusCover,
      g.proj = -1 ∧ g.phaseMap = CircleDeg1Lift.translate (Multiplicative.ofAdd 1) :=
  ⟨_, proj_ofComplex_neg_one, phaseMap_ofComplex_neg_one⟩

end TauCeti.GL2PlusCoverExamples
