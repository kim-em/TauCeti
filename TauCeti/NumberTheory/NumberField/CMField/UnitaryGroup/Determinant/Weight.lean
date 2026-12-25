/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight characters at the determinant of a real point

Let $`E` be a CM field with a CM type $`\Phi`, $`s` a sign vector and $`\gamma` a weight on the
infinite places. The determinant of a real point $`y = (y, 1)` of $`G(s)` is the norm-one idele with
infinite component $`\det y` and finite part $`1`, so the weight character of $`\gamma` takes the
value $`\prod_w \det(\Phi_w y_w)^{\gamma_w}` there, where $`\Phi_w y_w` is the component of $`y` at
$`w` read through the embedding $`\Phi_w` ({name}`TauCeti.CMType.unitaryAt`).

## Main results

* {forward}`TauCeti.CMType.coe_normOneWeightCharacter_det_ofInfinite`: the weight character of
  $`\gamma` at the determinant of a real point $`y` is $`\prod_w \det(\Phi_w y_w)^{\gamma_w}`.

## Attribution

Ported from the source's lemma on the integrated pair Weil action in
[src/Lib/Weil/DualPair/WeilAction.lean][WeilAction] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), where this computation is a step of the action of real points.

[WeilAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open NumberField Matrix

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- The weight character of {lean}`γ` at the determinant of a real point $`y = (y, 1)` of $`G(s)` is
$`\prod_w \det(\Phi_w y_w)^{\gamma_w}`. -/
theorem coe_normOneWeightCharacter_det_ofInfinite (Φ : CMType E)
    (γ : InfinitePlace E → ℤ) (y : infiniteAdelicUnitaryGroup E s) :
    (Φ.normOneWeightCharacter γ (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofInfinite E s y)) :
        ℂ) =
      ∏ w : InfinitePlace E, (((Φ.unitaryAt w s y : GL n ℂ) : Matrix n n ℂ).det) ^ γ w := by
  rw [Φ.coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ γ w) ?_
  rw [CMType.coe_unitaryAt, InfinitePlace.coe_ideleInfiniteCoord,
    adelicUnitaryGroup.coe_det_ofInfinite, IdeleGroup.coe_ofInfiniteIdele,
    ← CMType.infiniteAdeleToComplex_apply, GeneralLinearGroup.val_det_apply, RingHom.map_det,
    RingHom.mapMatrix_apply]

end TauCeti.CMType
