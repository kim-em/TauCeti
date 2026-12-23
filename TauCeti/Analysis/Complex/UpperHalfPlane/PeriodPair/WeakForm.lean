/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The lattice invariants $`g_2` and $`g_3` are weak forms

For $`z \in \mathbb{H}`, the invariants of the lattice $`\mathbb{Z} z + \mathbb{Z}` are
$`g_2 = (4 \pi^4 / 3) E_4(z)` and $`g_3 = (8 \pi^6 / 27) E_6(z)`
({name}`UpperHalfPlane.g₂_periodPair`, {name}`UpperHalfPlane.g₃_periodPair`). As multiples of
modular forms of level one, they are weak forms of weight $`4` and $`6` for
$`\operatorname{SL}(2, \mathbb{Z})`.

## Main results

* {forward}`UpperHalfPlane.isWeakForm_g₂_periodPair`: $`z \mapsto g_2(\mathbb{Z} z + \mathbb{Z})` is
  a weak form of weight $`4`.
* {forward}`UpperHalfPlane.isWeakForm_g₃_periodPair`: $`z \mapsto g_3(\mathbb{Z} z + \mathbb{Z})` is
  a weak form of weight $`6`.
-/

public section

open ModularForm TauCeti
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups

namespace UpperHalfPlane

/-- The invariant $`g_2` of $`\mathbb{Z} z + \mathbb{Z}` is a weak form of weight $`4` for
$`\operatorname{SL}(2, \mathbb{Z})`: it is $`(4 \pi^4 / 3) E_4`. -/
theorem isWeakForm_g₂_periodPair : IsWeakForm ⊤ 4 fun z : ℍ ↦ z.periodPair.g₂ := by
  convert (ModularFormClass.isWeakForm (Γ := ⊤) (E₄.restrict
    (𝒢 := (⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (Subgroup.map_le_range _ _))).smul
    (4 * (Real.pi : ℂ) ^ 4 / 3) using 1
  ext z
  simp [g₂_periodPair]

/-- The invariant $`g_3` of $`\mathbb{Z} z + \mathbb{Z}` is a weak form of weight $`6` for
$`\operatorname{SL}(2, \mathbb{Z})`: it is $`(8 \pi^6 / 27) E_6`. -/
theorem isWeakForm_g₃_periodPair : IsWeakForm ⊤ 6 fun z : ℍ ↦ z.periodPair.g₃ := by
  convert (ModularFormClass.isWeakForm (Γ := ⊤) (E₆.restrict
    (𝒢 := (⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (Subgroup.map_le_range _ _))).smul
    (8 * (Real.pi : ℂ) ^ 6 / 27) using 1
  ext z
  simp [g₃_periodPair]

end UpperHalfPlane
