/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Depletion
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

set_option doc.verso true

/-!
# Checks for depletion

* The $`2`-depletion $`1 - V_2 U_2` takes $`\Delta = q - 24 q^2 + 252 q^3 + \cdots`, of level one,
  to $`q + 252 q^3 + \cdots` at level $`4` ({name}`CuspForm.qExpansion_depletion_coeff`). Applying
  it again, at level $`8`, gives the same function ({name}`CuspForm.coe_depletion_depletion`): a
  repeated prime does not deplete twice.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauCeti.Examples.Depletion

/-- The `2`-depletion of `Δ`, at level `4`, is `q + 252 q³ + ⋯`. -/
example : (qExpansion 1 (CuspForm.depletion 2 (L := 4) (by norm_num) (by norm_num)
      discriminantNewform.toCuspForm)).coeff 1 = 1 ∧
    (qExpansion 1 (CuspForm.depletion 2 (L := 4) (by norm_num) (by norm_num)
      discriminantNewform.toCuspForm)).coeff 2 = 0 ∧
    (qExpansion 1 (CuspForm.depletion 2 (L := 4) (by norm_num) (by norm_num)
      discriminantNewform.toCuspForm)).coeff 3 = 252 := by
  simp only [_root_.CuspForm.qExpansion_depletion_coeff]
  refine ⟨?_, ?_, ?_⟩
  · simpa using discriminantNewform.qExpansion_coeff_one
  · simp
  · rw [coe_discriminantNewform]
    norm_num [ModularForm.discriminant_qExpansion_coeff_three]

/-- Depleting the `2`-depletion of `Δ` again, at level `8`, gives the same function. -/
example : ⇑(CuspForm.depletion 2 (L := 8) (by norm_num) (by norm_num)
      (CuspForm.depletion 2 (L := 4) (by norm_num) (by norm_num)
        discriminantNewform.toCuspForm)) =
    ⇑(CuspForm.depletion 2 (L := 4) (by norm_num) (by norm_num)
      discriminantNewform.toCuspForm) :=
  _root_.CuspForm.coe_depletion_depletion _ _ _ _ _

end TauCeti.Examples.Depletion
