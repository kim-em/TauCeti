/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import scripts.DocRoles

set_option doc.verso true

/-!
# Level-one forms: odd-weight vanishing, the dimension formula and $`E_4`

Mathlib's {module}`Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula` proves that every
level-one modular form of odd weight vanishes ({name}`ModularForm.levelOne_odd_weight_eq_zero`), and
computes the dimension of the space of level-one modular forms of even weight
({name}`ModularForm.dimension_level_one`). This file records the {name}`CuspForm` companions: the
first via the injective inclusion {name}`CuspForm.toModularFormₗ`, the second from the decomposition
$`\dim M_k = 1 + \dim S_k` ({name}`ModularForm.rank_eq_one_add_rank_cuspForm`) in weight $`k \ge 3`.
It also records that the Eisenstein series $`E_4` spans the modular forms of weight $`4`, which form
a line ({name}`ModularForm.levelOne_weight_four_rank_one`).

## Main results

* {forward}`CuspForm.levelOne_odd_weight_eq_zero`: every cusp form of odd weight on
  $`\operatorname{SL}(2, \mathbb{Z})` is zero.
* {forward}`CuspForm.dimension_level_one`: for even $`k`,
  $`\dim S_k(\operatorname{SL}(2, \mathbb{Z}))` is $`\lfloor k / 12\rfloor - 1` if
  $`k \equiv 2 (\operatorname{mod}(12))` and $`\lfloor k / 12\rfloor` otherwise.
* {forward}`ModularForm.span_singleton_E₄_eq_top`: $`E_4` spans the modular forms of weight $`4` on
  $`\operatorname{SL}(2, \mathbb{Z})`.
-/

public section

open Module
open scoped MatrixGroups

namespace CuspForm

/-- A level-one cusp form of odd weight is zero, the {name}`CuspForm` companion to
{name}`ModularForm.levelOne_odd_weight_eq_zero`. -/
theorem levelOne_odd_weight_eq_zero {k : ℤ} (hk : Odd k) (f : CuspForm 𝒮ℒ k) : f = 0 :=
  toModularFormₗ_injective (ModularForm.levelOne_odd_weight_eq_zero hk f)

/-- *The dimension formula for level-one cusp forms of even weight*:
$`\dim S_k(\operatorname{SL}(2, \mathbb{Z}))` is $`\lfloor k / 12\rfloor - 1` if
$`k \equiv 2 (\operatorname{mod}(12))` and $`\lfloor k / 12\rfloor` otherwise. This is the
{name}`CuspForm` companion to {name}`ModularForm.dimension_level_one`; in weights below $`12` both
sides vanish. -/
theorem dimension_level_one (k : ℕ) (hk2 : Even k) :
    finrank ℂ (CuspForm 𝒮ℒ k) = if k ≡ 2 [MOD 12] then k / 12 - 1 else k / 12 := by
  rcases lt_or_ge k 12 with hk | hk
  · -- below weight twelve there are no cusp forms
    rw [finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk)),
      Nat.div_eq_of_lt hk]
    simp
  · -- `dim M_k = 1 + dim S_k`, with `dim M_k` given by `ModularForm.dimension_level_one`
    have : FiniteDimensional ℂ (CuspForm 𝒮ℒ k) := .of_injective _ toModularFormₗ_injective
    have hMS := ModularForm.rank_eq_one_add_rank_cuspForm (k := k) (by omega) hk2
    rw [← finrank_eq_rank, ← finrank_eq_rank] at hMS
    norm_cast at hMS
    have hM := finrank_eq_of_rank_eq (ModularForm.dimension_level_one k hk2)
    split_ifs at hM ⊢ <;> omega

end CuspForm

namespace ModularForm

/-- *{name}`E₄` spans the modular forms of weight $`4` and level one*: they form a line
({name}`ModularForm.levelOne_weight_four_rank_one`), and {name}`E₄` is not zero. -/
theorem span_singleton_E₄_eq_top : ℂ ∙ E₄ = ⊤ :=
  (Submodule.span_singleton_eq_top_iff _ _).2 <|
    (finrank_eq_one_iff_of_ne_zero' _ (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩)).1
      (rank_eq_one_iff_finrank_eq_one.1 levelOne_weight_four_rank_one)

end ModularForm
