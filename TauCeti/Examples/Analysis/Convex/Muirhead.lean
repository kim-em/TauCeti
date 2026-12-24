/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Muirhead

import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the Muirhead symmetric sum

* In two variables,
  $`\operatorname{muirheadSum}(\alpha, x) = x_0^{\alpha_0} x_1^{\alpha_1} + x_1^{\alpha_0} x_0^{\alpha_1}`
  ({forward (full := TauCeti.Examples.Muirhead.muirheadSum_fin_two)}`muirheadSum_fin_two`). At
  $`x = (1, 2)`, $`\operatorname{muirheadSum}((1, 1), x) = 4` and
  $`\operatorname{muirheadSum}((2, 0), x) = 5`, which matches $`(1, 1) \prec (2, 0)`
  ({forward (full := TauCeti.Examples.Muirhead.muirheadSum_one_one)}`muirheadSum_one_one`,
  {forward (full := TauCeti.Examples.Muirhead.muirheadSum_two_zero)}`muirheadSum_two_zero`).
* Negative control: the sum over the permutations counts the monomial $`x_0 x_1` two times, so
  $`\operatorname{muirheadSum}((1, 1), (1, 2))` is $`4`, not the value $`2` of the sum over distinct
  monomials.
* In three variables, at $`x = (1, 2, 3)`, $`\operatorname{muirheadSum}((1, 1, 1), x) = 36` and
  $`\operatorname{muirheadSum}((3, 0, 0), x) = 72`
  ({forward (full := TauCeti.Examples.Muirhead.muirheadSum_one_one_one)}`muirheadSum_one_one_one`,
  {forward (full := TauCeti.Examples.Muirhead.muirheadSum_three_zero_zero)}`muirheadSum_three_zero_zero`).
* $`\operatorname{muirheadSum}(0, x) = (\operatorname{card} \iota)!` for every $`x`
  ({name}`TauCeti.muirheadSum_zero_left`).
* The simp lemmas for permutations of the exponent and of the variables.
* The arithmetic-geometric mean inequality is the Muirhead inequality for the constant exponent
  $`(\sum \beta) / \operatorname{card} \iota`, which is majorized by $`\beta`.
-/
public section

open Finset

namespace TauCeti.Examples.Muirhead

/-- The Muirhead sum in two variables:
$`x_0^{\alpha_0} x_1^{\alpha_1} + x_1^{\alpha_0} x_0^{\alpha_1}`. -/
theorem muirheadSum_fin_two (α x : Fin 2 → ℝ) :
    muirheadSum α x = x 0 ^ α 0 * x 1 ^ α 1 + x 1 ^ α 0 * x 0 ^ α 1 := by
  rw [muirheadSum_def, Equiv.Perm.univ_fin_two, sum_pair (by decide)]
  simp [Fin.prod_univ_two]

/-- $`\operatorname{muirheadSum}((1, 1), (1, 2)) = 4`. -/
theorem muirheadSum_one_one : muirheadSum ![1, 1] (![1, 2] : Fin 2 → ℝ) = 4 := by
  norm_num [muirheadSum_fin_two]

/-- $`\operatorname{muirheadSum}((2, 0), (1, 2)) = 5`. -/
theorem muirheadSum_two_zero : muirheadSum ![2, 0] (![1, 2] : Fin 2 → ℝ) = 5 := by
  norm_num [muirheadSum_fin_two]

/-- Negative control: the sum over distinct monomials, `x₀ x₁ = 2`, is not the Muirhead sum. -/
example : muirheadSum ![1, 1] (![1, 2] : Fin 2 → ℝ) ≠ 2 := by
  norm_num [muirheadSum_one_one]

/-- $`\operatorname{muirheadSum}((1, 1, 1), (1, 2, 3)) = 3! \cdot (1 \cdot 2 \cdot 3) = 36`. -/
theorem muirheadSum_one_one_one : muirheadSum ![1, 1, 1] (![1, 2, 3] : Fin 3 → ℝ) = 36 := by
  have hα : (![1, 1, 1] : Fin 3 → ℝ) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;> simp
  rw [hα, muirheadSum_def]
  norm_num [Equiv.prod_comp, Fintype.card_perm, Fin.prod_univ_three, Nat.factorial]

/-- $`\operatorname{muirheadSum}((3, 0, 0), (1, 2, 3)) = 2! \cdot (1 + 8 + 27) = 72`. -/
theorem muirheadSum_three_zero_zero : muirheadSum ![3, 0, 0] (![1, 2, 3] : Fin 3 → ℝ) = 72 := by
  simp only [muirheadSum_def, Fin.prod_univ_three]
  rw [← Equiv.sum_comp (Equiv.inv _)]
  norm_num [Equiv.Perm.sum_comp_symm_apply_zero fun i ↦ (![1, 2, 3] : Fin 3 → ℝ) i ^ 3,
    Fin.sum_univ_succ, Nat.factorial]

/-- The Muirhead sum with the zero exponent is `(card ι)!`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    muirheadSum 0 x = (Fintype.card ι).factorial := by
  simp

/-- The Muirhead sum is symmetric in the exponent and in the variables. -/
example (α x : Fin 2 → ℝ) :
    muirheadSum (α ∘ Equiv.swap 0 1) x = muirheadSum α (x ∘ Equiv.swap 0 1) := by
  simp

/-- The arithmetic-geometric mean inequality as a Muirhead inequality: the constant exponent
`(∑ β) / card ι` is majorized by `β`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (β x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    muirheadSum (fun _ ↦ (∑ j, β j) / Fintype.card ι) x ≤ muirheadSum β x :=
  (majorizes_const_sum_div_card β).muirheadSum_le hx

end TauCeti.Examples.Muirhead
