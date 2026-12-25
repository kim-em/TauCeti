/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`q`-expansion of a finite sum of cusp forms

For any subgroup $`\Gamma` of $`\operatorname{GL}(2, \mathbb{R})` and a positive strict period $`h`
of $`\Gamma`, the $`q`-expansion of width $`h` is additive on the modular forms of weight $`k`
({name}`ModularForm.qExpansionAddHom`), and a cusp form is a modular form, additively. So the
$`q`-expansion of a finite sum of cusp forms is the sum of their $`q`-expansions, and its
coefficient $`a_n` is the sum of their coefficients $`a_n`. No determinant condition on $`\Gamma` is
needed.

## Main results

* {forward}`CuspForm.qExpansion_sum`: the $`q`-expansion of $`\sum_i F_i` is $`\sum_i` of the
  $`q`-expansions of the $`F_i`.
* {forward}`CuspForm.qExpansion_coeff_sum`: $`a_n(\sum_i F_i) = \sum_i a_n(F_i)`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §1.2.
-/

public section

open UpperHalfPlane

/-- *The $`q`-expansion of a finite sum of cusp forms is the sum of their $`q`-expansions*, at a
positive strict period {lean}`h` of any subgroup {lean}`Γ`. -/
theorem CuspForm.qExpansion_sum {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι) (F : ι → CuspForm Γ k) :
    qExpansion h ⇑(∑ i ∈ s, F i) = ∑ i ∈ s, qExpansion h ⇑(F i) := by
  -- a cusp form is a modular form, additively
  let toModularForm : CuspForm Γ k →+ ModularForm Γ k :=
    AddMonoidHom.mk' ModularFormClass.modularForm fun F G ↦ DFunLike.coe_injective <| by
      simp only [ModularFormClass.coe_modularForm, FunLike.coe_add]
  simpa only [AddMonoidHom.comp_apply, ModularForm.qExpansionAddHom_apply, toModularForm,
    AddMonoidHom.mk'_apply, ModularFormClass.coe_modularForm] using
    map_sum ((ModularForm.qExpansionAddHom hh hΓ k).comp toModularForm) F s

/-- *The coefficients of a finite sum of cusp forms are the sums of their coefficients*: at a
positive strict period {lean}`h` of any subgroup {lean}`Γ`, $`a_n(\sum_i F_i) = \sum_i a_n(F_i)`. -/
theorem CuspForm.qExpansion_coeff_sum {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι) (F : ι → CuspForm Γ k)
    (n : ℕ) :
    (qExpansion h ⇑(∑ i ∈ s, F i)).coeff n = ∑ i ∈ s, (qExpansion h ⇑(F i)).coeff n := by
  rw [qExpansion_sum hh hΓ, map_sum]
