/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary matrices of $`\operatorname{SL}(2, \mathbb{C})`

For $`A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{C})` the
second column $`(b, d)` is nonzero
({forward}`Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two`), and $`A` is unitary exactly
when $`(b, d)` is a unit vector orthogonal to the first column $`(a, c)`
({forward}`Matrix.SpecialLinearGroup.coe_mem_unitaryGroup_iff_fin_two`); the first column is then
forced to be $`(\operatorname{conj}(d), -\operatorname{conj}(b))`
({forward}`Matrix.SpecialLinearGroup.eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two`), because the
determinant is one. These facts read the action of a Möbius transformation near $`0` off its second
column, which spans the image of $`0`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_pos_fin_two`: $`0 < |b|^2 + |d|^2`.
* {forward}`Matrix.SpecialLinearGroup.eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two`: a matrix of
  $`\operatorname{SL}(2, \mathbb{C})` whose second column is a unit vector orthogonal to the first
  is $`\begin{pmatrix} \operatorname{conj}(d) & b \\ -\operatorname{conj}(b) & d \end{pmatrix}`.
* {forward}`Matrix.SpecialLinearGroup.coe_mem_unitaryGroup_iff_fin_two`: the unitary matrices of
  $`\operatorname{SL}(2, \mathbb{C})` are those whose second column is a unit vector orthogonal to
  the first.
-/

public section

open ComplexConjugate Matrix

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable (A : SL(2, ℂ))

/-- A unit vector $`(b, d)` satisfies {lean}`b * conj b + d * conj d = 1`. -/
private theorem mul_conj_add_mul_conj_eq_one {b d : ℂ} (h : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1) :
    b * conj b + d * conj d = 1 := by
  rw [← Complex.ofReal_sq_norm_add_sq_norm, h, Complex.ofReal_one]

/-- The second column $`(b, d)` of a matrix of $`\operatorname{SL}(2, \mathbb{C})` is nonzero:
$`0 < |b|^2 + |d|^2`. -/
theorem sq_norm_add_sq_norm_pos_fin_two : 0 < ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  by_contra h
  have hb : A 0 1 = 0 := by
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 1‖, norm_nonneg (A 0 1)]
  have hd : A 1 1 = 0 := by
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 1‖, norm_nonneg (A 1 1)]
  simpa [hb, hd] using fin_two_mul_sub_mul_eq_one A

variable {A}

/-- A matrix {forward_lean}`!![a, b; c, d]` of $`\operatorname{SL}(2, \mathbb{C})` whose second
column $`(b, d)` is a unit vector orthogonal to its first column $`(a, c)` is
{forward_lean}`!![conj d, b; -conj b, d]`. -/
theorem eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two (hN : ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 = 1)
    (hκ : A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1) = 0) :
    A 0 0 = conj (A 1 1) ∧ A 1 0 = -conj (A 0 1) := by
  have hN' := mul_conj_add_mul_conj_eq_one hN
  have hdet := fin_two_mul_sub_mul_eq_one A
  constructor
  · linear_combination -A 0 0 * hN' + A 0 1 * hκ + conj (A 1 1) * hdet
  · linear_combination -A 1 0 * hN' + A 1 1 * hκ - conj (A 0 1) * hdet

/-- *The unitary matrices of $`\operatorname{SL}(2, \mathbb{C})`.* A matrix
{forward_lean}`!![a, b; c, d]` of $`\operatorname{SL}(2, \mathbb{C})` is unitary exactly when its
second column $`(b, d)` is a unit vector orthogonal to its first column $`(a, c)`.
-/
theorem coe_mem_unitaryGroup_iff_fin_two :
    (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ ↔
      ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 = 1 ∧ A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1) = 0 := by
  rw [mem_unitaryGroup_iff']
  constructor
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def,
      one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h11 h10
    refine ⟨?_, ?_⟩
    · apply Complex.ofReal_injective
      push_cast [← Complex.mul_conj']
      linear_combination h11
    · linear_combination h10
  · rintro ⟨hN, hκ⟩
    obtain ⟨ha, hc⟩ := eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two hN hκ
    have hN' := mul_conj_add_mul_conj_eq_one hN
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, star_apply,
        RCLike.star_def, Fin.sum_univ_two, ha, hc, RingHomCompTriple.comp_apply, RingHom.id_apply,
        map_neg, mul_neg, neg_mul, neg_neg, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        one_apply_eq, one_apply_ne]
    · linear_combination hN'
    · ring
    · ring
    · linear_combination hN'

end Matrix.SpecialLinearGroup

