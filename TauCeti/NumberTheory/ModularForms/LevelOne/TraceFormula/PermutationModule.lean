/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
public import TauCeti.RepresentationTheory.OfMulAction
import TauCeti.NumberTheory.Modular.Relations
import scripts.DocRoles

set_option doc.verso true

/-!
# The permutation module of the determinant-$`n` matrix module

Popa and Zagier carry out their proof of the Eichler–Selberg trace formula in
$`\mathcal{R}_n = \mathbb{Q}[\mathcal{M}_n]`, the free $`\mathbb{Q}`-module on the projective
determinant-$`n` matrix module $`\mathcal{M}_n`, which is
{forward_lean}`TauCeti.TraceFormulaMatrixModule n`. For $`n \ne 1` the set $`\mathcal{M}_n` is not a
group, since it does not contain the identity matrix, of determinant $`1`; $`\mathcal{R}_n` is the
free $`\mathbb{Q}`-module on $`\mathcal{M}_n`, with an action of the group ring
$`\mathbb{Q}[\operatorname{PSL}(2, \mathbb{Z})]` on each side. No new type is introduced for it:
$`\mathcal{R}_n` is Mathlib's
{forward_lean (ns := TauCeti.TraceFormulaMatrixModule)}`MonoidAlgebra ℚ (TraceFormulaMatrixModule n)`,
which is the space of every permutation representation {name}`Representation.ofMulAction` over
$`\mathbb{Q}` of a monoid acting on $`\mathcal{M}_n`. The three actions of
$`\operatorname{PSL}(2, \mathbb{Z})` on $`\mathcal{M}_n` give three such representations on
$`\mathcal{R}_n`:

* the left action
  {forward_lean}`Representation.ofMulAction ℚ (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)
    (TauCeti.TraceFormulaMatrixModule n)`, with $`\rho g [M] = [g M]`;
* the right action
  {forward_lean}`Representation.ofMulAction ℚ (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)ᵐᵒᵖ
    (TauCeti.TraceFormulaMatrixModule n)`, with
  $`\rho(\operatorname{op}(g))[M] = [M g]`, so that Popa–Zagier's product $`\xi \cdot g` is
  {forward_lean}`Representation.ofMulAction ℚ (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)ᵐᵒᵖ
    (TauCeti.TraceFormulaMatrixModule n) (MulOpposite.op g) ξ`;
* the conjugation action
  {forward_lean}`Representation.ofMulAction ℚ
    (ConjAct (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)) (TauCeti.TraceFormulaMatrixModule n)`,
  with
  $`\rho(\operatorname{toConjAct}(g))[M] = [g M g^{-1}]`.

This file records how they fit together, over an arbitrary coefficient semiring $`k`.

## Main results

* {forward}`TauCeti.TraceFormulaMatrixModule.ofMulAction_coe`: the left representation of the class
  of a determinant-one matrix $`g` is the left representation of $`g` itself.
* {forward}`TauCeti.TraceFormulaMatrixModule.ofMulAction_toConjAct`: the conjugation representation
  of $`g` is the left representation of $`g` after the right representation of $`g^{-1}`.
* {forward}`TauCeti.TraceFormulaMatrixModule.ofMulAction_S_sq`,
  {forward}`TauCeti.TraceFormulaMatrixModule.ofMulAction_T_mul_S_pow_three`: on $`k[\mathcal{M}_n]`,
  $`S^2 = 1` and $`U^3 = 1` for $`U = T S`, since $`S^2 = U^3 = -1` in
  $`\operatorname{SL}(2, \mathbb{Z})` and $`-1` acts trivially.
* {forward}`TauCeti.TraceFormulaMatrixModule.ofMulAction_op_S_sq`,
  {forward}`TauCeti.TraceFormulaMatrixModule.ofMulAction_op_S_mul_op_T_pow_three`: $`S^2 = 1` and
  $`U^3 = 1` for right multiplication on $`k[\mathcal{M}_n]`, since both relations hold in
  $`\operatorname{PSL}(2, \mathbb{Z})`.

The left and right representations commute, so $`\mathcal{R}_n` is a
$`\mathbb{Q}[\operatorname{PSL}(2, \mathbb{Z})]`-bimodule. This is the general
{name}`TauCeti.commute_ofMulAction` (in {module}`TauCeti.RepresentationTheory.OfMulAction`), applied
to the instance
{forward_lean}`SMulCommClass (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)
  (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)ᵐᵒᵖ (TauCeti.TraceFormulaMatrixModule n)` saying
that left and right multiplication on $`\mathcal{M}_n` commute.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. *762* (2020), 105–122, arXiv:1711.00327, §1.
-/

public section

open scoped MatrixGroups

namespace TauCeti.TraceFormulaMatrixModule

variable {k : Type*} [Semiring k] {n : ℤ}

/-- The left representation of the projective class of a determinant-one matrix {lean}`g` on
$`k[\mathcal{M}_n]` is the left representation of {lean}`g`. -/
@[simp]
theorem ofMulAction_coe (g : SL(2, ℤ)) :
    Representation.ofMulAction k PSL(2, ℤ) (TraceFormulaMatrixModule n) g =
      Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) g := by
  -- on basis vectors both sides are `single (g • x) r`, by `coe_smul`
  ext
  simp [coe_smul]

/-- The central sign $`-1 \in \operatorname{SL}(2, \mathbb{Z})` acts trivially on $`\mathcal{M}_n`,
so {lean}`g` and $`-g` act on $`k[\mathcal{M}_n]` in the same way. -/
@[simp]
theorem ofMulAction_neg (g : SL(2, ℤ)) :
    Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) (-g) =
      Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) g := by
  have h : Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) (-1) = 1 := by
    ext
    simp
  rw [← neg_one_mul, map_mul, h, one_mul]

open _root_.ModularGroup in
/-- Left multiplication by {name}`S` on $`k[\mathcal{M}_n]` is an involution: $`S^2 = 1`. -/
@[simp]
theorem ofMulAction_S_sq :
    Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S ^ 2 = 1 := by
  -- `S² = -1` in `SL(2, ℤ)`, which acts trivially on `ℳₙ`
  rw [← map_pow, sq, S_mul_S_eq, ofMulAction_neg, map_one]

open _root_.ModularGroup in
/-- Left multiplication by $`U = T S` on $`k[\mathcal{M}_n]` satisfies $`U^3 = 1`. The left-hand
side is the simp-normal form of the action of $`T \cdot S`. -/
@[simp]
theorem ofMulAction_T_mul_S_pow_three :
    (Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T *
      Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S) ^ 3 = 1 := by
  -- `U³ = -1` in `SL(2, ℤ)`, which acts trivially on `ℳₙ`
  rw [← map_mul, ← map_pow, show (T * S) ^ 3 = -1 by decide +kernel, ofMulAction_neg, map_one]

open _root_.ModularGroup in
/-- Right multiplication by {name}`S` on $`k[\mathcal{M}_n]` is an involution: $`S^2 = 1`. -/
@[simp]
theorem ofMulAction_op_S_sq :
    Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (.op ↑S) ^ 2 = 1 := by
  rw [← map_pow, ← MulOpposite.op_pow, TauCeti.ModularGroup.coe_S_sq, MulOpposite.op_one, map_one]

open _root_.ModularGroup in
/-- Right multiplication by $`U = T S` on $`k[\mathcal{M}_n]` satisfies $`U^3 = 1`. The left-hand
side is the simp-normal form of the right action of $`T \cdot S`: right multiplication by {name}`S`
after right multiplication by {name}`T`. -/
@[simp]
theorem ofMulAction_op_S_mul_op_T_pow_three :
    (Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (.op ↑S) *
      Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (.op ↑T)) ^ 3 =
        1 := by
  rw [← map_mul, ← MulOpposite.op_mul, ← map_pow, ← MulOpposite.op_pow,
    TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three, MulOpposite.op_one, map_one]

/-- Conjugation by {lean}`g` on $`k[\mathcal{M}_n]` is left multiplication by {lean}`g` after right
multiplication by $`g^{-1}`. -/
@[simp]
theorem ofMulAction_toConjAct (g : PSL(2, ℤ)) :
    Representation.ofMulAction k (ConjAct PSL(2, ℤ)) (TraceFormulaMatrixModule n)
        (ConjAct.toConjAct g) =
      Representation.ofMulAction k PSL(2, ℤ) (TraceFormulaMatrixModule n) g *
        Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)
          (MulOpposite.op g)⁻¹ := by
  ext
  simp

end TauCeti.TraceFormulaMatrixModule
