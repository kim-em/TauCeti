/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.PermutationModule
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.NumberTheory.Modular.Acyclicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Acyclicity of the permutation module of $`\mathcal{M}_n`

For $`n \ne 0`, the left action of $`\operatorname{PSL}(2, \mathbb{Z})` on the projective
determinant-$`n` matrix module $`\mathcal{M}_n` is free
({name}`TauCeti.TraceFormulaMatrixModule.isCancelSMul`). Hence the acyclicity of permutation modules
of free $`\operatorname{PSL}(2, \mathbb{Z})`-sets
({name}`TauCeti.ModularGroup.disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq`) applies to
$`k[\mathcal{M}_n]`: no nonzero element is killed by both $`1 + S` and $`1 + U + U^2`, where
$`U = T \cdot S`. Popa and Zagier state this (their Lemma 2) for $`\mathbb{Q}[\mathcal{M}]`, with
$`\mathcal{M}` the integral matrices of positive determinant modulo sign; its summands
$`\mathcal{R}_n = \mathbb{Q}[\mathcal{M}_n]` are the case needed for the trace formula. The right
action of $`\operatorname{PSL}(2, \mathbb{Z})` on $`\mathcal{M}_n` is free as well
({name}`TauCeti.TraceFormulaMatrixModule.isCancelSMul_mulOpposite`), so the same holds for $`S` and
$`U` acting on $`k[\mathcal{M}_n]` by right multiplication.

The hypothesis $`n \ne 0` is needed. On $`\mathcal{M}_0` the left action is not free ($`T` fixes the
class of $`\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}`), and acyclicity for the left action fails
for a nontrivial ring $`k`: $`S` swaps the classes of
$`\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}` and $`\begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}`,
and $`U` permutes them cyclically with the class of $`\begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}`,
so
$`\left[\begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}\right] - \left[\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}\right]`
is a nonzero element of both kernels on $`k[\mathcal{M}_0]`.

## Main results

* {forward}`TauCeti.TraceFormulaMatrixModule.disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq`: for
  $`n \ne 0`, acyclicity of $`k[\mathcal{M}_n]`, stated with the $`\operatorname{SL}(2, \mathbb{Z})`
  permutation representation.
* {forward}`TauCeti.TraceFormulaMatrixModule.disjoint_ker_one_add_op_S_ker_one_add_op_T_mul_S_add_sq`:
  for $`n \ne 0`, acyclicity of $`k[\mathcal{M}_n]` for the right action of
  $`\operatorname{PSL}(2, \mathbb{Z})`.
* {forward}`TauCeti.TraceFormulaMatrixModule.one_sub_S_apply_mem_range_one_sub_T_iff`: for
  $`n \ne 0`, the Choie–Zagier criterion on $`k[\mathcal{M}_n]`, which follows from acyclicity.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler--Selberg trace formula_,
  J. Reine Angew. Math. 762 (2020), 105--122, arXiv:1711.00327, §3, Lemmas 1 and 2.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.TraceFormulaMatrixModule

open _root_.ModularGroup

variable {n : ℤ}

/-- *Acyclicity of $`k[\mathcal{M}_n]`* (Popa--Zagier, Lemma 2): for $`n \ne 0`, on the permutation
module $`k[\mathcal{M}_n]` of the left action of $`\operatorname{SL}(2, \mathbb{Z})`, the kernels of
$`1 + S` and $`1 + U + U^2`, with $`U = T \cdot S`, are disjoint. -/
theorem disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq {k : Type*} [Ring k] (hn : n ≠ 0) :
    Disjoint
      (LinearMap.ker (1 + Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S))
      (LinearMap.ker (1 +
        Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) (T * S) +
        Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) (T * S) ^ 2)) := by
  have := isCancelSMul hn
  simpa only [← ofMulAction_coe, QuotientGroup.mk_mul] using
    ModularGroup.disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq

/-- *Acyclicity of $`k[\mathcal{M}_n]` for the right action* (Popa--Zagier, Lemma 2): for
$`n \ne 0`, on the permutation module $`k[\mathcal{M}_n]` of the right action of
$`\operatorname{PSL}(2, \mathbb{Z})`, the kernels of $`1 + S` and $`1 + U + U^2`, with {name}`S` and
$`U = T \cdot S` acting by right multiplication, are disjoint. -/
theorem disjoint_ker_one_add_op_S_ker_one_add_op_T_mul_S_add_sq {k : Type*} [Ring k] (hn : n ≠ 0) :
    Disjoint
      (LinearMap.ker
        (1 + Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (.op S)))
      (LinearMap.ker (1 +
        Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)
          (.op ((T : PSL(2, ℤ)) * S)) +
        Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)
          (.op ((T : PSL(2, ℤ)) * S)) ^ 2)) :=
  have := isCancelSMul_mulOpposite hn
  ModularGroup.disjoint_ker_one_add_op_S_ker_one_add_op_T_mul_S_add_sq

/-- *The Choie–Zagier criterion on $`k[\mathcal{M}_n]`* (Popa–Zagier, §3, Lemma 1): for $`n \ne 0`
and $`2`, $`3` invertible in {lean}`k`, an element $`x \in k[\mathcal{M}_n]` lies in
$`(1 + S) k[\mathcal{M}_n] + (1 + U + U^2) k[\mathcal{M}_n]`, with $`U = T \cdot S`, if and only if
$`(1 - S) x \in (1 - T) k[\mathcal{M}_n]`, all products being left multiplications. -/
theorem one_sub_S_apply_mem_range_one_sub_T_iff {k : Type*} [Ring k] [Invertible (2 : k)]
    [Invertible (3 : k)] (hn : n ≠ 0) {x : MonoidAlgebra k (TraceFormulaMatrixModule n)} :
    (1 - Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S) x ∈
        LinearMap.range (1 - Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) T) ↔
      x ∈ LinearMap.range
          (1 + Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) S) ⊔
        LinearMap.range (1 +
          Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) (T * S) +
          Representation.ofMulAction k SL(2, ℤ) (TraceFormulaMatrixModule n) (T * S) ^ 2) := by
  rw [← TauCeti.End.one_sub_apply_mem_range_one_sub_mul_iff ofMulAction_S_sq (by simp)
    (disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq hn)]
  -- `U S = T`, as `S² = 1` on `k[ℳₙ]`
  simp only [map_mul, mul_assoc, ← sq, ofMulAction_S_sq, mul_one]

end TauCeti.TraceFormulaMatrixModule
