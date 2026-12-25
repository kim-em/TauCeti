/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule

import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Double cosets of $`\operatorname{PSL}(2, \mathbb{Z})` in $`\mathcal{M}_n`

Let $`\Gamma = \operatorname{PSL}(2, \mathbb{Z})` act on the projective determinant-$`n` matrix
module $`\mathcal{M}_n` by left and by right multiplication. For $`n > 0` the elementary divisor
theorem puts every $`M \in \mathcal{M}_n` into the double coset of a diagonal matrix:
$`M = g \cdot \operatorname{diag}(d_0, d_1) \cdot g'` with
$`g \in \operatorname{SL}(2, \mathbb{Z})`, $`g' \in \Gamma`, $`0 < d_0`, $`d_0 \mid d_1` and
$`d_0 d_1 = n`. Writing $`d_0 = a` and $`d_1 = am`, the double cosets
$`\Gamma \begin{pmatrix} a & 0 \\ 0 & am \end{pmatrix} \Gamma` with $`a, m \ge 1` therefore cover
$`\mathcal{M} = \bigcup_{n \ge 1} \mathcal{M}_n`, as in Popa and Zagier's decomposition of
$`\mathcal{M}` into double cosets.

The right coset $`\operatorname{diag}(d_0, d_1) \cdot \Gamma` and the orbit of
$`\operatorname{diag}(d_0, d_1)` under left multiplication by $`\Gamma_{\infty} = \langle T\rangle`
are described explicitly below; for $`\operatorname{diag}(1, m)` the former is Popa and Zagier's
coset $`K_0 = \begin{pmatrix} 1 & 0 \\ 0 & m \end{pmatrix} \Gamma`.

## Main results

* {forward}`TauCeti.TraceFormulaMatrixModule.exists_eq_smul_op_smul_mk_diagonal`: for $`n > 0`,
  every element of $`\mathcal{M}_n` lies in the double coset of some
  $`\operatorname{diag}(d_0, d_1)` with $`0 < d_0`, $`d_0 \mid d_1`.
* {forward}`TauCeti.TraceFormulaMatrixModule.mk_mem_orbit_op_mk_diagonal_iff`: for $`n \ne 0`, the
  class of $`A` lies in the right coset $`\operatorname{diag}(d_0, d_1) \cdot \Gamma` if and only if
  $`d_0` divides the first row of $`A` and $`d_1` its second row.
* {forward}`TauCeti.TraceFormulaMatrixModule.mk_mem_orbit_zpowers_T_mk_diagonal_iff`: the
  $`\Gamma_{\infty}`-orbit of $`\operatorname{diag}(d_0, d_1)` consists of the classes of
  $`\begin{pmatrix} d_0 & j d_1 \\ 0 & d_1 \end{pmatrix}`.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_, J. Reine Angew.
  Math. 762 (2020), 105–122, arXiv:1711.00327. The decomposition into double cosets and the
  description of $`K_0` are in §4, proof of Theorem 4(b); the $`\Gamma_{\infty}`-orbits of the
  matrices $`\begin{pmatrix} 1 & b \\ 0 & n \end{pmatrix}` are used in §3, proof of Theorem 2(b).
-/

public section

open Matrix ModularGroup
open scoped MatrixGroups RightActions

namespace TauCeti

variable {n : ℤ}

namespace TraceFormulaMatrixModule

/-- *Diagonal representatives of the double cosets* (Popa–Zagier, §4, proof of Theorem 4(b)): for
$`n > 0`, every $`x \in \mathcal{M}_n` is $`g \cdot \operatorname{diag}(d_0, d_1) \cdot \gamma` for
some $`g \in \operatorname{SL}(2, \mathbb{Z})`, $`\gamma \in \operatorname{PSL}(2, \mathbb{Z})` and
$`d_0 d_1 = n` with $`0 < d_0` and $`d_0 \mid d_1`. -/
theorem exists_eq_smul_op_smul_mk_diagonal (hn : 0 < n) (x : TraceFormulaMatrixModule n) :
    ∃ (d₀ d₁ : ℤ) (h : d₀ * d₁ = n), 0 < d₀ ∧ d₀ ∣ d₁ ∧
      ∃ (g : SL(2, ℤ)) (γ : PSL(2, ℤ)), x = g • mk (FixedDetMatrix.diagonal d₀ d₁ h) <• γ := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  -- the Smith normal form `L A R = diag(d₀, d₁)` gives `A = L⁻¹ diag(d₀, d₁) R⁻¹`
  obtain ⟨L, R, d, hd, hdvd, hLR⟩ := A.val.exists_smith_normal_form_of_det_pos
      (A.property.symm ▸ hn)
  have hdet : d 0 * d 1 = n := by
    simpa [Fin.prod_univ_two, A.property] using prod_eq_det_of_mul_mul_eq_diagonal hLR
  refine ⟨d 0, d 1, hdet, hd 0, hdvd (Fin.zero_le 1), L⁻¹, (R : PSL(2, ℤ))⁻¹, ?_⟩
  rw [eq_inv_smul_iff, MulOpposite.op_inv, eq_inv_smul_iff, smul_mk, op_smul_mk]
  congr 1
  apply FixedDetMatrices.ext'
  simp [FixedDetMatrices.smul_coe, hLR, diagonal_fin_two]

/-- *The right coset of a diagonal matrix* (Popa–Zagier, §4, proof of Theorem 4(b)): for
$`n = d_0 d_1 \ne 0`, the class of a determinant-{lean}`n` matrix {lean}`A` lies in the right coset
$`\operatorname{diag}(d_0, d_1) \cdot \Gamma` if and only if {lean}`d₀` divides the first row of
{lean}`A` and {lean}`d₁` its second row. -/
@[simp high]
theorem mk_mem_orbit_op_mk_diagonal_iff {d₀ d₁ : ℤ} (h : d₀ * d₁ = n) (hn : n ≠ 0)
    {A : TraceFormulaMatrix n} :
    mk A ∈ MulAction.orbit PSL(2, ℤ)ᵐᵒᵖ (mk (FixedDetMatrix.diagonal d₀ d₁ h)) ↔
      d₀ ∣ A.val 0 0 ∧ d₀ ∣ A.val 0 1 ∧ d₁ ∣ A.val 1 0 ∧ d₁ ∣ A.val 1 1 := by
  rw [mk_mem_orbit_op_mk_iff, FixedDetMatrix.val_diagonal, ← Matrix.diagonal_vec2,
    Matrix.exists_eq_diagonal_mul_iff (by simp [A.property, h]) (A.property ▸ IsRegular.of_ne_zero
        hn).left]
  simp [Fin.forall_fin_two, and_assoc]

/-- *The $`\Gamma_{\infty}`-orbit of a diagonal matrix*: the class of {lean}`A` lies in the orbit of
$`\operatorname{diag}(d_0, d_1)` under left multiplication by $`\Gamma_{\infty} = \langle T\rangle`
if and only if $`A = \pm \begin{pmatrix} d_0 & j d_1 \\ 0 & d_1 \end{pmatrix}` for some
$`j \in \mathbb{Z}`. -/
@[simp]
theorem mk_mem_orbit_zpowers_T_mk_diagonal_iff {d₀ d₁ : ℤ} (h : d₀ * d₁ = n)
    {A : TraceFormulaMatrix n} :
    mk A ∈ MulAction.orbit (Subgroup.zpowers T) (mk (FixedDetMatrix.diagonal d₀ d₁ h)) ↔
      ∃ j : ℤ, A.val = !![d₀, j * d₁; 0, d₁] ∨ A.val = -!![d₀, j * d₁; 0, d₁] := by
  rw [MulAction.mem_orbit_iff, Subgroup.exists_zpowers]
  refine exists_congr fun j ↦ ?_
  have hT : (T ^ j • FixedDetMatrix.diagonal d₀ d₁ h).val = !![d₀, j * d₁; 0, d₁] := by
    simp [FixedDetMatrices.smul_coe, coe_T_zpow]
  rw [Subgroup.smul_def, smul_mk, mk_eq_iff]
  grind [FixedDetMatrices.ext', TraceFormulaMatrix.val_neg]

end TraceFormulaMatrixModule

end TauCeti
