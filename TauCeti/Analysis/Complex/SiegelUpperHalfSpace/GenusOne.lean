/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import TauCeti.LinearAlgebra.Matrix.Reindex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Siegel upper half space of genus one and the Möbius action

In genus one a period matrix is a $`1 \times 1` matrix $`(\tau)`, and the Siegel space $`H_1` is the
upper half plane through {name}`TauCeti.siegelUpperHalfSpaceOneEquiv`. A real block matrix
$`M = [[a, b], [c, d]]`, indexed by {lean}`Fin 1 ⊕ Fin 1`, is read as a $`2 \times 2` matrix through
{lean}`finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2`. Under these identifications the automorphy factor
$`C \Omega + D` of the Siegel action is Mathlib's {name}`UpperHalfPlane.denom`, $`c \tau + d`, and
the fractional linear action $`(A \Omega + B) (C \Omega + D)^{-1}` is
$`(a \tau + b) / (c \tau + d)`. So the action of $`\operatorname{GSp}^+_2(\mathbb{R})` on $`H_1` is
Mathlib's Möbius action of {lean}`GL (Fin 2) ℝ` on the upper half plane
({forward}`TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul`): every genus-one statement about the
Siegel action, the automorphy factor or the slash operators built from them can be compared with its
classical counterpart through these lemmas.

## Main results

* {forward}`TauCeti.det_siegelFactor_eq_denom`: in genus one, $`\det(C(\Omega) + D)` is
  $`c \tau + d`.
* {forward}`TauCeti.siegelAction_apply_eq_num_div_denom`: in genus one, the entry of
  $`M \cdot \Omega` is $`(a \tau + b) / (c \tau + d)`.
* {forward}`TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul` and
  {forward}`TauCeti.smul_siegelUpperHalfSpaceOneEquiv`: the action of
  $`\operatorname{GSp}^+_2(\mathbb{R})` on $`H_1` is the Möbius action on the upper half plane.
-/

public section

open Matrix UpperHalfPlane

namespace TauCeti

/-- *The genus-one automorphy factor is $`c \tau + d`*: for a real block matrix
$`M = [[a, b], [c, d]]`, $`\det(C \Omega + D) = c \Omega_{00} + d`, Mathlib's
{name}`UpperHalfPlane.denom` of {lean}`M` read as a $`2 \times 2` matrix. -/
theorem det_siegelFactor_eq_denom (M : GL (Fin 1 ⊕ Fin 1) ℝ) (Ω : Matrix (Fin 1) (Fin 1) ℂ) :
    (siegelFactor (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) Ω).det =
      denom (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) := by
  simp [-reindex_apply, denom, reindex_finSumFinEquiv_fin_one, det_unique, siegelFactor_def,
    Matrix.mul_apply, toBlocks₂₁, toBlocks₂₂]

/-- *The genus-one action is $`(a \tau + b) / (c \tau + d)`*: for a real block matrix
$`M = [[a, b], [c, d]]`, the entry of $`M \cdot \Omega` is
$`(a \Omega_{00} + b) / (c \Omega_{00} + d)`, Mathlib's {name}`UpperHalfPlane.num` over
{name}`UpperHalfPlane.denom` of {lean}`M` read as a $`2 \times 2` matrix. -/
theorem siegelAction_apply_eq_num_div_denom (M : GL (Fin 1 ⊕ Fin 1) ℝ)
    (Ω : Matrix (Fin 1) (Fin 1) ℂ) (i j : Fin 1) :
    siegelAction (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) Ω i j =
      num (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) /
        denom (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← det_siegelFactor_eq_denom]
  simp [-reindex_apply, num, reindex_finSumFinEquiv_fin_one, det_unique, siegelAction_def,
    siegelNumerator_def, Matrix.mul_apply, div_eq_mul_inv, toBlocks₁₁, toBlocks₁₂]

/-- *The action of $`\operatorname{GSp}^+_2(\mathbb{R})` on $`H_1` is the Möbius action*: under
{name}`TauCeti.siegelUpperHalfSpaceOneEquiv`, $`\gamma \cdot \Omega` is Mathlib's action on the
upper half plane of {lean}`γ` read as a $`2 \times 2` matrix. -/
theorem siegelUpperHalfSpaceOneEquiv_symm_smul (γ : GSpPos (Fin 1) ℝ)
    (Ω : SiegelUpperHalfSpace 1) :
    siegelUpperHalfSpaceOneEquiv.symm (γ • Ω) =
      GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) •
        siegelUpperHalfSpaceOneEquiv.symm Ω := by
  ext
  rw [coe_smul_of_det_pos <| by
    simpa only [GeneralLinearGroup.val_det_apply] using GSpPos.det_reindex_pos γ]
  simp [SiegelUpperHalfSpace.coe_smul, siegelAction_apply_eq_num_div_denom]

/-- *The Möbius action is the action of $`\operatorname{GSp}^+_2(\mathbb{R})` on $`H_1`*: the form
of {name}`TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul` read in the other direction. -/
theorem smul_siegelUpperHalfSpaceOneEquiv (γ : GSpPos (Fin 1) ℝ) (τ : UpperHalfPlane) :
    γ • siegelUpperHalfSpaceOneEquiv τ =
      siegelUpperHalfSpaceOneEquiv
        (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) •
          τ) := by
  rw [← Equiv.symm_apply_eq, siegelUpperHalfSpaceOneEquiv_symm_smul, Equiv.symm_apply_apply]

end TauCeti
