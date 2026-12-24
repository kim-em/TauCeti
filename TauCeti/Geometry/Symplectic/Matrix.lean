/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic form of the symplectic matrices

Mathlib's real symplectic matrices {forward_lean}`Matrix.symplecticGroup (Fin n) ℝ`, the matrices
$`A` with $`A \cdot J \cdot A^T = J`, are defined through the canonical skew-symmetric matrix $`J`,
given by {forward_lean}`Matrix.J (Fin n) ℝ`. The alternating form $`u \cdot J w` behind them is
{forward_lean}`TauCeti.stdSymplecticBilinForm ℝ n`. This file bundles it as a symplectic form
{forward_lean}`TauCeti.stdSumSymplecticForm n` on $`\mathbb{R}^{2n}`, that is
{forward_lean}`Fin n ⊕ Fin n → ℝ`,

$`\omega(u, w) = u \cdot J w = \sum_i \left(u(\operatorname{inr}(i)) \cdot w(\operatorname{inl}(i)) - u(\operatorname{inl}(i)) \cdot w(\operatorname{inr}(i))\right)`

({forward}`TauCeti.stdSumSymplecticForm_apply_eq_sum`), so that the symplectic matrices are the
linear symmetries of a symplectic vector space in the sense of {name}`TauCeti.SymplecticForm`: a
matrix preserves $`\omega` exactly when it is symplectic
({forward}`TauCeti.stdSumSymplecticForm_mulVec_mulVec_iff`). Its bilinear form is
{forward_lean}`TauCeti.stdSymplecticBilinForm ℝ n`
({forward}`TauCeti.stdSumSymplecticForm_toBilinForm`), so the infinitesimal symmetries are described
by {name}`TauCeti.toLin'_mem_skewAdjointLieSubalgebra_stdSymplecticBilinForm_iff`.

This is the linear model on which the real symplectic group acts, and the input for its moment map
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.SymplecticGroup`.

## Main definitions

* {forward_lean}`TauCeti.stdSumSymplecticForm n`: the symplectic form $`u \cdot J w` on
  {forward_lean}`Fin n ⊕ Fin n → ℝ`.

## Main results

* {forward}`TauCeti.stdSumSymplecticForm_mulVec_mulVec_iff`: the linear symplectomorphisms of
  {forward_lean (ns := TauCeti)}`stdSumSymplecticForm n` are the symplectic matrices.
* {forward}`TauCeti.stdSumSymplecticForm_smul_smul`: the symplectic group acts by linear
  symplectomorphisms of {forward_lean (ns := TauCeti)}`stdSumSymplecticForm n`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable (n : ℕ)

/-- The *standard symplectic form on {lean}`Fin n ⊕ Fin n → ℝ`*: the form
$`\omega(u, w) = u \cdot J w` with Gram matrix Mathlib's canonical skew-symmetric matrix $`J`, given
by {forward_lean}`Matrix.J (Fin n) ℝ`, that is {lean}`TauCeti.stdSymplecticBilinForm ℝ n` bundled as
a symplectic form. In coordinates it is $`\sum_i dp_i \wedge dq_i` for
$`q_i = \operatorname{inl}(i)` and $`p_i = \operatorname{inr}(i)`
({forward}`TauCeti.stdSumSymplecticForm_apply_eq_sum`). -/
def stdSumSymplecticForm : SymplecticForm (Fin n ⊕ Fin n → ℝ) where
  toBilinForm := stdSymplecticBilinForm ℝ n
  isAlt := isAlt_stdSymplecticBilinForm ℝ n
  nondegenerate := stdSymplecticBilinForm_nondegenerate ℝ n

variable {n}

/-- The bilinear form of the standard symplectic form is {lean}`TauCeti.stdSymplecticBilinForm ℝ n`.
-/
theorem stdSumSymplecticForm_toBilinForm :
    (stdSumSymplecticForm n).toBilinForm = stdSymplecticBilinForm ℝ n :=
  (rfl)

/-- The standard symplectic form is $`\omega(u, w) = u \cdot J w`. -/
@[simp]
theorem stdSumSymplecticForm_apply (u w : Fin n ⊕ Fin n → ℝ) :
    stdSumSymplecticForm n u w = u ⬝ᵥ J (Fin n) ℝ *ᵥ w :=
  stdSymplecticBilinForm_apply ℝ n u w

/-- The standard symplectic form in coordinates: $`\omega = \sum_i dp_i \wedge dq_i` for
$`q_i = \operatorname{inl}(i)` and $`p_i = \operatorname{inr}(i)`. -/
theorem stdSumSymplecticForm_apply_eq_sum (u w : Fin n ⊕ Fin n → ℝ) :
    stdSumSymplecticForm n u w =
      ∑ i, (u (Sum.inr i) * w (Sum.inl i) - u (Sum.inl i) * w (Sum.inr i)) := by
  simp [J, fromBlocks_mulVec, neg_mulVec, dotProduct,
    Fintype.sum_sum_type, Finset.sum_add_distrib, sub_eq_neg_add]

/-- *The linear symplectomorphisms of $`u \cdot J w` are the symplectic matrices.* A matrix
{lean}`A` preserves the standard symplectic form, $`\omega(A u, A w) = \omega(u, w)` for all $`u`
and $`w`, exactly when it lies in {lean}`Matrix.symplecticGroup (Fin n) ℝ`. This is
{name}`TauCeti.toMatrix'_mem_symplecticGroup_iff` for the endomorphism {lean}`toLin' A`. -/
theorem stdSumSymplecticForm_mulVec_mulVec_iff (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (∀ u w, stdSumSymplecticForm n (A *ᵥ u) (A *ᵥ w) = stdSumSymplecticForm n u w) ↔
      A ∈ symplecticGroup (Fin n) ℝ := by
  simpa [BilinForm.isIsometry_iff] using
    (toMatrix'_mem_symplecticGroup_iff ℝ n (f := toLin' A)).symm

/-- Symplectic matrices preserve the standard symplectic form: $`\omega(A u, A w) = \omega(u, w)`.
-/
theorem stdSumSymplecticForm_mulVec_mulVec {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ symplecticGroup (Fin n) ℝ) (u w : Fin n ⊕ Fin n → ℝ) :
    stdSumSymplecticForm n (A *ᵥ u) (A *ᵥ w) = stdSumSymplecticForm n u w :=
  LinearMap.congr_fun₂ (stdSymplecticBilinForm_comp_stdSymplecticRep ℝ n ⟨A, hA⟩) u w

/-- The symplectic group acts by linear symplectomorphisms of $`u \cdot J w`. -/
theorem stdSumSymplecticForm_smul_smul (g : symplecticGroup (Fin n) ℝ)
    (u w : Fin n ⊕ Fin n → ℝ) :
    stdSumSymplecticForm n (g • u) (g • w) = stdSumSymplecticForm n u w :=
  stdSumSymplecticForm_mulVec_mulVec g.property u w

end TauCeti
