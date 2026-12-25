/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal conjugation on the symmetric subspace

For {forward_lean}`(U : Matrix.orthogonalGroup (Fin p) ℝ)`, conjugation
$`A \mapsto U \cdot A \cdot U^T` is the $`\mathbb{k} = \mathbb{R}` specialization
{forward}`Matrix.UnitaryGroup.symmetricConj` of {name}`Matrix.UnitaryGroup.selfAdjointConj`: a
linear isometry equivalence whose underlying continuous linear equivalence is
{forward_lean}`Matrix.GeneralLinearGroup.symmetricCongruence (Unitary.toUnits U)`.

## Main declarations

* {forward}`Matrix.UnitaryGroup.symmetricConj`,
  {forward}`Matrix.UnitaryGroup.toContinuousLinearEquiv_symmetricConj`.
* {forward}`Matrix.UnitaryGroup.measurePreserving_symmetricConj_volume`,
  {forward}`Matrix.UnitaryGroup.measurePreserving_symmetricConj_symmetricLebesgue`.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped Matrix

namespace Matrix.UnitaryGroup

/-- Orthogonal conjugation $`A \mapsto U \cdot A \cdot U^T` as a linear isometry equivalence of the
real symmetric subspace, specializing {name}`Matrix.UnitaryGroup.selfAdjointConj` to $`\mathbb{R}`.
-/
abbrev symmetricConj {p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ≃ₗᵢ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) := selfAdjointConj U

/-- Forgetting the metric, {lean}`symmetricConj U` is
{lean}`GeneralLinearGroup.symmetricCongruence (Unitary.toUnits U)`. -/
theorem toContinuousLinearEquiv_symmetricConj {p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ) :
    (symmetricConj U).toContinuousLinearEquiv =
      Matrix.GeneralLinearGroup.symmetricCongruence (Unitary.toUnits U) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext <| by simp

/-- Ambient matrix coercion of {name}`Matrix.UnitaryGroup.symmetricConj`. -/
theorem coe_symmetricConj_apply {p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (symmetricConj U A : Matrix (Fin p) (Fin p) ℝ) =
      (U : Matrix (Fin p) (Fin p) ℝ) * A * (U : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using coe_selfAdjointConj_apply U A

/-- Ambient matrix coercion of the inverse of {name}`Matrix.UnitaryGroup.symmetricConj`. -/
theorem coe_symmetricConj_symm_apply {p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ((symmetricConj U).symm A : Matrix (Fin p) (Fin p) ℝ) =
      (U : Matrix (Fin p) (Fin p) ℝ)ᵀ * A * (U : Matrix (Fin p) (Fin p) ℝ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using coe_selfAdjointConj_symm_apply U A

/-- Conjugating by $`U^{-1}` is the inverse linear isometry equivalence. -/
theorem symmetricConj_inv {p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ) :
    symmetricConj U⁻¹ = (symmetricConj U).symm := selfAdjointConj_inv U

/-- Orthogonal conjugation preserves the Frobenius {name}`volume` on the real symmetric subspace. -/
theorem measurePreserving_symmetricConj_volume {p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ) :
    MeasurePreserving (symmetricConj U) volume volume := measurePreserving_selfAdjointConj_volume U

/-- Orthogonal conjugation preserves {name}`TauCeti.symmetricLebesgue`. -/
theorem measurePreserving_symmetricConj_symmetricLebesgue {p : ℕ}
    (U : Matrix.orthogonalGroup (Fin p) ℝ) :
    MeasurePreserving (symmetricConj U) (symmetricLebesgue p) (symmetricLebesgue p) := by
  rw [symmetricLebesgue_eq_smul_volume]
  exact (measurePreserving_symmetricConj_volume U).smul_measure _

end Matrix.UnitaryGroup
