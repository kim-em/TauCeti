/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.NumberTheory.ModularForms.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Forced zeros at the elliptic points $`i` and $`\rho`

The matrix $`S` fixes $`i` and $`S \cdot T` fixes $`\rho`, with automorphy factors $`i` and
$`\rho + 1` there. These are primitive fourth and sixth roots of unity, so the transformation law of
a form of weight $`k` at the fixed point reads $`f z = \zeta^k f z`. Hence a form invariant under
$`S` vanishes at $`i` unless $`4 \mid k`, and one invariant under $`S \cdot T` vanishes at $`\rho`
unless $`6 \mid k`.

## Main results

* {forward}`TauCeti.ModularForm.apply_I_eq_zero_of_not_dvd`: a form of weight $`k` for a group
  containing $`S` vanishes at $`i` unless $`4 \mid k`.
* {forward}`TauCeti.ModularForm.apply_ρ_eq_zero_of_not_dvd`: a form of weight $`k` for a group
  containing $`S \cdot T` vanishes at $`\rho` unless $`6 \mid k`.

## References

* J.-P. Serre, _A Course in Arithmetic_, VII.3.
-/

public section

open UpperHalfPlane ModularGroup MatrixGroups Matrix.SpecialLinearGroup
open UpperHalfPlane (I)

namespace TauCeti.ModularForm

/-- The automorphy factor of {name}`S` at its fixed point $`i` is $`i`. -/
private lemma denom_S_I : denom (mapGL ℝ S) I = Complex.I := by
  simp [denom, coe_S, mapGL_coe_matrix]

/-- The automorphy factor of $`S \cdot T` at its fixed point {name}`ρ` is $`\rho + 1`. -/
private lemma denom_S_mul_T_ρ : denom (mapGL ℝ (S * T)) ρ = ρ + 1 := by
  simp [denom, coe_S, coe_T, mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- A form of weight {lean}`k` for a group containing {name}`S` vanishes at the elliptic point $`i`
unless $`4 \mid k`. -/
theorem apply_I_eq_zero_of_not_dvd {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} [SlashInvariantFormClass F Γ k] (hS : mapGL ℝ S ∈ Γ) (f : F)
    (hk : ¬ (4 : ℤ) ∣ k) : f I = 0 := by
  have hSI : mapGL ℝ S • I = I := by
    rw [← MulAction.compHom_smul_def]
    exact stabilizer_I.mpr (by simp)
  have h := SlashInvariantForm.slash_action_eqn_of_det_pos f hS
    (det_pos_of_mem_slGL ⟨S, rfl⟩) I
  rw [hSI, denom_S_I] at h
  simp at h
  by_contra hf
  exact hk ((Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd k).mp ((mul_eq_right₀ hf).mp h.symm))

/-- A form of weight {lean}`k` for a group containing $`S \cdot T` vanishes at the elliptic point
{name}`ρ` unless $`6 \mid k`. -/
theorem apply_ρ_eq_zero_of_not_dvd {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} [SlashInvariantFormClass F Γ k] (hST : mapGL ℝ (S * T) ∈ Γ)
    (f : F) (hk : ¬ (6 : ℤ) ∣ k) : f ρ = 0 := by
  have hSTρ : mapGL ℝ (S * T) • ρ = ρ := by
    rw [← MulAction.compHom_smul_def]
    exact stabilizer_ρ.mpr (by simp)
  have h := SlashInvariantForm.slash_action_eqn_of_det_pos f hST
    (det_pos_of_mem_slGL ⟨S * T, rfl⟩) ρ
  rw [hSTρ, denom_S_mul_T_ρ] at h
  simp at h
  by_contra hf
  exact hk ((isPrimitiveRoot_ρ_add_one.zpow_eq_one_iff_dvd k).mp ((mul_eq_right₀ hf).mp h.symm))

end TauCeti.ModularForm
