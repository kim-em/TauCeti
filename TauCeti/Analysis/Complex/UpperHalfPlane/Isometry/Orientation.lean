/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation-preserving isometries of the upper half-plane are
$`\operatorname{PSL}(2, \mathbb{R})`

Every isometry of the upper half-plane $`\mathbb{H}` for the hyperbolic distance is the action of
exactly one element of $`\operatorname{PGL}(2, \mathbb{R})`
({name}`Isometry.existsUnique_pgl_smul_eq`). This file identifies, among them, the
orientation-preserving and the holomorphic ones with the image of
$`\operatorname{PSL}(2, \mathbb{R})` under Mathlib's injective
{name}`Matrix.ProjectiveSpecialLinearGroup.toPGL`, which is the set of classes of positive
determinant ({name}`Matrix.ProjGenLinGroup.ker_signDet`). The classes of negative determinant act by
orientation-reversing maps, through complex conjugation.

Orientation is read from the real Jacobian: the map $`w \mapsto c \cdot \operatorname{ofComplex}(w)`
of $`\mathbb{C}`, which agrees with the action of $`c` on the open upper half-plane, has a real
derivative at each $`\tau \in \mathbb{H}`, and the sign of its determinant is the sign of the
determinant of $`c` ({forward}`TauCeti.UpperHalfPlane.sign_det_fderiv_pgl_smul`), by Mathlib's
formula {name}`UpperHalfPlane.det_smulFDeriv`. A map that is complex differentiable at $`\tau` has a
complex-linear derivative there, whose real determinant is $`|f'(\tau)|^2 \ge 0`, so an element of
negative determinant is holomorphic at no point of $`\mathbb{H}`. Conversely
$`\operatorname{PSL}(2, \mathbb{R})` acts by holomorphic maps.

## Main results

* {forward}`TauCeti.UpperHalfPlane.sign_det_fderiv_pgl_smul`: the sign of the real Jacobian of the
  action of $`c : \operatorname{PGL}(2, \mathbb{R})` at any point is
  {name}`Matrix.ProjGenLinGroup.signDet` of $`c`.
* {forward}`TauCeti.UpperHalfPlane.det_fderiv_pgl_smul_pos_iff` and
  {forward}`TauCeti.UpperHalfPlane.det_fderiv_pgl_smul_neg_iff`: $`c` preserves orientation at a
  point exactly when it lies in $`\operatorname{PSL}(2, \mathbb{R})`, and reverses it exactly when
  it does not.
* {forward}`TauCeti.UpperHalfPlane.mdifferentiableAt_pgl_smul_iff` and
  {forward}`TauCeti.UpperHalfPlane.mdifferentiable_pgl_smul_iff`: $`c` acts holomorphically, at one
  point or everywhere, exactly when it lies in $`\operatorname{PSL}(2, \mathbb{R})`.
* {forward}`Isometry.exists_psl_smul_eq_iff_det_fderiv_pos`,
  {forward}`Isometry.exists_psl_smul_eq_iff_mdifferentiableAt` and
  {forward}`Isometry.exists_psl_smul_eq_iff_mdifferentiable`: an isometry of $`\mathbb{H}` is the
  action of an element of $`\operatorname{PSL}(2, \mathbb{R})` exactly when it preserves orientation
  at some point, exactly when it is holomorphic at some point, and exactly when it is holomorphic.

## References

* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, Chapter 1.
* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, §7.1.
-/

public section

noncomputable section

open UpperHalfPlane Matrix
open _root_.UpperHalfPlane (I)
open scoped MatrixGroups Manifold

namespace TauCeti.UpperHalfPlane

/-- The sign of the real Jacobian at {lean}`τ` of the action of
$`c : \operatorname{PGL}(2, \mathbb{R})` on $`\mathbb{H}`, read on $`\mathbb{C}` through
{name}`UpperHalfPlane.ofComplex`, is the sign of the determinant of {lean}`c`. -/
theorem sign_det_fderiv_pgl_smul (c : PGL(2, ℝ)) (τ : ℍ) :
    SignType.sign (fderiv ℝ (fun w : ℂ ↦ ((c • ofComplex w : ℍ) : ℂ)) τ).det =
      ProjGenLinGroup.signDet c := by
  induction c using ProjGenLinGroup.induction_on with
  | mk g =>
    simp_rw [pglMk_smul]
    rw [(hasStrictFDerivAt_smul g τ).hasFDerivAt.fderiv, det_smulFDeriv,
      ProjGenLinGroup.val_signDet_mk]
    have hpos : 0 < (g.det : ℝ) ^ 2 / ‖denom g τ‖ ^ 4 := by
      have := denom_ne_zero g τ
      have := g.det.ne_zero
      positivity
    rw [mul_div_assoc, sign_mul, sign_pos hpos, mul_one]
    rcases g.det.ne_zero.lt_or_gt with h | h
    · rw [GeneralLinearGroup.val_det_apply] at h
      simp [sign_neg h]
    · rw [GeneralLinearGroup.val_det_apply] at h
      simp [sign_pos h]

/-- The action of $`c : \operatorname{PGL}(2, \mathbb{R})` on $`\mathbb{H}` preserves orientation at
{lean}`τ` exactly when {lean}`c` lies in the image of $`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem det_fderiv_pgl_smul_pos_iff (c : PGL(2, ℝ)) (τ : ℍ) :
    0 < (fderiv ℝ (fun w : ℂ ↦ ((c • ofComplex w : ℍ) : ℂ)) τ).det ↔
      c ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  rw [← ProjGenLinGroup.ker_signDet (R := ℝ), MonoidHom.mem_ker, ← Units.val_eq_one,
    ← sign_det_fderiv_pgl_smul c τ, sign_eq_one_iff]

/-- The action of $`c : \operatorname{PGL}(2, \mathbb{R})` on $`\mathbb{H}` reverses orientation at
{lean}`τ` exactly when {lean}`c` does not lie in the image of $`\operatorname{PSL}(2, \mathbb{R})`.
-/
theorem det_fderiv_pgl_smul_neg_iff (c : PGL(2, ℝ)) (τ : ℍ) :
    (fderiv ℝ (fun w : ℂ ↦ ((c • ofComplex w : ℍ) : ℂ)) τ).det < 0 ↔
      c ∉ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  rw [← ProjGenLinGroup.ker_signDet (R := ℝ), MonoidHom.mem_ker, ← Units.val_eq_one,
    ← sign_eq_neg_one_iff, sign_det_fderiv_pgl_smul c τ]
  rcases hs : (ProjGenLinGroup.signDet c : SignType) with _ | _ | _
  · exact absurd hs (ProjGenLinGroup.signDet c).ne_zero
  all_goals simp

/-- The action of $`c : \operatorname{PGL}(2, \mathbb{R})` on $`\mathbb{H}` is holomorphic at
{lean}`τ` exactly when {lean}`c` lies in the image of $`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem mdifferentiableAt_pgl_smul_iff (c : PGL(2, ℝ)) (τ : ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c • · : ℍ → ℍ) τ ↔
      c ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  constructor
  · intro h
    have hF : DifferentiableAt ℂ (fun w : ℂ ↦ ((c • ofComplex w : ℍ) : ℂ)) τ :=
      mdifferentiableAt_iff.mp ((mdifferentiable_coe (c • τ)).comp τ h)
    rw [← det_fderiv_pgl_smul_pos_iff c τ]
    refine lt_of_le_of_ne ?_ fun h0 ↦ (ProjGenLinGroup.signDet c).ne_zero ?_
    · rw [hF.fderiv_restrictScalars ℝ]
      exact LinearMap.det_restrictScalars_nonneg _
    · rw [← sign_det_fderiv_pgl_smul c τ, ← h0, sign_zero]
  · rintro ⟨q, rfl⟩
    simp_rw [toPGL_smul]
    exact (contMDiff_const_smul (n := 1) q).mdifferentiableAt one_ne_zero

/-- The action of $`c : \operatorname{PGL}(2, \mathbb{R})` on $`\mathbb{H}` is holomorphic exactly
when {lean}`c` lies in the image of $`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem mdifferentiable_pgl_smul_iff (c : PGL(2, ℝ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c • · : ℍ → ℍ) ↔
      c ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range :=
  ⟨fun h ↦ (mdifferentiableAt_pgl_smul_iff c I).mp (h I),
    fun h τ ↦ (mdifferentiableAt_pgl_smul_iff c τ).mpr h⟩

end TauCeti.UpperHalfPlane

open TauCeti.UpperHalfPlane

namespace Isometry

variable {f : ℍ → ℍ}

/-- An isometry of $`\mathbb{H}` is the action of an element of $`\operatorname{PSL}(2, \mathbb{R})`
exactly when it preserves orientation at a point {lean}`τ`, read through its real Jacobian on
$`\mathbb{C}`. -/
theorem exists_psl_smul_eq_iff_det_fderiv_pos (hf : Isometry f) (τ : ℍ) :
    (∃ q : PSL(2, ℝ), ∀ z, q • z = f z) ↔
      0 < (fderiv ℝ (fun w : ℂ ↦ (f (ofComplex w) : ℂ)) τ).det := by
  obtain ⟨c, hc⟩ := hf.exists_pgl_smul_eq
  obtain rfl : (c • · : ℍ → ℍ) = f := funext hc
  rw [exists_psl_smul_eq_iff_mem_range, det_fderiv_pgl_smul_pos_iff]

/-- An isometry of $`\mathbb{H}` is the action of an element of $`\operatorname{PSL}(2, \mathbb{R})`
exactly when it is holomorphic at a point {lean}`τ`. -/
theorem exists_psl_smul_eq_iff_mdifferentiableAt (hf : Isometry f) (τ : ℍ) :
    (∃ q : PSL(2, ℝ), ∀ z, q • z = f z) ↔ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ := by
  obtain ⟨c, hc⟩ := hf.exists_pgl_smul_eq
  obtain rfl : (c • · : ℍ → ℍ) = f := funext hc
  rw [exists_psl_smul_eq_iff_mem_range, mdifferentiableAt_pgl_smul_iff]

/-- The holomorphic isometries of $`\mathbb{H}` are exactly the actions of the elements of
$`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem exists_psl_smul_eq_iff_mdifferentiable (hf : Isometry f) :
    (∃ q : PSL(2, ℝ), ∀ z, q • z = f z) ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  obtain ⟨c, hc⟩ := hf.exists_pgl_smul_eq
  obtain rfl : (c • · : ℍ → ℍ) = f := funext hc
  rw [exists_psl_smul_eq_iff_mem_range, mdifferentiable_pgl_smul_iff]

end Isometry
