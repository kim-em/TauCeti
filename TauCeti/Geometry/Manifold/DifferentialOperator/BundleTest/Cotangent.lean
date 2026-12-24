/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactly supported one-forms as bundle tests of the cotangent bundle

Let $`M` be a smooth manifold. A smooth real one-form $`\varphi` is the same as the smooth section
$`x \mapsto \varphi_x` of the cotangent bundle ({name}`TauCeti.SmoothForm.degreeOneEquiv`), and the
two have the same closed support ({name}`TauCeti.SmoothForm.tsupport_degreeOneEquiv`). So a
compactly supported smooth one-form is the same as a compactly supported smooth section of the
cotangent bundle, that is, a bundle test of the cotangent bundle ({name}`TauCeti.BundleTest`). This
file records this identification as a linear equivalence
({forward}`TauCeti.compactlySupportedForms.cotangentTestEquiv`), through which the compactly
supported one-forms inherit the LF topology of bundle tests.

Unlike
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.BundleTest.Forms")}`TauCeti.BundleTest.toCompactlySupportedForms`,
which identifies the bundle tests of the bundle of $`k`-forms with compactly supported $`k`-forms
over a manifold modelled on $`\mathbb{R}^n`, this identification uses the cotangent bundle
$`x \mapsto (T_x M \to_{L[\mathbb{R}]} \mathbb{R})` (continuous
linear functionals on each tangent space) and works over any model.

## Main definitions

* {forward}`TauCeti.compactlySupportedForms.cotangentTestEquiv`: compactly supported smooth
  one-forms as the bundle tests of the cotangent bundle.

## Main results

* {forward}`TauCeti.compactlySupportedForms.cotangentTestEquiv_apply`,
  {forward}`TauCeti.compactlySupportedForms.degreeOneEquiv_cotangentTestEquiv_symm_apply`: the form
  and the bundle test take the same values.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace compactlySupportedForms

variable (I M) in
/-- *Compactly supported one-forms are the bundle tests of the cotangent bundle.* A compactly
supported smooth real one-form $`\varphi` is the same as the compactly supported smooth section
$`x \mapsto \varphi_x` of the cotangent bundle, through {name}`TauCeti.SmoothForm.degreeOneEquiv`.
-/
def cotangentTestEquiv :
    compactlySupportedForms I M 1 ≃ₗ[ℝ]
      BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) where
  toFun φ := BundleTest.ofCompactlySupported I _ _
    ⟨SmoothForm.degreeOneEquiv φ.val, by
      rw [ContMDiffSection.mem_compactlySupported, SmoothForm.tsupport_degreeOneEquiv]
      exact (mem_compactlySupportedForms I).1 φ.property⟩
  invFun s := ⟨SmoothForm.degreeOneEquiv.symm ((BundleTest.ofCompactlySupported I _ _).symm s).val,
    by
      rw [mem_compactlySupportedForms, ← SmoothForm.tsupport_degreeOneEquiv,
        LinearEquiv.apply_symm_apply, ← ContMDiffSection.mem_compactlySupported]
      exact ((BundleTest.ofCompactlySupported I _ _).symm s).property⟩
  map_add' φ ψ := BundleTest.ext fun x ↦ by simp
  map_smul' c φ := BundleTest.ext fun x ↦ by simp
  left_inv φ := Subtype.ext <| by simp
  right_inv s := BundleTest.ext fun x ↦ by simp

/-- The bundle test of a compactly supported one-form {lean}`φ` is its section
$`x \mapsto \varphi_x` of the cotangent bundle. -/
@[simp]
theorem cotangentTestEquiv_apply (φ : compactlySupportedForms I M 1) (x : M) :
    cotangentTestEquiv I M φ x = SmoothForm.degreeOneEquiv φ.val x :=
  (rfl)

/-- The one-form of a bundle test {lean}`s` of the cotangent bundle has section {lean}`s`. -/
@[simp]
theorem degreeOneEquiv_cotangentTestEquiv_symm_apply
    (s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) (x : M) :
    SmoothForm.degreeOneEquiv ((cotangentTestEquiv I M).symm s).val x = s x := by
  conv_rhs => rw [← (cotangentTestEquiv I M).apply_symm_apply s, cotangentTestEquiv_apply]

/-- The one-form of a bundle test {lean}`s` of the cotangent bundle evaluates a tangent vector
{lean}`v` as the covector {lean}`s x` does. -/
theorem cotangentTestEquiv_symm_apply_apply
    (s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) (x : M)
    (v : TangentSpace I x) :
    ((cotangentTestEquiv I M).symm s).val.val x (fun _ ↦ v) = s x v := by
  rw [← degreeOneEquiv_cotangentTestEquiv_symm_apply, SmoothForm.degreeOneEquiv_apply_apply]

end compactlySupportedForms

end TauCeti
