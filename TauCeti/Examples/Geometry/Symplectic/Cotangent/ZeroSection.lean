/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.AddCircle
public import TauCeti.Geometry.Manifold.Morse.Examples.Circle.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Intersection
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: graphs of one-forms meeting the zero section

On a compact boundaryless manifold with at least two points, the graph of the differential of a
smooth function meets the zero section of the cotangent bundle at least twice
({name}`TauCeti.CotangentBundle.two_le_encard_range_section_mextDerivₗ_inter_range_zeroSection`).
These examples show that the count two is attained and that neither compactness nor exactness of the
one-form can be dropped. Unqualified names below are in
$`\mathtt{TauCeti.Examples.CotangentZeroSection}`.

* *Two is sharp.* On the circle $`\mathbb{R} / 2\pi\mathbb{Z}`, the critical points of the cosine
  ({name}`TauCeti.circleCos`) are $`\theta = 0` and $`\theta = \pi`
  ({name}`TauCeti.mem_criticalPoints_circleCos_iff`), so the graph of
  $`d \cos \theta = -\sin \theta \, d\theta` meets the zero section exactly over these two points
  ({forward (full := TauCeti.Examples.CotangentZeroSection.encard_range_section_mextDerivₗ_circleCos_inter_range_zeroSection)}`encard_range_section_mextDerivₗ_circleCos_inter_range_zeroSection`).
* *Compactness is needed.* On the noncompact line $`\mathbb{R}`, the graph of $`dx`, the
  differential of the coordinate $`x`, misses the zero section, since $`x` has no critical point
  ({forward (full := TauCeti.Examples.CotangentZeroSection.range_section_mextDerivₗ_id_inter_range_zeroSection)}`range_section_mextDerivₗ_id_inter_range_zeroSection`).
* *Exactness is needed.* On a circle $`\mathbb{R} / p\mathbb{Z}`, the graph of the time form
  $`d\theta` is a Lagrangian section, since $`d\theta` is closed, but not an exact one, since
  $`d\theta` is not exact ({name}`AddCircle.timeForm_notMem_exactForms`); it misses the zero
  section, since $`d\theta` vanishes nowhere
  ({forward (full := TauCeti.Examples.CotangentZeroSection.range_section_timeForm_inter_range_zeroSection)}`range_section_timeForm_inter_range_zeroSection`).

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 3.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 9.1.
-/

public section

noncomputable section

open Bundle Set Real TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentZeroSection

/-! ### The graph of $`d \cos \theta` on the circle $`\mathbb{R} / 2\pi\mathbb{Z}` -/

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- *The graph of $`d \cos \theta` meets the zero section over $`0` and $`\pi`.* On the circle
$`\mathbb{R} / 2\pi\mathbb{Z}`, the graph of the differential of the cosine meets the zero section
of the cotangent bundle exactly in the zero covectors over the classes of $`0` and $`\pi`. -/
theorem range_section_mextDerivₗ_circleCos_inter_range_zeroSection :
    range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.ofFunction
            (⟨circleCos, contMDiff_circleCos⟩ : C^∞⟮𝓘(ℝ), AddCircle (2 * π); ℝ⟯))) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ)
          (fun x : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)) =
      zeroSection (ℝ →L[ℝ] ℝ) (fun x : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ) ''
        {0, (π : AddCircle (2 * π))} := by
  -- The function underlying the `0`-form is the cosine on the circle.
  have hf : (fun y ↦ (SmoothForm.ofFunction
      (⟨circleCos, contMDiff_circleCos⟩ : C^∞⟮𝓘(ℝ), AddCircle (2 * π); ℝ⟯)).val y 0) = circleCos :=
    (SmoothForm.ofFunction_apply_zero _).trans (ContMDiffMap.coeFn_mk _ _)
  rw [range_section_mextDerivₗ_inter_range_zeroSection, hf]
  exact congrArg _ (Set.ext fun _ ↦ mem_criticalPoints_circleCos_iff)

/-- *The lower bound two is sharp.* On the circle $`\mathbb{R} / 2\pi\mathbb{Z}`, the graph of
$`d \cos \theta` meets the zero section of the cotangent bundle in exactly two points. -/
theorem encard_range_section_mextDerivₗ_circleCos_inter_range_zeroSection :
    (range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.ofFunction
            (⟨circleCos, contMDiff_circleCos⟩ : C^∞⟮𝓘(ℝ), AddCircle (2 * π); ℝ⟯))) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ)
          (fun x : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ))).encard = 2 := by
  rw [range_section_mextDerivₗ_circleCos_inter_range_zeroSection,
    (zeroSection_injective _ _).encard_image]
  -- `Real.Angle` is by definition `AddCircle (2 * π)`, with the same coercion from `ℝ`.
  exact encard_pair Real.Angle.pi_ne_zero.symm

/-! ### The graph of $`dx` on the line -/

/-- *Compactness is needed.* On the noncompact line $`\mathbb{R}`, the graph of the differential
$`dx` of the coordinate $`x` does not meet the zero section of the cotangent bundle: $`x` has no
critical point. -/
theorem range_section_mextDerivₗ_id_inter_range_zeroSection :
    range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv
            (mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.ofFunction (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯))) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)) = ∅ := by
  rw [range_section_mextDerivₗ_inter_range_zeroSection, image_eq_empty,
    eq_empty_iff_forall_notMem]
  intro x hx
  -- The function underlying the `0`-form is the coordinate `x`, with derivative `1`.
  have hf : (fun y ↦ (SmoothForm.ofFunction (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)).val y 0) =
      id :=
    (SmoothForm.ofFunction_apply_zero _).trans (ContMDiffMap.coeFn_mk _ _)
  rw [hf, mem_criticalPoints_iff_deriv_eq_zero, deriv_id] at hx
  exact one_ne_zero hx

/-! ### The graph of $`d\theta` on a circle -/

variable (p : ℝ) [Fact (0 < p)]

/-- *The graph of $`d\theta` is Lagrangian.* On the circle $`\mathbb{R} / p\mathbb{Z}`, the section
of the cotangent bundle defined by the time form $`d\theta` is a Lagrangian map for the canonical
symplectic form, since $`d\theta` is closed. -/
theorem isLagrangianMap_section_timeForm :
    (isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := AddCircle p)).isNondegenerate.IsLagrangianMap
      𝓘(ℝ) (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (AddCircle.timeForm p) x)) :=
  (isLagrangianMap_section_iff _).2 (AddCircle.isClosed_timeForm p)

/-- *The graph of $`d\theta` is not exact.* On the circle $`\mathbb{R} / p\mathbb{Z}`, the section
of the cotangent bundle defined by the time form $`d\theta` is not an exact Lagrangian map for the
primitive $`\lambda` of $`\omega = -d\lambda`, whatever primitive on the circle is chosen, since
$`d\theta` is not exact. -/
theorem not_exists_isExactLagrangianMap_section_timeForm :
    ¬∃ h : AddCircle p → ℝ,
      (isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := AddCircle p)).isNondegenerate
        |>.IsExactLagrangianMap 𝓘(ℝ) (liouvilleForm _ _)
        (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p) x)) h := by
  rw [exists_isExactLagrangianMap_section_iff]
  exact AddCircle.timeForm_notMem_exactForms

/-- *Exactness is needed.* On the circle $`\mathbb{R} / p\mathbb{Z}`, the graph of the closed,
non-exact time form $`d\theta` does not meet the zero section of the cotangent bundle, since
$`d\theta` vanishes nowhere. -/
theorem range_section_timeForm_inter_range_zeroSection :
    range (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p) x)) ∩
        range (zeroSection (ℝ →L[ℝ] ℝ) (fun x : AddCircle p ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)) =
      ∅ := by
  rw [range_mk_inter_range_zeroSection, image_eq_empty, eq_empty_iff_forall_notMem]
  exact fun x hx ↦ SmoothForm.degreeOneEquiv_ne_zero (AddCircle.timeForm_apply_ne_zero p x) hx

end TauCeti.Examples.CotangentZeroSection
