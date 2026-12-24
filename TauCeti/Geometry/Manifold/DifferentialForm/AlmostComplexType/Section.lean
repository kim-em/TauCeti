/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Symplectic.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# The almost complex structure of one-forms on smooth sections

Let $`J` be a smooth almost complex structure on a manifold $`M`. The almost complex structure
$`J_1` of smooth real one-forms, $`(J_1 a)_x(v) = -a_x(J_x v)`
({name}`TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`), is read here on the smooth
sections of the bundle $`\Lambda^1(T)\cdot M`. It acts pointwise, so it commutes with multiplication
by smooth functions and is a differential operator of order $`0`, a bundle map.

## Main definitions

* {forward}`TauCeti.SmoothAlmostComplexStructure.covectorSectionComplexStructure`: $`J_1` on smooth
  sections of $`\Lambda^1(T)\cdot M`.

## Main results

* {forward}`TauCeti.SmoothAlmostComplexStructure.covectorSectionComplexStructure_apply_apply`:
  $`J_1` acts at every point by $`a \mapsto -a \circ J_x`.
* {forward (full := TauCeti.SmoothAlmostComplexStructure.covectorSectionComplexStructure_mem_differentialOperators_zero)}`covectorSectionComplexStructure_mem_differentialOperators_zero`:
  $`J_1` is a differential operator of order $`0`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace TauCeti.SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- *The almost complex structure $`J_1` of one-forms on smooth sections* of $`\Lambda^1(T)\cdot M`,
given by $`(J_1 a)_x(v) = -a_x(J_x v)`
({name}`TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`). -/
def covectorSectionComplexStructure :
    AlmostComplexStructure Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ :=
  J.covectorComplexStructure.transport
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1)

/-- $`J_1` on sections is $`J_1` on forms read through the identification of smooth one-forms with
smooth sections of $`\Lambda^1(T)\cdot M`. -/
theorem covectorSectionComplexStructure_apply
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    J.covectorSectionComplexStructure s =
      SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1 (J.covectorComplexStructure
        ((SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm s)) :=
  (rfl)

/-- $`J_1` on sections acts at every point by $`a \mapsto -a \circ J_x`. -/
@[simp]
theorem covectorSectionComplexStructure_apply_apply
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) (v : Fin 1 → TangentSpace I x) :
    J.covectorSectionComplexStructure s x v = -s x ![J x (v 0)] := by
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  simp [covectorSectionComplexStructure, SmoothBundleForm.toContMDiffSectionEquiv_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]

/-- $`J_1` on sections commutes with multiplication by smooth functions: it is a bundle map. -/
theorem covectorSectionComplexStructure_smul (f : C^∞⟮I, M; ℝ⟯)
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    J.covectorSectionComplexStructure (f • s) = f • J.covectorSectionComplexStructure s := by
  ext x v
  simp

/-- $`J_1` on sections is a differential operator of order $`0`, a bundle map. -/
theorem covectorSectionComplexStructure_mem_differentialOperators_zero :
    J.covectorSectionComplexStructure.toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ 0 :=
  mem_differentialOperators_zero_iff.2 J.covectorSectionComplexStructure_smul

end TauCeti.SmoothAlmostComplexStructure
