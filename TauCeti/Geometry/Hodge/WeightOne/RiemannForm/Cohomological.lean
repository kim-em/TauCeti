/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.Dual.Polarization
public import TauCeti.Geometry.Hodge.WeightOne.Cohomological
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Homological
import scripts.DocRoles

set_option doc.verso true

/-!
# The polarization of the cohomological Hodge structure by a Riemann form

For a complex torus $`V_{\mathbb{R}} / \Lambda` with complex structure $`J`, the cohomological Hodge
structure {name}`TauCeti.AlmostComplexStructure.RiemannForm.cohomological` of weight one on
$`H^1 = \operatorname{Hom}(\Lambda, \mathbb{Z})` is the dual of the homological structure on
$`\Lambda = H_1`. The structure itself carries no form. A Riemann form $`E` for $`J` gives the
polarization $`Q = -E` of the homological structure
({name (full := TauCeti.AlmostComplexStructure.IsRiemannForm.homologicalPolarization)}`IsRiemannForm.homologicalPolarization`).
If a positive integer $`a` kills the cokernel of
$`E^\flat : \Lambda \to \operatorname{Hom}(\Lambda, \mathbb{Z})`, the integral form $`a Q^\vee` on
$`H^1` ({name}`LinearMap.BilinForm.scaledDualForm`) polarizes the cohomological structure
({forward (full := TauCeti.AlmostComplexStructure.IsRiemannForm.isPolarization_cohomological)}`IsRiemannForm.isPolarization_cohomological`).
When $`E` is principal one may take $`a = 1`, and the dual form $`Q^\vee` itself polarizes the
cohomological structure
({forward (full := TauCeti.AlmostComplexStructure.IsRiemannForm.isPolarization_cohomological_one)}`IsRiemannForm.isPolarization_cohomological_one`).

The construction follows the Stanford VIGRE notes, _Complex theory of abelian varieties_,
Definitions 1.13–1.14 and Lemma 1.16.

## Main declarations

* {forward}`TauCeti.AlmostComplexStructure.IsRiemannForm.isPolarization_cohomological`:
  $`a (-E)^\vee` polarizes the cohomological structure, for $`a > 0` killing the cokernel of
  $`E^\flat`.
* {forward}`TauCeti.AlmostComplexStructure.IsRiemannForm.isPolarization_cohomological_one`: for a
  principal $`E`, $`(-E)^\vee` polarizes it.
* {forward}`TauCeti.AlmostComplexStructure.IsRiemannForm.cohomologicalPolarization`: the bundled
  polarization, with
  {forward (full := TauCeti.AlmostComplexStructure.IsRiemannForm.cohomologicalPolarization_Qint)}`cohomologicalPolarization_Qint`
  and
  {forward (full := TauCeti.AlmostComplexStructure.IsRiemannForm.cohomologicalPolarization_Q)}`cohomologicalPolarization_Q`.
-/

public section

namespace TauCeti.AlmostComplexStructure

open scoped TensorProduct

universe u v

variable {V : Type u} {Vℂ : Type v}
variable [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ}

namespace IsRiemannForm

variable {J : AlmostComplexStructure (Hodge.Realification V)} {E : LinearMap.BilinForm ℤ V}
variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- *The scaled dual form polarizes the cohomological structure.* If {lean}`E` is a Riemann form for
{lean}`J` and the positive integer {lean}`a` kills the cokernel of
$`E^\flat : \Lambda \to \operatorname{Hom}(\Lambda, \mathbb{Z})`, then $`a Q^\vee` with $`Q = -E`
polarizes the weight-one structure on $`H^1 = \operatorname{Hom}(\Lambda, \mathbb{Z})`. -/
theorem isPolarization_cohomological (h : J.IsRiemannForm E) (hℂ : IsBaseChange ℂ ιℂ) {a : ℤ}
    (ha : ∀ η : Module.Dual ℤ V, a • η ∈ LinearMap.range E) (ha0 : 0 < a) :
    Hodge.IsPolarization (Hodge.isBaseChange_dualLatticeMap hℂ) (RiemannForm.cohomological J hℂ)
      ((-E).scaledDualForm h.injective_neg a (E.smul_mem_range_neg a ha)) :=
  RiemannForm.cohomological_def J hℂ ▸
    (h.isPolarization_homological hℂ).scaledDualForm (E.smul_mem_range_neg a ha) ha0

/-- *The dual of a principal Riemann form polarizes the cohomological structure.* If {lean}`E` is a
principal Riemann form for {lean}`J`, the integral dual form $`Q^\vee` of $`Q = -E` polarizes the
weight-one structure on $`H^1 = \operatorname{Hom}(\Lambda, \mathbb{Z})`. -/
theorem isPolarization_cohomological_one (h : J.IsRiemannForm E) (hℂ : IsBaseChange ℂ ιℂ)
    [E.IsPerfPair] :
    Hodge.IsPolarization (Hodge.isBaseChange_dualLatticeMap hℂ) (RiemannForm.cohomological J hℂ)
      ((-E).scaledDualForm h.injective_neg 1 E.one_smul_mem_range_neg_of_isPerfPair) :=
  h.isPolarization_cohomological hℂ E.one_smul_mem_range_of_isPerfPair one_pos

/-- The polarization $`a Q^\vee`, $`Q = -E`, of the cohomological structure defined by a Riemann
form {lean}`E`, for a positive integer {lean}`a` killing the cokernel of $`E^\flat`
({name}`isPolarization_cohomological`). -/
noncomputable def cohomologicalPolarization (h : J.IsRiemannForm E) (hℂ : IsBaseChange ℂ ιℂ)
    {a : ℤ} (ha : ∀ η : Module.Dual ℤ V, a • η ∈ LinearMap.range E) (ha0 : 0 < a) :
    Hodge.Polarization (Hodge.isBaseChange_dualLatticeMap hℂ) (RiemannForm.cohomological J hℂ) where
  Qint := (-E).scaledDualForm h.injective_neg a (E.smul_mem_range_neg a ha)
  isPolarization := h.isPolarization_cohomological hℂ ha ha0

/-- The integral form of the cohomological polarization of {lean}`E` is $`a (-E)^\vee`. -/
@[simp]
theorem cohomologicalPolarization_Qint (h : J.IsRiemannForm E) (hℂ : IsBaseChange ℂ ιℂ) {a : ℤ}
    (ha : ∀ η : Module.Dual ℤ V, a • η ∈ LinearMap.range E) (ha0 : 0 < a) :
    (h.cohomologicalPolarization hℂ ha ha0).Qint =
      (-E).scaledDualForm h.injective_neg a (E.smul_mem_range_neg a ha) :=
  (rfl)

/-- The complex form of the cohomological polarization of {lean}`E` is the complexification of
$`a (-E)^\vee`. -/
@[simp]
theorem cohomologicalPolarization_Q (h : J.IsRiemannForm E) (hℂ : IsBaseChange ℂ ιℂ) {a : ℤ}
    (ha : ∀ η : Module.Dual ℤ V, a • η ∈ LinearMap.range E) (ha0 : 0 < a) :
    (h.cohomologicalPolarization hℂ ha ha0).Q =
      IsBaseChange.bilinForm (Hodge.isBaseChange_dualLatticeMap hℂ)
        ((-E).scaledDualForm h.injective_neg a (E.smul_mem_range_neg a ha)) := by
  rw [Hodge.Polarization.Q_def, cohomologicalPolarization_Qint]

end IsRiemannForm

end TauCeti.AlmostComplexStructure
