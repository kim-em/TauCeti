/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectrum of the Laplacian of a closed manifold

Let $`M` be a closed manifold with a Riemannian metric, its Riemannian volume $`dV`, and the
self-adjoint realization $`\Delta^+` of the nonnegative Laplacian
$`-\operatorname{div} \operatorname{grad}` on $`L^2(M)`
({name}`TauCeti.Manifold.SobolevH1.negLaplacian`). This file describes its spectrum
$`\sigma(\Delta^+)` ({name}`LinearPMap.spectrum`) and its eigenspaces $`\ker (\Delta^+ - \mu)`.

* *Eigenspaces.* $`\ker (\Delta^+ - \mu)` is the image in $`L^2(M)` of the weak $`\mu`-eigenspace
  $`E_\mu \subseteq H^1(M)` ({name}`TauCeti.Manifold.SobolevH1.weakEigenspace`)
  ({forward}`TauCeti.Manifold.SobolevH1.ker_subScalar_negLaplacian`). For a $`C^1` metric the value
  map $`H^1(M) \to L^2(M)` is injective, so it restricts to a linear equivalence between the two
  ({forward}`TauCeti.Manifold.SobolevH1.weakEigenspaceEquivKerSubScalar`).
* *Pure point spectrum.* $`\Delta^+` is the operator of the Dirichlet form along the value map,
  which is compact by the Rellich–Kondrachov theorem, so every point of its spectrum is a weak
  eigenvalue
  ({name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.Form.Operator")}`TauCeti.IsCoercive.mem_spectrum_formOperator_iff`):
  $`\mu` lies in the spectrum exactly when the weak $`\mu`-eigenspace is nonzero
  ({forward}`TauCeti.Manifold.SobolevH1.mem_spectrum_negLaplacian_iff`). Weak eigenvalues are
  nonnegative, so the spectrum lies in $`[0, \infty)`
  ({forward}`TauCeti.Manifold.SobolevH1.spectrum_negLaplacian_subset_Ici`). For a smooth metric,
  every eigenvalue of a nonzero smooth eigenfunction of the Laplace–Beltrami operator lies in the
  spectrum
  ({forward}`TauCeti.Manifold.SobolevH1.mem_spectrum_negLaplacian_of_smoothLaplaceBeltrami_eq`).

So statements about weak eigenfunctions, such as the transplantation of eigenfunctions along
finite coverings or Sunada's theorem, become statements about the spectrum and the eigenspaces of
the self-adjoint operator $`\Delta^+`.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.ker_subScalar_negLaplacian`: the eigenspaces of $`\Delta^+`
  are the values of the weak eigenspaces.
* {forward}`TauCeti.Manifold.SobolevH1.weakEigenspaceEquivKerSubScalar`: for a $`C^1` metric, the
  value map is a linear equivalence from the weak $`\mu`-eigenspace onto $`\ker (\Delta^+ - \mu)`.
* {forward}`TauCeti.Manifold.SobolevH1.mem_spectrum_negLaplacian_iff`: the spectrum of $`\Delta^+`
  consists of the weak eigenvalues.
* {forward}`TauCeti.Manifold.SobolevH1.mem_spectrum_negLaplacian_iff_ker_subScalar_ne_bot`: for a
  $`C^1` metric, the spectrum of $`\Delta^+` consists of its eigenvalues.
* {forward}`TauCeti.Manifold.SobolevH1.spectrum_negLaplacian_subset_Ici`: the spectrum of
  $`\Delta^+` is nonnegative.
* {forward}`TauCeti.Manifold.SobolevH1.mem_spectrum_negLaplacian_of_smoothLaplaceBeltrami_eq`: for a
  smooth metric, the eigenvalue of a nonzero smooth eigenfunction lies in the spectrum of
  $`\Delta^+`.

## References

* I. Chavel, _Eigenvalues in Riemannian Geometry_, Academic Press, 1984, Chapter I (the discrete
  spectrum of the Laplacian of a closed manifold).
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics IV: Analysis of Operators_,
  §XIII.14.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- *The eigenspaces of the Laplacian.* The {lean}`μ`-eigenspace $`\ker (\Delta^+ - \mu)` of the
self-adjoint Laplacian on $`L^2(M)` is the image of the weak {lean}`μ`-eigenspace in $`H^1(M)` under
the value map. -/
theorem ker_subScalar_negLaplacian (μ : ℝ) :
    ((negLaplacian I M).subScalar μ).ker =
      (weakEigenspace I M μ).map (toLp : SobolevH1 I M →L[ℝ] _).toLinearMap := by
  ext f
  rw [LinearPMap.mem_ker_subScalar_iff, exists_negLaplacian_apply_eq_smul_iff, Submodule.mem_map,
    ContinuousLinearMap.coe_coe]

variable [I.Boundaryless]

/-- *The Laplacian has pure point spectrum.* {lean}`μ` lies in the spectrum of the self-adjoint
Laplacian $`\Delta^+` on $`L^2(M)` exactly when the weak {lean}`μ`-eigenspace is nonzero. -/
theorem mem_spectrum_negLaplacian_iff {μ : ℝ} :
    μ ∈ (negLaplacian I M).spectrum ↔ weakEigenspace I M μ ≠ ⊥ := by
  simp_rw [negLaplacian_def, isCoercive_innerSL.mem_spectrum_formOperator_iff isCompactOperator_toLp
    denseRange_toLp inner_eq_dirichletForm_add, Submodule.ne_bot_iff, mem_weakEigenspace_iff]
  exact exists_congr fun w ↦ and_comm

/-- *The spectrum of the Laplacian is nonnegative.* Every point of the spectrum of the
self-adjoint Laplacian $`\Delta^+` on $`L^2(M)` is nonnegative. -/
theorem spectrum_negLaplacian_subset_Ici : (negLaplacian I M).spectrum ⊆ Set.Ici 0 := fun μ hμ ↦ by
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_spectrum_negLaplacian_iff.1 hμ)
  -- A weak eigenfunction with zero value is zero: its `H¹` norm is `D(w, w) + ‖J w‖² = 0`.
  refine nonneg_of_mem_weakEigenspace_of_toLp_ne_zero hw fun h ↦ hw₀ ?_
  have hw' := inner_eq_dirichletForm_add w w
  rw [mem_weakEigenspace_iff.1 hw w, h, inner_zero_left, mul_zero, mul_zero, add_zero,
    innerSL_apply_apply] at hw'
  exact inner_self_eq_zero.1 hw'

section Smooth

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- *Smooth eigenvalues are in the spectrum.* For a smooth metric, if a nonzero smooth function
{lean}`u` satisfies $`\Delta u = -\mu u`, where $`\Delta = \operatorname{div} \operatorname{grad}`,
then {lean}`μ` lies in the spectrum of the self-adjoint Laplacian $`\Delta^+ = -\Delta`. -/
theorem mem_spectrum_negLaplacian_of_smoothLaplaceBeltrami_eq {μ : ℝ} {u : C^∞⟮I, M; ℝ⟯}
    (hu : smoothLaplaceBeltrami I M u = -μ • u) (hu₀ : u ≠ 0) :
    μ ∈ (negLaplacian I M).spectrum :=
  mem_spectrum_negLaplacian_iff.2 <| (Submodule.ne_bot_iff _).2
    ⟨_, ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq hu, ofSmooth_eq_zero_iff.not.2 hu₀⟩

end Smooth

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- For a $`C^1` metric, the value map $`H^1(M) \to L^2(M)` restricts to a linear equivalence from
the weak {lean}`μ`-eigenspace onto the {lean}`μ`-eigenspace $`\ker (\Delta^+ - \mu)` of the
self-adjoint Laplacian. -/
def weakEigenspaceEquivKerSubScalar (μ : ℝ) :
    weakEigenspace I M μ ≃ₗ[ℝ] ((negLaplacian I M).subScalar μ).ker :=
  (Submodule.equivMapOfInjective (toLp : SobolevH1 I M →L[ℝ] _).toLinearMap toLp_injective _).trans
    (LinearEquiv.ofEq _ _ (ker_subScalar_negLaplacian μ).symm)

@[simp]
theorem coe_weakEigenspaceEquivKerSubScalar_apply (μ : ℝ) (w : weakEigenspace I M μ) :
    (weakEigenspaceEquivKerSubScalar I M μ w : Lp ℝ 2 (riemannianVolume I M)) = toLp w :=
  (rfl)

@[simp]
theorem toLp_weakEigenspaceEquivKerSubScalar_symm_apply (μ : ℝ)
    (f : ((negLaplacian I M).subScalar μ).ker) :
    toLp ((weakEigenspaceEquivKerSubScalar I M μ).symm f : SobolevH1 I M) = f := by
  rw [← coe_weakEigenspaceEquivKerSubScalar_apply, LinearEquiv.apply_symm_apply]

/-- *The spectrum of the Laplacian consists of its eigenvalues.* For a $`C^1` metric, {lean}`μ` lies
in the spectrum of the self-adjoint Laplacian $`\Delta^+` on $`L^2(M)` exactly when its eigenspace
$`\ker (\Delta^+ - \mu)` is nonzero. -/
theorem mem_spectrum_negLaplacian_iff_ker_subScalar_ne_bot {μ : ℝ} :
    μ ∈ (negLaplacian I M).spectrum ↔ ((negLaplacian I M).subScalar μ).ker ≠ ⊥ := by
  rw [mem_spectrum_negLaplacian_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot]
  exact (weakEigenspaceEquivKerSubScalar I M μ).toEquiv.nontrivial_congr

end TauCeti.Manifold.SobolevH1
