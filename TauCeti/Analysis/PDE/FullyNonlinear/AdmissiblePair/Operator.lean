/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.AdmissiblePair
public import TauCeti.Analysis.Matrix.Eigenvalues.SpectralGradient
public import TauCeti.Analysis.Matrix.Eigenvalues.SpectralFunction.ContDiff
public import TauCeti.Analysis.Convex.SpectralFunction
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The operator of an admissible pair

An admissible pair $`(f, \Gamma)` ({name}`TauCeti.IsAdmissiblePair`) on $`\mathbb{R}^n`, for $`n`
the size of the matrices, defines the operator $`F_f(A) = f(\lambda(A))` on the Hermitian matrices
$`A` whose decreasingly sorted eigenvalue vector $`\lambda(A)` lies in $`\Gamma`, with gradient
$`\nabla F_f(A)` ({name}`Matrix.IsHermitian.spectralGradient`). This file transfers the conditions
on the pair to the operator:

* the domain $`\{A \mid \lambda(A) \in \Gamma\}` is open
  ({name (scope := "TauCeti.Analysis.Matrix.Eigenvalues.Continuous")}`Matrix.isOpen_setOf_eigenvalues₀_mem`,
  as $`\Gamma` is open), and $`F_f` is $`C^1` on it (Lewis's theorem,
  {name}`Matrix.contDiffOn_spectralFunction_iff`), applied to the symmetric extension of $`f` by
  $`0` off $`\Gamma`;
* $`\nabla F_f(A)` is positive definite (ellipticity);
* Euler's identity $`\operatorname{Re} tr(\nabla F_f(A) A) = F_f(A)`, and
  $`\nabla \log F_f = \nabla F_f / F_f`;
* $`F_f` is concave on its domain when the pair is concave;
* the structural condition $`\prod_j \partial_j f \ge \gamma` on $`\Gamma` holds if and only if
  $`\det \nabla F_f(A) \ge \gamma` for every Hermitian $`A` with $`\lambda(A) \in \Gamma`, since
  $`\det \nabla F_f(A) = \prod_j \partial_j f(\lambda(A))` and the product of the partial
  derivatives of a symmetric function is invariant under permutations of the point.

## Main results

* {forward}`TauCeti.IsAdmissiblePair.contDiffOn_spectralFunction`: $`F_f` is $`C^1` on
  $`\{A \mid \lambda(A) \in \Gamma\}`.
* {forward}`TauCeti.IsAdmissiblePair.posDef_spectralGradient`: $`\nabla F_f(A)` is positive
  definite.
* {forward}`TauCeti.IsAdmissiblePair.re_trace_spectralGradient_mul_self`: Euler's identity.
* {forward}`TauCeti.IsAdmissiblePair.spectralGradient_log`: $`\nabla \log F_f = \nabla F_f / F_f`.
* {forward}`TauCeti.IsAdmissiblePair.concaveOn_spectralFunction`: concavity for a concave pair.
* {forward}`TauCeti.IsAdmissiblePair.hasStructuralConstant_iff_le_re_det_spectralGradient`: the
  structural condition through $`\det \nabla F_f`.

## References

* B. Guo, D. H. Phong and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), (1.4) for the structural condition.
-/

public section

noncomputable section

open Finset
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {Γ : Set (Fin (Fintype.card ι) → ℝ)} {f : (Fin (Fintype.card ι) → ℝ) → ℝ}

namespace TauCeti.IsAdmissiblePair

/-- *The operator of an admissible pair is $`C^1`* on the Hermitian matrices $`A` with
$`\lambda(A) \in \Gamma`. -/
theorem contDiffOn_spectralFunction (h : IsAdmissiblePair Γ f) :
    ContDiffOn ℝ 1 (fun B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ↦
      f B.property.isHermitian.eigenvalues₀)
      {B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | B.property.isHermitian.eigenvalues₀ ∈ Γ} := by
  have hgC : ContDiffOn ℝ 1 (Γ.indicator f) Γ :=
    h.contDiffOn.congr fun μ hμ ↦ Set.indicator_of_mem hμ f
  exact ((Matrix.contDiffOn_spectralFunction_iff h.indicator_apply_comp_perm
    h.isAdmissibleCone.isOpen (fun σ _ hμ ↦ h.isAdmissibleCone.comp_perm_mem σ hμ)).2 hgC).congr
    fun B hB ↦ by
      have hμ : B.property.isHermitian.eigenvalues₀ ∈ Γ := hB
      exact (Set.indicator_of_mem hμ f).symm

/-- *Ellipticity of the operator*: the gradient $`\nabla F_f(A)` of the operator of an admissible
pair is positive definite at every Hermitian {lean}`A` with $`\lambda(A) \in \Gamma`. -/
theorem posDef_spectralGradient (h : IsAdmissiblePair Γ f) {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hAΓ : hA.eigenvalues₀ ∈ Γ) : (hA.spectralGradient f).PosDef :=
  hA.posDef_spectralGradient (h.fderiv_single_pos hAΓ)

/-- *Euler's identity for the operator* of an admissible pair:
$`\operatorname{Re} tr(\nabla F_f(A) A) = F_f(A)` for Hermitian {lean}`A` with
$`\lambda(A) \in \Gamma`. -/
theorem re_trace_spectralGradient_mul_self (h : IsAdmissiblePair Γ f) {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hAΓ : hA.eigenvalues₀ ∈ Γ) :
    RCLike.re (hA.spectralGradient f * A).trace = f hA.eigenvalues₀ :=
  hA.re_trace_spectralGradient_mul_self_of_homogeneous (h.differentiableAt hAΓ)
    fun _ ht ↦ h.apply_smul ht hAΓ

/-- *The gradient of $`\log F_f`* for an admissible pair:
$`\nabla \log F_f(A) = \nabla F_f(A) / F_f(A)` at every Hermitian {lean}`A` with
$`\lambda(A) \in \Gamma`. The case of interest is $`F_f(A) > 0`, which holds for instance whenever
{lean}`A` is positive definite ({name}`TauCeti.IsAdmissiblePair.pos_of_forall_pos`). -/
theorem spectralGradient_log (h : IsAdmissiblePair Γ f) {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hAΓ : hA.eigenvalues₀ ∈ Γ) :
    hA.spectralGradient (fun μ ↦ Real.log (f μ)) =
      ((f hA.eigenvalues₀)⁻¹ : 𝕜) • hA.spectralGradient f :=
  hA.spectralGradient_log (h.differentiableAt hAΓ)

/-- *Concavity of the operator* of a concave admissible pair on the Hermitian matrices $`A` with
$`\lambda(A) \in \Gamma`. -/
theorem concaveOn_spectralFunction (h : IsAdmissiblePair Γ f) (hf : ConcaveOn ℝ Γ f) :
    ConcaveOn ℝ
      {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | A.property.isHermitian.eigenvalues₀ ∈ Γ}
      fun A ↦ f A.property.isHermitian.eigenvalues₀ :=
  Matrix.concaveOn_spectralFunction (fun σ _ hμ ↦ h.isAdmissibleCone.comp_perm_mem σ hμ)
    (fun σ _ hμ ↦ h.apply_comp_perm σ hμ) hf

/-- *The structural condition through the gradient of the operator* (Guo–Phong–Tong (1.4)): an
admissible pair has structural constant {lean}`γ` if and only if $`\det \nabla F_f(A) \ge \gamma`
for every Hermitian $`A` with $`\lambda(A) \in \Gamma`. -/
theorem hasStructuralConstant_iff_le_re_det_spectralGradient (h : IsAdmissiblePair Γ f)
    {γ : ℝ} : HasStructuralConstant Γ f γ ↔
      ∀ (A : Matrix ι ι 𝕜) (hA : A.IsHermitian), hA.eigenvalues₀ ∈ Γ →
        γ ≤ RCLike.re (hA.spectralGradient f).det := by
  simp_rw [Matrix.IsHermitian.det_spectralGradient, RCLike.ofReal_re]
  refine ⟨fun hs A hA hAΓ ↦ hs.le_prod_fderiv_single hAΓ, fun H ↦ ⟨fun {μ} hμ ↦ ?_⟩⟩
  -- Evaluate at the diagonal matrix `diag(μ)`, whose sorted eigenvalues are a permutation of `μ`.
  set B := Matrix.conjDiagonalSelfAdjoint (1 : Matrix ι ι 𝕜) μ
  have hB : B.property.isHermitian.eigenvalues₀ = μ ∘ Tuple.sortDesc μ :=
    Matrix.eigenvalues₀_conjDiagonalSelfAdjoint (one_mem _) μ
  have := H B B.property.isHermitian (by rw [hB]; exact h.isAdmissibleCone.comp_perm_mem _ hμ)
  -- `f` is symmetric near `μ ∈ Γ`, so the product of its partials is the same at `μ ∘ σ`.
  have hsymm : (fun ν ↦ f (ν ∘ Tuple.sortDesc μ)) =ᶠ[nhds μ] f := by
    filter_upwards [h.isAdmissibleCone.isOpen.mem_nhds hμ] with ν hν
    exact h.apply_comp_perm _ hν
  rwa [hB, prod_fderiv_comp_perm_apply_single hsymm] at this

end TauCeti.IsAdmissiblePair
