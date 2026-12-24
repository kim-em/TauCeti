/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal symbol of a density transpose

Let $`V` and $`W` be smooth real vector bundles of finite rank over a σ-compact Hausdorff manifold
$`M`, and let $`|\Lambda|` be its density line. If
$`Q : \Gamma(\operatorname{Hom}(W, |\Lambda|)) \to \Gamma(\operatorname{Hom}(V, |\Lambda|))` is a
density transpose ({name}`LinearMap.IsDensityTranspose`) of a differential operator
$`P : \Gamma(V) \to \Gamma(W)` of order at most $`m`, and $`Q` is a differential operator of order
at most $`m` too, then the geometric principal symbol ({name}`TauCeti.sectionPrincipalSymbol`) of
$`Q` is $`(-1)^m` times the fibrewise transpose of that of $`P`:

$`\sigma_{\mathrm{geom}}(Q)(\xi)\,\tau = (-1)^m \tau \circ \sigma_{\mathrm{geom}}(P)(\xi)` for
$`\xi \in T_x\cdot M` and $`\tau : W_x \to |\Lambda|_x`.

Without boundary every differential operator $`P` has a density transpose $`P^t`, of the same order
({name}`LinearMap.densityTranspose`), so this computes the principal symbol of $`P^t`
({forward}`LinearMap.sectionPrincipalSymbol_densityTranspose_apply_apply`). The transpose is the
operator through which $`P` acts on distributional sections of $`V`; unlike the formal adjoint
({name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.PrincipalSymbol")}`LinearMap.IsFormalAdjoint.sectionPrincipalSymbol_eq_smul_adjoint`)
it involves no fibre metric and no measure, and its principal symbol involves none either. By
homogeneity of degree $`m`, the identity reads
$`\sigma_{\mathrm{geom}}(P^t)(\xi) = \sigma_{\mathrm{geom}}(P)(-\xi)^t`, which is Hörmander's form
and does not depend on the symbol convention.

The proof reads the symbols off the iterated commutators. With $`\xi = df_x`, the $`m`-fold
commutator $`[\cdots[P, f], \ldots, f]` is an operator of order zero whose fibre map at $`x` is
$`m!` times $`\sigma_{\mathrm{geom}}(P)(\xi)`, and its density transpose is the $`m`-fold commutator
$`[\cdots[Q, -f], \ldots, -f]` ({name}`LinearMap.IsDensityTranspose.smulCommutator_pow`), whose
fibre map is $`m!` times $`\sigma_{\mathrm{geom}}(Q)(-\xi) = (-1)^m \sigma_{\mathrm{geom}}(Q)(\xi)`.
Density transposes of operators of order zero are pointwise transposes
({name}`LinearMap.IsDensityTranspose.apply_apply_eq_of_mem_differentialOperators_zero`).

## Main results

* {forward}`LinearMap.IsDensityTranspose.sectionPrincipalSymbol_apply_apply`: the identity above.
* {forward}`LinearMap.sectionPrincipalSymbol_densityTranspose_apply_apply`: the same identity for
  the density transpose $`P^t` of a differential operator on a manifold without boundary.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (the transpose of a differential operator on a manifold).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]
  {x : M} {m : ℕ}

/-- *The principal symbol of a density transpose.* If the differential operator
$`Q : \Gamma(\operatorname{Hom}(W, |\Lambda|)) \to \Gamma(\operatorname{Hom}(V, |\Lambda|))` of
order at most {lean}`m` is a density transpose of the differential operator
$`P : \Gamma(V) \to \Gamma(W)` of order at most {lean}`m`, then at every interior point the
geometric principal symbol of {lean}`Q` is $`(-1)^m` times the fibrewise transpose of that of
{lean}`P`:
$`\sigma_{\mathrm{geom}}(Q)(\xi)(\tau)(v) = (-1)^m \tau(\sigma_{\mathrm{geom}}(P)(\xi)(v))`. -/
theorem IsDensityTranspose.sectionPrincipalSymbol_apply_apply
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}
    {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ m}
    (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsDensityTranspose
      (Q : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
        Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯))
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (τ : W x →L[ℝ] DensityBundle I M x) (v : V x) :
    sectionPrincipalSymbol I hx Q ξ τ v = (-1 : ℝ) ^ m • τ (sectionPrincipalSymbol I hx P ξ v) := by
  obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) ξ
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) ∞ x v
  obtain ⟨σ, rfl⟩ :=
    ContMDiffSection.evalLinearMap_surjective (I := I) (F := F' →L[ℝ] ℝ)
      (V := fun x ↦ W x →L[ℝ] DensityBundle I M x) ∞ x τ
  simp only [ContMDiffSection.evalLinearMap_apply]
  -- The `m`-fold commutators of `P` with `f` and of `Q` with `-f` are density transposes of each
  -- other, and the first has order zero, so they are pointwise transposes.
  have hPs := tsupport_differentialOperators_section_apply_subset P.property
  have hQs := tsupport_differentialOperators_section_apply_subset Q.property
  have hC := (h.smulCommutator_pow hPs hQs f m).apply_apply_eq_of_mem_differentialOperators_zero
    (smulCommutator_pow_mem_differentialOperators (m := 0) (by simp [P.property]) f) s σ x
  -- The symbol of `Q` at `df_x` is `(-1) ^ m` times its symbol at `d(-f)_x = -df_x`.
  have hQ : sectionPrincipalSymbol I hx Q (mvfderiv I f x) =
      (-1 : ℝ) ^ m • sectionPrincipalSymbol I hx Q (mvfderiv I (-f : C^∞⟮I, M; ℝ⟯) x) := by
    rw [ContMDiffMap.coe_neg, mvfderiv_neg, ← neg_one_smul ℝ (mvfderiv I f x),
      sectionPrincipalSymbol_smul_covector, smul_smul]
    simp [← mul_pow]
  rw [hQ, LinearMap.smul_apply, sectionPrincipalSymbol_mvfderiv, sectionPrincipalSymbol_mvfderiv]
  simp [map_smul, hC]

/-- *The principal symbol of the density transpose* of a differential operator {lean}`P` of order at
most {lean}`m` on a manifold without boundary:
$`\sigma_{\mathrm{geom}}(P^t)(\xi)(\tau)(v) = (-1)^m \tau(\sigma_{\mathrm{geom}}(P)(\xi)(v))`. -/
theorem sectionPrincipalSymbol_densityTranspose_apply_apply [I.Boundaryless]
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (τ : W x →L[ℝ] DensityBundle I M x) (v : V x) :
    sectionPrincipalSymbol I hx ⟨P.densityTranspose, densityTranspose_mem_differentialOperators hP⟩
        ξ τ v =
      (-1 : ℝ) ^ m • τ (sectionPrincipalSymbol I hx ⟨P, hP⟩ ξ v) :=
  IsDensityTranspose.sectionPrincipalSymbol_apply_apply
    (isDensityTranspose_densityTranspose_of_mem_differentialOperators hP) hx ξ τ v

end LinearMap
