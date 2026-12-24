/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Symplectic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Polar
import TauCeti.Topology.Algebra.Module.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatible complex structures and symplectic connections on the symplectic normal bundle

Let $`\sigma` be a nondegenerate two-form on a finite-dimensional manifold $`N`, and let
$`f : M \to N` be a smooth embedding with symplectic tangent images, so that $`f` parametrizes a
symplectic submanifold. Its symplectic normal bundle $`TM^{\sigma}`, whose fibre at $`x` is the
symplectic complement $`df_x(T_x M)^{\sigma}` of the tangent space, is a smooth subbundle of
$`f^{*} TN` ({name}`TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`), complementary
to the tangent spaces of the submanifold, and the restrictions of $`\sigma` to its fibres form a
smooth nondegenerate section $`\Omega` of its bundle of bilinear forms
({name}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpaceFlat`,
{name}`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_injective`). So $`(TM^{\sigma}, \Omega)` is
a smooth symplectic vector bundle. This file equips it, over a σ-compact Hausdorff submanifold, with
the two further structures of a symplectic vector bundle used to build a closed two-form near its
zero section:

* a smooth complex structure $`J` compatible on every fibre with $`\Omega`, read as the linear
  symplectic form {name}`TauCeti.SmoothEmbedding.symplecticNormalSpaceForm`
  ({forward}`TauCeti.SmoothEmbedding.exists_compatible_symplecticNormalSpaceForm_contMDiff`), the
  polar normalization of $`\Omega` for a smooth bundle metric
  ({name}`TauCeti.Bundle.exists_compatible_contMDiff`);
* a smooth *symplectic connection*, a smooth covariant derivative $`\nabla` on $`TM^{\sigma}` for
  which $`\Omega` is parallel, $`\nabla\Omega = 0`
  ({forward (full := TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero)}`exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero`,
  in the namespace {name}`TauCeti.SmoothEmbedding`): the symplectic part of any smooth connection
  ({name}`CovariantDerivative.exists_contMDiffCovariantDerivative_derivBilinearTensor_eq_zero`). By
  {name}`CovariantDerivative.derivBilinearTensor_eq_zero_iff`, $`\Omega` then satisfies the product
  rule $`v(\Omega(s, s')) = \Omega(\nabla_v s, s') + \Omega(s, \nabla_v s')` for sections
  differentiable at the base point of $`v`.

These are the data of Sternberg's minimal coupling construction on $`TM^{\sigma}`: in a local frame
of $`TM^{\sigma}` in which $`\Omega` has constant coefficients, the product rule says that the
connection one-forms of $`\nabla` take values in the symplectic Lie algebra of $`\Omega`, which is
the hypothesis under which the minimal coupling form
{name (scope := "TauCeti.Geometry.Symplectic.MinimalCoupling")}`TauCeti.minimalCouplingForm` of a
connection is computed. Such frames exist near every point
({name}`TauCeti.SmoothEmbedding.exists_contMDiffOn_symplecticNormalSpaceFlat_symm_apply_eq`): the
preferred trivialization of $`TM^{\sigma}`, corrected by a smooth family of operators on
$`\mathbb{R}^r`, an instance of
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Frame")}`Bundle.Trivialization.exists_contMDiffOn_bilinear_symm_apply_eq`.

Both structures are constructed on $`TM^{\sigma}` itself, inside the ambient tangent bundle. The
complex structure is the counterpart, on this complement of the tangent spaces, of the compatible
complex structure of the intrinsic normal bundle
({name}`TauCeti.SmoothEmbedding.exists_compatible_symplecticNormalForm_contMDiff`). No compactness
of $`M` and no closedness of $`\sigma` is used.

## Main results

* {forward}`TauCeti.SmoothEmbedding.exists_compatible_symplecticNormalSpaceForm_contMDiff`:
  $`TM^{\sigma}` carries a smooth complex structure compatible with its fibre form.
* {forward (full := TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero)}`exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero`
  (in the namespace {name}`TauCeti.SmoothEmbedding`): $`TM^{\sigma}` carries a smooth connection for
  which its fibre form is parallel.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Sections 3.4 and 6.1 (symplectic connections on the symplectic normal
  bundle and the minimal coupling form).
* I. Vaisman, _Symplectic curvature tensors_, Monatsh. Math. 100 (1985), 299–327, Section 1
  (existence of symplectic connections on symplectic vector bundles).
-/

public noncomputable section

open Bundle Manifold Module Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate}

section Smooth

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {r : ℕ}
  (f : SmoothEmbedding I J n M N)
  (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hn' : ∞ ≤ n)
  (hr : finrank ℝ V = finrank ℝ E + r)

/-- *The symplectic normal bundle carries a smooth compatible complex structure.* For a smooth
embedding of a σ-compact Hausdorff symplectic submanifold with $`\dim N = \dim M + r`, the
symplectic normal bundle $`TM^{\sigma}` carries a continuous complex structure $`J_\nu`, compatible
on every fibre with the restriction of {lean}`σ`, which is a smooth section of the endomorphism
bundle of $`TM^{\sigma}`. -/
theorem exists_compatible_symplecticNormalSpaceForm_contMDiff :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    ∃ Jν : Bundle.ContinuousComplexStructure (Fin r → ℝ)
        (fun x ↦ f.symplecticNormalSpace hσ x hn),
      (∀ x, (f.symplecticNormalSpaceForm h x hn).Compatible (Jν.almostComplexStructureAt x)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ))) ∞
        (fun x ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ))
          (E := fun x ↦ f.symplecticNormalSpace hσ x hn →L[ℝ] f.symplecticNormalSpace hσ x hn) x
          (Jν x)) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ n := by simpa using hn'
  let := f.symplecticNormalFiberBundle h hn hm (by simp) hr
  let := f.symplecticNormalVectorBundle h hn hm (by simp) hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm (by simp) hr
  exact Bundle.exists_compatible_contMDiff
    (f.contMDiff_symplecticNormalSpaceFlat h hn hm _ hr)
    (f.symplecticNormalSpaceForm h · hn)
    fun x u v ↦ by simp

/-- *The symplectic normal bundle carries a smooth symplectic connection.* For a smooth embedding of
a σ-compact Hausdorff symplectic submanifold with $`\dim N = \dim M + r`, the symplectic normal
bundle $`TM^{\sigma}` carries a smooth covariant derivative $`\nabla` for which the restriction
$`\Omega` of {lean}`σ` to its fibres is parallel, $`\nabla\Omega = 0`. -/
theorem exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    haveI := f.symplecticNormalContMDiffVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    ∃ cov : CovariantDerivative I (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
        ∀ x, cov.derivBilinearTensor (f.symplecticNormalSpaceFlat hσ · hn) x = 0 := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ n := by simpa using hn'
  let := f.symplecticNormalFiberBundle h hn hm (by simp) hr
  let := f.symplecticNormalVectorBundle h hn hm (by simp) hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm (by simp) hr
  refine CovariantDerivative.exists_contMDiffCovariantDerivative_derivBilinearTensor_eq_zero
    (f.contMDiff_symplecticNormalSpaceFlat h hn hm _ hr) (fun x v w ↦ ?_)
    (fun x ↦ ContinuousLinearMap.isInvertible_of_injective
      (f.symplecticNormalSpaceFlat_injective h x hn))
  simpa using f.symplecticNormalSpaceFlat_swap hσ x hn v w

end Smooth

end TauCeti.SmoothEmbedding
