/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Action
public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle.Invariant
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant connections and minimal coupling forms on the symplectic normal bundle

Let $`\sigma` be a nondegenerate two-form on a finite-dimensional manifold $`N`, and let
$`f : M \to N` be a smooth embedding of a σ-compact Hausdorff manifold with symplectic tangent
images, so that $`f` parametrizes a symplectic submanifold with symplectic normal bundle
$`TM^\sigma` ({name}`TauCeti.SmoothEmbedding.symplecticNormalSpace`) and fibre form
$`\Omega = \sigma|_{TM^\sigma}` ({name}`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`). Let a
compact Lie group $`\Gamma` act smoothly on $`N` preserving $`\sigma`, and on $`M` so that $`f` is
equivariant; for instance $`\Gamma` may fix the submanifold pointwise and act trivially on $`M`. The
differentials of the action form a smooth linear action of $`\Gamma` on $`TM^\sigma` preserving
$`\Omega` ({name}`TauCeti.SmoothEmbedding.symplecticNormalAction`).

This file shows that $`TM^\sigma` carries a smooth connection $`\nabla` invariant under this action,
and that its minimal coupling form $`\omega_\nabla = \pi^* (f^* \sigma) + d\lambda_\nabla`
({name}`CovariantDerivative.minimalCouplingForm`) is invariant under the action of $`\Gamma` on the
total space of $`TM^\sigma`
({forward}`TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_symplecticNormalAction`).
This specializes the general existence of invariant connections with invariant minimal coupling
forms
({name}`CovariantDerivative.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul`),
whose connection is the Haar average of any smooth connection: the action of $`\Gamma` on $`M` is
smooth and preserves the form $`f^* \sigma` on the base, because $`f` is equivariant and $`\sigma`
is preserved.

This is the model for the equivariant normal form of a symplectic action near an invariant compact
symplectic submanifold, such as a component of the fixed set of a compact group of
symplectomorphisms: the minimal coupling normal form
({name (scope := "TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.NormalForm")}`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate`)
holds for every smooth connection, and an invariant one makes the model form invariant.

## Main results

* {forward (full := TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_symplecticNormalAction)}`exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_symplecticNormalAction`,
  in the namespace {name}`TauCeti.SmoothEmbedding`: the symplectic normal bundle of an equivariant
  symplectic embedding carries a smooth invariant connection with invariant minimal coupling form.

## References

* V. Guillemin and S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 22 (equivariant normal forms near invariant submanifolds).
* V. Guillemin, E. Lerman and S. Sternberg, _Symplectic fibrations and multiplicity diagrams_,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
-/

public section

noncomputable section

open Bundle Manifold Module Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate} {r : ℕ}
  {Γ : Type*} [Group Γ] [MulAction Γ M] [MulAction Γ N]
  {EΓ HΓ : Type*} [NormedAddCommGroup EΓ] [NormedSpace ℝ EΓ] [TopologicalSpace HΓ]
  {IΓ : ModelWithCorners ℝ EΓ HΓ} [TopologicalSpace Γ] [ChartedSpace HΓ Γ] [LieGroup IΓ ∞ Γ]
  [CompactSpace Γ] [T2Space Γ] [ContMDiffSMul IΓ J ∞ Γ N]
  {f : SmoothEmbedding I J n M N} (h : hσ.HasSymplecticTangentImages I f)
  (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
  (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ = σ) (hn : n ≠ 0) (hn' : ∞ ≤ n)
  (hr : finrank ℝ V = finrank ℝ E + r)

/-- *Invariant minimal coupling forms on the symplectic normal bundle.* Let a compact Lie group
{lean}`Γ` act smoothly on {lean}`N` preserving the nondegenerate two-form {lean}`σ`, and on
{lean}`M` so that the smooth embedding {lean}`f` of a σ-compact Hausdorff symplectic submanifold of
codimension {lean}`r` is equivariant. Then the symplectic normal bundle $`TM^\sigma` carries a
smooth connection $`\nabla` which is invariant under the action of {lean}`Γ` by the differentials of
its action on {lean}`N` ({name}`TauCeti.SmoothEmbedding.symplecticNormalAction`): for every section
$`s` differentiable at $`g^{-1} \cdot y`,
$`\nabla (g \cdot s) y = g \circ \nabla s (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`. Its minimal
coupling form $`\pi^* (f^* \sigma) + d\lambda_\nabla`, for the fibre form
$`\Omega = \sigma|_{TM^\sigma}`, is pulled back to itself by the action $`v \mapsto g^{-1} \cdot v`
of every $`g` on the total space of $`TM^\sigma`. -/
theorem exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_symplecticNormalAction :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    haveI := f.symplecticNormalContMDiffVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    ∃ (cov : CovariantDerivative I (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn))
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞),
      (∀ (g : Γ) {s : Π x, f.symplecticNormalSpace hσ x hn} {y : M},
        MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
          (E := fun x ↦ f.symplecticNormalSpace hσ x hn) x (s x)) (g⁻¹ • y) →
        cov (fun z ↦ f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g z (s (g⁻¹ • z))) y =
          (f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g y :
              f.symplecticNormalSpace hσ (g⁻¹ • y) hn →L[ℝ] f.symplecticNormalSpace hσ y hn) ∘L
            cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : M ↦ g⁻¹ • z) y) ∧
      ∀ (g : Γ) (ha : ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞
          fun v : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
            TotalSpace.mk' (Fin r → ℝ) (E := fun x ↦ f.symplecticNormalSpace hσ x hn)
              (g⁻¹ • v.proj)
              ((f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g v.proj).symm v.snd)),
        SmoothForm.mpullback _ ha (cov.minimalCouplingForm
            (fun x ↦ f.symplecticNormalSpaceFlat hσ x hn)
            (f.contMDiff_symplecticNormalSpaceFlat h hn (m := ∞) (by simpa using hn') (by simp) hr)
            (SmoothForm.mpullback f (f.contMDiff.of_le hn') σ)) =
          cov.minimalCouplingForm (fun x ↦ f.symplecticNormalSpaceFlat hσ x hn)
            (f.contMDiff_symplecticNormalSpaceFlat h hn (m := ∞) (by simpa using hn') (by simp) hr)
            (SmoothForm.mpullback f (f.contMDiff.of_le hn') σ) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ n := by simpa using hn'
  let := f.symplecticNormalFiberBundle h hn hm (by simp) hr
  let := f.symplecticNormalVectorBundle h hn hm (by simp) hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm (by simp) hr
  have : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
  let Φ := f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn
  have hΦ := f.contMDiff_symplecticNormalAction_symm (IΓ := IΓ) h hf hσΓ hn hm (by simp) hr
  obtain ⟨cov, hcov, hinv, hform⟩ :=
    CovariantDerivative.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_inv_smul
      (f.contMDiff_symplecticNormalSpaceFlat h hn hm _ hr) Φ hΦ
      f.symplecticNormalSpaceFlat_symplecticNormalAction
  refine ⟨cov, hcov, hinv, fun g ha ↦ ?_⟩
  have hfs : ContMDiff I J ∞ f := f.contMDiff.of_le hn'
  -- The action of `g⁻¹` on `M` is smooth, since `f` intertwines it with that on `N`.
  have hcomp : f ∘ (fun y : M ↦ g⁻¹ • y) = (fun z : N ↦ g⁻¹ • z) ∘ f := funext (hf g⁻¹)
  have hg : ContMDiff I I ∞ fun y : M ↦ g⁻¹ • y :=
    ((f.isSmoothEmbedding.of_le hn').contMDiff_iff_comp).2
      (hcomp ▸ (contMDiff_const_smul g⁻¹).comp hfs)
  -- The action of `g⁻¹` on `M` preserves `f^* σ`.
  exact hform g _ hg ha <| by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq hg hfs hfs (contMDiff_const_smul g⁻¹) hcomp,
      hσΓ g⁻¹]

end TauCeti.SmoothEmbedding
