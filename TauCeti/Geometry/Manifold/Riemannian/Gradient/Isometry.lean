/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the Riemannian gradient under local isometries

The differential of a local Riemannian isometry carries the gradient of a pulled-back real function
to its target gradient, and preserves its norm. Differentiability is required only at the target
point. Consequently the pointwise inner product $`\langle \nabla u, \nabla v \rangle` of two
gradients, the integrand of the Dirichlet energy, is natural:
$`\langle \nabla(u \circ f), \nabla(v \circ f) \rangle = \langle \nabla u, \nabla v \rangle \circ f`.

A local isometry $`f` of $`M` that preserves a function $`\varphi`, $`\varphi \circ f = \varphi`,
therefore preserves the length of its gradient
({forward}`TauCeti.IsLocalRiemannianIsometry.norm_mgradient_apply_of_comp_eq`), carries the negative
gradient field of $`\varphi` to itself, and so carries negative gradient trajectories of $`\varphi`
to negative gradient trajectories
({forward}`TauCeti.IsLocalRiemannianIsometry.isMIntegralCurve_comp_neg_mgradient`). By uniqueness of
integral curves, a trajectory through a fixed point of $`f` consists of fixed points of $`f`
({forward}`TauCeti.IsLocalRiemannianIsometry.apply_eq_of_isMIntegralCurve_neg_mgradient`):
symmetries of $`\varphi` and of the metric confine its gradient flow to their fixed point sets.

See J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Chapter 2.
-/

public noncomputable section

open Bundle
open scoped Manifold

namespace TauCeti.IsLocalRiemannianIsometry

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {f : M → N}

/-- A local isometry carries the gradient of a pullback to the target gradient, under
pointwise differentiability of the target function. -/
@[simp]
theorem mfderiv_mgradient_comp (hf : IsLocalRiemannianIsometry I J f)
    {φ : N → ℝ} {x : M} (hφ : MDifferentiableAt J 𝓘(ℝ) φ (f x)) :
    mfderiv I J f x (mgradient I (φ ∘ f) x) = mgradient J φ (f x) := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w, rfl⟩ := hf.mfderiv_surjective x v
  rw [hf.inner_mfderiv, inner_mgradient_comp hφ (hf.mdifferentiableAt x)]

/-- A local isometry carries the negative gradient of a pullback to the target negative gradient,
under pointwise differentiability of the target function. -/
theorem mfderiv_neg_mgradient_comp (hf : IsLocalRiemannianIsometry I J f)
    {φ : N → ℝ} {x : M} (hφ : MDifferentiableAt J 𝓘(ℝ) φ (f x)) :
    mfderiv I J f x (-mgradient I (φ ∘ f) x) = -mgradient J φ (f x) := by
  rw [map_neg, hf.mfderiv_mgradient_comp hφ]

/-- A local isometry pulls back the pointwise inner product of two gradients:
$`\langle \nabla(\varphi \circ f), \nabla(\psi \circ f) \rangle = \langle \nabla \varphi, \nabla \psi \rangle \circ f`.
-/
theorem inner_mgradient_comp_comp (hf : IsLocalRiemannianIsometry I J f)
    {φ ψ : N → ℝ} {x : M} (hφ : MDifferentiableAt J 𝓘(ℝ) φ (f x))
    (hψ : MDifferentiableAt J 𝓘(ℝ) ψ (f x)) :
    inner ℝ (mgradient I (φ ∘ f) x) (mgradient I (ψ ∘ f) x) =
      inner ℝ (mgradient J φ (f x)) (mgradient J ψ (f x)) := by
  rw [← hf.inner_mfderiv, hf.mfderiv_mgradient_comp hφ, hf.mfderiv_mgradient_comp hψ]

/-- A local isometry preserves the norm of the gradient of a pulled-back function. -/
theorem norm_mgradient_comp (hf : IsLocalRiemannianIsometry I J f)
    {φ : N → ℝ} {x : M} (hφ : MDifferentiableAt J 𝓘(ℝ) φ (f x)) :
    ‖mgradient I (φ ∘ f) x‖ = ‖mgradient J φ (f x)‖ := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  rw [← e.norm_map, he, hf.mfderiv_mgradient_comp hφ]

/-- For a local isometry {lean}`f` and {lean}`φ` differentiable at {lean}`f x`, the differential of
$`\varphi \circ f` at {lean}`x` has the length of the gradient of {lean}`φ` at {lean}`f x`. -/
theorem norm_mvfderiv_comp_eq_norm_mgradient (hf : IsLocalRiemannianIsometry I J f)
    {φ : N → ℝ} {x : M} (hφ : MDifferentiableAt J 𝓘(ℝ) φ (f x)) :
    ‖mvfderiv I (φ ∘ f) x‖ = ‖mgradient J φ (f x)‖ := by
  rw [← norm_mgradient_eq_norm_mvfderiv, hf.norm_mgradient_comp hφ]

section Symmetry

variable {f : M → M} {φ : M → ℝ} {γ : ℝ → M}

/-- A local isometry {lean}`f` of {lean}`M` with $`\varphi \circ f = \varphi` preserves the length
of the gradient of {lean}`φ`: $`\|\nabla\varphi (f x)\| = \|\nabla\varphi x\|`, given
differentiability of {lean}`φ` at {lean}`f x`. -/
theorem norm_mgradient_apply_of_comp_eq (hf : IsLocalRiemannianIsometry I I f) (hφf : φ ∘ f = φ)
    {x : M} (hφ : MDifferentiableAt I 𝓘(ℝ) φ (f x)) :
    ‖mgradient I φ (f x)‖ = ‖mgradient I φ x‖ := by
  rw [← hf.norm_mgradient_comp hφ, hφf]

/-- *A symmetry carries negative gradient trajectories to negative gradient trajectories.* A local
isometry {lean}`f` of {lean}`M` with $`\varphi \circ f = \varphi` sends every global integral curve
of $`-\operatorname{grad}(\varphi)` to one. -/
theorem isMIntegralCurve_comp_neg_mgradient (hf : IsLocalRiemannianIsometry I I f)
    (hφ : MDifferentiable I 𝓘(ℝ) φ) (hφf : ∀ x, φ (f x) = φ x)
    (hγ : IsMIntegralCurve γ (-mgradient I φ)) : IsMIntegralCurve (f ∘ γ) (-mgradient I φ) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  refine hγ.map_of_mfderiv_eq (fun t _ ↦ hf.mdifferentiableAt (γ t)) fun t _ ↦ ?_
  have h := hf.mfderiv_mgradient_comp (hφ (f (γ t))) (x := γ t)
  rw [show φ ∘ f = φ from funext hφf] at h
  simp only [Pi.neg_apply, map_neg, h]

/-- *Negative gradient trajectories through fixed points of a symmetry stay fixed.* Let {lean}`f` be
a local isometry of a Hausdorff boundaryless manifold with a $`C^1` metric, and {lean}`φ` a $`C^2`
function with $`\varphi \circ f = \varphi`. If a global integral curve {lean}`γ` of
$`-\operatorname{grad}(\varphi)` passes through a fixed point of {lean}`f`, then every point of
{lean}`γ` is fixed by {lean}`f`. -/
theorem apply_eq_of_isMIntegralCurve_neg_mgradient [IsManifold I 2 M] [T2Space M]
    [BoundarylessManifold I M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hf : IsLocalRiemannianIsometry I I f) (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hφf : ∀ x, φ (f x) = φ x) (hγ : IsMIntegralCurve γ (-mgradient I φ)) {t₀ : ℝ}
    (h₀ : f (γ t₀) = γ t₀) (t : ℝ) : f (γ t) = γ t :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (contMDiff_neg_mgradient_one hφ)
    (hf.isMIntegralCurve_comp_neg_mgradient (hφ.mdifferentiable two_ne_zero) hφf hγ) hγ
    (t₀ := t₀) h₀) t

end Symmetry

end TauCeti.IsLocalRiemannianIsometry
