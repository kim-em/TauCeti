/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.ContMDiff.Complex
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the complex Laplacian under local isometries

A local Riemannian isometry $`f : M \to N` pulls back the nonnegative Laplacian of complex
functions: $`\Delta_M (u \circ f) = (\Delta_N u) \circ f` at every point where $`u` is $`C^2`
({forward}`TauCeti.IsLocalRiemannianIsometry.complexNegLaplacian_comp`). It also pulls back the
pointwise Hermitian pairing of differentials:
$`\langle d(v \circ f), d(u \circ f)\rangle_g = \langle dv, du\rangle_g \circ f` at every point
where $`u` and $`v` are differentiable
({forward}`TauCeti.IsLocalRiemannianIsometry.gradientPairing_comp`).

Both follow from the real statements for the real and imaginary parts: naturality of the
Laplace–Beltrami operator ({name}`TauCeti.IsLocalRiemannianIsometry.laplaceBeltrami_comp`) and of
inner products of gradients ({name}`TauCeti.IsLocalRiemannianIsometry.inner_mgradient_comp_comp`).
Applied to an isometry $`q` of $`M`, the first says that $`\Delta` commutes with
$`u \mapsto u \circ q`.
-/

public section

noncomputable section

open Bundle TauCeti.Manifold
open scoped Manifold

namespace TauCeti.IsLocalRiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {f : M → N}

/-- A local Riemannian isometry pulls back the pointwise Hermitian pairing of differentials:
$`\langle d(v \circ f), d(u \circ f)\rangle_g = \langle dv, du\rangle_g \circ f` at a point where
{lean}`u` and {lean}`v` are differentiable. -/
theorem gradientPairing_comp [IsManifold I 1 M] [IsManifold J 1 N]
    (hf : IsLocalRiemannianIsometry I J f) {u v : N → ℂ} {x : M}
    (hu : MDifferentiableAt J 𝓘(ℝ, ℂ) u (f x)) (hv : MDifferentiableAt J 𝓘(ℝ, ℂ) v (f x)) :
    gradientPairing I (v ∘ f) (u ∘ f) x = gradientPairing J v u (f x) := by
  have hure : (fun y ↦ ((u ∘ f) y).re) = (fun z ↦ (u z).re) ∘ f := rfl
  have huim : (fun y ↦ ((u ∘ f) y).im) = (fun z ↦ (u z).im) ∘ f := rfl
  have hvre : (fun y ↦ ((v ∘ f) y).re) = (fun z ↦ (v z).re) ∘ f := rfl
  have hvim : (fun y ↦ ((v ∘ f) y).im) = (fun z ↦ (v z).im) ∘ f := rfl
  rw [gradientPairing_def, gradientPairing_def, hure, huim, hvre, hvim,
    hf.inner_mgradient_comp_comp hv.re hu.re, hf.inner_mgradient_comp_comp hv.im hu.im,
    hf.inner_mgradient_comp_comp hv.re hu.im, hf.inner_mgradient_comp_comp hv.im hu.re]

/-- *Naturality of the complex Laplacian.* A local Riemannian isometry pulls back the nonnegative
Laplacian of complex functions: $`\Delta_M (u \circ f) = (\Delta_N u) \circ f` at every point where
{lean}`u` is $`C^2`. -/
theorem complexNegLaplacian_comp [IsManifold I 2 M] [IsManifold J 2 N]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (hf : IsLocalRiemannianIsometry I J f) {u : N → ℂ} {x : M}
    (hu : ContMDiffAt J 𝓘(ℝ, ℂ) 2 u (f x)) :
    complexNegLaplacian I (u ∘ f) x = complexNegLaplacian J u (f x) := by
  have hre : (fun y ↦ ((u ∘ f) y).re) = (fun z ↦ (u z).re) ∘ f := rfl
  have him : (fun y ↦ ((u ∘ f) y).im) = (fun z ↦ (u z).im) ∘ f := rfl
  rw [complexNegLaplacian_def, complexNegLaplacian_def, hre, him,
    hf.laplaceBeltrami_comp hu.re, hf.laplaceBeltrami_comp hu.im]

end TauCeti.IsLocalRiemannianIsometry
