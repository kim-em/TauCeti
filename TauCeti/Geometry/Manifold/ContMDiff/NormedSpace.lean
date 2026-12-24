/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Normed.Operator.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of continuous-linear-map coproducts on manifolds

Two families of continuous linear maps $`g`, sending each point of $`M` to a continuous
$`\Bbbk`-linear map from $`F_1` to $`F_3` and $`f`, sending each point of $`M` to a continuous
$`\Bbbk`-linear map from $`F_2` to $`F_3` on a manifold combine into the family $`x \mapsto`
{name}`ContinuousLinearMap.coprod` of $`g(x)` and $`f(x)` on $`F_1 \times F_2` by composing
$`(g, f)` with the continuous linear equivalence {name}`ContinuousLinearMap.coprodEquivL`.
Consequently, $`C^n` regularity is preserved at a point within a set, at a point, on a set, and
globally.

## Main results

* {forward}`ContMDiffWithinAt.clm_coprod`, {forward}`ContMDiffAt.clm_coprod`,
  {forward}`ContMDiffOn.clm_coprod`, {forward}`ContMDiff.clm_coprod`: $`C^n` regularity of
  $`x \mapsto \operatorname{coprod}(g(x), f(x))`.

## Formal sources

These lemmas parallel {name}`ContMDiffWithinAt.clm_prodMap` in
{module}`Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`, by Sébastien Gouëzel and Floris van
Doorn, replacing {name}`ContinuousLinearMap.prodMapL` by {name}`ContinuousLinearMap.coprodEquivL`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {s : Set M} {x : M} {n : ℕ∞ω}

/-- Taking the coproduct {lean}`(g x).coprod (f x)` of two operator families that are $`C^n` within
{lean}`s` at {lean}`x` yields an operator family that is $`C^n` within {lean}`s` at {lean}`x`. -/
theorem ContMDiffWithinAt.clm_coprod {g : M → F₁ →L[𝕜] F₃} {f : M → F₂ →L[𝕜] F₃}
    (hg : ContMDiffWithinAt I 𝓘(𝕜, F₁ →L[𝕜] F₃) n g s x)
    (hf : ContMDiffWithinAt I 𝓘(𝕜, F₂ →L[𝕜] F₃) n f s x) :
    ContMDiffWithinAt I 𝓘(𝕜, (F₁ × F₂) →L[𝕜] F₃) n (fun x ↦ (g x).coprod (f x)) s x :=
  (ContinuousLinearMap.coprodEquivL (𝕜 := 𝕜) (E := F₁) (F := F₂) (G := F₃)
    𝕜).contDiff.comp_contMDiffWithinAt (hg.prodMk_space hf)

/-- Taking the coproduct {lean}`(g x).coprod (f x)` of two operator families that are $`C^n` at
{lean}`x` yields an operator family that is $`C^n` at {lean}`x`. -/
nonrec theorem ContMDiffAt.clm_coprod {g : M → F₁ →L[𝕜] F₃} {f : M → F₂ →L[𝕜] F₃}
    (hg : ContMDiffAt I 𝓘(𝕜, F₁ →L[𝕜] F₃) n g x)
    (hf : ContMDiffAt I 𝓘(𝕜, F₂ →L[𝕜] F₃) n f x) :
    ContMDiffAt I 𝓘(𝕜, (F₁ × F₂) →L[𝕜] F₃) n (fun x ↦ (g x).coprod (f x)) x :=
  hg.clm_coprod hf

/-- Taking the coproduct {lean}`(g x).coprod (f x)` of two operator families that are $`C^n` on
{lean}`s` yields an operator family that is $`C^n` on {lean}`s`. -/
theorem ContMDiffOn.clm_coprod {g : M → F₁ →L[𝕜] F₃} {f : M → F₂ →L[𝕜] F₃}
    (hg : ContMDiffOn I 𝓘(𝕜, F₁ →L[𝕜] F₃) n g s)
    (hf : ContMDiffOn I 𝓘(𝕜, F₂ →L[𝕜] F₃) n f s) :
    ContMDiffOn I 𝓘(𝕜, (F₁ × F₂) →L[𝕜] F₃) n (fun x ↦ (g x).coprod (f x)) s :=
  fun x hx ↦ (hg x hx).clm_coprod (hf x hx)

/-- Taking the coproduct {lean}`(g x).coprod (f x)` of two $`C^n` operator families yields a $`C^n`
operator family. -/
theorem ContMDiff.clm_coprod {g : M → F₁ →L[𝕜] F₃} {f : M → F₂ →L[𝕜] F₃}
    (hg : ContMDiff I 𝓘(𝕜, F₁ →L[𝕜] F₃) n g)
    (hf : ContMDiff I 𝓘(𝕜, F₂ →L[𝕜] F₃) n f) :
    ContMDiff I 𝓘(𝕜, (F₁ × F₂) →L[𝕜] F₃) n (fun x ↦ (g x).coprod (f x)) :=
  fun x ↦ (hg x).clm_coprod (hf x)

end
