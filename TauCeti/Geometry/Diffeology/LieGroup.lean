/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Diffeology.ContMDiffMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth multiplication, Lie groups, and diffeological translation families

This file bridges Mathlib's smooth monoids ({name}`ContMDiffMul`) and Lie groups ({name}`LieGroup`)
with diffeological spaces and functional diffeologies:

* On a diffeological space $`G` compatible with a manifold structure modelled on
  $`\mathcal{I}(\mathbb{R}, E)` with a {name}`ContMDiffMul` instance for this model and
  smoothness $`\infty`, multiplication is diffeologically smooth ({forward}`TauCeti.dSmooth_mul`),
  and on a {name}`LieGroup` for this model and smoothness $`\infty`, inversion is
  diffeologically smooth ({forward}`TauCeti.dSmooth_inv`), together with their additive counterparts
  {forward}`TauCeti.dSmooth_add` and {forward}`TauCeti.dSmooth_neg`.
* Converting Mathlib's bundled left and right translations {name}`smoothLeftMul` and
  {name}`smoothRightMul` by $`g` (for the model $`\mathcal{I}(\mathbb{R}, E)`) to
  {name}`TauCeti.Diffeology.DSmoothMap` from $`G` to $`G` agrees with
  {name}`TauCeti.Diffeology.DSmoothMap.mulLeft` and {name}`TauCeti.Diffeology.DSmoothMap.mulRight`
  ({forward}`TauCeti.toDSmoothMap_smoothLeftMul`, {forward}`TauCeti.toDSmoothMap_smoothRightMul`),
  so the left- and right-translation families maps from $`G` to
  {name (full := TauCeti.Diffeology.DSmoothMap)}`DSmoothMap` from $`G` to $`G` are smooth for the
  functional diffeology ({forward}`TauCeti.dSmooth_toDSmoothMap_smoothLeftMul`,
  {forward}`TauCeti.dSmooth_toDSmoothMap_smoothRightMul`).

## References

* P. Iglesias-Zemmour, _Diffeology_, Mathematical Surveys and Monographs *185*, American
  Mathematical Society (2013), Chapters 1 and 7, for diffeological groups and functional
  diffeologies of translation maps.
-/

public noncomputable section

open Diffeology
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
  [DiffeologicalSpace G] [IsContMDiffCompatible E G]

/-- Multiplication on a manifold-compatible space with smooth multiplication is diffeologically
smooth. -/
@[to_additive
/-- Addition on a manifold-compatible space with smooth addition is diffeologically smooth. -/]
theorem dSmooth_mul [Mul G] [ContMDiffMul 𝓘(ℝ, E) ∞ G] :
    DSmooth (fun p : G × G ↦ p.1 * p.2) :=
  (contMDiff_mul 𝓘(ℝ, E) ∞).dSmooth_prod_dom

/-- Inversion on a manifold-compatible Lie group is diffeologically smooth. -/
@[to_additive
/-- Negation on a manifold-compatible additive Lie group is diffeologically smooth. -/]
theorem dSmooth_inv [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    DSmooth (Inv.inv : G → G) :=
  (contMDiff_inv 𝓘(ℝ, E) ∞).dSmooth

/-- Converting {lean}`smoothLeftMul 𝓘(ℝ, E) g` to
{name (full := TauCeti.Diffeology.DSmoothMap)}`DSmoothMap` gives
{name (full := TauCeti.Diffeology.DSmoothMap.mulLeft)}`DSmoothMap.mulLeft`. -/
@[simp]
theorem toDSmoothMap_smoothLeftMul [Mul G] [ContMDiffMul 𝓘(ℝ, E) ∞ G] (g : G) :
    (smoothLeftMul 𝓘(ℝ, E) g).toDSmoothMap = Diffeology.DSmoothMap.mulLeft dSmooth_mul g :=
  Diffeology.DSmoothMap.ext fun _ ↦ by simp

/-- Converting {lean}`smoothRightMul 𝓘(ℝ, E) g` to
{name (full := TauCeti.Diffeology.DSmoothMap)}`DSmoothMap` gives
{name (full := TauCeti.Diffeology.DSmoothMap.mulRight)}`DSmoothMap.mulRight`. -/
@[simp]
theorem toDSmoothMap_smoothRightMul [Mul G] [ContMDiffMul 𝓘(ℝ, E) ∞ G] (g : G) :
    (smoothRightMul 𝓘(ℝ, E) g).toDSmoothMap = Diffeology.DSmoothMap.mulRight dSmooth_mul g :=
  Diffeology.DSmoothMap.ext fun _ ↦ by simp

/-- Left translation {lean}`fun g : G ↦ (smoothLeftMul 𝓘(ℝ, E) g).toDSmoothMap` on a
manifold-compatible space with smooth multiplication is smooth into the functional diffeology
{name (full := TauCeti.Diffeology.DSmoothMap)}`DSmoothMap` from $`G` to $`G`. -/
@[fun_prop]
theorem dSmooth_toDSmoothMap_smoothLeftMul [Mul G] [ContMDiffMul 𝓘(ℝ, E) ∞ G] :
    DSmooth (fun g : G ↦ (smoothLeftMul 𝓘(ℝ, E) g).toDSmoothMap) := by
  simp_rw [toDSmoothMap_smoothLeftMul]
  exact Diffeology.DSmoothMap.dSmooth_mulLeft dSmooth_mul

/-- Right translation {lean}`fun g : G ↦ (smoothRightMul 𝓘(ℝ, E) g).toDSmoothMap` on a
manifold-compatible space with smooth multiplication is smooth into the functional diffeology
{name (full := TauCeti.Diffeology.DSmoothMap)}`DSmoothMap` from $`G` to $`G`. -/
@[fun_prop]
theorem dSmooth_toDSmoothMap_smoothRightMul [Mul G] [ContMDiffMul 𝓘(ℝ, E) ∞ G] :
    DSmooth (fun g : G ↦ (smoothRightMul 𝓘(ℝ, E) g).toDSmoothMap) := by
  simp_rw [toDSmoothMap_smoothRightMul]
  exact Diffeology.DSmoothMap.dSmooth_mulRight dSmooth_mul

end TauCeti
