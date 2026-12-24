/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit cosphere bundle of a Euclidean space

Let $`E` be a real inner product space with its Euclidean metric. In the global coordinates
$`T^*E \simeq E \times (E \to \mathbb{R})`, with $`E \to \mathbb{R}` the continuous
$`\mathbb{R}`-linear functionals on $`E` of the cotangent bundle of $`E`
({name}`TauCeti.CotangentBundle.modelSpaceDiffeomorph`), the covector norm of the metric is the
operator norm on the space of continuous $`\mathbb{R}`-linear maps from $`E` to $`\mathbb{R}`
({forward}`TauCeti.CotangentBundle.norm_snd_eq_norm_modelSpaceDiffeomorph_snd`), so the unit
cosphere bundle $`S\cdot E` is the product of $`E` with
the unit sphere of $`E \to_L[\mathbb{R}] \mathbb{R}`
({forward}`TauCeti.CotangentBundle.image_modelSpaceDiffeomorph_cosphereBundle`).

## Main results

* {forward}`TauCeti.CotangentBundle.norm_snd_eq_norm_modelSpaceDiffeomorph_snd`: the covector norm
  of the Euclidean metric is the operator norm.
* {forward}`TauCeti.CotangentBundle.image_modelSpaceDiffeomorph_cosphereBundle`: $`S\cdot E` is
  $`\operatorname{univ} \times \operatorname{sphere}(0, 1)`.
-/

public section

open Bundle Set Metric
open scoped Manifold

namespace TauCeti.CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *Covector norms of the Euclidean metric.* For the Euclidean metric of an inner product space
{lean}`E`, the norm of a covector $`p` at $`q` is the operator norm of $`p` in {lean}`E →L[ℝ] ℝ`,
its second coordinate in the global coordinates $`T^*E \simeq E \times (E \to \mathbb{R})`, with
$`E \to \mathbb{R}` the continuous $`\mathbb{R}`-linear functionals on $`E`. -/
theorem norm_snd_eq_norm_modelSpaceDiffeomorph_snd (z : CotangentBundle 𝓘(ℝ, E) E) :
    ‖z.snd‖ = ‖(modelSpaceDiffeomorph E z).2‖ := by
  -- The two sides are operator norms of the same functional, for the norm of the tangent space
  -- `T_q E` and for the norm of `E`; these agree through `NormedSpace.fromTangentSpace`.
  have hξ (v : E) : (modelSpaceDiffeomorph E z).2 v = z.snd v := by
    rw [modelSpaceDiffeomorph_apply]
    -- Both sides evaluate the covector `z.snd` at `v`, read once as a vector of `E` and once as a
    -- vector of `T_q E`, which is `E` by definition.
    rfl
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
  · have h := (modelSpaceDiffeomorph E z).2.le_opNorm (NormedSpace.fromTangentSpace z.proj v)
    rwa [hξ, ← norm_tangentSpace_vectorSpace] at h
  · have h := z.snd.le_opNorm ((NormedSpace.fromTangentSpace z.proj).symm v)
    rwa [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      NormedSpace.fromTangentSpace_symm_apply, ← hξ] at h

/-- *The unit cosphere bundle of a Euclidean space.* In the global coordinates $`T^*E` ≃
{lean}`E × (E →L[ℝ] ℝ)`, the unit cosphere bundle of the Euclidean metric of {lean}`E` is the
product of {lean}`E` with the unit sphere of {lean}`E →L[ℝ] ℝ` for the operator norm. -/
@[simp]
theorem image_modelSpaceDiffeomorph_cosphereBundle :
    modelSpaceDiffeomorph E '' cosphereBundle 𝓘(ℝ, E) E = univ ×ˢ sphere 0 1 := by
  ext w
  rw [(modelSpaceDiffeomorph E).image_eq_preimage_symm, mem_preimage, mem_cosphereBundle,
    norm_snd_eq_norm_modelSpaceDiffeomorph_snd, Diffeomorph.apply_symm_apply, mem_prod,
    mem_sphere_zero_iff_norm, and_iff_right (mem_univ _)]

end TauCeti.CotangentBundle
