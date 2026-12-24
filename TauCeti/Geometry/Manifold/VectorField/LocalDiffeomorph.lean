/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector fields related by a local diffeomorphism

Let $`p : N \to M` be a $`C^m` map. Vector fields $`V` on $`N` and $`V'` on $`M` are $`p`-related
when $`dp_z(V(z)) = V'(p(z))` for every $`z`. If $`p` is a local diffeomorphism at $`z`, then near
$`p(z)` the field $`V'` is the image of $`V` under the tangent map of $`p`, read through a local
inverse $`\sigma` of $`p`: $`V'(y) = dp_{\sigma(y)}(V(\sigma(y)))`. So $`V'` is $`C^n` at $`p(z)`
when $`V` is $`C^n` at $`z`, the fields are $`p`-related near $`z` and $`n + 1 \le m`
({forward}`IsLocalDiffeomorphAt.contMDiffAt_of_related`), and $`V'` is $`C^n` when $`V` is $`C^n`
and $`p` is a surjective local diffeomorphism ({forward}`IsLocalDiffeomorph.contMDiff_of_related`).
This is how a vector field defined on a quotient, such as the negative gradient of a function for a
metric which descends along a covering map, is seen to be smooth from a smooth field upstairs.

## Main results

* {forward}`IsLocalDiffeomorphAt.contMDiffAt_of_related`: a vector field $`p`-related to a field
  which is $`C^n` at $`z` is $`C^n` at $`p(z)`.
* {forward}`IsLocalDiffeomorph.contMDiff_of_related`: a vector field $`p`-related to a $`C^n` field
  along a surjective local diffeomorphism is $`C^n`.
-/

public section

open Function Filter Bundle
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {m n : ℕ∞ω} {p : N → M} {V : Π z : N, TangentSpace J z} {V' : Π y : M, TangentSpace I y}

/-- *Related vector fields are smooth.* Let {lean}`p` be a $`C^m` local diffeomorphism at {lean}`z`
and {lean}`V'` a vector field {lean}`p`-related near {lean}`z` to a vector field {lean}`V` which is
$`C^n` at {lean}`z`, $`dp_w(V(w)) = V'(p(w))` for $`w` near {lean}`z`, with $`n + 1 \le m`. Then
{lean}`V'` is $`C^n` at {lean}`p z`: near {lean}`p z` it is the tangent map of {lean}`p` applied to
$`V \circ \sigma`, for a local inverse $`\sigma` of {lean}`p`. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_of_related {z : N} (hp : IsLocalDiffeomorphAt J I m p z)
    (hmn : n + 1 ≤ m) (hV : ContMDiffAt J J.tangent n (fun z ↦ (⟨z, V z⟩ : TangentBundle J N)) z)
    (hVV' : ∀ᶠ w in 𝓝 z, mfderiv J I p w (V w) = V' (p w)) :
    ContMDiffAt I I.tangent n (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) (p z) := by
  set σ := hp.localInverse
  have hσz : σ (p z) = z := hp.localInverse_left_inv hp.localInverse_mem_target
  have hσ : Tendsto σ (𝓝 (p z)) (𝓝 z) := by
    have := hp.contMDiffAt_localInverse.continuousAt
    rwa [ContinuousAt, hσz] at this
  -- Near `p z` the section `V'` is the tangent map of `p` applied to `V ∘ σ`.
  have heq : (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) =ᶠ[𝓝 (p z)]
      tangentMap J I p ∘ (fun z' ↦ (⟨z', V z'⟩ : TangentBundle J N)) ∘ σ := by
    filter_upwards [σ.open_source.mem_nhds hp.localInverse_mem_source, hσ.eventually hVV']
      with y hy hy'
    simp only [comp_apply, tangentMap, hy']
    exact (congrArg (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M))
      (hp.localInverse_right_inv hy)).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hpσ : ContMDiffAt J I m p (σ (p z)) := by rw [hσz]; exact hp.contMDiffAt
  refine (hpσ.contMDiffAt_tangentMap hmn).comp _ (ContMDiffAt.comp _ ?_
    (hp.contMDiffAt_localInverse.of_le (le_trans (le_add_of_nonneg_right zero_le_one) hmn)))
  rw [hσz]
  exact hV

/-- *Related vector fields along a surjective local diffeomorphism are smooth.* If {lean}`p` is a
surjective $`C^m` local diffeomorphism and {lean}`V'` is {lean}`p`-related to a $`C^n` vector field
{lean}`V`, with $`n + 1 \le m`, then {lean}`V'` is $`C^n`. -/
theorem IsLocalDiffeomorph.contMDiff_of_related (hp : IsLocalDiffeomorph J I m p)
    (hsurj : Surjective p) (hmn : n + 1 ≤ m)
    (hV : ContMDiff J J.tangent n fun z ↦ (⟨z, V z⟩ : TangentBundle J N))
    (hVV' : ∀ z, mfderiv J I p z (V z) = V' (p z)) :
    ContMDiff I I.tangent n fun y ↦ (⟨y, V' y⟩ : TangentBundle I M) := fun y ↦ by
  obtain ⟨z, rfl⟩ := hsurj y
  exact (hp z).contMDiffAt_of_related hmn (hV z) (.of_forall hVV')
