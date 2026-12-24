/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Extend
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending operators on smooth sections to the little Hölder spaces

Let $`V \to M` and $`V' \to M` be smooth real vector bundles over a smooth manifold without
boundary, with finite bundle atlases $`A` and $`A'`, and let $`T : \Gamma(V) \to \Gamma(V')` be a
linear map between their smooth sections, such as a differential or pseudodifferential operator. The
little Hölder space $`h^{k,\alpha}(V)` ({name}`TauCeti.HolderSection.littleHolder`) is the closure
of the smooth sections in the Hölder space $`C^{k,\alpha}(V)`, so $`T` has at most one continuous
extension $`h^{k,\alpha}(V) \to h^{k',\alpha'}(V')`. It has one exactly when it satisfies an a
priori estimate

$`\|T s\|_{C^{k',\alpha'}} \le C \|s\|_{C^{k,\alpha}}`

on smooth sections. Given the estimate, this file constructs the extension
({forward}`TauCeti.HolderSection.littleHolderExtension`): it agrees with $`T` on smooth sections
({forward}`TauCeti.HolderSection.littleHolderExtension_ofContMDiffSection`), it satisfies the same
estimate ({forward}`TauCeti.HolderSection.norm_littleHolderExtension_apply_le`), and it is the only
continuous operator agreeing with $`T` on smooth sections
({forward}`TauCeti.HolderSection.littleHolderExtension_unique`).

The extension is Tau Ceti's {name}`LinearMap.extendOfBound`, along the map from the smooth sections
of $`V` to $`h^{k,\alpha}(V)`, which has dense range
({name}`TauCeti.HolderSection.denseRange_ofContMDiffSection_codRestrict_littleHolder`).

This is how bounded operators on the Hölder scale restrict to the little Hölder spaces using only
their action on smooth sections: the little Hölder spaces are the completions of the smooth
sections in the Hölder norms.

## Main definitions

* {forward}`TauCeti.HolderSection.littleHolderExtension`: the continuous extension of $`T` to
  $`h^{k,\alpha}(V) \to h^{k',\alpha'}(V')`, for $`T` satisfying an a priori estimate.

## Main results

* {forward}`TauCeti.HolderSection.littleHolderExtension_ofContMDiffSection`: it agrees with $`T` on
  smooth sections.
* {forward}`TauCeti.HolderSection.norm_littleHolderExtension_apply_le`: it satisfies the estimate of
  $`T`.
* {forward}`TauCeti.HolderSection.littleHolderExtension_unique`: uniqueness.

## References

* A. Lunardi, _Analytic Semigroups and Optimal Regularity in Parabolic Problems_, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
-/

public section

noncomputable section

open Bundle
open scoped NNReal Manifold ContDiff

universe u

namespace TauCeti

namespace HolderSection

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {V' : M → Type*}
  [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V) (A' : FiniteBundleAtlas E M F' V') {k k' : ℕ} {α α' : ℝ≥0}

/-- *The extension of an operator on smooth sections to the little Hölder spaces.* A linear map
{lean}`T` between the smooth sections of {lean}`V` and {lean}`V'` satisfying an a priori estimate
$`\|T s\|_{C^{k',\alpha'}} \le C \|s\|_{C^{k,\alpha}}` extends by continuity from the smooth
sections, which are dense in $`h^{k,\alpha}(V)`, to a continuous linear map
$`h^{k,\alpha}(V) \to h^{k',\alpha'}(V')`
({forward}`TauCeti.HolderSection.littleHolderExtension_ofContMDiffSection`). -/
def littleHolderExtension (k k' : ℕ) (hα : α ≤ 1) (hα' : α' ≤ 1)
    (T : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯)
    (hT : ∃ C, ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖) :
    littleHolder A k α →L[ℝ] littleHolder A' k' α' :=
  -- The types are given explicitly: unification alone does not find the additive group
  -- structures of these subspaces of subspaces.
  LinearMap.extendOfBound (E := littleHolder A k α) (F := littleHolder A' k' α')
    (((ofContMDiffSection A' (by simp) hα').codRestrict _
      (ofContMDiffSection_mem_littleHolder hα')) ∘ₗ T)
    ((ofContMDiffSection A (by simp) hα).codRestrict _ (ofContMDiffSection_mem_littleHolder hα))
    hT.choose hT.choose_spec

variable {A A'} {T : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯}

/-- *The extension agrees with the operator on smooth sections.* -/
@[simp]
theorem littleHolderExtension_ofContMDiffSection (hα : α ≤ 1) (hα' : α' ≤ 1)
    (hT : ∃ C, ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖) (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    (littleHolderExtension A A' k k' hα hα' T hT ⟨_, ofContMDiffSection_mem_littleHolder hα s⟩ :
        HolderSection A' k' α') = ofContMDiffSection A' (by simp) hα' (T s) := by
  rw [littleHolderExtension]
  exact congrArg Subtype.val (LinearMap.extendOfBound_apply (E := littleHolder A k α)
    (F := littleHolder A' k' α') _ _ _ _
    (denseRange_ofContMDiffSection_codRestrict_littleHolder hα) s)

/-- *The extension preserves the estimate.* If
$`\|T s\|_{C^{k',\alpha'}} \le C \|s\|_{C^{k,\alpha}}` on smooth sections, then the extension of
{lean}`T` satisfies the same bound on $`h^{k,\alpha}(V)`. By proof irrelevance this applies to the
extension built from any proof of the estimate. -/
theorem norm_littleHolderExtension_apply_le (hα : α ≤ 1) (hα' : α' ≤ 1) {C : ℝ}
    (hC : ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖) (w : littleHolder A k α) :
    ‖littleHolderExtension A A' k k' hα hα' T ⟨C, hC⟩ w‖ ≤ C * ‖w‖ := by
  suffices ∀ hT, ‖littleHolderExtension A A' k k' hα hα' T hT w‖ ≤ C * ‖w‖ from this _
  intro hT
  have h := LinearMap.norm_extendOfBound_apply_le (E := littleHolder A k α)
    (F := littleHolder A' k' α') (((ofContMDiffSection A' (by simp) hα').codRestrict _
      (ofContMDiffSection_mem_littleHolder hα')) ∘ₗ T) _ C hC
    (denseRange_ofContMDiffSection_codRestrict_littleHolder hα) w
  -- The extension is built from a chosen bound, which need not be `C` itself.
  rwa [← LinearMap.extendOfBound_eq_of_bound _ _ hT.choose C hT.choose_spec hC] at h

/-- *Uniqueness of the extension.* A continuous operator $`h^{k,\alpha}(V) \to h^{k',\alpha'}(V')`
agreeing with {lean}`T` on smooth sections is the extension of {lean}`T`. -/
theorem littleHolderExtension_unique (hα : α ≤ 1) (hα' : α' ≤ 1)
    (hT : ∃ C, ∀ s, ‖ofContMDiffSection A' (k := k') (by simp) hα' (T s)‖ ≤
      C * ‖ofContMDiffSection A (k := k) (by simp) hα s‖)
    (L : littleHolder A k α →L[ℝ] littleHolder A' k' α')
    (hL : ∀ s, (L ⟨_, ofContMDiffSection_mem_littleHolder hα s⟩ : HolderSection A' k' α') =
      ofContMDiffSection A' (by simp) hα' (T s)) :
    littleHolderExtension A A' k k' hα hα' T hT = L := by
  rw [littleHolderExtension]
  refine LinearMap.extendOfBound_unique (E := littleHolder A k α) (F := littleHolder A' k' α')
    _ _ _ _ (denseRange_ofContMDiffSection_codRestrict_littleHolder hα) L fun s ↦ ?_
  exact Subtype.ext (hL s)

end HolderSection

end TauCeti
