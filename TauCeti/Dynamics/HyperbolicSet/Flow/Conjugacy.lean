/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
public import TauCeti.Dynamics.Flow.Conjugacy
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Semiconj
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugacy of hyperbolic sets of flows

A $`C^1` diffeomorphism $`h : M \to N` conjugating a $`C^1` flow $`g` on $`M` to a flow $`\psi` on
$`N` ($`h \circ g^t = \psi^t \circ h` for every $`t`) carries hyperbolic splittings and compact
hyperbolic sets of $`g` to those of $`\psi`. The generator of $`\psi` at $`h(x)` is $`Dh_x X(x)`
({name}`Flow.mfderiv_generator_of_semiconj`), so $`Dh_x` carries the decomposition
$`T_xM = E^s_x \oplus \mathbb{R}X(x) \oplus E^u_x` to a decomposition of $`T_{h x}N` of the same
shape, and the hyperbolicity estimates transfer with the constant scaled by bounds for $`\|Dh\|` on
$`\Lambda` and $`\|D(h^{-1})\|` on $`h '' \Lambda`, which exist by compactness.

## Main definitions

* {forward}`TauCeti.FlowHyperbolicSplitting.map`: the image of a hyperbolic splitting of $`g` over
  $`\Lambda` under a conjugacy $`h` from $`g` to $`\psi`, a hyperbolic splitting of $`\psi` over
  $`h '' \Lambda`. Its stable and unstable subspaces at $`h(x)` are the images under $`Dh_x`
  ({forward}`TauCeti.FlowHyperbolicSplitting.stable_map`,
  {forward}`TauCeti.FlowHyperbolicSplitting.unstable_map`, and at any point $`y = h(x)`
  {forward}`TauCeti.FlowHyperbolicSplitting.stable_map_of_eq`,
  {forward}`TauCeti.FlowHyperbolicSplitting.unstable_map_of_eq`), its rate is unchanged, and its
  constant is scaled by bounds for $`\|Dh\|` and $`\|D(h^{-1})\|`.

## Main results

* {forward}`TauCeti.IsFlowHyperbolicSet.image_of_semiconj`: the image of a hyperbolic set of a flow
  under a $`C^1` conjugacy is a hyperbolic set of the conjugate flow.
* {forward}`TauCeti.IsFlowHyperbolicSet.image_conjFlow`: in particular for the conjugate flow
  {name}`Homeomorph.conjFlow` along $`h`.
* {forward}`TauCeti.IsAnosovFlow.of_semiconj`, {forward}`TauCeti.IsAnosovFlow.conjFlow`: a flow
  $`C^1` conjugate to an Anosov flow is Anosov.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold Topology

namespace TauCeti

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- $`Dh_x` carries the generator line of {lean}`g` at {lean}`x` to the generator line of {lean}`ψ`
at {lean}`h x`. -/
private theorem span_generator_of_semiconj {g : Flow ℝ M} {ψ : Flow ℝ N} (h : M ≃ₘ^1⟮I, J⟯ N)
    (hc : ∀ t, Semiconj h (g t) (ψ t)) (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
    (x : M) :
    ℝ ∙ ψ.generator J (h x) = (ℝ ∙ g.generator I x).map (mfderiv I J h x).toLinearMap := by
  rw [Submodule.map_span_singleton, ContinuousLinearMap.coe_coe,
    Flow.mfderiv_generator_of_semiconj hg (h.mdifferentiable one_ne_zero x) hc]

namespace FlowHyperbolicSplitting

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
  {g : Flow ℝ M} {ψ : Flow ℝ N} {Λ : Set M} {A B : ℝ}

/-- The image of a hyperbolic splitting of a flow {lean}`g` over an invariant set {lean}`Λ` under a
$`C^1` diffeomorphism {lean}`h` conjugating {lean}`g` to a flow {lean}`ψ`, a hyperbolic splitting of
{lean}`ψ` over $`h '' \Lambda`. Its subspaces at $`h(x)` are the images under $`Dh_x`, the rate is
unchanged, and the constant {name}`C` becomes $`A \cdot C \cdot B` for bounds {lean}`A` and
{lean}`B` on $`\|Dh\|` over {lean}`Λ` and on $`\|D(h^{-1})\|` over $`h '' \Lambda`. -/
def map (S : FlowHyperbolicSplitting I g Λ) (h : M ≃ₘ^1⟮I, J⟯ N)
    (hc : ∀ t, Semiconj h (g t) (ψ t)) (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
    (hinv : IsInvariant g Λ) (hA : 0 < A) (hB : 0 < B)
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B) :
    FlowHyperbolicSplitting J ψ (h '' Λ) where
  C := A * S.C * B
  rate := S.rate
  stable := h.pushTangentSubspace S.stable
  unstable := h.pushTangentSubspace S.unstable
  C_pos := mul_pos (mul_pos hA S.C_pos) hB
  rate_pos := S.rate_pos
  stable_eq_bot y hy := by
    have hx : h.symm y ∉ Λ := fun hx ↦ hy ⟨h.symm y, hx, h.apply_symm_apply y⟩
    rw [h.pushTangentSubspace_apply_of_eq S.stable (h.apply_symm_apply y), S.stable_eq_bot _ hx]
    exact Submodule.map_bot _
  unstable_eq_bot y hy := by
    have hx : h.symm y ∉ Λ := fun hx ↦ hy ⟨h.symm y, hx, h.apply_symm_apply y⟩
    rw [h.pushTangentSubspace_apply_of_eq S.unstable (h.apply_symm_apply y),
      S.unstable_eq_bot _ hx]
    exact Submodule.map_bot _
  disjoint_span_generator y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h.pushTangentSubspace_apply_image, span_generator_of_semiconj h hc hg,
      ← h.mfderivToContinuousLinearEquiv_toLinearMap one_ne_zero]
    exact Submodule.disjoint_map (LinearEquiv.injective _) (S.disjoint_span_generator x hx)
  isCompl y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h.pushTangentSubspace_apply_image, h.pushTangentSubspace_apply_image,
      span_generator_of_semiconj h hc hg, ← Submodule.map_sup,
      ← h.mfderivToContinuousLinearEquiv_toLinearMap one_ne_zero]
    exact Submodule.isCompl_map _ (S.isCompl x hx)
  map_stable y hy t := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h.pushTangentSubspace_apply_image, h.pushTangentSubspace_apply_of_eq S.stable (hc t x),
      ← S.map_stable x hx t]
    -- The two sides are subspaces of the tangent spaces at `ψ t (h x)` and `h (g t x)`, equal
    -- points; both tangent spaces are `F`.
    exact h.map_mfderiv_map_mfderiv_of_semiconj one_ne_zero (hc t) x (S.stable x)
  map_unstable y hy t := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h.pushTangentSubspace_apply_image, h.pushTangentSubspace_apply_of_eq S.unstable (hc t x),
      ← S.map_unstable x hx t]
    exact h.map_mfderiv_map_mfderiv_of_semiconj one_ne_zero (hc t) x (S.unstable x)
  norm_stable_le y hy t ht v hv := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h.pushTangentSubspace_apply_image] at hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact (h.norm_mfderiv_apply_le_of_semiconj one_ne_zero (hc t) (hAB _ (hinv t hx))
      (hBA (h x) (mem_image_of_mem h hx)) (S.norm_stable_le x hx t ht w hw)).trans_eq
      (by simp only [ContinuousLinearMap.coe_coe]; ring)
  norm_unstable_le y hy t ht v hv := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h.pushTangentSubspace_apply_image] at hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact (h.norm_mfderiv_apply_le_of_semiconj one_ne_zero (hc (-t)) (hAB _ (hinv (-t) hx))
      (hBA (h x) (mem_image_of_mem h hx)) (S.norm_unstable_le x hx t ht w hw)).trans_eq
      (by simp only [ContinuousLinearMap.coe_coe]; ring)

section Map

variable (S : FlowHyperbolicSplitting I g Λ) (h : M ≃ₘ^1⟮I, J⟯ N)
  (hc : ∀ t, Semiconj h (g t) (ψ t)) (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
  (hinv : IsInvariant g Λ) (hA : 0 < A) (hB : 0 < B)
  (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B)

@[simp]
theorem C_map : (S.map h hc hg hinv hA hB hAB hBA).C = A * S.C * B := by
  unfold map; rfl

@[simp]
theorem rate_map : (S.map h hc hg hinv hA hB hAB hBA).rate = S.rate := by
  unfold map; rfl

/-- The stable subspace of {lean}`S.map h hc hg hinv hA hB hAB hBA` at {lean}`h x` is the image of
the stable subspace of {lean}`S` at {lean}`x` under $`Dh_x`. -/
@[simp]
theorem stable_map (x : M) :
    (S.map h hc hg hinv hA hB hAB hBA).stable (h x) =
      (S.stable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact h.pushTangentSubspace_apply_image S.stable x

/-- The unstable subspace of {lean}`S.map h hc hg hinv hA hB hAB hBA` at {lean}`h x` is the image of
the unstable subspace of {lean}`S` at {lean}`x` under $`Dh_x`. -/
@[simp]
theorem unstable_map (x : M) :
    (S.map h hc hg hinv hA hB hAB hBA).unstable (h x) =
      (S.unstable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact h.pushTangentSubspace_apply_image S.unstable x

/-- The stable subspace of {lean}`S.map h hc hg hinv hA hB hAB hBA` at any point {lean}`y = h x` is
the image of the stable subspace of {lean}`S` at {lean}`x` under $`Dh_x`. -/
theorem stable_map_of_eq {x : M} {y : N} (hxy : h x = y) :
    (S.map h hc hg hinv hA hB hAB hBA).stable y =
      (S.stable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact h.pushTangentSubspace_apply_of_eq S.stable hxy

/-- The unstable subspace of {lean}`S.map h hc hg hinv hA hB hAB hBA` at any point {lean}`y = h x`
is the image of the unstable subspace of {lean}`S` at {lean}`x` under $`Dh_x`. -/
theorem unstable_map_of_eq {x : M} {y : N} (hxy : h x = y) :
    (S.map h hc hg hinv hA hB hAB hBA).unstable y =
      (S.unstable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact h.pushTangentSubspace_apply_of_eq S.unstable hxy

end Map

end FlowHyperbolicSplitting

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
  {g : Flow ℝ M} {ψ : Flow ℝ N} {Λ : Set M}

/-- *Hyperbolicity is invariant under $`C^1` conjugacy of flows.* If a $`C^1` diffeomorphism
{lean}`h` conjugates a flow {lean}`g` to a flow {lean}`ψ`, then the image under {lean}`h` of a
hyperbolic set of {lean}`g` is a hyperbolic set of {lean}`ψ`, for any continuous Riemannian metric
on the target. See {name}`TauCeti.FlowHyperbolicSplitting.map` for the image of a splitting, with
its subspaces and constants. -/
theorem IsFlowHyperbolicSet.image_of_semiconj (hΛ : IsFlowHyperbolicSet I g Λ)
    (h : M ≃ₘ^1⟮I, J⟯ N) (hc : ∀ t, Semiconj h (g t) (ψ t)) :
    IsFlowHyperbolicSet J ψ (h '' Λ) := by
  have hg := hΛ.contMDiff.mdifferentiable one_ne_zero
  obtain ⟨S⟩ := hΛ.nonempty_flowHyperbolicSplitting
  have hK := hΛ.isCompact.image h.continuous
  obtain ⟨A, hA, hAB⟩ := hΛ.isCompact.exists_pos_bound_norm_mfderiv
    (fun x _ ↦ h.contMDiffAt (x := x))
  obtain ⟨B, hB, hBA⟩ := hK.exists_pos_bound_norm_mfderiv
    (fun y _ ↦ h.symm.contMDiffAt (x := y))
  refine (isFlowHyperbolicSet_iff).2 ⟨Flow.contMDiff_uncurry_of_semiconj h hc hΛ.contMDiff, hK, ?_,
    ?_, ⟨S.map h hc hg hΛ.isInvariant hA hB hAB hBA⟩⟩
  · rintro t _ ⟨x, hx, rfl⟩
    exact ⟨g t x, hΛ.isInvariant t hx, hc t x⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← Flow.mfderiv_generator_of_semiconj hg (h.mdifferentiable one_ne_zero x) hc,
      ← h.mfderivToContinuousLinearEquiv_apply one_ne_zero]
    exact (map_ne_zero_iff _ (h.mfderivToContinuousLinearEquiv one_ne_zero x).injective).2
      (hΛ.generator_ne_zero hx)

/-- The image under a $`C^1` diffeomorphism {lean}`h` of a hyperbolic set of a flow {lean}`g` is a
hyperbolic set of the conjugate flow {name}`Homeomorph.conjFlow` along {lean}`h`. -/
theorem IsFlowHyperbolicSet.image_conjFlow (hΛ : IsFlowHyperbolicSet I g Λ)
    (h : M ≃ₘ^1⟮I, J⟯ N) :
    IsFlowHyperbolicSet J (h.toHomeomorph.conjFlow g) (h '' Λ) :=
  hΛ.image_of_semiconj h (h.toHomeomorph.isSemiconjugacy_conjFlow g).semiconj

/-- *Being Anosov is invariant under $`C^1` conjugacy of flows.* -/
theorem IsAnosovFlow.of_semiconj (hg : IsAnosovFlow I g) (h : M ≃ₘ^1⟮I, J⟯ N)
    (hc : ∀ t, Semiconj h (g t) (ψ t)) : IsAnosovFlow J ψ := by
  have := hg.compactSpace
  have : CompactSpace N := h.toHomeomorph.compactSpace
  refine isAnosovFlow_iff.2 ⟨this, ?_⟩
  simpa [Set.image_univ_of_surjective h.surjective] using
    hg.isFlowHyperbolicSet.image_of_semiconj h hc

/-- The conjugate flow {name}`Homeomorph.conjFlow` of an Anosov flow along a $`C^1` diffeomorphism
is Anosov. -/
theorem IsAnosovFlow.conjFlow (hg : IsAnosovFlow I g) (h : M ≃ₘ^1⟮I, J⟯ N) :
    IsAnosovFlow J (h.toHomeomorph.conjFlow g) :=
  hg.of_semiconj h (h.toHomeomorph.isSemiconjugacy_conjFlow g).semiconj

end TauCeti
