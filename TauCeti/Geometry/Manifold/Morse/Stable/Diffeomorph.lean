/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morse–Smale conditions under diffeomorphisms

Let $`\sigma : M \to M'` be a diffeomorphism between compact boundaryless manifolds, and $`X_0`,
$`X_1` pseudo-gradients on $`M` adapted to $`f_0` and $`f_1`, which $`\sigma` intertwines with
pseudo-gradients $`X_0'` and $`X_1'` on $`M'` adapted to $`f_0'` and $`f_1'`:
$`d\sigma(X_i(y)) = X_i'(\sigma(y))`. Then $`\sigma` carries the unstable and stable manifolds of
$`X_0` and $`X_1` onto those of $`X_0'` and $`X_1'`
({name}`TauCeti.IsAdaptedPseudoGradient.preimage_unstableSet_diffeomorph`,
{name}`TauCeti.IsAdaptedPseudoGradient.preimage_stableSet_diffeomorph`), and its differential
carries transverse intersections to transverse intersections
({name}`HasMFDerivAt.span_mtangentConeAt_image_sup_eq_top`). So the Morse–Smale condition for the
pair $`(X_0', X_1')` pulls back to the Morse–Smale condition for $`(X_0, X_1)`, and likewise for a
single pseudo-gradient.

The intertwining hypothesis holds for the pullbacks $`\sigma^* X_0'` and $`\sigma^* X_1'`
({name}`TauCeti.IsAdaptedPseudoGradient.mpullback`, {name}`Diffeomorph.mfderiv_apply_mpullback`),
whose unstable and stable manifolds are therefore the preimages under $`\sigma` of those of $`X_0'`
and $`X_1'` ({forward}`TauCeti.IsAdaptedPseudoGradient.unstableSet_mpullback`,
{forward}`TauCeti.IsAdaptedPseudoGradient.stableSet_mpullback`). For instance, the stable manifolds
of the pullback of a Morse–Smale pseudo-gradient $`X_1` along the transition diffeomorphism of a
continuation are again those of a Morse–Smale pseudo-gradient, which is what the transversality
condition for continuations compares with the unstable manifolds of the pseudo-gradient at the other
end.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.pullback)}`IsMorseSmalePair.pullback`:
  the Morse–Smale condition for a pair pulls back along a diffeomorphism intertwining the fields.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.pullback)}`IsMorseSmale.pullback`:
  the Morse–Smale condition pulls back along a diffeomorphism intertwining the fields.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.unstableSet_mpullback)}`unstableSet_mpullback`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.stableSet_mpullback)}`stableSet_mpullback`: the
  unstable and stable manifolds of the pullback $`\sigma^* X'` are the preimages under $`\sigma` of
  those of $`X'`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_mpullback_iff)}`isMorseSmalePair_mpullback_iff`:
  for a diffeomorphism $`\Phi : M \to M'`, the pair $`(X_0, \Phi^* X_1')` is Morse–Smale exactly
  when the unstable manifolds of $`X_0` meet the preimages under $`\Phi` of the stable manifolds of
  $`X_1'` transversally.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.image_flow_unstableSet_inter_preimage_stableSet)}`image_flow_unstableSet_inter_preimage_stableSet`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_mpullback_iff_of_apply_eq_flow)}`isMorseSmalePair_mpullback_iff_of_apply_eq_flow`:
  for $`\Psi = \Phi_t^{X_1} \circ \Phi \circ \Phi_s^{X_0}`, the time-$`s` map of $`X_0` carries
  $`W^u_{X_0}(p) \cap \Psi^{-1} (W^s_{X_1}(q))` onto $`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))`,
  and $`(X_0, \Psi^* X_1)` is Morse–Smale exactly when $`(X_0, \Phi^* X_1)` is.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ f₁ : M → ℝ} {f₀' f₁' : M' → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₀' X₁' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'}

namespace IsAdaptedPseudoGradient

section Pullback

variable {f' : M' → ℝ} {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x}
  (hX' : IsAdaptedPseudoGradient f' X') (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M')

/-- The unstable manifolds of the pullback $`\sigma^* X'` are the preimages under {lean}`σ` of those
of {lean}`X'`: $`W^u_{\sigma^* X'}(p) = \sigma^{-1}(W^u_{X'}(\sigma(p)))`. -/
@[simp]
theorem unstableSet_mpullback (p : M) :
    (hX'.mpullback σ).flow.unstableSet p = σ ⁻¹' hX'.flow.unstableSet (σ p) :=
  (preimage_unstableSet_diffeomorph (hX'.mpullback σ) hX'
    (σ.mfderiv_apply_mpullback (by simp) X') p).symm

/-- The stable manifolds of the pullback $`\sigma^* X'` are the preimages under {lean}`σ` of those
of {lean}`X'`: $`W^s_{\sigma^* X'}(q) = \sigma^{-1}(W^s_{X'}(\sigma(q)))`. -/
@[simp]
theorem stableSet_mpullback (q : M) :
    (hX'.mpullback σ).flow.stableSet q = σ ⁻¹' hX'.flow.stableSet (σ q) :=
  (preimage_stableSet_diffeomorph (hX'.mpullback σ) hX'
    (σ.mfderiv_apply_mpullback (by simp) X') q).symm

end Pullback

/-- *The Morse–Smale condition for a pair pulls back along a diffeomorphism.* If {lean}`σ`
intertwines {lean}`X₀` with {lean}`X₀'` and {lean}`X₁` with {lean}`X₁'`, and $`(X_0', X_1')` is a
Morse–Smale pair, then so is $`(X_0, X_1)`: at a point {lean}`y` of
$`W^u_{X_0}(a) \cap W^s_{X_1}(b)`, the differential of $`\sigma^{-1}` at {lean}`σ y` carries the
transverse intersection $`W^u_{X_0'}(\sigma a) \cap W^s_{X_1'}(\sigma b)` there onto
$`W^u_{X_0}(a) \cap W^s_{X_1}(b)`. -/
theorem IsMorseSmalePair.pullback {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₀' : IsAdaptedPseudoGradient f₀' X₀'}
    {hX₁' : IsAdaptedPseudoGradient f₁' X₁'} (h : IsMorseSmalePair hX₀' hX₁')
    (hσ₀ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X₀ y) = X₀' (σ y))
    (hσ₁ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X₁ y) = X₁' (σ y)) :
    IsMorseSmalePair hX₀ hX₁ := by
  refine isMorseSmalePair_iff.2 fun a b y hy ↦ ?_
  rw [← preimage_unstableSet_diffeomorph hX₀ hX₀' hσ₀,
    ← preimage_stableSet_diffeomorph hX₁ hX₁' hσ₁] at hy ⊢
  have htr :=
    (σ.symm.mdifferentiable (by simp) (σ y)).hasMFDerivAt.span_mtangentConeAt_image_sup_eq_top
      (σ.symm.isInvertible_mfderiv (by simp)).surjective (h.span_mtangentConeAt_sup_eq_top hy)
  rwa [σ.symm_image_eq_preimage, σ.symm_image_eq_preimage, σ.symm_apply_apply] at htr

/-- *The Morse–Smale condition pulls back along a diffeomorphism.* If {lean}`σ` intertwines
{lean}`X` with {lean}`X'` and {lean}`X'` is Morse–Smale, then so is {lean}`X`. -/
theorem IsMorseSmale.pullback {f : M → ℝ} {f' : M' → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    {hX' : IsAdaptedPseudoGradient f' X'} (h : hX'.IsMorseSmale)
    (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X' (σ y)) : hX.IsMorseSmale :=
  (isMorseSmalePair_self_iff hX).1 <|
    ((isMorseSmalePair_self_iff hX').2 h).pullback hσX hσX

/-- *The Morse–Smale condition for a pair pulled back at one end.* For a diffeomorphism
$`\Phi : M \to M'` and a pseudo-gradient {lean}`X₁'` on {lean}`M'`, the pair $`(X_0, \Phi^* X_1')`
is Morse–Smale exactly when, for all points $`a` of {lean}`M` and $`b` of {lean}`M'`, the unstable
manifold $`W^u_{X_0}(a)` meets the preimage $`\Phi^{-1} (W^s_{X_1'}(b))` transversally: the stable
manifolds of $`\Phi^* X_1'` are these preimages. -/
theorem isMorseSmalePair_mpullback_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    (hX₁' : IsAdaptedPseudoGradient f₁' X₁') (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M') :
    IsMorseSmalePair hX₀ (hX₁'.mpullback Φ) ↔ ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃y : M⦄,
      y ∈ hX₀.flow.unstableSet a ∩ Φ ⁻¹' hX₁'.flow.stableSet b →
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ ⁻¹' hX₁'.flow.stableSet b) y) = ⊤ := by
  simp_rw [isMorseSmalePair_iff, stableSet_mpullback hX₁' Φ]
  refine ⟨fun h a b y hy ↦ ?_, fun h a b y hy ↦ h hy⟩
  have h' := @h a (Φ.symm b) y
  rw [Φ.apply_symm_apply] at h'
  exact h' hy

/-- The time-{lean}`s` map of the flow of {lean}`X₀` carries
$`W^u_{X_0}(p) \cap \Psi^{-1} (W^s_{X_1}(q))` onto $`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))`,
for $`\Psi = \Phi_t^{X_1} \circ \Phi \circ \Phi_s^{X_0}`: the flow of {lean}`X₀` preserves its
unstable manifolds, and the flow of {lean}`X₁` its stable manifolds. -/
theorem image_flow_unstableSet_inter_preimage_stableSet (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Φ : M → M) (s t : ℝ) (p q : M) :
    hX₀.flow s '' (hX₀.flow.unstableSet p ∩
      (hX₁.flow t ∘ Φ ∘ hX₀.flow s) ⁻¹' hX₁.flow.stableSet q) =
      hX₀.flow.unstableSet p ∩ Φ ⁻¹' hX₁.flow.stableSet q := by
  have hinv (z : M) : hX₀.flow s (hX₀.flow (-s) z) = z := by
    rw [← Flow.map_add]
    simp
  ext z
  simp only [mem_image, mem_inter_iff, mem_preimage, Function.comp_apply,
    Flow.apply_mem_stableSet_iff]
  refine ⟨?_, fun hz ↦ ⟨hX₀.flow (-s) z, ?_, hinv z⟩⟩
  · rintro ⟨y, ⟨hyu, hys⟩, rfl⟩
    exact ⟨(Flow.apply_mem_unstableSet_iff _ _).2 hyu, hys⟩
  · rw [hinv z]
    exact ⟨(Flow.apply_mem_unstableSet_iff _ _).2 hz.1, hz.2⟩

/-- *The Morse–Smale condition is invariant under the end flows.* If {lean}`Ψ` is the diffeomorphism
{lean}`Φ` preceded by the time-{lean}`s` map of the flow of {lean}`X₀` and followed by the
time-{lean}`t` map of the flow of {lean}`X₁`, then $`(X_0, \Psi^* X_1)` is a Morse–Smale pair
exactly when $`(X_0, \Phi^* X_1)` is. -/
theorem isMorseSmalePair_mpullback_iff_of_apply_eq_flow (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) {Φ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {s t : ℝ}
    (h : ∀ x, Ψ x = hX₁.flow t (Φ (hX₀.flow s x))) :
    IsMorseSmalePair hX₀ (hX₁.mpullback Ψ) ↔ IsMorseSmalePair hX₀ (hX₁.mpullback Φ) := by
  rw [isMorseSmalePair_mpullback_iff hX₁, isMorseSmalePair_mpullback_iff hX₁]
  set σ := hX₀.flowDiffeomorph s
  have hσ (x : M) : σ x = hX₀.flow s x := hX₀.flowDiffeomorph_apply s x
  -- The time map `σ` preserves the unstable manifolds of `X₀`, and `Ψ⁻¹` is `σ⁻¹ ∘ Φ⁻¹` on the
  -- stable manifolds of `X₁`.
  have hU (a : M) : σ ⁻¹' hX₀.flow.unstableSet a = hX₀.flow.unstableSet a := by
    ext y
    rw [mem_preimage, hσ]
    exact Flow.apply_mem_unstableSet_iff _ _
  have hS (b : M) : Ψ ⁻¹' hX₁.flow.stableSet b = σ ⁻¹' (Φ ⁻¹' hX₁.flow.stableSet b) := by
    ext y
    rw [mem_preimage, h, Flow.apply_mem_stableSet_iff, mem_preimage, mem_preimage, hσ]
  -- The differential of `σ` carries the tangent spaces at `y` to those at `σ y`.
  have key (a b y : M) :
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ ⁻¹' hX₁.flow.stableSet b) y) = ⊤ ↔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) (σ y)) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ ⁻¹' hX₁.flow.stableSet b) (σ y)) = ⊤ := by
    have hmap := σ.map_span_mtangentConeAt_preimage (by simp) (hX₀.flow.unstableSet a) y
    rw [hU a] at hmap
    rw [hS, ← hmap]
    exact (σ.map_span_mtangentConeAt_sup_eq_top_iff (by simp) _ _ y).symm
  have hmem (a b y : M) : y ∈ hX₀.flow.unstableSet a ∩ Ψ ⁻¹' hX₁.flow.stableSet b ↔
      σ y ∈ hX₀.flow.unstableSet a ∩ Φ ⁻¹' hX₁.flow.stableSet b := by
    rw [← image_flow_unstableSet_inter_preimage_stableSet hX₀ hX₁ Φ s t a b, hσ,
      show ⇑Ψ = hX₁.flow t ∘ Φ ∘ hX₀.flow s from funext h]
    exact ((hX₀.flow.toHomeomorph s).injective.mem_set_image).symm
  refine ⟨fun hΨ a b z hz ↦ ?_, fun hΦ a b y hy ↦ (key a b y).2 (hΦ ((hmem a b y).1 hy))⟩
  have hz' : σ (σ.symm z) = z := σ.apply_symm_apply z
  rw [← hz'] at hz ⊢
  exact (key a b _).1 (hΨ ((hmem a b _).2 hz))

end IsAdaptedPseudoGradient

end TauCeti
