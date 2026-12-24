/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulled-back tangent bundles along a map followed by a diffeomorphism

Let $`\Phi : M \simeq M'` be a $`C^k` diffeomorphism, with $`k \ge n + 1`, let $`g : B \to M` be a
$`C^n` map, and let $`\mathcal{l} : B \to M'` be a continuous map with
$`\mathcal{l} = \Phi \circ g`. The differential of $`\Phi` along $`g` identifies the pullbacks of
the tangent bundles: at $`x \in B` the differential $`d\Phi_{g(x)} : T_{g(x)} M \to T_{\ell(x)} M'`
is a linear isomorphism ({name}`Diffeomorph.mfderivToContinuousLinearEquiv`), and these isomorphisms
form a $`C^n` diffeomorphism of total spaces $`g^* TM \simeq \ell^* TM'` over the identity of $`B`
({forward}`Diffeomorph.pullbackTangentDiffeomorph`). Over a complex model at $`n = \omega` it is a
biholomorphism of total spaces, so $`g^* TM` and $`\ell^* TM'` are isomorphic holomorphic vector
bundles.

This is how a statement about the tangent bundle along one map transfers to every translate of the
map by a diffeomorphism of the target: for instance, a splitting of the tangent bundle of
projective space along one line gives the same splitting along every line, since the projective
linear transformations act transitively on lines.

The smoothness of the forward map is that of the tangent map $`TM \to TM'` of $`\Phi`
({name}`ContMDiff.contMDiff_tangentMap`), read through the criterion for maps into a pullback bundle
({name}`Bundle.Pullback.contMDiff_iff`). The inverse is smooth because the fibres have finite rank
({name}`TauCeti.bundleDiffeomorph`).

## Main definitions

* {forward}`Diffeomorph.pullbackTangentDiffeomorph`: the $`C^n` diffeomorphism
  $`g^* TM \simeq \ell^* TM'` given on the fibre over $`x` by the differential of $`\Phi` at
  $`g(x)`.
-/

public section

open Bundle Manifold

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E E' EB : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {H H' HB : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace HB]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'} {IB : ModelWithCorners 𝕜 EB HB}
  {M M' B : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M'] [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold I 1 M] [IsManifold J 1 M'] {k n : WithTop ℕ∞}
  {K L : Type*} [FunLike K B M] [ContinuousMapClass K B M] [FunLike L B M']
  [ContinuousMapClass L B M']

/-- *The tangent bundle along a map followed by a diffeomorphism.* For a $`C^k` diffeomorphism
$`\Phi : M \simeq M'` with $`n + 1 \le k`, a $`C^n` map $`g : B \to M` and a continuous map
$`\mathcal{l} : B \to M'` with $`\mathcal{l} = \Phi \circ g`, the differentials
$`d\Phi_{g(x)} : T_{g(x)} M \to T_{\ell(x)} M'` form a $`C^n` diffeomorphism of the total spaces of
the pullbacks $`g^* TM` and $`\ell^* TM'`, over the identity of {lean}`B`. For $`n = \omega` over
$`\mathbb{C}` it is a biholomorphism of total spaces. -/
noncomputable def pullbackTangentDiffeomorph (Φ : M ≃ₘ^k⟮I, J⟯ M') (hk : n + 1 ≤ k)
    (g : K) (hg : ContMDiff IB I n g) (ℓ : L) (h : ∀ x, ℓ x = Φ (g x)) :
    TotalSpace E ((g : B → M) *ᵖ (TangentSpace I)) ≃ₘ^n⟮IB.prod 𝓘(𝕜, E), IB.prod 𝓘(𝕜, E')⟯
      TotalSpace E' ((ℓ : B → M') *ᵖ (TangentSpace J)) :=
  -- The fibres over `x` are the model spaces `E` and `E'`, by definition, so the differential of
  -- `Φ` at `g x` is a map between them.
  TauCeti.bundleDiffeomorph (fun x ↦ Φ.mfderivToContinuousLinearEquiv
      (fun h0 ↦ by simp [h0] at hk) (g x)) <| by
    have hℓ : ContMDiff IB J n ℓ :=
      ((Φ.contMDiff.of_le (le_self_add.trans hk)).comp hg).congr fun x ↦ h x
    refine (Pullback.contMDiff_iff ℓ hℓ).2 ⟨contMDiff_proj _, ?_⟩
    -- The lift to `TM'` is the tangent map of `Φ` after the lift to `TM`; their base points are
    -- `ℓ x` and `Φ (g x)`.
    have ht := (Φ.contMDiff.contMDiff_tangentMap hk).comp
      (Pullback.contMDiff_lift (F := E) (E := TangentSpace I) g hg)
    refine ht.congr fun p ↦ ?_
    exact TotalSpace.ext (h p.proj) (heq_of_eq (Φ.mfderivToContinuousLinearEquiv_apply _ _ _))

@[simp]
theorem pullbackTangentDiffeomorph_apply (Φ : M ≃ₘ^k⟮I, J⟯ M') (hk : n + 1 ≤ k)
    (g : K) (hg : ContMDiff IB I n g) (ℓ : L) (h : ∀ x, ℓ x = Φ (g x))
    (p : TotalSpace E ((g : B → M) *ᵖ (TangentSpace I))) :
    pullbackTangentDiffeomorph Φ hk g hg ℓ h p = ⟨p.proj, mfderiv I J Φ (g p.proj) p.snd⟩ := by
  refine (TauCeti.bundleDiffeomorph_apply _ _ p).trans ?_
  exact congrArg (fun v ↦ (⟨p.proj, v⟩ : TotalSpace E' ((ℓ : B → M') *ᵖ (TangentSpace J))))
    (Φ.mfderivToContinuousLinearEquiv_apply _ _ _)

/-- The inverse of $`g^* TM \simeq \ell^* TM'` is the inverse of the differential of {lean}`Φ` on
each fibre.
-/
@[simp]
theorem pullbackTangentDiffeomorph_symm_apply (Φ : M ≃ₘ^k⟮I, J⟯ M') (hk : n + 1 ≤ k)
    (g : K) (hg : ContMDiff IB I n g) (ℓ : L) (h : ∀ x, ℓ x = Φ (g x))
    (p : TotalSpace E' ((ℓ : B → M') *ᵖ (TangentSpace J))) :
    (pullbackTangentDiffeomorph Φ hk g hg ℓ h).symm p =
      ⟨p.proj, (Φ.mfderivToContinuousLinearEquiv (fun h0 ↦ by simp [h0] at hk) (g p.proj)).symm
        p.snd⟩ :=
  TauCeti.bundleDiffeomorph_symm_apply _ _ p

/-- The diffeomorphism $`g^* TM \simeq \ell^* TM'` lies over the identity of {lean}`B`. -/
theorem proj_pullbackTangentDiffeomorph (Φ : M ≃ₘ^k⟮I, J⟯ M') (hk : n + 1 ≤ k)
    (g : K) (hg : ContMDiff IB I n g) (ℓ : L) (h : ∀ x, ℓ x = Φ (g x))
    (p : TotalSpace E ((g : B → M) *ᵖ (TangentSpace I))) :
    (pullbackTangentDiffeomorph Φ hk g hg ℓ h p).proj = p.proj := by
  simp

end Diffeomorph
