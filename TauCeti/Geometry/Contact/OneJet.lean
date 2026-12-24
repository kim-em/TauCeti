/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# One-jets of functions

Let $`\theta` be a one-form on a manifold $`W`, and give $`W \times \mathbb{R}` the contactization
form $`dz - \theta` ({name}`TauCeti.SmoothForm.contactization`). For smooth maps $`\iota : L \to W`
and $`h : L \to \mathbb{R}`, the map $`x \mapsto (\iota x, h x)` is horizontal for the distribution
$`\ker (dz - \theta)`, a contact structure when $`-d\theta` is nondegenerate, exactly when
$`\iota^* \theta = dh` ({name}`TauCeti.SmoothForm.isHorizontalMap_contactization_iff`, in
{module}`TauCeti.Geometry.Contact.Contactization`).

For the cotangent bundle $`W = T\cdot Q` with its Liouville form $`\lambda`, the contactization
$`dz - \lambda` is the standard contact form of the space of one-jets
$`J^1Q = T^*Q \times \mathbb{R}`. A smooth one-form $`\alpha` and a smooth function $`g` on $`Q`
give the section $`q \mapsto (\alpha_q, g q)` of $`J^1Q \to Q`. Since $`\lambda` is tautological,
this section is horizontal for $`\ker (dz - \lambda)` exactly when $`\alpha = dg`
({forward}`TauCeti.CotangentBundle.isHorizontalMap_contactization_liouvilleForm_iff`). For any
contact form on $`J^1Q`, such a section is a Legendrian embedding exactly when it is horizontal
({forward}`TauCeti.CotangentBundle.isLegendrianEmbedding_iff_isHorizontalMap`). The *one-jet*
$`j^1g : q \mapsto (dg_q, g q)` of a smooth function is therefore a Legendrian embedding of $`Q`
({forward}`TauCeti.CotangentBundle.isLegendrianEmbedding_contactization_liouvilleForm`), the
Legendrian lift of the exact Lagrangian graph of $`dg`.

The *one-jet lift* $`(p, z) \mapsto (T^* \psi(p), z)` of a diffeomorphism $`\psi : Q \to Q'` is a
strict contactomorphism $`J^1Q \to J^1Q'`: it pulls $`dz - \lambda'` back to $`dz - \lambda`, since
the cotangent lift preserves the Liouville forms
({forward}`Diffeomorph.mpullback_prodCongr_cotangent_contactization_liouvilleForm`).

## Main results

* {forward}`TauCeti.CotangentBundle.isHorizontalMap_contactization_liouvilleForm_iff`: the graph
  criterion in $`J^1Q`.
* {forward}`TauCeti.CotangentBundle.isLegendrianEmbedding_iff_isHorizontalMap`: for any contact form
  on $`J^1Q`, a section is a Legendrian embedding exactly when it is horizontal.
* {forward}`TauCeti.CotangentBundle.isLegendrianEmbedding_contactization_liouvilleForm`: one-jets of
  smooth functions are Legendrian embeddings.
* {forward}`TauCeti.CotangentBundle.contactization_liouvilleForm_apply_zeroSection`,
  {forward}`TauCeti.CotangentBundle.mextDeriv_contactization_liouvilleForm_apply`: the value of
  $`dz - \lambda` over zero covectors, and its exterior derivative, the canonical symplectic form of
  $`T\cdot M`.
* {forward}`Diffeomorph.mpullback_prodCongr_cotangent_contactization_liouvilleForm`: the one-jet
  lift of a diffeomorphism is a strict contactomorphism of one-jet spaces.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Chapter 2 (the space of one-jets and Legendrian submanifolds).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer (1989), Appendix 4 (contact structures, Legendre submanifolds and the
  space of one-jets).
-/

public section

noncomputable section

open Bundle Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-! ### One-jets of functions -/

namespace CotangentBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {g : M → ℝ}

/-- *The graph criterion in $`J^1Q`.* For a smooth one-form {lean}`α` and a smooth function
{lean}`g` on {lean}`M`, the section $`q \mapsto (\alpha_q, g q)` of the one-jet space
$`T\cdot M \times \mathbb{R}` is horizontal for the kernel of the contact form $`dz - \lambda`
exactly when $`\alpha = dg`. -/
theorem isHorizontalMap_contactization_liouvilleForm_iff (α : SmoothForm I M ℝ 1)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsHorizontalMap I (liouvilleForm I M).contactization.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) ↔
      α.val = mextDeriv (RoughForm.ofFunction I g) := by
  rw [SmoothForm.isHorizontalMap_contactization_iff _ (SmoothForm.degreeOneEquiv α).contMDiff hg,
    mpullback_liouvilleForm]

/-- *The one-jet form along the zero section.* At a point $`(0_q, s)` of
$`J^1M = T^*M \times \mathbb{R}` over a zero covector, the form $`dz - \lambda` evaluates a tangent
vector to its $`z`-component, since the Liouville form vanishes at zero covectors. -/
theorem contactization_liouvilleForm_apply_zeroSection (q : M) (s : ℝ)
    (w : TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q, s)) :
    (liouvilleForm I M).contactization.val
        (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q, s) ![w] = w.2 := by
  rw [SmoothForm.contactization_apply, liouvilleForm_apply, Manifold.tangentSpaceProdEquiv_apply]
  -- The Liouville form at the zero covector is the zero covector applied to `dπ w.1`.
  simp only [NormedSpace.fromTangentSpace_apply, zeroSection_snd, zero_apply,
    sub_zero]

/-- *The exterior derivative of the one-jet form.* At a point {lean}`p` of
$`J^1M = T^*M \times \mathbb{R}`, read in the preferred chart at {lean}`p` itself, the exterior
derivative of $`dz - \lambda` is the canonical symplectic form $`\omega = -d\lambda` on the
cotangent components: it pairs {lean}`v` and {lean}`w` to $`w_{12}(v_{11}) - v_{12}(w_{11})`, where
$`v = ((v_{11}, v_{12}), v_2)` with $`v_{11}` a base coordinate and $`v_{12}` a covector coordinate.
-/
theorem mextDeriv_contactization_liouvilleForm_apply (p : CotangentBundle I M × ℝ)
    (v w : TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) p) :
    mextDeriv (liouvilleForm I M).contactization.val p ![v, w] = w.1.2 v.1.1 - v.1.2 w.1.1 := by
  rw [SmoothForm.mextDeriv_contactization_apply, ← symplecticForm_eq_neg_mextDerivₗ,
    eval₂_symplecticForm, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply]
  exact strongDualCotangentSymplecticForm_apply (V := E) v.1 w.1

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- *Horizontal sections of the one-jet space are Legendrian.* For a contact form {lean}`θ` on the
one-jet space $`T\cdot M \times \mathbb{R}`, a smooth one-form {lean}`α` and a smooth function
{lean}`g` on {lean}`M`, the section $`q \mapsto (\alpha_q, g q)` is a Legendrian embedding for
$`\ker \theta` exactly when it is horizontal: the base projection is a smooth left inverse, and the
dimensions match. -/
theorem isLegendrianEmbedding_iff_isHorizontalMap
    {θ : SmoothForm ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (CotangentBundle I M × ℝ) ℝ 1}
    (hθ : θ.IsContactForm) (α : SmoothForm I M ℝ 1) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsLegendrianEmbedding I θ.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) ↔
      IsHorizontalMap I θ.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) := by
  refine ⟨fun h ↦ h.isHorizontalMap, fun h ↦ ?_⟩
  -- The kernel of `θ` is a `C¹` contact structure, which needs a `C²` manifold structure.
  have : IsManifold ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (1 + 1) (CotangentBundle I M × ℝ) :=
    .of_le (n := ∞) (by norm_num)
  -- The base projection of `T*M × ℝ` is a smooth left inverse of the section.
  have hemb := ((SmoothForm.degreeOneEquiv α).contMDiff.prodMk hg).isSmoothEmbedding_of_leftInverse
    (by simp) ((contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).comp contMDiff_fst)
    (g := fun p ↦ p.1.proj) fun _ ↦ rfl
  refine (isLegendrianEmbedding_iff_of_isSmoothEmbedding hemb).2
    ⟨hθ.isContactDistribution_kerDistribution, hemb.isImmersion, h, ?_⟩
  rw [finrank_prod, finrank_prod, finrank_self, ContinuousLinearMap.dual_finrank_eq, two_mul]

/-- For a smooth function {lean}`g`, the section $`q \mapsto (\alpha_q, g q)` of the one-jet space
defined by a smooth one-form {lean}`α` is a Legendrian embedding exactly when $`\alpha = dg`. -/
theorem isLegendrianEmbedding_contactization_liouvilleForm_iff (α : SmoothForm I M ℝ 1)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsLegendrianEmbedding I (liouvilleForm I M).contactization.kerDistribution
        (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) ↔
      α.val = mextDeriv (RoughForm.ofFunction I g) :=
  (isLegendrianEmbedding_iff_isHorizontalMap isContactForm_contactization_liouvilleForm α hg).trans
    (isHorizontalMap_contactization_liouvilleForm_iff α hg)

/-- *One-jets of functions are Legendrian.* For a smooth function {lean}`g` on {lean}`M` with
differential $`\alpha = dg`, the one-jet $`j^1g : q \mapsto (dg_q, g q)` is a Legendrian embedding
of {lean}`M` into the one-jet space $`T\cdot M \times \mathbb{R}` with its contact form
$`dz - \lambda`. -/
theorem isLegendrianEmbedding_contactization_liouvilleForm (α : SmoothForm I M ℝ 1)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hα : α.val = mextDeriv (RoughForm.ofFunction I g)) :
    IsLegendrianEmbedding I (liouvilleForm I M).contactization.kerDistribution
      (fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x), g x)) :=
  (isLegendrianEmbedding_contactization_liouvilleForm_iff α hg).2 hα

end CotangentBundle

end TauCeti

/-! ### One-jet lifts of diffeomorphisms -/

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H Λ E' H' Λ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Λ'] [ChartedSpace H' Λ'] [IsManifold I' ∞ Λ']

/-- *One-jet lifts are strict contactomorphisms.* For a diffeomorphism
$`\psi : \Lambda \to \Lambda'`, the one-jet lift $`(p, z) \mapsto (T^* \psi(p), z)` of {lean}`ψ`,
the cotangent lift of {lean}`ψ` times the identity of $`\mathbb{R}`, pulls the contact form
$`dz - \lambda'` of $`J^1\Lambda' = T^* \Lambda' \times \mathbb{R}` back to the contact form
$`dz - \lambda` of $`J^1\Lambda`. -/
theorem mpullback_prodCongr_cotangent_contactization_liouvilleForm (ψ : Λ ≃ₘ⟮I, I'⟯ Λ') :
    SmoothForm.mpullback (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞))
        (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff
        (liouvilleForm I' Λ').contactization =
      (liouvilleForm I Λ).contactization := by
  rw [SmoothForm.mpullback_congr _ (ψ.cotangent.contMDiff.prodMap contMDiff_id)
      (by rw [coe_prodCongr, coe_refl]),
    SmoothForm.mpullback_prodMap_contactization ψ.cotangent.contMDiff,
    mpullback_cotangent_liouvilleForm]

end Diffeomorph
