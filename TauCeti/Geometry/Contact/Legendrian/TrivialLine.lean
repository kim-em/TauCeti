/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.Neighborhood
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator
import TauCeti.Geometry.Contact.Coorientation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Legendrian neighbourhoods of a contact structure with trivial contact line

Let $`\xi` be a contact structure on a manifold $`M` of dimension $`2 n + 1`, given by its
hyperplanes alone, and let $`\iota : \Lambda \to M` be a Legendrian embedding of an $`n`-manifold.
The contact structure need not be coorientable, so there may be no contact form with kernel $`\xi`
on all of $`M`. Suppose that the contact line $`TM / \xi` is trivial along $`\Lambda`, in the form
of a continuous choice of nonzero covectors $`\sigma q` annihilating $`\xi(\iota(q))`: a
trivialization of the dual line $`\xi^0` along $`\Lambda`.

The one-jet space $`J^1\Lambda = T^* \Lambda \times \mathbb{R}` carries the contact form
$`dz - \lambda`, for the Liouville form $`\lambda` of $`T^* \Lambda`
({name}`TauCeti.SmoothForm.contactization`). This file proves that a neighbourhood of
$`\iota(\Lambda)` is contactomorphic to a neighbourhood of the zero section of $`J^1\Lambda`
({forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_kerDistribution_eq_contactization`):
there is a partial diffeomorphism $`\varphi` from $`J^1\Lambda` to $`M`, defined on an open
neighbourhood of the zero section, with $`\varphi(0_q, 0) = \iota q` for every $`q`, whose
differential carries the hyperplanes $`\ker (dz - \lambda)` onto the hyperplanes of $`\xi` at every
point of its source. Along the zero section it matches the given trivialization of the contact line
with that of $`J^1\Lambda` up to positive factors:
$`\sigma(q) \circ d\varphi = c(q) \cdot (dz - \lambda)` at $`(0_q, 0)` with $`c(q) > 0`. Neither
compactness of $`\Lambda` nor closedness of its image is assumed.

This is the trivial-line case of the Legendrian neighbourhood theorem for contact structures. The
proof reduces it to the strict theorem for contact forms
({name}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mpullback_eq_contactization`). The
trivialization $`\sigma` gives a contact form $`\alpha` with kernel $`\xi` on an open neighbourhood
$`W` of $`\iota(\Lambda)`, a positive multiple of $`\sigma` along $`\iota`
({name}`TauCeti.IsContactDistribution.exists_opens_isContactForm_pos_smul`). The embedding $`\iota`
is Legendrian for $`\ker \alpha` as a map into $`W`, the strict theorem on $`W` gives $`\varphi`
with $`\varphi^* \alpha = dz - \lambda`, and $`\varphi` is read in $`M` through the inclusion of
$`W`.

## Main results

* {forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_kerDistribution_eq_contactization`:
  the Legendrian neighbourhood theorem for a contact structure whose contact line is trivial along
  the Legendrian submanifold.

## References

* A. Kriegl, P. W. Michor, _The Convenient Setting of Global Analysis_, Mathematical Surveys and
  Monographs 53, AMS (1997), Proposition 43.18.
* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {F G M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]
  {D : Π x : M, Submodule ℝ (TangentSpace J x)}

namespace SmoothEmbedding

variable {E H Λ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ] [J.Boundaryless]
  [SecondCountableTopology M]

/-- *The Legendrian neighbourhood theorem for a contact structure with trivial contact line.* Let
{lean}`D` be a contact structure on a Hausdorff second-countable manifold {lean}`M` and
$`\iota : \Lambda \to M` a smooth embedding of a nonempty manifold which is Legendrian for
{lean}`D`. Suppose the contact line is trivial along {lean}`Λ`: $`\sigma q` is a nonzero covector
annihilating $`D(\iota(q))`, depending continuously on $`q`. Then there is a partial diffeomorphism
$`\varphi` from the one-jet space $`J^1\Lambda = T^* \Lambda \times \mathbb{R}` to {lean}`M`, whose
source contains the zero section, with $`\varphi(0_q, 0) = \iota q` for every $`q`, whose
differential carries the kernel of $`dz - \lambda` onto {lean}`D` at every point of its source, and
which pulls $`\sigma q` back to a positive multiple of $`dz - \lambda` at $`(0_q, 0)`. Neither
compactness of {lean}`Λ` nor closedness of $`\iota(\Lambda)` nor coorientability of {lean}`D` is
needed. -/
theorem exists_partialDiffeomorph_kerDistribution_eq_contactization [Nonempty Λ]
    (hD : IsContactDistribution J ∞ D) (ι : SmoothEmbedding I J ∞ Λ M)
    (hι : IsLegendrianImmersion I D ι) {σ : Π q : Λ, TangentSpace J (ι q) →L[ℝ] ℝ}
    (hσ : Continuous fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q) (σ q))
    (hσ₀ : ∀ q, σ q ≠ 0) (hσD : ∀ q, σ q ∈ CotangentBundle.annihilatorSpace J D (ι q)) :
    ∃ φ : PartialDiffeomorph ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J
        (CotangentBundle I Λ × ℝ) M ∞,
      (∀ q, (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, (0 : ℝ)) ∈
        φ.source) ∧
      (∀ q, φ (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, 0) = ι q) ∧
      (∀ x ∈ φ.source, (CotangentBundle.liouvilleForm I Λ).contactization.kerDistribution x =
        (D (φ x)).comap (mfderiv _ J φ x).toLinearMap) ∧
      ∀ q, ∃ c : ℝ, 0 < c ∧ ∀ w, σ q (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J φ
          (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, 0) w) =
        c * (CotangentBundle.liouvilleForm I Λ).contactization.val
          (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, 0) ![w] := by
  obtain ⟨W, hιW, α, -, hker, hpos⟩ :=
    hD.exists_opens_isContactForm_pos_smul ι.isEmbedding.isInducing hσ hσ₀ hσD
  have hιW' : ∀ q, ι q ∈ W := fun q ↦ hιW ⟨q, rfl⟩
  let ι' := ι.codRestrict W hιW'
  have hι'_val : ∀ q, (ι' q : M) = ι q := ι.val_codRestrict_apply W hιW'
  -- The restricted embedding is Legendrian for `ker α`.
  have hι' : IsLegendrianImmersion I α.kerDistribution ι' := by
    rw [hker, show (ι' : Λ → W) = fun q ↦ ⟨ι q, hιW' q⟩ from funext fun q ↦ Subtype.ext (hι'_val q)]
    exact hι.codRestrict W hιW'
  have : Nonempty W := ⟨ι' (Classical.arbitrary Λ)⟩
  obtain ⟨φ, hsrc, hval, hφ⟩ := exists_partialDiffeomorph_mpullback_eq_contactization ι' hι'
  -- Read `φ` in `M` through the inclusion of `W`.
  let Ψ := φ.trans (PartialDiffeomorph.subtypeVal J ∞ W this)
  have hΨsrc : Ψ.source = φ.source := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.subtypeVal_source, preimage_univ,
      inter_univ]
  have hdΨ : ∀ x w, mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J Ψ x w =
      mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J φ x w := fun x w ↦ by
    rw [PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_subtypeVal]
    exact Manifold.mfderiv_subtype_val_comp_apply w
  have hΨ : ∀ x, Ψ x = (φ x : M) := fun x ↦ by
    rw [PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_subtypeVal, Function.comp_apply]
  refine ⟨Ψ, fun q ↦ hΨsrc ▸ hsrc q, fun q ↦ ?_, fun x hx ↦ ?_, fun q ↦ ?_⟩
  · rw [hΨ, hval q, hι'_val]
  · rw [hΨsrc] at hx
    ext v
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hdΨ, hΨ, ← congrFun hker (φ x)]
    simp only [SmoothForm.mem_kerDistribution, ← hφ x hx, TauCeti.mpullback_apply_one]
    exact SmoothForm.mem_kerDistribution.symm
  obtain ⟨c, hc, hce⟩ := hpos q (hιW' q)
  refine ⟨c⁻¹, inv_pos.2 hc, fun w ↦ ?_⟩
  have hx := hsrc q
  have key : ∀ y : W, (y : M) = ι q → ∀ v : TangentSpace J y, α.val y ![v] = c * σ q v := by
    rintro ⟨y, hyW⟩ hy v
    dsimp only at hy
    subst hy
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, hce]
    exact (smul_apply (σ q) c v).trans (smul_eq_mul c (σ q v))
  rw [hdΨ, ← hφ _ hx, TauCeti.mpullback_apply_one, key _ (by rw [hval q, hι'_val]),
    ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end SmoothEmbedding

end TauCeti
