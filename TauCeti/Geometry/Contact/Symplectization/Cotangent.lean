/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectization of a contact form inside the cotangent bundle

Let $`\alpha` be a one-form on a manifold $`M`. The map

$`\iota_{\alpha} : \mathbb{R} \times M \to T\cdot M`, $`(t, x) \mapsto e^t \alpha_x`

({forward}`TauCeti.SmoothForm.symplectizationToCotangent` α) puts the symplectization
$`\mathbb{R} \times M` of $`\alpha` into the cotangent bundle, over the identity of $`M`. It is the
case $`\iota = (x \mapsto \alpha_x)` of the map $`(t, y) \mapsto e^t \iota(y)` rescaling a smooth
family $`\iota : N \to T\cdot M` of covectors ({forward}`TauCeti.CotangentBundle.expSMul`). Since
$`\lambda` is linear on fibres, that map pulls $`\lambda` back to the symplectization form of
$`\iota^* \lambda` ({forward}`TauCeti.CotangentBundle.mpullback_expSMul_liouvilleForm`). As
$`\lambda` is tautological, $`\iota_{\alpha}` therefore pulls $`\lambda` back to the symplectization
form $`\theta = e^t \alpha`
({forward}`TauCeti.SmoothForm.mpullback_symplectizationToCotangent_liouvilleForm`), so $`\theta` is
the tautological form $`\theta_{(t, x)}(v) = e^t \alpha_x(d\pi(v))` of the covectors in its image.
Hence it pulls the canonical symplectic form $`\omega = -d\lambda` back to $`-d\theta`, and this is
nondegenerate exactly when $`\alpha` is a contact form
({forward}`TauCeti.SmoothForm.isNondegenerate_mpullback_symplectizationToCotangent_iff`). In
particular, for a contact form $`\alpha` the map $`\iota_{\alpha}` is an immersion whose tangent
images are symplectic subspaces of $`T\cdot M`
({forward}`TauCeti.SmoothForm.IsContactForm.injective_mfderiv_symplectizationToCotangent`,
{forward}`TauCeti.SmoothForm.IsContactForm.hasSymplecticTangentImages_symplectizationToCotangent`).

The image of $`\iota_{\alpha}` is the half $`\{c \alpha_x \mid c > 0\}` of the annihilator line
$`(\ker \alpha)^0 \subset T\cdot M`. The other half is the image of $`\iota_{-\alpha}`, the
symplectization of the oppositely cooriented form; over each point where $`\alpha` does not vanish,
the two images together are exactly the nonzero covectors vanishing on $`\ker \alpha`
({forward}`TauCeti.SmoothForm.mem_range_symplectizationToCotangent_or_neg_iff`). For a nowhere
vanishing $`\alpha`, the map $`\iota_{\alpha}` is injective and the two images are disjoint. Since
both maps are injective, two copies of $`\mathbb{R} \times M` parametrize the punctured annihilator
line of the contact structure $`\ker \alpha` bijectively: this is the trivialization by $`\alpha` of
its punctured dual contact line.

Contactomorphisms act on this picture through their cotangent lifts. Let $`F : M \simeq M'` be a
diffeomorphism with $`F^* \alpha' = f \alpha`. Where $`f > 0`, the cotangent lift of $`F` restricts
to the lift $`(t, x) \mapsto (t - \log f(x), F(x))` of {name}`TauCeti.symplectizationLift`
({forward}`Diffeomorph.cotangent_symplectizationToCotangent`); where $`f < 0`, it sends the positive
half to the negative half, by the lift for $`-\alpha'` and $`-f`
({forward}`Diffeomorph.cotangent_symplectizationToCotangent_of_neg`). Since cotangent lifts preserve
$`\lambda`, these lifts preserve $`\theta`, including for coorientation-reversing contactomorphisms
({name}`TauCeti.SmoothForm.mpullback_symplectizationLift_neg_symplectization`). For a nowhere
vanishing $`\alpha`, they are the only lifts of $`F` of the form
$`(t, x) \mapsto (\varphi(t, x), F(x))` preserving $`\theta`
({name}`TauCeti.SmoothForm.eq_symplectizationLift_of_mpullback_symplectization_eq`).

## Main definitions

* {forward}`TauCeti.CotangentBundle.expSMul` ι: the map $`(t, y) \mapsto e^t \iota(y)` into
  $`T\cdot M`.
* {forward}`TauCeti.SmoothForm.symplectizationToCotangent` α: the map $`(t, x) \mapsto e^t \alpha_x`
  into $`T\cdot M`.

## Main results

* {forward}`TauCeti.CotangentBundle.mpullback_expSMul_liouvilleForm`,
  {forward}`TauCeti.CotangentBundle.mpullback_expSMul_symplecticForm`:
  $`(t, y) \mapsto e^t \iota(y)` pulls $`\lambda` and $`\omega` back to $`e^t \iota^* \lambda` and
  $`d(e^t \iota^* (-\lambda))`.
* {forward}`TauCeti.SmoothForm.mpullback_symplectizationToCotangent_liouvilleForm`:
  $`\iota_{\alpha}^* \lambda = e^t \alpha`.
* {forward}`TauCeti.SmoothForm.mpullback_symplectizationToCotangent_symplecticForm`:
  $`\iota_{\alpha}^* \omega = -d(e^t \alpha)`.
* {forward}`TauCeti.SmoothForm.isNondegenerate_mpullback_symplectizationToCotangent_iff`:
  $`\iota_{\alpha}^* \omega` is nondegenerate exactly when $`\alpha` is a contact form.
* {forward}`TauCeti.SmoothForm.mem_range_symplectizationToCotangent_or_neg_iff`: the images of
  $`\iota_{\alpha}` and $`\iota_{-\alpha}` cover the punctured annihilator line of $`\ker \alpha`.
* {forward}`Diffeomorph.cotangent_symplectizationToCotangent`,
  {forward}`Diffeomorph.cotangent_symplectizationToCotangent_of_neg`: cotangent lifts of
  contactomorphisms restrict to the lifts of the symplectizations, on either half.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1 and Appendix B (the symplectization as the annihilator of the contact structure in
  the cotangent bundle).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Springer, 1989,
  Appendix 4 (contact structures, and the symplectification of a contact manifold).
-/

public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Radial rescaling of a family of covectors -/

namespace CotangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {ι : N → CotangentBundle I M}

/-- The map $`(t, y) \mapsto e^t \iota(y)` from $`\mathbb{R} \times N` to the cotangent bundle,
rescaling a family {lean}`ι` of covectors by $`e^t` without moving their base points. -/
def expSMul (ι : N → CotangentBundle I M) (p : ℝ × N) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) (ι p.2).proj (Real.exp p.1 • (ι p.2).snd)

omit [IsManifold I ∞ M] [TopologicalSpace N] [IsManifold J ∞ N] in
/-- The covector $`e^t \iota(y)` is $`e^t` times $`\iota(y)`, over the same base point. -/
@[simp]
theorem expSMul_apply (ι : N → CotangentBundle I M) (p : ℝ × N) :
    expSMul ι p = TotalSpace.mk' (E →L[ℝ] ℝ) (ι p.2).proj (Real.exp p.1 • (ι p.2).snd) :=
  (rfl)

omit [IsManifold J ∞ N] in
/-- The map $`(t, y) \mapsto e^t \iota(y)` is smooth when {lean}`ι` is. -/
theorem contMDiff_expSMul (hι : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ι) :
    ContMDiff (𝓘(ℝ).prod J) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (expSMul ι) :=
  (Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul_totalSpace (hι.comp contMDiff_snd)

/-- The map $`(t, y) \mapsto e^t \iota(y)` pulls the Liouville form back to the symplectization form
of $`\iota^* \lambda`. -/
theorem mpullback_expSMul_liouvilleForm (hι : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ι) :
    SmoothForm.mpullback (expSMul ι) (contMDiff_expSMul hι) (liouvilleForm I M) =
      (SmoothForm.mpullback ι hι (liouvilleForm I M)).symplectization := by
  apply Subtype.ext
  funext p
  -- `expSMul ι p` is `eᵗ` times the covector `ι p.2`, over the same base point.
  rw [mpullback_liouvilleForm_apply_of_eq_smul (contMDiff_expSMul hι) (hι.comp contMDiff_snd)
    (fun p : ℝ × N ↦ Real.exp p.1) (fun _ ↦ rfl) p, SmoothForm.coe_symplectization,
    SmoothForm.mpullback_mpullback]

/-- The map $`(t, y) \mapsto e^t \iota(y)` pulls $`-\lambda` back to the symplectization form of
$`\iota^* (-\lambda)`. -/
theorem mpullback_expSMul_neg_liouvilleForm
    (hι : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ι) :
    SmoothForm.mpullback (expSMul ι) (contMDiff_expSMul hι) (-liouvilleForm I M) =
      (SmoothForm.mpullback ι hι (-liouvilleForm I M)).symplectization := by
  rw [map_neg, map_neg, mpullback_expSMul_liouvilleForm, SmoothForm.symplectization_neg]

/-- The map $`(t, y) \mapsto e^t \iota(y)` pulls $`\omega = -d\lambda` back to the exterior
derivative of the symplectization form of $`\iota^* (-\lambda)`. -/
theorem mpullback_expSMul_symplecticForm (hι : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ι) :
    SmoothForm.mpullback (expSMul ι) (contMDiff_expSMul hι) (symplecticForm I M) =
      mextDerivₗ (𝓘(ℝ).prod J) 1
        (SmoothForm.mpullback ι hι (-liouvilleForm I M)).symplectization := by
  rw [symplecticForm_eq_neg_mextDerivₗ, ← map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_expSMul_neg_liouvilleForm]

/-- The map $`(t, y) \mapsto e^t \iota(y)` pulls $`-\omega = d\lambda` back to the exterior
derivative of the symplectization form of $`\iota^* \lambda`. -/
theorem mpullback_expSMul_neg_symplecticForm
    (hι : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ι) :
    SmoothForm.mpullback (expSMul ι) (contMDiff_expSMul hι) (-symplecticForm I M) =
      mextDerivₗ (𝓘(ℝ).prod J) 1
        (SmoothForm.mpullback ι hι (liouvilleForm I M)).symplectization := by
  rw [symplecticForm_eq_neg_mextDerivₗ, neg_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_expSMul_liouvilleForm]

end CotangentBundle

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The map $`(t, x) \mapsto e^t \alpha_x` from the symplectization $`\mathbb{R} \times M` of a
one-form {lean}`α` to the cotangent bundle $`T\cdot M`. It lies over the projection to {lean}`M`,
and pulls the Liouville form of $`T\cdot M` back to the symplectization form $`e^t \alpha`
({forward}`TauCeti.SmoothForm.mpullback_symplectizationToCotangent_liouvilleForm`). -/
def symplectizationToCotangent (α : SmoothForm I M ℝ 1) (p : ℝ × M) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) p.2 (Real.exp p.1 • degreeOneEquiv α p.2)

/-- The map $`(t, x) \mapsto e^t \alpha_x` rescales the section $`x \mapsto \alpha_x` of the
cotangent bundle by $`e^t`. -/
theorem symplectizationToCotangent_eq_expSMul (α : SmoothForm I M ℝ 1) :
    α.symplectizationToCotangent =
      CotangentBundle.expSMul fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x) :=
  (rfl)

/-- The covector $`e^t \alpha_x` lies over $`x`. -/
@[simp]
theorem proj_symplectizationToCotangent (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    (α.symplectizationToCotangent p).proj = p.2 :=
  (rfl)

/-- The covector $`e^t \alpha_x` evaluates a tangent vector {lean}`v` to $`e^t \alpha_x(v)`. -/
@[simp]
theorem symplectizationToCotangent_snd_apply (α : SmoothForm I M ℝ 1) (p : ℝ × M)
    (v : TangentSpace I p.2) :
    (α.symplectizationToCotangent p).snd v = Real.exp p.1 * α.val p.2 ![v] := by
  rw [symplectizationToCotangent, smul_apply, degreeOneEquiv_apply_apply_vec,
    smul_eq_mul]

/-- The map $`(t, x) \mapsto e^t \alpha_x` is smooth. -/
theorem contMDiff_symplectizationToCotangent (α : SmoothForm I M ℝ 1) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ α.symplectizationToCotangent := by
  rw [symplectizationToCotangent_eq_expSMul]
  exact CotangentBundle.contMDiff_expSMul (degreeOneEquiv α).contMDiff

/-- *The symplectization form is tautological.* The map $`(t, x) \mapsto e^t \alpha_x` pulls the
Liouville form of $`T\cdot M` back to the symplectization form $`e^t \alpha` of {lean}`α`. -/
@[simp]
theorem mpullback_symplectizationToCotangent_liouvilleForm (α : SmoothForm I M ℝ 1) :
    mpullback α.symplectizationToCotangent α.contMDiff_symplectizationToCotangent
        (CotangentBundle.liouvilleForm I M) =
      α.symplectization := by
  -- `(t, x) ↦ eᵗ α_x` rescales the section of `α`, along which `λ` pulls back to `α`.
  simp only [symplectizationToCotangent_eq_expSMul, CotangentBundle.mpullback_expSMul_liouvilleForm
    (degreeOneEquiv α).contMDiff, CotangentBundle.mpullback_liouvilleForm]

/-- The map $`(t, x) \mapsto e^t \alpha_x` pulls the canonical symplectic form $`\omega = -d\lambda`
of $`T\cdot M` back to $`-d(e^t \alpha)`. -/
theorem mpullback_symplectizationToCotangent_symplecticForm (α : SmoothForm I M ℝ 1) :
    mpullback α.symplectizationToCotangent α.contMDiff_symplectizationToCotangent
        (CotangentBundle.symplecticForm I M) =
      -mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization := by
  rw [CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, map_neg, ← mextDerivₗ_mpullback,
    mpullback_symplectizationToCotangent_liouvilleForm]

/-- The map $`(t, x) \mapsto e^t \alpha_x` pulls the canonical symplectic form of $`T\cdot M` back
to a nondegenerate form exactly when {lean}`α` is a contact form. -/
theorem isNondegenerate_mpullback_symplectizationToCotangent_iff {α : SmoothForm I M ℝ 1} :
    SmoothTwoForm.IsNondegenerate
        (mpullback α.symplectizationToCotangent α.contMDiff_symplectizationToCotangent
          (CotangentBundle.symplecticForm I M)) ↔
      α.IsContactForm := by
  rw [mpullback_symplectizationToCotangent_symplecticForm,
    ← isNondegenerate_mextDerivₗ_symplectization_iff]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- The map $`(t, x) \mapsto e^t \alpha_x` pulls the canonical symplectic form of $`T\cdot M` back
to a symplectic form exactly when {lean}`α` is a contact form. -/
theorem isSymplectic_mpullback_symplectizationToCotangent_iff {α : SmoothForm I M ℝ 1} :
    SmoothTwoForm.IsSymplectic
        (mpullback α.symplectizationToCotangent α.contMDiff_symplectizationToCotangent
          (CotangentBundle.symplecticForm I M)) ↔
      α.IsContactForm := by
  rw [mpullback_symplectizationToCotangent_symplecticForm, SmoothTwoForm.isSymplectic_neg_iff,
    isSymplectic_mextDerivₗ_symplectization_iff]

/-- For a contact form {lean}`α`, the map $`(t, x) \mapsto e^t \alpha_x` is an immersion. -/
theorem IsContactForm.injective_mfderiv_symplectizationToCotangent {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (p : ℝ × M) :
    Function.Injective
      (mfderiv (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α.symplectizationToCotangent p) :=
  ((CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.isNondegenerate_mpullback_iff
    α.contMDiff_symplectizationToCotangent).1
      (isNondegenerate_mpullback_symplectizationToCotangent_iff.2 hα)).2 p

/-- For a contact form {lean}`α`, the tangent images of the map $`(t, x) \mapsto e^t \alpha_x` are
symplectic subspaces of the tangent spaces of $`T\cdot M`. -/
theorem IsContactForm.hasSymplecticTangentImages_symplectizationToCotangent
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.HasSymplecticTangentImages
      (𝓘(ℝ).prod I) α.symplectizationToCotangent :=
  ((CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.isNondegenerate_mpullback_iff
    α.contMDiff_symplectizationToCotangent).1
      (isNondegenerate_mpullback_symplectizationToCotangent_iff.2 hα)).1

/-! ### The two halves of the annihilator line -/

/-- For a nowhere vanishing one-form {lean}`α`, the map $`(t, x) \mapsto e^t \alpha_x` is injective.
-/
theorem symplectizationToCotangent_injective {α : SmoothForm I M ℝ 1} (hα : ∀ x, α.val x ≠ 0) :
    Function.Injective α.symplectizationToCotangent := by
  rintro ⟨t, x⟩ ⟨s, y⟩ h
  obtain rfl : x = y := congrArg TotalSpace.proj h
  obtain ⟨v, hv⟩ := RoughForm.exists_apply_ne_zero (hα x)
  have hv' := congrArg (fun z : CotangentBundle I M ↦ z.snd v) h
  simp only [symplectizationToCotangent_snd_apply] at hv'
  rw [mul_left_inj' hv, Real.exp_eq_exp] at hv'
  rw [hv']

/-- A covector lies in the image of $`(t, x) \mapsto e^t \alpha_x` exactly when it is a positive
multiple of the value of {lean}`α` at its base point. -/
theorem mem_range_symplectizationToCotangent_iff {α : SmoothForm I M ℝ 1}
    {z : CotangentBundle I M} :
    z ∈ Set.range α.symplectizationToCotangent ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v, z.snd v = c * α.val z.proj ![v] := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨Real.exp p.1, Real.exp_pos _, symplectizationToCotangent_snd_apply α p⟩
  · rintro ⟨c, hc, hz⟩
    refine ⟨(Real.log c, z.proj), CotangentBundle.ext rfl fun v ↦ ?_⟩
    exact (symplectizationToCotangent_snd_apply α _ v).trans
      (by rw [Real.exp_log hc]; exact (hz v).symm)

/-- A covector lies in the image of $`(t, x) \mapsto e^t \alpha_x` or in that of
$`(t, x) \mapsto e^t (-\alpha)_x` exactly when it is a nonzero multiple of the value of {lean}`α` at
its base point. -/
private theorem mem_range_or_neg_iff_exists_ne_zero {α : SmoothForm I M ℝ 1}
    {z : CotangentBundle I M} :
    z ∈ Set.range α.symplectizationToCotangent ∨ z ∈ Set.range (-α).symplectizationToCotangent ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ v, z.snd v = c * α.val z.proj ![v] := by
  simp only [mem_range_symplectizationToCotangent_iff]
  constructor
  · rintro (⟨c, hc, hz⟩ | ⟨c, hc, hz⟩)
    · exact ⟨c, hc.ne', hz⟩
    · exact ⟨-c, neg_ne_zero.2 hc.ne', fun v ↦ by simp [hz]⟩
  · rintro ⟨c, hc, hz⟩
    rcases hc.lt_or_gt with hc | hc
    · exact Or.inr ⟨-c, neg_pos.2 hc, fun v ↦ by simp [hz]⟩
    · exact Or.inl ⟨c, hc, hz⟩

/-- For a nowhere vanishing one-form {lean}`α`, the images of $`(t, x) \mapsto e^t \alpha_x` and of
$`(t, x) \mapsto e^t (-\alpha)_x` are disjoint. -/
theorem disjoint_range_symplectizationToCotangent_neg {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, α.val x ≠ 0) :
    Disjoint (Set.range α.symplectizationToCotangent)
      (Set.range (-α).symplectizationToCotangent) := by
  refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
  obtain ⟨c, hc, hzc⟩ := mem_range_symplectizationToCotangent_iff.1 hz
  obtain ⟨d, hd, hzd⟩ := mem_range_symplectizationToCotangent_iff.1 hz'
  obtain ⟨v, hv⟩ := RoughForm.exists_apply_ne_zero (hα z.proj)
  have h : (c + d) * α.val z.proj ![v] = 0 := by
    have h := (hzc v).symm.trans (hzd v)
    simp only [NegMemClass.coe_neg, Pi.neg_apply, FunLike.coe_neg] at h
    linear_combination h
  exact (mul_ne_zero (add_pos hc hd).ne' hv) h

/-- *The punctured annihilator line.* At a point where a one-form {lean}`α` does not vanish, the
images of $`(t, x) \mapsto e^t \alpha_x` and of $`(t, x) \mapsto e^t (-\alpha)_x` together consist
exactly of the nonzero covectors vanishing on $`\ker \alpha`. -/
theorem mem_range_symplectizationToCotangent_or_neg_iff {α : SmoothForm I M ℝ 1}
    {z : CotangentBundle I M} (hα : α.val z.proj ≠ 0) :
    z ∈ Set.range α.symplectizationToCotangent ∨ z ∈ Set.range (-α).symplectizationToCotangent ↔
      z.snd ≠ 0 ∧ ∀ v, α.val z.proj ![v] = 0 → z.snd v = 0 := by
  rw [mem_range_or_neg_iff_exists_ne_zero]
  constructor
  · rintro ⟨c, hc, hz⟩
    obtain ⟨v₀, hv₀⟩ := RoughForm.exists_apply_ne_zero hα
    refine ⟨fun h0 ↦ ?_, fun v hv ↦ by rw [hz, hv, mul_zero]⟩
    have := hz v₀
    rw [h0, zero_apply] at this
    exact mul_ne_zero hc hv₀ this.symm
  · rintro ⟨hz0, hz⟩
    -- A functional vanishing on `ker α` is a multiple of `α`.
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (Module.Dual.mem_span_singleton_of_ker_le_ker (f := RoughForm.eval α.val z.proj)
        (g := (z.snd : TangentSpace I z.proj →ₗ[ℝ] ℝ)) fun v hv ↦ hz v (by simpa using hv))
    have hzc (v : TangentSpace I z.proj) : z.snd v = c * α.val z.proj ![v] := by
      simpa using (LinearMap.congr_fun hc v).symm
    refine ⟨c, fun h0 ↦ hz0 (ContinuousLinearMap.ext fun v ↦ ?_), hzc⟩
    rw [hzc, h0, zero_mul, zero_apply]

end SmoothForm

end TauCeti

/-! ### Cotangent lifts of contactomorphisms -/

namespace Diffeomorph

open TauCeti

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {F : M ≃ₘ⟮I, I'⟯ M'} {f : M → ℝ} {α : SmoothForm I M ℝ 1} {α' : SmoothForm I' M' ℝ 1}

/-- If a diffeomorphism {lean}`F` pulls {lean}`α'` back to $`f \alpha`, then $`f(x)` times the image
of the covector $`e^t \alpha_x` under the cotangent lift of {lean}`F` is $`e^t \alpha'_{F x}`. -/
private theorem cotangent_symplectizationToCotangent_snd_apply
    (hα : ∀ x, (SmoothForm.mpullback F F.contMDiff α').val x = f x • α.val x) (p : ℝ × M)
    (w : TangentSpace I' (F p.2)) :
    f p.2 * (F.cotangent (α.symplectizationToCotangent p)).snd w =
      Real.exp p.1 * α'.val (F p.2) ![w] := by
  set u := mfderiv I' I F.symm (F p.2) w
  have hvec : (fun i ↦ mfderiv I I' F p.2 (![u] i)) = ![w] := by
    ext i
    fin_cases i
    exact F.mfderiv_apply_mfderiv_symm_apply (by simp) p.2 w
  have h : α'.val (F p.2) ![w] = f p.2 * α.val p.2 ![u] := by
    rw [← hvec]
    have h' := congrArg (fun A ↦ A ![u]) (hα p.2)
    simp only [SmoothForm.mpullback_apply, _root_.smul_apply, smul_eq_mul] at h'
    exact h'
  rw [h]
  refine (congrArg (f p.2 * ·) ((cotangent_snd_apply F _ w).trans
    (SmoothForm.symplectizationToCotangent_snd_apply α p u))).trans ?_
  ring

/-- *Cotangent lifts of contactomorphisms, positive case.* If a diffeomorphism {lean}`F` pulls
{lean}`α'` back to $`f \alpha` and {lean}`f` is positive at the base point $`x` of $`p = (t, x)`,
the cotangent lift of {lean}`F` sends $`e^t \alpha_x` to $`e^{t - \log f(x)} \alpha'_{F x}`: on the
image of $`(t, x) \mapsto e^t \alpha_x` it is the lift $`(t, x) \mapsto (t - \log f(x), F(x))` of
the symplectizations. -/
theorem cotangent_symplectizationToCotangent
    (hα : ∀ x, (SmoothForm.mpullback F F.contMDiff α').val x = f x • α.val x) {p : ℝ × M}
    (hp : 0 < f p.2) :
    F.cotangent (α.symplectizationToCotangent p) =
      α'.symplectizationToCotangent (symplectizationLift F f p) := by
  refine CotangentBundle.ext (by simp) fun w ↦ ?_
  have h := cotangent_symplectizationToCotangent_snd_apply hα p w
  refine Eq.trans ?_ (SmoothForm.symplectizationToCotangent_snd_apply α' _ w).symm
  rw [symplectizationLift_apply, Real.exp_sub, Real.exp_log hp, div_mul_eq_mul_div,
    eq_div_iff hp.ne', mul_comm]
  exact h

/-- *Cotangent lifts of contactomorphisms, negative case.* If a diffeomorphism {lean}`F` pulls
{lean}`α'` back to $`f \alpha` and {lean}`f` is negative at the base point $`x` of $`p = (t, x)`,
the cotangent lift of {lean}`F` sends $`e^t \alpha_x` to $`e^{t - \log(-f(x))} (-\alpha')_{F x}`: it
carries the image of $`(t, x) \mapsto e^t \alpha_x` to the image of
$`(t, x) \mapsto e^t (-\alpha')_x` by the lift $`(t, x) \mapsto (t - \log(-f(x)), F(x))`. -/
theorem cotangent_symplectizationToCotangent_of_neg
    (hα : ∀ x, (SmoothForm.mpullback F F.contMDiff α').val x = f x • α.val x) {p : ℝ × M}
    (hp : f p.2 < 0) :
    F.cotangent (α.symplectizationToCotangent p) =
      (-α').symplectizationToCotangent (symplectizationLift F (-f) p) :=
  cotangent_symplectizationToCotangent
    (fun x ↦ SmoothForm.mpullback_neg_apply_eq_neg_smul (hα x))
    (neg_pos.2 hp)

end Diffeomorph
