/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ContactType
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Radial identification of unit cosphere bundles

Let $`h : M \to N` be a smooth diffeomorphism between Riemannian manifolds without boundary. Its
cotangent lift $`T\cdot h` sends a nonzero covector to a nonzero covector, but in general does not
preserve the norms of covectors. Rescaling each lifted covector to norm one gives the *radial
identification* of the unit cosphere bundles

$`\rho_h : S\cdot M \to S\cdot N`, $`\rho_h(z) = T\cdot h(z) / \|T\cdot h(z)\|`

({forward}`Diffeomorph.cosphereRadial` applied to $`h`). It is a smooth diffeomorphism, with inverse
$`\rho_{h^{-1}}` ({forward}`Diffeomorph.cosphereRadial_symm`), and it is functorial in $`h`
({forward}`Diffeomorph.cosphereRadial_trans`), because $`T\cdot h` is linear on fibres and
normalization only depends on the ray of a covector. The case of two metrics $`g_0` and $`g_1` on
one manifold $`M` is $`h = \operatorname{diffeomorphWithMetric}(g_0, g_1, \infty)`, the identity of
$`M` between the copies of $`M` carrying the two metrics: then $`\rho_h(p) = p / \|p\|_{g_1}` on
covectors of $`g_0`-norm one.

The cosphere bundles carry the two contact forms $`\alpha_g = \lambda|_{S^*}` and
$`\alpha_b = -\lambda|_{S^*}` of opposite coorientations
({name}`TauCeti.CotangentBundle.isContactForm_mpullback_liouvilleForm_cosphereBundle`). Since
$`T\cdot h` preserves the Liouville form $`\lambda` and dividing a covector by $`r` divides
$`\lambda` by $`r`, the radial identification pulls each of them back to a positive multiple of the
corresponding form:

$`\rho_h^* \alpha_g = \|T\cdot h(z)\|^{-1} \cdot \alpha_g`,
$`\rho_h^* \alpha_b = \|T\cdot h(z)\|^{-1} \cdot \alpha_b`

({forward}`Diffeomorph.mpullback_cosphereRadial_liouvilleForm_apply`,
{forward}`Diffeomorph.mpullback_cosphereRadial_neg_liouvilleForm_apply`). Consequently $`\rho_h`
carries the contact hyperplanes of $`S\cdot M` onto those of $`S\cdot N`
({forward}`Diffeomorph.kerDistribution_mpullback_cosphereRadial_liouvilleForm`) and preserves both
coorientations: a tangent vector is on the positive side of $`\alpha_g` exactly when its image is
({forward}`Diffeomorph.pos_mpullback_cosphereRadial_liouvilleForm_iff`), and likewise for
$`\alpha_b`.

So $`\rho_h` is a coorientation-preserving contactomorphism for both forms
({forward}`Diffeomorph.preservesCoorientation_cosphereRadial_liouvilleForm`,
{forward}`Diffeomorph.preservesCoorientation_cosphereRadial_neg_liouvilleForm`). The contact
structure $`D` of $`S\cdot M` is the pullback of the contact structure $`D'` of $`S\cdot N` along
$`\rho_h` ({forward}`Diffeomorph.comap_mfderiv_cosphereRadial_kerDistribution`), so the differential
of $`\rho_h` induces isomorphisms of contact lines $`TS\cdot M / D \simeq TS\cdot N / D'`. A
coorientation of a contact structure is an orientation of its contact line, and these isomorphisms
carry the orientation of the contact line of $`S\cdot M` defined by $`\alpha_g` to that of
$`S\cdot N` defined by $`\alpha_g`, and likewise for $`\alpha_b`
({forward}`Diffeomorph.pullbackQuotientOrientation_cosphereRadial_liouvilleForm`,
{forward}`Diffeomorph.pullbackQuotientOrientation_cosphereRadial_neg_liouvilleForm`).

## Main definitions

* {forward}`Diffeomorph.cosphereRadial` applied to $`h`: the radial identification
  $`S\cdot M \simeq S\cdot N` of a diffeomorphism.

## Main results

* {forward}`Diffeomorph.coe_cosphereRadial_apply`, {forward}`Diffeomorph.cosphereRadial_symm`,
  {forward}`Diffeomorph.cosphereRadial_refl`, {forward}`Diffeomorph.cosphereRadial_trans`: the
  formula, the inverse and functoriality.
* {forward}`Diffeomorph.mpullback_cosphereRadial_liouvilleForm_apply` and
  {forward}`Diffeomorph.mpullback_cosphereRadial_neg_liouvilleForm_apply`: the pullbacks of
  $`\alpha_g` and $`\alpha_b`.
* {forward}`Diffeomorph.kerDistribution_mpullback_cosphereRadial_liouvilleForm`: preservation of the
  contact hyperplanes.
* {forward}`Diffeomorph.pos_mpullback_cosphereRadial_liouvilleForm_iff` and
  {forward}`Diffeomorph.pos_mpullback_cosphereRadial_neg_liouvilleForm_iff`: preservation of the
  coorientations.
* {forward}`Diffeomorph.preservesCoorientation_cosphereRadial_liouvilleForm` and
  {forward}`Diffeomorph.preservesCoorientation_cosphereRadial_neg_liouvilleForm`: $`\rho_h` is a
  coorientation-preserving contactomorphism.
* {forward}`Diffeomorph.pullbackQuotientOrientation_cosphereRadial_liouvilleForm` and
  {forward}`Diffeomorph.pullbackQuotientOrientation_cosphereRadial_neg_liouvilleForm`: preservation
  of the contact line and of its orientations defined by $`\alpha_g` and $`\alpha_b`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 (the space of cooriented contact elements, which does not depend on a
  metric).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (the unit cotangent bundle as a hypersurface of contact type).
-/

public section

noncomputable section

open Bundle Module TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section Map

variable [IsManifold I 2 M] [IsManifold J 2 N]

/-- Normalizing before a cotangent lift does not change the normalized lift, since the lift is
linear on fibres. -/
private theorem normalize_cotangent_normalize (h : M ≃ₘ⟮I, J⟯ N) {q : CotangentBundle I M}
    (hq : q.snd ≠ 0) : normalize (h.cotangent (normalize q)) = normalize (h.cotangent q) := by
  rw [normalize_eq_mk_smul q, cotangent_mk_smul,
    normalize_mk_smul_of_pos (h.cotangent q) (c := ‖q.snd‖⁻¹)
      (inv_pos.2 ((norm_pos_iff (a := q.snd)).2 hq))]

/-- The cotangent lift of a covector of norm one, normalized to norm one. -/
private def cosphereRadialMap (h : M ≃ₘ⟮I, J⟯ N) (z : cosphereBundle I M) : cosphereBundle J N :=
  ⟨normalize (h.cotangent z.val), norm_snd_normalize
    ((h.cotangent_snd_eq_zero_iff).not.2 (snd_ne_zero_of_mem_cosphereBundle z.property))⟩

private theorem coe_cosphereRadialMap (h : M ≃ₘ⟮I, J⟯ N) (z : cosphereBundle I M) :
    (cosphereRadialMap h z : CotangentBundle J N) = normalize (h.cotangent z.val) :=
  (rfl)

private theorem cosphereRadialMap_symm_cosphereRadialMap (h : M ≃ₘ⟮I, J⟯ N)
    (z : cosphereBundle I M) : cosphereRadialMap h.symm (cosphereRadialMap h z) = z := by
  have hz : (h.cotangent z.val).snd ≠ 0 :=
    (h.cotangent_snd_eq_zero_iff).not.2 (snd_ne_zero_of_mem_cosphereBundle z.property)
  apply Subtype.ext
  -- Lifting back the normalized covector gives a positive multiple of `z`, by fibre linearity.
  rw [coe_cosphereRadialMap, coe_cosphereRadialMap, normalize_cotangent_normalize _ hz,
    ← cotangent_symm, symm_apply_apply, normalize_eq_self_of_norm_eq_one z.property]

/-- The scale $`\|T\cdot h(z)\|^{-1}` of the radial identification is positive. -/
private theorem inv_norm_cotangent_snd_pos (h : M ≃ₘ⟮I, J⟯ N) (z : cosphereBundle I M) :
    0 < ‖(h.cotangent z.val).snd‖⁻¹ :=
  inv_pos.2 ((norm_pos_iff (a := (h.cotangent z.val).snd)).2
    ((h.cotangent_snd_eq_zero_iff).not.2 (snd_ne_zero_of_mem_cosphereBundle z.property)))

end Map

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private theorem contMDiff_cosphereRadialMap (h : M ≃ₘ⟮I, J⟯ N) :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (F × (F →L[ℝ] ℝ)) - 1) → ℝ) ∞ (cosphereRadialMap h) :=
  contMDiff_normalize_cosphereBundle
    (h.cotangent.contMDiff.comp isSmoothEmbedding_coe_cosphereBundle.contMDiff)
    fun z ↦ (h.cotangent_snd_eq_zero_iff).not.2 (snd_ne_zero_of_mem_cosphereBundle z.property)

/-- The *radial identification* of the unit cosphere bundles of Riemannian manifolds along a smooth
diffeomorphism $`h : M \to N`: it sends a unit covector $`z` to $`T\cdot h(z) / \|T\cdot h(z)\|`,
the unit covector on the ray of its cotangent lift. -/
def cosphereRadial (h : M ≃ₘ⟮I, J⟯ N) :
    cosphereBundle I M ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ (F × (F →L[ℝ] ℝ)) - 1) → ℝ)⟯ cosphereBundle J N where
  toFun := cosphereRadialMap h
  invFun := cosphereRadialMap h.symm
  left_inv := cosphereRadialMap_symm_cosphereRadialMap h
  -- `h.symm.symm` is `h` up to structure eta, so this is the left inverse law for `h.symm`.
  right_inv := cosphereRadialMap_symm_cosphereRadialMap h.symm
  contMDiff_toFun := contMDiff_cosphereRadialMap h
  contMDiff_invFun := contMDiff_cosphereRadialMap h.symm

private theorem coe_cosphereRadial_eq_normalize (h : M ≃ₘ⟮I, J⟯ N) (z : cosphereBundle I M) :
    (h.cosphereRadial z : CotangentBundle J N) = normalize (h.cotangent z.val) :=
  (rfl)

/-- The radial identification divides the cotangent lift of a unit covector by its norm. -/
theorem coe_cosphereRadial_apply (h : M ≃ₘ⟮I, J⟯ N) (z : cosphereBundle I M) :
    (h.cosphereRadial z : CotangentBundle J N) =
      TotalSpace.mk' (F →L[ℝ] ℝ) (h z.val.proj) (‖(h.cotangent z.val).snd‖⁻¹ •
          (h.cotangent z.val).snd) := by
  rw [coe_cosphereRadial_eq_normalize, normalize_eq_mk_smul]
  exact CotangentBundle.ext (proj_cotangent h z.val) fun _ ↦ rfl

/-- The radial identification covers the diffeomorphism of the bases. -/
@[simp]
theorem proj_cosphereRadial (h : M ≃ₘ⟮I, J⟯ N) (z : cosphereBundle I M) :
    (h.cosphereRadial z).val.proj = h z.val.proj := by
  rw [coe_cosphereRadial_eq_normalize, proj_normalize, proj_cotangent]

/-- The inverse of the radial identification along {lean}`h` is the radial identification along the
inverse of {lean}`h`. -/
@[simp]
theorem cosphereRadial_symm (h : M ≃ₘ⟮I, J⟯ N) :
    h.cosphereRadial.symm = h.symm.cosphereRadial :=
  Diffeomorph.ext fun _ ↦ rfl

/-- The radial identification along the identity is the identity. -/
@[simp]
theorem cosphereRadial_refl :
    (Diffeomorph.refl I M ∞).cosphereRadial =
      Diffeomorph.refl 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) (cosphereBundle I M) ∞ :=
  Diffeomorph.ext fun z ↦ Subtype.ext <| by
    simpa [coe_cosphereRadial_eq_normalize] using normalize_eq_self_of_norm_eq_one z.property

/-- Radial identification is functorial: along a composite it is the composite of the radial
identifications. -/
@[simp]
theorem cosphereRadial_trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    [K.Boundaryless] {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    [RiemannianBundle (fun y : P ↦ TangentSpace K y)]
    [IsContMDiffRiemannianBundle K ∞ G (fun y : P ↦ TangentSpace K y)]
    (h : M ≃ₘ⟮I, J⟯ N) (g : N ≃ₘ⟮J, K⟯ P) :
    (h.trans g).cosphereRadial = h.cosphereRadial.trans g.cosphereRadial :=
  Diffeomorph.ext fun z ↦ Subtype.ext <| by
    simp only [Diffeomorph.coe_trans, Function.comp_apply, coe_cosphereRadial_eq_normalize]
    rw [normalize_cotangent_normalize _
      ((h.cotangent_snd_eq_zero_iff).not.2 (snd_ne_zero_of_mem_cosphereBundle z.property))]
    simp

section CotangentCoe

omit [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [FiniteDimensional ℝ F] [J.Boundaryless]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The cotangent lift restricted to the unit cosphere bundle, as a smooth map. -/
private theorem contMDiff_cotangent_coe (h : M ≃ₘ⟮I, J⟯ N) :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      fun y : cosphereBundle I M ↦ h.cotangent y.val :=
  h.cotangent.contMDiff.comp isSmoothEmbedding_coe_cosphereBundle.contMDiff

/-- The Liouville form of $`T\cdot N` pulled back to $`S\cdot M` along the cotangent lift is the
Liouville form of $`T\cdot M` restricted to $`S\cdot M`. -/
private theorem mpullback_cotangent_coe_liouvilleForm (h : M ≃ₘ⟮I, J⟯ N) :
    SmoothForm.mpullback _ (contMDiff_cotangent_coe h) (liouvilleForm J N) =
      SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M) := by
  have hcomp := LinearMap.congr_fun (SmoothForm.mpullback_comp Subtype.val h.cotangent
    isSmoothEmbedding_coe_cosphereBundle.contMDiff h.cotangent.contMDiff) (liouvilleForm J N)
  rw [LinearMap.comp_apply, mpullback_cotangent_liouvilleForm] at hcomp
  exact hcomp

end CotangentCoe

/-- The Liouville form of $`T\cdot N` pulled back to $`S\cdot M` along the radial identification,
read in $`T\cdot N`, is the pullback along the cotangent lift rescaled by $`\|T\cdot h(z)\|^{-1}`.
-/
private theorem mpullback_coe_comp_cosphereRadial_liouvilleForm_apply (h : M ≃ₘ⟮I, J⟯ N)
    (z : cosphereBundle I M) :
    (SmoothForm.mpullback (Subtype.val ∘ h.cosphereRadial)
        ((isSmoothEmbedding_coe_cosphereBundle (I := J) (M := N)).contMDiff.comp
          h.cosphereRadial.contMDiff) (liouvilleForm J N)).val z =
      ‖(h.cotangent z.val).snd‖⁻¹ •
        (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).val z := by
  rw [← mpullback_cotangent_coe_liouvilleForm h]
  exact mpullback_liouvilleForm_apply_of_eq_smul _ (contMDiff_cotangent_coe h)
    (fun y ↦ ‖(h.cotangent y.val).snd‖⁻¹)
    (fun y ↦ (coe_cosphereRadial_eq_normalize h y).trans (normalize_eq_mk_smul _)) z

/-- *The radial identification rescales the contact form $`\lambda|_{S^*}`.* It pulls the
restriction of the Liouville form of $`T\cdot N` to $`S\cdot N` back to the restriction of the
Liouville form of $`T\cdot M` to $`S\cdot M`, multiplied by the positive function
$`\|T\cdot h(z)\|^{-1}`. -/
theorem mpullback_cosphereRadial_liouvilleForm_apply (h : M ≃ₘ⟮I, J⟯ N)
    (z : cosphereBundle I M) :
    (SmoothForm.mpullback h.cosphereRadial h.cosphereRadial.contMDiff
        (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N))).val z =
      ‖(h.cotangent z.val).snd‖⁻¹ •
        (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).val z := by
  rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  exact mpullback_coe_comp_cosphereRadial_liouvilleForm_apply h z

/-- *The radial identification rescales the contact form $`-\lambda|_{S^*}`* by the same positive
function $`\|T\cdot h(z)\|^{-1}`. -/
theorem mpullback_cosphereRadial_neg_liouvilleForm_apply (h : M ≃ₘ⟮I, J⟯ N)
    (z : cosphereBundle I M) :
    (SmoothForm.mpullback h.cosphereRadial h.cosphereRadial.contMDiff
        (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm J N))).val z =
      ‖(h.cotangent z.val).snd‖⁻¹ •
        (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).val z := by
  simp only [map_neg]
  exact (congrArg Neg.neg (mpullback_cosphereRadial_liouvilleForm_apply h z)).trans
    (smul_neg _ _).symm

/-- *The radial identification preserves the contact hyperplanes.* The pullback of
$`\lambda|_{S\cdot N}` along $`\rho_h` has the same kernel as $`\lambda|_{S\cdot M}`, so the
differential of $`\rho_h` carries the contact hyperplanes of $`S\cdot M` onto those of $`S\cdot N`
({name}`TauCeti.SmoothForm.kerDistribution_mpullback`). The hyperplanes of $`-\lambda|_{S^*}` are
the same. -/
theorem kerDistribution_mpullback_cosphereRadial_liouvilleForm (h : M ≃ₘ⟮I, J⟯ N) :
    (SmoothForm.mpullback h.cosphereRadial h.cosphereRadial.contMDiff
        (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N))).kerDistribution =
      (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).kerDistribution :=
  SmoothForm.kerDistribution_of_eq_smul (fun z ↦ (inv_norm_cotangent_snd_pos h z).ne')
    (mpullback_cosphereRadial_liouvilleForm_apply h)

/-- *The radial identification preserves the coorientation of $`\lambda|_{S^*}`.* A tangent vector
{lean}`v` of $`S\cdot M` is on the positive side of the contact hyperplane of $`\lambda|_{S\cdot M}`
exactly when it is on the positive side for the pullback of $`\lambda|_{S\cdot N}` along $`\rho_h`,
that is, exactly when its image under the differential of $`\rho_h` is on the positive side of the
contact hyperplane of $`\lambda|_{S\cdot N}`. -/
theorem pos_mpullback_cosphereRadial_liouvilleForm_iff (h : M ≃ₘ⟮I, J⟯ N)
    (z : cosphereBundle I M)
    (v : TangentSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) z) :
    0 < (SmoothForm.mpullback h.cosphereRadial h.cosphereRadial.contMDiff
        (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N))).val z ![v] ↔
      0 < (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).val z ![v] := by
  rw [mpullback_cosphereRadial_liouvilleForm_apply, _root_.smul_apply,
    smul_eq_mul, mul_pos_iff_of_pos_left (inv_norm_cotangent_snd_pos h z)]

/-- *The radial identification preserves the coorientation of $`-\lambda|_{S^*}`.* -/
theorem pos_mpullback_cosphereRadial_neg_liouvilleForm_iff (h : M ≃ₘ⟮I, J⟯ N)
    (z : cosphereBundle I M)
    (v : TangentSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) z) :
    0 < (SmoothForm.mpullback h.cosphereRadial h.cosphereRadial.contMDiff
        (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm J N))).val z ![v] ↔
      0 < (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).val z ![v] := by
  rw [mpullback_cosphereRadial_neg_liouvilleForm_apply, _root_.smul_apply,
    smul_eq_mul, mul_pos_iff_of_pos_left (inv_norm_cotangent_snd_pos h z)]

/-! ### The contact line and its coorientation -/

/-- *The radial identification is a coorientation-preserving contactomorphism for
$`\lambda|_{S^*}`*: it pulls $`\lambda|_{S\cdot N}` back to a positive multiple of
$`\lambda|_{S\cdot M}` at every point. -/
theorem preservesCoorientation_cosphereRadial_liouvilleForm (h : M ≃ₘ⟮I, J⟯ N) :
    h.cosphereRadial.PreservesCoorientation
      (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M))
      (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N)) :=
  preservesCoorientation_def.2 fun z ↦
    ⟨_, inv_norm_cotangent_snd_pos h z, mpullback_cosphereRadial_liouvilleForm_apply h z⟩

/-- *The radial identification is a coorientation-preserving contactomorphism for
$`-\lambda|_{S^*}`*: it pulls $`-\lambda|_{S\cdot N}` back to a positive multiple of
$`-\lambda|_{S\cdot M}` at every point. -/
theorem preservesCoorientation_cosphereRadial_neg_liouvilleForm (h : M ≃ₘ⟮I, J⟯ N) :
    h.cosphereRadial.PreservesCoorientation
      (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M))
      (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm J N)) :=
  preservesCoorientation_def.2 fun z ↦
    ⟨_, inv_norm_cotangent_snd_pos h z, mpullback_cosphereRadial_neg_liouvilleForm_apply h z⟩

/-- *The contact hyperplanes of $`S\cdot M` are the pullbacks of those of $`S\cdot N`*: the
hyperplane of $`\lambda|_{S\cdot M}` at {lean}`z` is the preimage of the hyperplane of
$`\lambda|_{S\cdot N}` at $`\rho_h(z)` under the differential of $`\rho_h`. This is the
compatibility of $`\rho_h` with the contact structures under which it induces the isomorphism of
contact lines $`[v] \mapsto [d\rho_h v]` ({name}`IsLocalDiffeomorphAt.mfderivQuotientEquiv`,
{name}`TauCeti.IsContMDiffDistribution.quotientDiffeomorph`). -/
theorem comap_mfderiv_cosphereRadial_kerDistribution (h : M ≃ₘ⟮I, J⟯ N)
    (z : cosphereBundle I M) :
    ((SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N)).kerDistribution
          (h.cosphereRadial z)).comap
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ (F × (F →L[ℝ] ℝ)) - 1) → ℝ) h.cosphereRadial z).toLinearMap =
      (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).kerDistribution z := by
  rw [← SmoothForm.kerDistribution_mpullback _ h.cosphereRadial.contMDiff,
    kerDistribution_mpullback_cosphereRadial_liouvilleForm]

section ContactLine

variable (h : M ≃ₘ⟮I, J⟯ N) {k k' : ℕ} {D : Π z : cosphereBundle I M,
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) z)}
  {D' : Π z : cosphereBundle J N,
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin (finrank ℝ (F × (F →L[ℝ] ℝ)) - 1) → ℝ) z)}
  (hDs : IsContMDiffDistribution 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) ∞ k D)
  (hk : k + 1 = finrank ℝ (Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ))
  (hDs' : IsContMDiffDistribution 𝓘(ℝ, Fin (finrank ℝ (F × (F →L[ℝ] ℝ)) - 1) → ℝ) ∞ k' D')
  (hk' : k' + 1 = finrank ℝ (Fin (finrank ℝ (F × (F →L[ℝ] ℝ)) - 1) → ℝ))

/-- *The radial identification preserves the coorientation of the contact line of
$`\lambda|_{S^*}`.* Let {lean}`D` and {lean}`D'` be the contact structures of $`\lambda|_{S\cdot M}`
and $`\lambda|_{S\cdot N}`, so that $`D = \rho_h^* D'`
({name}`Diffeomorph.comap_mfderiv_cosphereRadial_kerDistribution`). The isomorphisms of contact
lines $`TS\cdot M / D \simeq TS\cdot N / D'` induced by the differential of $`\rho_h` carry the
orientation in which $`\lambda|_{S\cdot M}` is positive to the orientation in which
$`\lambda|_{S\cdot N}` is positive. -/
theorem pullbackQuotientOrientation_cosphereRadial_liouvilleForm
    (hα : ∀ z, (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
      isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).val z ≠ 0 ∧
      RoughForm.ker (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).val z = D z)
    (hβ : ∀ z, (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
      isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N)).val z ≠ 0 ∧
      RoughForm.ker (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N)).val z = D' z) :
    -- `D = ρ_h^* D'`: both are the contact structures of `λ|S*`
    h.cosphereRadial.isLocalDiffeomorph.pullbackQuotientOrientation (by simp) (fun z ↦ by
        rw [← (hα z).2, ← (hβ _).2, ← SmoothForm.kerDistribution_eq_ker,
          ← SmoothForm.kerDistribution_eq_ker]
        exact comap_mfderiv_cosphereRadial_kerDistribution h z)
        ((SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm J N)).quotientOrientation
            hDs' hk' hβ) =
      (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).quotientOrientation
          hDs hk hα :=
  (preservesCoorientation_iff_pullbackQuotientOrientation_eq hDs hk hDs' hk' _ hα hβ).1
    (preservesCoorientation_cosphereRadial_liouvilleForm h)

/-- *The radial identification preserves the coorientation of the contact line of
$`-\lambda|_{S^*}`*: the isomorphisms of contact lines induced by the differential of $`\rho_h`
carry the orientation in which $`-\lambda|_{S\cdot M}` is positive to the orientation in which
$`-\lambda|_{S\cdot N}` is positive. -/
theorem pullbackQuotientOrientation_cosphereRadial_neg_liouvilleForm
    (hα : ∀ z, (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
      isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).val z ≠ 0 ∧
      RoughForm.ker (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).val z = D z)
    (hβ : ∀ z, (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
      isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm J N)).val z ≠ 0 ∧
      RoughForm.ker (SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm J N)).val z = D' z) :
    -- `D = ρ_h^* D'`: both are the contact structures of `λ|S*`, which are those of `-λ|S*`
    h.cosphereRadial.isLocalDiffeomorph.pullbackQuotientOrientation (by simp) (fun z ↦ by
        rw [← (hα z).2, ← (hβ _).2, ← SmoothForm.kerDistribution_eq_ker,
          ← SmoothForm.kerDistribution_eq_ker, map_neg, map_neg, SmoothForm.kerDistribution_neg,
          SmoothForm.kerDistribution_neg]
        exact comap_mfderiv_cosphereRadial_kerDistribution h z)
        ((SmoothForm.mpullback (Subtype.val : cosphereBundle J N → CotangentBundle J N)
          isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm J N)).quotientOrientation
            hDs' hk' hβ) =
      (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).quotientOrientation
          hDs hk hα :=
  (preservesCoorientation_iff_pullbackQuotientOrientation_eq hDs hk hDs' hk' _ hα hβ).1
    (preservesCoorientation_cosphereRadial_neg_liouvilleForm h)

end ContactLine

end Diffeomorph
