/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Trivialization
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Symplectization
import scripts.DocRoles

set_option doc.verso true

/-!
# The punctured contact line of the unit cosphere bundle and the punctured cotangent bundle

Let $`M` be a smooth Riemannian manifold without boundary, with cotangent bundle $`T\cdot M`,
Liouville form $`\lambda = p \, dq` and canonical symplectic form $`\omega = -d\lambda`. The unit
cosphere bundle $`S\cdot M` carries the contact form $`\alpha_b = -\lambda|_{S\cdot M}` and its
negative $`\alpha_g = \lambda|_{S\cdot M}`, which define the same contact structure $`\xi`
({name}`TauCeti.CotangentBundle.isContactDistribution_cosphereContactDistribution`) with opposite
coorientations. The intrinsic symplectization of $`\xi` is the punctured annihilator line
$`\xi^0 \setminus 0 \subset T\cdot(S\cdot M)`
({name}`TauCeti.IsContactDistribution.annihilatorPunctured`), the punctured dual contact line, with
its tautological one-form $`\theta` and symplectic form $`d\theta`; it uses no contact form. For a
contact form $`\alpha` with kernel $`\xi`, the covectors $`r \alpha_z` with $`r > 0` form one half
of $`\xi^0 \setminus 0`, and on it $`\theta = r \alpha`.

This file identifies each half with the punctured cotangent bundle $`T\cdot M \setminus 0`
({name}`TauCeti.CotangentBundle.punctured`) by the radial map $`r \alpha_z \mapsto r z`.

* On the half of the positive multiples of $`\alpha_b`, the radial map
  {forward}`TauCeti.CotangentBundle.cosphereContactLineDiffeomorph` pulls $`-\lambda` back to
  $`\theta`
  ({forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm`)
  and hence the canonical form $`\omega` back to $`d\theta`
  ({forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_symplecticForm`). So
  it is an exact symplectomorphism onto $`(T\cdot M \setminus 0, \omega)`, carrying the primitive
  $`\theta` to the primitive $`-\lambda` of the convention $`\omega = -d\lambda`.
* On the other half, of the positive multiples of $`\alpha_g = -\alpha_b`, the radial map
  {forward}`TauCeti.CotangentBundle.cosphereContactLineNegDiffeomorph` pulls $`\lambda` back to
  $`\theta`
  ({forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm`), so
  it pulls $`\omega` back to $`-d\theta` and is anti-symplectic
  ({forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm`).

The punctured contact line keeps both halves, and only the half chosen by the canonical boundary
form $`\alpha_b` is symplectomorphic to $`(T\cdot M \setminus 0, \omega)` by the radial map. Each
radial map is the composite of the inverse of the contact-form trivialization
$`(t, z) \mapsto e^t \alpha_z` of $`\xi^0`
({name}`TauCeti.SmoothForm.symplectizationAnnihilatorDiffeomorph`), which pulls $`\theta` back to
$`e^t \alpha`, with the radial diffeomorphism
$`\mathbb{R} \times S\cdot M \simeq T\cdot M \setminus 0`, $`(t, z) \mapsto e^t z`
({name}`TauCeti.CotangentBundle.cosphereSymplectizationDiffeomorph`), which pulls $`-\lambda` back
to $`e^t \alpha_b` and $`\lambda` back to $`e^t \alpha_g`. In the fibre coordinate $`r = e^t`, the
radial maps send $`r (\alpha_b)_z` and $`r (\alpha_g)_z` to $`r z`, and their inverses send a
nonzero covector $`q` to $`\|q\| (\alpha_b)_{q / \|q\|}` and $`\|q\| (\alpha_g)_{q / \|q\|}`.

All statements assume $`S\cdot M` nonempty, as the manifold structure of the annihilator line does.

## Main definitions

* {forward}`TauCeti.CotangentBundle.cosphereContactLineDiffeomorph`: the radial diffeomorphism from
  the half of $`\xi^0 \setminus 0` of positive multiples of $`\alpha_b` onto
  $`T\cdot M \setminus 0`.
* {forward}`TauCeti.CotangentBundle.cosphereContactLineNegDiffeomorph`: the radial diffeomorphism
  from the half of $`\xi^0 \setminus 0` of positive multiples of $`\alpha_g` onto
  $`T\cdot M \setminus 0`.

## Main results

* {forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm`,
  {forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_symplecticForm`: the
  radial map of the $`\alpha_b` half pulls $`-\lambda` back to $`\theta` and $`\omega` back to
  $`d\theta`.
* {forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm`,
  {forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm`:
  the radial map of the $`\alpha_g` half pulls $`\lambda` back to $`\theta` and $`-\omega` back to
  $`d\theta`.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (the symplectization of a contact manifold and the unit cotangent bundle).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 and Appendix B (the symplectization of a contact structure, and the cotangent
  bundle minus its zero section).
-/

public section

noncomputable section

open Bundle Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The annihilator line of the unit cosphere bundle -/

variable [Nonempty (cosphereBundle I M)]

/-- $`C^{\infty + 1}` charts on $`S\cdot M`, needed by the annihilator bundle construction of
{name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness $`\infty`. -/
local instance : IsManifold 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
    ((∞ : WithTop ℕ∞) + 1) (cosphereBundle I M) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The annihilator line $`\xi^0` of the contact structure of $`S\cdot M`, as a fibre bundle of rank
one ({name}`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle`). -/
instance instFiberBundleAnnihilatorSpaceCosphereContactDistribution :
    FiberBundle (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
      annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
        (cosphereContactDistribution I M) z :=
  (isContactDistribution_cosphereContactDistribution I M).isContMDiffDistribution
    |>.annihilatorFiberBundle
      (isContactDistribution_cosphereContactDistribution I M).finrank_sub_one_add_one

/-- The annihilator line $`\xi^0` of the contact structure of $`S\cdot M` is a vector bundle
({name}`TauCeti.IsContMDiffDistribution.annihilatorVectorBundle`). -/
instance instVectorBundleAnnihilatorSpaceCosphereContactDistribution :
    VectorBundle ℝ (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
      annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
        (cosphereContactDistribution I M) z :=
  (isContactDistribution_cosphereContactDistribution I M).isContMDiffDistribution
    |>.annihilatorVectorBundle
      (isContactDistribution_cosphereContactDistribution I M).finrank_sub_one_add_one

/-- The annihilator line $`\xi^0` of the contact structure of $`S\cdot M` is a smooth vector bundle
({name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle`). -/
instance instContMDiffVectorBundleAnnihilatorSpaceCosphereContactDistribution :
    ContMDiffVectorBundle ∞ (Fin 1 → ℝ) (fun z : cosphereBundle I M ↦
      annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
        (cosphereContactDistribution I M) z)
      𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) :=
  (isContactDistribution_cosphereContactDistribution I M).isContMDiffDistribution
    |>.annihilatorContMDiffVectorBundle
      (isContactDistribution_cosphereContactDistribution I M).finrank_sub_one_add_one

/-- The total space of the annihilator line $`\xi^0` of $`S\cdot M` is a smooth manifold. -/
instance instIsManifoldTotalSpaceAnnihilatorSpaceCosphereContactDistribution :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
      (TotalSpace (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
        annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
          (cosphereContactDistribution I M) z) :=
  Bundle.TotalSpace.isManifold _ _

/-- $`C^1` charts on the total space of the annihilator line $`\xi^0` of $`S\cdot M`. -/
local instance :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
      (TotalSpace (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
        annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
          (cosphereContactDistribution I M) z) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- $`C^1` charts on the half of $`\xi^0 \setminus 0` of positive multiples of $`\alpha_b`, stated
directly so that instance search does not descend through the smoothness levels of $`S\cdot M`. -/
local instance :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
      (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image :=
  TopologicalSpace.Opens.instIsManifoldSubtypeMem _

/-- $`C^1` charts on the half of $`\xi^0 \setminus 0` of positive multiples of $`\alpha_g`, stated
directly for the same reason. -/
local instance :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
      (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image :=
  TopologicalSpace.Opens.instIsManifoldSubtypeMem _

/-! ### The half of the boundary form $`\alpha_b` -/

variable (I M) in
/-- *The radial symplectomorphism of the punctured contact line of $`S\cdot M`.* The half of the
punctured annihilator line $`\xi^0 \setminus 0` of the contact structure of the unit cosphere bundle
consisting of the positive multiples $`r (\alpha_b)_z` of $`\alpha_b = -\lambda|_{S\cdot M}` is
diffeomorphic to the punctured cotangent bundle $`T\cdot M \setminus 0` by the radial map
$`r (\alpha_b)_z \mapsto r z`. It pulls $`-\lambda` back to the tautological one-form $`\theta` and
$`\omega` back to $`d\theta`
({forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_symplecticForm`). -/
def cosphereContactLineDiffeomorph :
    (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image ≃ₘ⟮
      𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ),
      I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ punctured I M :=
  (SmoothForm.symplectizationAnnihilatorDiffeomorph
    (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
    (isContactDistribution_cosphereContactDistribution I M)).symm.trans
    (cosphereSymplectizationDiffeomorph I M)

/-- The radial map sends $`e^t (\alpha_b)_z` to the covector $`e^t z`. -/
@[simp]
theorem cosphereContactLineDiffeomorph_symplectizationAnnihilatorDiffeomorph
    (p : ℝ × cosphereBundle I M) :
    cosphereContactLineDiffeomorph I M
        (SmoothForm.symplectizationAnnihilatorDiffeomorph
          (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M) p) =
      cosphereSymplectizationDiffeomorph I M p := by
  simp [cosphereContactLineDiffeomorph]

/-- The inverse of the radial map sends a nonzero covector {lean}`q` to
$`\|q\| (\alpha_b)_{q / \|q\|}`. -/
@[simp]
theorem coe_cosphereContactLineDiffeomorph_symm_apply (q : punctured I M) :
    ((cosphereContactLineDiffeomorph I M).symm q :
        TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z) =
      SmoothForm.symplectizationToAnnihilator _
        (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
        (Real.log ‖q.val.snd‖,
          ⟨normalize q.val, normalize_mem_cosphereBundle (mem_punctured.1 q.property)⟩) := by
  simp [cosphereContactLineDiffeomorph]

/-- *The radial map is exact.* The radial diffeomorphism from the $`\alpha_b` half of the punctured
contact line of $`S\cdot M` onto $`T\cdot M \setminus 0` pulls the primitive $`-\lambda` of
$`\omega` back to the tautological one-form $`\theta`. -/
theorem mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm :
    SmoothForm.mpullback (cosphereContactLineDiffeomorph I M)
        (cosphereContactLineDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (-liouvilleForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm := by
  rw [cosphereContactLineDiffeomorph, SmoothForm.mpullback_trans,
    mpullback_cosphereSymplectizationDiffeomorph_neg_liouvilleForm,
    ← SmoothForm.mpullback_symplectizationAnnihilatorDiffeomorph_annihilatorLiouvilleForm
      (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
      (isContactDistribution_cosphereContactDistribution I M),
    SmoothForm.mpullback_symm_mpullback]

/-- *The radial map is symplectic.* The radial diffeomorphism from the $`\alpha_b` half of the
punctured contact line of $`S\cdot M` onto $`T\cdot M \setminus 0` pulls the canonical symplectic
form $`\omega = -d\lambda` back to the symplectic form $`d\theta` of the punctured contact line. -/
theorem mpullback_cosphereContactLineDiffeomorph_symplecticForm :
    SmoothForm.mpullback (cosphereContactLineDiffeomorph I M)
        (cosphereContactLineDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (symplecticForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (mextDerivₗ (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
          (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm) := by
  rw [symplecticForm_eq_neg_mextDerivₗ, ← map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm,
    SmoothForm.mextDerivₗ_mpullback]

/-! ### The half of the opposite form $`\alpha_g` -/

variable (I M) in
/-- *The radial anti-symplectomorphism of the punctured contact line of $`S\cdot M`.* The half of
the punctured annihilator line $`\xi^0 \setminus 0` of the contact structure of the unit cosphere
bundle consisting of the positive multiples $`r (\alpha_g)_z` of $`\alpha_g = \lambda|_{S\cdot M}`
is diffeomorphic to the punctured cotangent bundle $`T\cdot M \setminus 0` by the radial map
$`r (\alpha_g)_z \mapsto r z`. It pulls $`\lambda` back to the tautological one-form $`\theta` and
$`-\omega` back to $`d\theta`
({forward}`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm`).
-/
def cosphereContactLineNegDiffeomorph :
    (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image ≃ₘ⟮
      𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ),
      I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ punctured I M :=
  (SmoothForm.symplectizationAnnihilatorDiffeomorph
    (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
    (isContactDistribution_cosphereContactDistribution I M)).symm.trans
    (cosphereSymplectizationDiffeomorph I M)

/-- The radial map sends $`e^t (\alpha_g)_z` to the covector $`e^t z`. -/
@[simp]
theorem cosphereContactLineNegDiffeomorph_symplectizationAnnihilatorDiffeomorph
    (p : ℝ × cosphereBundle I M) :
    cosphereContactLineNegDiffeomorph I M
        (SmoothForm.symplectizationAnnihilatorDiffeomorph
          (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M) p) =
      cosphereSymplectizationDiffeomorph I M p := by
  simp [cosphereContactLineNegDiffeomorph]

/-- The inverse of the radial map sends a nonzero covector {lean}`q` to
$`\|q\| (\alpha_g)_{q / \|q\|}`. -/
@[simp]
theorem coe_cosphereContactLineNegDiffeomorph_symm_apply (q : punctured I M) :
    ((cosphereContactLineNegDiffeomorph I M).symm q :
        TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z) =
      SmoothForm.symplectizationToAnnihilator _
        (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
        (Real.log ‖q.val.snd‖,
          ⟨normalize q.val, normalize_mem_cosphereBundle (mem_punctured.1 q.property)⟩) := by
  simp [cosphereContactLineNegDiffeomorph]

/-- *The opposite radial map is exact for $`\lambda`.* The radial diffeomorphism from the
$`\alpha_g` half of the punctured contact line of $`S\cdot M` onto $`T\cdot M \setminus 0` pulls the
Liouville form $`\lambda` back to the tautological one-form $`\theta`. -/
theorem mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm :
    SmoothForm.mpullback (cosphereContactLineNegDiffeomorph I M)
        (cosphereContactLineNegDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (liouvilleForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm := by
  rw [cosphereContactLineNegDiffeomorph, SmoothForm.mpullback_trans,
    mpullback_cosphereSymplectizationDiffeomorph_liouvilleForm,
    ← SmoothForm.mpullback_symplectizationAnnihilatorDiffeomorph_annihilatorLiouvilleForm
      (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
      (isContactDistribution_cosphereContactDistribution I M),
    SmoothForm.mpullback_symm_mpullback]

/-- *The opposite radial map is anti-symplectic.* The radial diffeomorphism from the $`\alpha_g`
half of the punctured contact line of $`S\cdot M` onto $`T\cdot M \setminus 0` pulls
$`-\omega = d\lambda` back to the symplectic form $`d\theta` of the punctured contact line, so it
pulls $`\omega` back to $`-d\theta`. -/
theorem mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm :
    SmoothForm.mpullback (cosphereContactLineNegDiffeomorph I M)
        (cosphereContactLineNegDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (-symplecticForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (mextDerivₗ (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
          (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm) := by
  rw [symplecticForm_eq_neg_mextDerivₗ, neg_neg, ← SmoothForm.mextDerivₗ_mpullback,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm,
    SmoothForm.mextDerivₗ_mpullback]

end CotangentBundle

end TauCeti
