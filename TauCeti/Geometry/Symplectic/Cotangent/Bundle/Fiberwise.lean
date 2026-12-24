/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Translate
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibrewise translation and dilation of a cotangent bundle

This file records how two families of fibre-preserving diffeomorphisms of the cotangent bundle
$`T^*M` = {name}`TauCeti.CotangentBundle` $`I` $`M` act on its Liouville form $`\lambda` and on its
canonical symplectic form $`\omega = -d\lambda`. Both cover the identity of $`M`, and both are
instances of general vector-bundle constructions.

* The *fibre translation* by a smooth one-form $`\alpha` on $`M`, $`\tau_{\alpha}(p) = p + \alpha_x`
  for a covector $`p` over $`x`: this is {name}`TauCeti.vectorBundleTranslateDiffeomorph` for the
  section of $`T\cdot M` defined by $`\alpha`. It satisfies
  $`\tau_{\alpha}^*\lambda = \lambda + \pi^*\alpha` and
  $`\tau_{\alpha}^*\omega = \omega - \pi^*d\alpha`, where $`\pi : T\cdot M \to M` is the bundle
  projection. Hence $`\tau_{\alpha}` preserves $`\omega` exactly when $`\alpha` is closed
  ({forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff`),
  and preserves $`\lambda` exactly when $`\alpha = 0`
  ({forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff`).
  Pointwise, $`\tau_{\alpha}` preserves $`\omega` at every covector over a point where $`d\alpha`
  vanishes:
  {forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_apply_eq_self`
* The *fibre dilation* by a nonzero real number $`c`, $`p \mapsto c \cdot p`
  ({forward}`TauCeti.CotangentBundle.fiberDilation`): this is
  {name}`TauCeti.vectorBundleScalarDiffeomorph` for the constant function $`c`. It satisfies
  $`(c \cdot)^*\lambda = c \cdot \lambda` and $`(c \cdot)^*\omega = c \cdot \omega`. For $`c = -1`
  this is the fibre negation {forward}`TauCeti.CotangentBundle.fiberNeg`, which reverses both
  $`\lambda` and $`\omega`; for $`c = e^t` it is the time-$`t` map of the radial Liouville flow.

Composing a fibre translation with a cotangent lift gives the affine symplectomorphisms of cotangent
bundles. For a diffeomorphism $`h : M \to N` and a one-form $`\alpha` on $`N`, the cotangent lift of
$`h` followed by $`\tau_{\alpha}` pulls $`\lambda_N` back to $`\lambda_M + \pi^*(h^*\alpha)`
({forward}`Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_liouvilleForm`),
hence pulls $`\omega_N` back to $`\omega_M` when $`\alpha` is closed
({forward}`Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_symplecticForm`).
A fibre translation alone is never a cotangent lift unless it is the identity: cotangent lifts of
diffeomorphisms, and cotangent maps of local diffeomorphisms, preserve $`\lambda`, while
$`\tau_{\alpha}` does not for $`\alpha \ne 0`
({forward}`Diffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph`,
{forward}`IsLocalDiffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph`). So a fibre translation
by a closed nonzero one-form is a symplectomorphism that is not a cotangent lift.

The cotangent projection pulls forms back injectively, because it has the zero section as a smooth
right inverse ({name}`TauCeti.SmoothForm.mpullback_proj_injective`); this turns the identity
$`\tau_{\alpha}^*\omega = \omega - \pi^*d\alpha` into the closedness criterion. These maps are the
global versions of the linear-model maps
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Fiberwise")}`TauCeti.cotangentFiberNeg` and
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Fiberwise")}`TauCeti.cotangentFiberTranslate`;
the latter translates by $`-\sigma`, following the magnetic convention, whereas $`\tau_{\alpha}`
translates by $`+\alpha`.

## Main declarations

* {forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm` and
  {forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm`.
* {forward}`TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_liouvilleForm` and
  {forward}`TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_symplecticForm`.
* {forward}`TauCeti.CotangentBundle.fiberDilation`: the fibre dilation $`p \mapsto c \cdot p` by a
  constant $`c \ne 0`.
* {forward}`TauCeti.CotangentBundle.fiberNeg`: the fibre negation $`\nu(q, p) = (q, -p)`, and
  {forward}`TauCeti.CotangentBundle.mpullback_fiberNeg_symplecticForm`: it is anti-symplectic.
* {forward}`Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_liouvilleForm`
  and
  {forward}`Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_symplecticForm`:
  a cotangent lift followed by a fibre translation.
* {forward}`Diffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph` and
  {forward}`IsLocalDiffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph`: a fibre translation
  by a nonzero one-form is not a cotangent lift.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Action on the Liouville form -/

section Liouville

variable [IsManifold I 2 M]

/-- *Fibre translation shifts the Liouville form.* Translating the fibres of the cotangent bundle
by a one-form {lean}`α` pulls the Liouville form back to $`\lambda + \pi^*\alpha`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (liouvilleForm I M) =
      liouvilleForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) α := by
  apply Subtype.ext
  funext z
  ext v
  rw [mpullback_liouvilleForm_apply_of_proj_eq (vectorBundleTranslateDiffeomorph _ _).contMDiff
      (fun _ ↦ by simp), vectorBundleTranslateDiffeomorph_apply]
  simp [Fin.fin_one_eq_zero, Matrix.vec_single_eq_const]

/-- *Fibre dilation rescales the Liouville form.* Multiplying the fibres of the cotangent bundle
by a nonzero real number {lean}`c` pulls the Liouville form back to $`c \cdot \lambda`. -/
theorem mpullback_vectorBundleScalarDiffeomorph_liouvilleForm {c : ℝ} (hc : c ≠ 0) :
    SmoothForm.mpullback _
        (vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
          (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
          (fun _ ↦ c) (contMDiff_const (n := ∞)) fun _ ↦ hc).contMDiff (liouvilleForm I M) =
      c • liouvilleForm I M := by
  apply Subtype.ext
  funext z
  ext v
  rw [mpullback_liouvilleForm_apply_of_proj_eq (vectorBundleScalarDiffeomorph _ _ _).contMDiff
      (fun _ ↦ by simp), vectorBundleScalarDiffeomorph_apply]
  simp

/-- *Fibre translation preserves the Liouville form only when trivial.* Translating the fibres of
the cotangent bundle by a one-form {lean}`α` preserves the Liouville form exactly when
$`\alpha = 0`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (liouvilleForm I M) =
      liouvilleForm I M ↔ α = 0 := by
  rw [mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm, add_eq_left,
    map_eq_zero_iff _ SmoothForm.mpullback_proj_injective]

end Liouville

/-! ### Action on the canonical symplectic form -/

section Symplectic

variable [IsManifold I ∞ M]

/-- *Fibre translation shifts the canonical symplectic form.* Translating the fibres of the
cotangent bundle by a one-form {lean}`α` pulls the canonical symplectic form back to
$`\omega - \pi^*d\alpha`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_symplecticForm (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (symplecticForm I M) =
      symplecticForm I M -
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _)
          (mextDerivₗ I 1 α) := by
  rw [symplecticForm_eq_neg_mextDerivₗ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm, map_add,
    SmoothForm.mextDerivₗ_mpullback, neg_add, sub_eq_add_neg]

/-- *Fibre dilation rescales the canonical symplectic form.* Multiplying the fibres of the cotangent
bundle by a nonzero real number {lean}`c` pulls the canonical symplectic form back to
$`c \cdot \omega`. In particular the fibre negation reverses $`\omega`. -/
theorem mpullback_vectorBundleScalarDiffeomorph_symplecticForm {c : ℝ} (hc : c ≠ 0) :
    SmoothForm.mpullback _
        (vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
          (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
          (fun _ ↦ c) (contMDiff_const (n := ∞)) fun _ ↦ hc).contMDiff (symplecticForm I M) =
      c • symplecticForm I M := by
  rw [symplecticForm_eq_neg_mextDerivₗ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_vectorBundleScalarDiffeomorph_liouvilleForm hc, map_smul, smul_neg]

variable (I M) in
/-- The fibre dilation $`(q, p) \mapsto (q, c \cdot p)` of the cotangent bundle by a nonzero real
number {lean}`c`: the fibre rescaling {name}`TauCeti.vectorBundleScalarDiffeomorph` by the constant
{lean}`c`. -/
def fiberDilation {c : ℝ} (hc : c ≠ 0) :
    CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ CotangentBundle I M :=
  vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ c) (contMDiff_const (n := ∞))
    fun _ ↦ hc

variable (I M) in
/-- The fibre dilation by {lean}`c` is the fibre rescaling by the constant {lean}`c`. -/
theorem fiberDilation_def {c : ℝ} (hc : c ≠ 0) :
    fiberDilation I M hc = vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ c) (contMDiff_const (n := ∞))
      fun _ ↦ hc :=
  (rfl)

@[simp]
theorem fiberDilation_apply {c : ℝ} (hc : c ≠ 0) (p : CotangentBundle I M) :
    fiberDilation I M hc p = ⟨p.proj, c • p.snd⟩ := by
  simp [fiberDilation]

/-- The inverse of the fibre dilation by {lean}`c` is the fibre dilation by $`c^{-1}`. -/
@[simp]
theorem fiberDilation_symm {c : ℝ} (hc : c ≠ 0) :
    (fiberDilation I M hc).symm = fiberDilation I M (inv_ne_zero hc) :=
  Diffeomorph.ext fun _ ↦ by simp [fiberDilation, vectorBundleScalarDiffeomorph_symm]

variable (I M) in
/-- The fibre negation $`(q, p) \mapsto (q, -p)` of the cotangent bundle, the fibre dilation by
$`-1`. -/
def fiberNeg : CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
    CotangentBundle I M :=
  fiberDilation I M (neg_ne_zero.2 one_ne_zero)

variable (I M) in
/-- The fibre negation is the fibre dilation by $`-1`. -/
theorem fiberNeg_def : fiberNeg I M = fiberDilation I M (neg_ne_zero.2 one_ne_zero) :=
  (rfl)

@[simp]
theorem fiberNeg_apply (p : CotangentBundle I M) : fiberNeg I M p = ⟨p.proj, -p.snd⟩ := by
  simp [fiberNeg]

/-- The fibre negation is an involution. -/
@[simp]
theorem fiberNeg_symm : (fiberNeg I M).symm = fiberNeg I M :=
  Diffeomorph.ext fun p ↦ by simp [fiberNeg]

/-- *The fibre negation is anti-symplectic*: it pulls the canonical symplectic form back to its
negative, $`\nu^* \omega = -\omega`. -/
theorem mpullback_fiberNeg_symplecticForm :
    SmoothForm.mpullback _ (fiberNeg I M).contMDiff (symplecticForm I M) = -symplecticForm I M := by
  rw [fiberNeg_def, fiberDilation_def, mpullback_vectorBundleScalarDiffeomorph_symplecticForm]
  ext x v
  simp

/-- *Fibre translation by a closed one-form is symplectic.* Translating the fibres of the cotangent
bundle by a one-form {lean}`α` preserves the canonical symplectic form exactly when {lean}`α` is
closed. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (symplecticForm I M) =
      symplecticForm I M ↔ α.IsClosed := by
  rw [mpullback_vectorBundleTranslateDiffeomorph_symplecticForm, sub_eq_self,
    map_eq_zero_iff _ SmoothForm.mpullback_proj_injective, SmoothForm.isClosed_def,
    ← mextDerivₗ_apply I 1 α, ZeroMemClass.coe_eq_zero]

/-- *Fibre translation preserves the canonical symplectic form where the one-form is closed.* At a
covector over a point where the exterior derivative of {lean}`α` vanishes, translating the fibres of
the cotangent bundle by {lean}`α` pulls the canonical symplectic form back to itself. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_apply_eq_self
    (α : SmoothForm I M ℝ 1) {z : CotangentBundle I M} (hz : (mextDerivₗ I 1 α).val z.proj = 0) :
    (SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (symplecticForm I M)).val z =
      (symplecticForm I M).val z := by
  have hd : mextDeriv α.val z.proj = 0 := by simpa using hz
  rw [mpullback_vectorBundleTranslateDiffeomorph_symplecticForm]
  ext v
  simp [SmoothForm.coe_mpullback, mpullback_apply, hd]

end Symplectic

end CotangentBundle

end TauCeti

/-! ### Cotangent lifts followed by fibre translations -/

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- *A cotangent lift followed by a fibre translation shifts the Liouville form.* For a smooth
diffeomorphism $`h : M \to N` and a one-form {lean}`α` on {lean}`N`, the cotangent lift of {lean}`h`
followed by the translation of the fibres of $`T\cdot N` by {lean}`α` pulls the Liouville form of
$`T\cdot N` back to $`\lambda_M + \pi^*(h^*\alpha)`. -/
theorem mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_liouvilleForm
    [IsManifold I 2 M] [IsManifold J 2 N] (h : M ≃ₘ⟮I, J⟯ N) (α : SmoothForm J N ℝ 1) :
    SmoothForm.mpullback _ (h.cotangent.trans (vectorBundleTranslateDiffeomorph
        (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv α).contMDiff)).contMDiff
        (liouvilleForm J N) =
      liouvilleForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _)
          (SmoothForm.mpullback h h.contMDiff α) := by
  simp only [coe_trans]
  rw [← SmoothForm.mpullback_mpullback _ _ h.cotangent.contMDiff
      (vectorBundleTranslateDiffeomorph _ (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff,
    mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm, map_add,
    mpullback_cotangent_liouvilleForm, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  -- The cotangent lift covers `h`, so pulling back along `π_N ∘ T*h` is pulling back along
  -- `h ∘ π_M`.
  have hcomm : (TotalSpace.proj ∘ h.cotangent) = h ∘ TotalSpace.proj :=
    funext (proj_cotangent h)
  simp only [hcomm]

/-- *A cotangent lift followed by a closed fibre translation is symplectic.* For a smooth
diffeomorphism $`h : M \to N` and a closed one-form {lean}`α` on {lean}`N`, the cotangent lift of
{lean}`h` followed by the translation of the fibres of $`T\cdot N` by {lean}`α` pulls the canonical
symplectic form of $`T\cdot N` back to that of $`T\cdot M`. -/
theorem mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_symplecticForm
    [IsManifold I ∞ M] [IsManifold J ∞ N] (h : M ≃ₘ⟮I, J⟯ N) {α : SmoothForm J N ℝ 1}
    (hα : α.IsClosed) :
    SmoothForm.mpullback _ (h.cotangent.trans (vectorBundleTranslateDiffeomorph
        (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv α).contMDiff)).contMDiff
        (symplecticForm J N) = symplecticForm I M := by
  simp only [coe_trans]
  -- The translation by the closed form `α` preserves `ω`, and so does the cotangent lift.
  rw [← SmoothForm.mpullback_mpullback _ _ h.cotangent.contMDiff
      (vectorBundleTranslateDiffeomorph _ (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff,
    (mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff α).2 hα,
    mpullback_cotangent_symplecticForm h]

end Diffeomorph

/-! ### Fibre translations are not cotangent lifts -/

namespace IsLocalDiffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- *A nonzero fibre translation is not a cotangent map.* Translating the fibres of the cotangent
bundle by a nonzero one-form {lean}`α` is not the cotangent map of any smooth local diffeomorphism
of {lean}`M`: cotangent maps preserve the Liouville form, and the translation by {lean}`α` does not.
-/
theorem cotangent_ne_vectorBundleTranslateDiffeomorph {f : M → M}
    (hf : IsLocalDiffeomorph I I ∞ f) {α : SmoothForm I M ℝ 1} (hα : α ≠ 0) :
    hf.cotangent ≠ vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
      (SmoothForm.degreeOneEquiv α).contMDiff := by
  intro heq
  refine hα ((mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff α).1 ?_)
  refine Eq.trans ?_ hf.mpullback_cotangent_liouvilleForm
  congr 2
  exact heq.symm

end IsLocalDiffeomorph

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- *A nonzero fibre translation is not a cotangent lift.* Translating the fibres of the cotangent
bundle by a nonzero one-form {lean}`α` is not the cotangent lift of any smooth diffeomorphism of
{lean}`M`: cotangent lifts preserve the Liouville form, and the translation by {lean}`α` does not.
-/
theorem cotangent_ne_vectorBundleTranslateDiffeomorph (h : M ≃ₘ⟮I, I⟯ M)
    {α : SmoothForm I M ℝ 1} (hα : α ≠ 0) :
    h.cotangent ≠ vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
      (SmoothForm.degreeOneEquiv α).contMDiff := fun heq ↦
  h.isLocalDiffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph hα <| by
    rw [← coe_cotangent, heq]

end Diffeomorph
