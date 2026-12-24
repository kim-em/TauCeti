/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Twisted
public import TauCeti.Geometry.Symplectic.Hamiltonian.AlmostExistence
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact magnetic cotangent bundles

A one-form $`\sigma` on a manifold $`M` twists the canonical symplectic form $`\omega = -d\lambda`
of the cotangent bundle $`T\cdot M` by the exact magnetic term $`\pi^* d\sigma`, where
$`\pi : T\cdot M \to M` is the projection. The result is the *exact magnetic symplectic form*

$`\omega_{\sigma} = \omega + \pi^* d\sigma`

({forward}`TauCeti.CotangentBundle.magneticSymplecticForm`), which models a charged particle in the
magnetic field $`d\sigma`. It is the twisted symplectic form $`\omega + \pi^* \beta` of
{module}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Twisted` for the exact magnetic term
$`\beta = d\sigma`
({forward}`TauCeti.CotangentBundle.magneticSymplecticForm_eq_twistedSymplecticForm`). It changes the
symplectic form exactly when $`\sigma` is not closed
({forward}`TauCeti.CotangentBundle.magneticSymplecticForm_eq_symplecticForm_iff`).

The magnetic term is removed by translating the fibres: the translation $`\tau(p) = p - \sigma_x` of
a covector $`p` over $`x` pulls $`\omega` back to $`\omega_{\sigma}`
({forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm`),
so $`\tau` is a symplectomorphism from $`(T\cdot M, \omega_{\sigma})` to $`(T\cdot M, \omega)`
({forward}`TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph_neg`). In
particular $`\omega_{\sigma}` is symplectic
({forward}`TauCeti.CotangentBundle.isSymplectic_magneticSymplecticForm`). The translation covers the
identity of $`M` ({name}`TauCeti.vectorBundleTranslateDiffeomorph_apply`), so it changes neither the
projection to $`M` of a map into $`T\cdot M` nor hence its degree over $`M`, and it carries the zero
section to the graph of $`-\sigma`.

Barraud, Damian, Humilière and Oancea work with the opposite canonical form
$`\omega_{\mathrm{src}} = d\lambda = -\omega` (their $`\omega_Q = \Sigma dp_i \land dq_i` of §1.2,
written $`d(p\, dq)` in §4.2), the exact magnetic form $`\omega_{\mathrm{src}} + \pi^* d\sigma` and
the translation $`\Psi_{\sigma}(q, p) = (q, p + \sigma_q)` of the proof of their Corollary D, which
is a symplectomorphism from $`\omega_{\mathrm{src}} + \pi^* d\sigma` to $`\omega_{\mathrm{src}}`
({forward}`TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph`). The fibre
negation $`\nu(q, p) = (q, -p)` ({name}`TauCeti.CotangentBundle.fiberNeg`) translates between the
two conventions. It covers the identity of $`M`, so it carries
$`\omega_{\mathrm{src}} + \pi^* d\sigma` to $`\omega + \pi^* d\sigma`
({forward}`TauCeti.CotangentBundle.isSymplectomorphism_fiberNeg`, for every magnetic term $`\beta`
in place of $`d\sigma`), and it conjugates their translation $`\Psi_{\sigma}` into the translation
$`\Psi'_{\sigma}(q, p) = (q, p - \sigma_q)` used here,
$`\nu \circ \Psi_{\sigma} = \Psi'_{\sigma} \circ \nu`
({forward}`TauCeti.CotangentBundle.vectorBundleTranslateDiffeomorph_trans_fiberNeg`).

Consequently the contractible almost existence property in an exact magnetic cotangent bundle is the
same property in the standard one. A level $`F^{-1}(c)` has it for $`\omega_{\sigma}` in a set $`W`
exactly when the level $`c` of $`F \circ \tau^{-1}`, which is $`\tau(F^{-1}(c))`, has it for
$`\omega` in $`\tau(W)`
({forward}`TauCeti.CotangentBundle.hasContractibleAlmostExistence_magneticSymplecticForm_iff`). This
is how Barraud, Damian, Humilière and Oancea transport their almost existence theorems for domains
of cotangent bundles to exact magnetic cotangent bundles (their Corollary D): the domain $`U` is
replaced by $`\tau(U)`, whose maps from closed manifolds have the same projections to $`M`. The
translated function $`F \circ \tau^{-1}` is again smooth with compact sublevel sets and the same
regular values, and it is below $`c` on $`\tau(K)` when $`F` is on $`K`
({forward (full := TauCeti.CotangentBundle.exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm)}`exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm`
in {name}`TauCeti.CotangentBundle`), so an almost existence theorem for $`\omega` stated for such
functions, as Theorems A and C are, gives the same theorem for $`\omega_{\sigma}`.

## Main declarations

* {forward}`TauCeti.CotangentBundle.magneticSymplecticForm`: the exact magnetic symplectic form
  $`\omega + \pi^* d\sigma`.
* {forward}`TauCeti.CotangentBundle.magneticSymplecticForm_eq_twistedSymplecticForm`: it is the
  twisted symplectic form with magnetic term $`d\sigma`.
* {forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm`:
  the fibre translation by $`-\sigma` pulls $`\omega` back to $`\omega_{\sigma}`.
* {forward}`TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph_neg`: the
  fibre translation by $`-\sigma` is a symplectomorphism from $`\omega_{\sigma}` to $`\omega`.
* {forward}`TauCeti.CotangentBundle.isSymplectic_magneticSymplecticForm`: $`\omega_{\sigma}` is
  symplectic.
* {forward}`TauCeti.CotangentBundle.isSymplectomorphism_fiberNeg`: the fibre negation is a
  symplectomorphism from $`-\omega + \pi^* \beta` to $`\omega + \pi^* \beta`.
* {forward}`TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph`: the fibre
  translation by $`\sigma` is a symplectomorphism from $`-\omega + \pi^* d\sigma` to $`-\omega`.
* {forward}`TauCeti.CotangentBundle.vectorBundleTranslateDiffeomorph_trans_fiberNeg`: the fibre
  negation conjugates the translation by $`\sigma` into the translation by $`-\sigma`.
* {forward}`TauCeti.CotangentBundle.hasContractibleAlmostExistence_magneticSymplecticForm_iff`:
  almost existence for $`\omega_{\sigma}` is almost existence for $`\omega` after the fibre
  translation.
* {forward (full := TauCeti.CotangentBundle.exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm)}`exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm`
  in {name}`TauCeti.CotangentBundle`: for a smooth function $`F` with compact sublevel sets, regular
  value $`c` and below $`c` on $`K`, there is a smooth function $`F'` (namely $`F \circ \tau^{-1}`)
  with compact sublevel sets, regular value $`c` and below $`c` on $`\tau(K)`, whose almost
  existence at $`c` for $`\omega` gives that of $`F` for $`\omega_{\sigma}`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2 and §4.2 (the convention
  $`\omega = d\lambda`), and Corollary D and its proof (the translation $`\Psi_{\sigma}`).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The *exact magnetic symplectic form* $`\omega_{\sigma} = \omega + \pi^* d\sigma` of the
cotangent bundle $`T\cdot M`, for a one-form {lean}`σ` on {lean}`M`: the twisted symplectic form
whose magnetic term is the exact two-form $`d\sigma`. -/
def magneticSymplecticForm (σ : SmoothForm I M ℝ 1) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  twistedSymplecticForm (mextDerivₗ I 1 σ)

/-- The exact magnetic symplectic form of {lean}`σ` is the twisted symplectic form
$`\omega + \pi^* \beta` with the exact magnetic term $`\beta = d\sigma`. -/
theorem magneticSymplecticForm_eq_twistedSymplecticForm (σ : SmoothForm I M ℝ 1) :
    magneticSymplecticForm σ = twistedSymplecticForm (mextDerivₗ I 1 σ) :=
  (rfl)

/-- Without a magnetic field the magnetic symplectic form is the canonical one. -/
@[simp]
theorem magneticSymplecticForm_zero :
    magneticSymplecticForm (0 : SmoothForm I M ℝ 1) = symplecticForm I M := by
  rw [magneticSymplecticForm_eq_twistedSymplecticForm, map_zero, twistedSymplecticForm_zero]

/-- The magnetic symplectic form of {lean}`σ` is the canonical one exactly when {lean}`σ` is closed,
that is, when the magnetic field $`d\sigma` vanishes. -/
theorem magneticSymplecticForm_eq_symplecticForm_iff (σ : SmoothForm I M ℝ 1) :
    magneticSymplecticForm σ = symplecticForm I M ↔ σ.IsClosed := by
  rw [magneticSymplecticForm_eq_twistedSymplecticForm, twistedSymplecticForm_eq_symplecticForm_iff,
    SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]

/-- *The fibre translation by $`-\sigma` removes the magnetic term.* Translating the fibres of the
cotangent bundle by $`-\sigma`, $`p \mapsto p - \sigma_x`, pulls the canonical symplectic form back
to the exact magnetic symplectic form $`\omega + \pi^* d\sigma`. So this translation is a
symplectomorphism from $`(T\cdot M, \omega_{\sigma})` to $`(T\cdot M, \omega)`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm (σ : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff).contMDiff (symplecticForm I M) =
      magneticSymplecticForm σ := by
  rw [← twistedSymplecticForm_zero,
    mpullback_vectorBundleTranslateDiffeomorph_twistedSymplecticForm, map_neg, zero_sub, neg_neg,
    magneticSymplecticForm_eq_twistedSymplecticForm]

/-- The exact magnetic symplectic form is closed and nondegenerate. -/
theorem isSymplectic_magneticSymplecticForm (σ : SmoothForm I M ℝ 1) :
    (magneticSymplecticForm σ).IsSymplectic :=
  isSymplectic_twistedSymplecticForm (SmoothForm.isClosed_mextDerivₗ σ)

/-! ### The source's sign convention -/

/-- *The fibre negation carries the twisted form of the opposite convention to the twisted form.*
The fibre negation $`\nu(q, p) = (q, -p)` pulls $`\omega + \pi^* \beta` back to
$`-\omega + \pi^* \beta`: it reverses the canonical form and, covering the identity of {lean}`M`,
keeps the magnetic term. -/
theorem mpullback_fiberNeg_twistedSymplecticForm (β : SmoothTwoForm I M) :
    SmoothForm.mpullback _ (fiberNeg I M).contMDiff (twistedSymplecticForm β) =
      -symplecticForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) β := by
  rw [twistedSymplecticForm_def, map_add, mpullback_fiberNeg_symplecticForm,
    SmoothForm.mpullback_mpullback]
  -- The fibre negation covers the identity of `M`.
  have hproj : (TotalSpace.proj : CotangentBundle I M → M) ∘ fiberNeg I M = TotalSpace.proj :=
    funext fun p ↦ by rw [Function.comp_apply, fiberNeg_apply]
  simp only [hproj]

/-- *The fibre negation is a symplectomorphism from $`-\omega + \pi^* \beta` to
$`\omega + \pi^* \beta`.* For $`\beta = d\sigma` this identifies the exact magnetic form
$`\omega_{\mathrm{src}} + \pi^* d\sigma` of Barraud–Damian–Humilière–Oancea, whose canonical form is
$`\omega_{\mathrm{src}} = d\lambda = -\omega` (their §1.2 and §4.2), with the exact magnetic form
$`\omega + \pi^* d\sigma` ({name}`TauCeti.CotangentBundle.magneticSymplecticForm`). -/
theorem isSymplectomorphism_fiberNeg (β : SmoothTwoForm I M) :
    SmoothTwoForm.IsSymplectomorphism
      (-symplecticForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) β)
      (twistedSymplecticForm β) (fiberNeg I M) :=
  SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq.2 (mpullback_fiberNeg_twistedSymplecticForm β)

/-- *The magnetic fibre translation is a symplectomorphism*: the translation
$`p \mapsto p - \sigma_x` of the fibres is a symplectomorphism from
$`(T^*M, \omega + \pi^* d\sigma)` to $`(T\cdot M, \omega)`, covering the identity of {lean}`M`. It
pulls the Liouville form $`\lambda` back to $`\lambda - \pi^* \sigma`
({name}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm` with
$`\alpha = -\sigma`). -/
theorem isSymplectomorphism_vectorBundleTranslateDiffeomorph_neg (σ : SmoothForm I M ℝ 1) :
    (magneticSymplecticForm σ).IsSymplectomorphism (symplecticForm I M)
      (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
        (SmoothForm.degreeOneEquiv (-σ)).contMDiff) :=
  SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq.2
    (mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm σ)

/-- *The fibre translation in the source's convention.* The translation
$`\Psi_{\sigma}(q, p) = (q, p + \sigma_q)` of Barraud–Damian–Humilière–Oancea (the proof of their
Corollary D) is a symplectomorphism from their exact magnetic form
$`\omega_{\mathrm{src}} + \pi^* d\sigma` to their canonical form $`\omega_{\mathrm{src}}`, where
$`\omega_{\mathrm{src}} = -\omega` (their §1.2 and §4.2). -/
theorem isSymplectomorphism_vectorBundleTranslateDiffeomorph (σ : SmoothForm I M ℝ 1) :
    SmoothTwoForm.IsSymplectomorphism
      (-symplecticForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _)
          (mextDerivₗ I 1 σ))
      (-symplecticForm I M) (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
        (SmoothForm.degreeOneEquiv σ).contMDiff) := by
  rw [SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq, map_neg,
    mpullback_vectorBundleTranslateDiffeomorph_symplecticForm, neg_sub, neg_add_eq_sub]

/-- *The fibre negation conjugates the two magnetic fibre translations*:
$`\nu \circ \Psi_{\sigma} = \Psi'_{\sigma} \circ \nu`, where $`\nu(q, p) = (q, -p)` is the fibre
negation, $`\Psi_{\sigma}(q, p) = (q, p + \sigma_q)` is the fibre translation of
Barraud–Damian–Humilière–Oancea (the proof of their Corollary D) and
$`\Psi'_{\sigma}(q, p) = (q, p - \sigma_q)` is the magnetic fibre translation of the convention
$`\omega = -d\lambda`. Since $`\nu` is an involution
({name}`TauCeti.CotangentBundle.fiberNeg_symm`),
$`\Psi'_{\sigma} = \nu \circ \Psi_{\sigma} \circ \nu^{-1}`. -/
theorem vectorBundleTranslateDiffeomorph_trans_fiberNeg (σ : SmoothForm I M ℝ 1) :
    (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
        (SmoothForm.degreeOneEquiv σ).contMDiff).trans (fiberNeg I M) =
      (fiberNeg I M).trans (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
        (SmoothForm.degreeOneEquiv (-σ)).contMDiff) := by
  rw [fiberNeg_def, fiberDilation_def,
    vectorBundleTranslateDiffeomorph_trans_vectorBundleScalarDiffeomorph]
  -- Both translations add `-σ_x`: the sections `(-1) • σ` and `-σ` agree.
  congr 1
  exact Diffeomorph.ext fun p ↦ by simp

variable [FiniteDimensional ℝ E]

/-- *Almost existence transfers from $`\omega_{\sigma}` to $`\omega`.* This is the reduction step
behind Barraud–Damian–Humilière–Oancea, Corollary D (almost existence in an exact magnetic cotangent
bundle); it does not itself prove almost existence. Let $`\tau` be the fibre translation
$`p \mapsto p - \sigma_x`, which covers the identity of {lean}`M`. A level $`F^{-1}(c)` has the
contractible almost existence property in {lean}`W` for the magnetic form $`\omega_{\sigma}` exactly
when the level {lean}`c` of $`F \circ \tau^{-1}`, the hypersurface $`\tau(F^{-1}(c))`, has it in
$`\tau(W)` for the canonical form $`\omega`. -/
theorem hasContractibleAlmostExistence_magneticSymplecticForm_iff (σ : SmoothForm I M ℝ 1)
    {W : Set (CotangentBundle I M)} {F : CotangentBundle I M → ℝ} {c : ℝ} :
    (magneticSymplecticForm σ).HasContractibleAlmostExistence W F c ↔
      (symplecticForm I M).HasContractibleAlmostExistence
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff '' W)
        (F ∘ (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff).symm) c :=
  (isSymplectic_symplecticForm.isNondegenerate.hasContractibleAlmostExistence_image_iff _
    (mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm σ)).symm

/-- *Corollary D of Barraud–Damian–Humilière–Oancea, reduced to almost existence for $`\omega`.* Let
$`\tau` be the fibre translation $`p \mapsto p - \sigma_x`, which covers the identity of {lean}`M`,
and let {lean}`F` be a smooth function on $`T\cdot M` with compact sublevel sets and regular value
{lean}`c`, below {lean}`c` on a set {lean}`K`. Then there is a smooth function $`F'` with compact
sublevel sets and regular value {lean}`c`, below {lean}`c` on $`\tau(K)`, such that if its level
{lean}`c` has the contractible almost existence property for the canonical form $`\omega`, the level
{lean}`c` of {lean}`F` has it for the magnetic form $`\omega_{\sigma}`; namely $`F \circ \tau^{-1}`.

So an almost existence theorem for the canonical form, for the regular levels of the functions with
compact sublevel sets that are below the level on a set $`\tau(K)`, gives the same theorem for
$`\omega_{\sigma}` on {lean}`K`. When {lean}`K` is the image of a map $`\varphi` from a closed
manifold, $`\tau(K)` is the image of $`\tau \circ \varphi`, whose projection to {lean}`M` is that of
$`\varphi` ({name}`TauCeti.vectorBundleTranslateDiffeomorph_apply`): this is how Theorems A and C of
Barraud–Damian–Humilière–Oancea pass to exact magnetic cotangent bundles. -/
theorem exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm
    (σ : SmoothForm I M ℝ 1)
    {F : CotangentBundle I M → ℝ} {c : ℝ} {K : Set (CotangentBundle I M)}
    (hF : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F)
    (hFc : ∀ b, IsCompact (F ⁻¹' Set.Iic b))
    (hreg : IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) F c) (hK : ∀ x ∈ K, F x < c) :
    ∃ F' : CotangentBundle I M → ℝ, ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F' ∧
      (∀ b, IsCompact (F' ⁻¹' Set.Iic b)) ∧
      IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) F' c ∧
      (∀ x ∈ vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff '' K, F' x < c) ∧
      ((symplecticForm I M).HasContractibleAlmostExistence Set.univ F' c →
        (magneticSymplecticForm σ).HasContractibleAlmostExistence Set.univ F c) := by
  set τ := vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
    (SmoothForm.degreeOneEquiv (-σ)).contMDiff
  refine ⟨F ∘ τ.symm, hF.comp τ.symm.contMDiff, fun b ↦ ?_,
    (τ.symm.isRegularValue_comp_iff (by simp)).2 hreg, ?_, fun hae ↦ ?_⟩
  · -- The sublevel sets of `F ∘ τ⁻¹` are the images under `τ` of those of `F`.
    rw [Set.preimage_comp, ← τ.image_eq_preimage_symm]
    exact (hFc b).image τ.continuous
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hK x hx
  · rw [hasContractibleAlmostExistence_magneticSymplecticForm_iff,
      Set.image_univ_of_surjective (EquivLike.surjective _)]
    exact hae

end CotangentBundle

end TauCeti
