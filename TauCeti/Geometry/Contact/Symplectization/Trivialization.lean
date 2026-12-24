/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Annihilator
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import scripts.DocRoles

set_option doc.verso true

/-!
# The contact-form trivialization of the symplectization

Let $`\xi` be a contact structure on a finite-dimensional manifold $`M`. Its symplectization is the
complement $`\xi^0 \setminus 0` of the zero section in the annihilator line
$`\xi^0 \subset T\cdot M`, with the tautological one-form $`\theta_z(v) = z(d\pi\, v)`
({name}`TauCeti.IsContactDistribution.annihilatorLiouvilleForm`) and the symplectic form $`d\theta`.
This needs no coorientation of $`\xi`.

When $`\xi = \ker \alpha` for a global one-form $`\alpha`, the map

$`\kappa_{\alpha} : \mathbb{R} \times M \to \xi^0`, $`(t, x) \mapsto e^t \alpha_x`

({forward}`TauCeti.SmoothForm.symplectizationToAnnihilator`) identifies the usual symplectization
$`\mathbb{R} \times M`, with the form $`e^t \alpha`, with one half of $`\xi^0 \setminus 0`. Composed
with the inclusion $`\xi^0 \to T\cdot M` it is the map $`(t, x) \mapsto e^t \alpha_x` into the
cotangent bundle ({name}`TauCeti.SmoothForm.symplectizationToCotangent`). This file proves:

* $`\kappa_{\alpha}` is smooth and pulls $`\theta` back to the symplectization form $`e^t \alpha`,
  hence $`d\theta` back to $`d(e^t \alpha)`
  ({forward}`TauCeti.SmoothForm.mpullback_symplectizationToAnnihilator_annihilatorLiouvilleForm`);
* for nowhere vanishing $`\alpha`, $`\kappa_{\alpha}` is injective, its image consists of the
  covectors that are positive multiples of $`\alpha`, and the images of $`\kappa_{\alpha}` and
  $`\kappa_{-\alpha}` are disjoint and together form $`\xi^0 \setminus 0`
  ({forward}`TauCeti.SmoothForm.mem_range_symplectizationToAnnihilator_or_neg_iff`);
* for a contact form $`\alpha` on a boundaryless manifold, $`\kappa_{\alpha}` is a local
  diffeomorphism ({forward}`TauCeti.SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator`). So
  $`\kappa_{\alpha}` is a diffeomorphism from $`\mathbb{R} \times M` onto an open half of
  $`\xi^0 \setminus 0` ({forward}`TauCeti.SmoothForm.symplectizationAnnihilatorDiffeomorph`)
  carrying $`e^t \alpha` to $`\theta` and $`d(e^t \alpha)` to $`d\theta`
  ({forward}`TauCeti.SmoothForm.mpullback_symplectizationAnnihilatorDiffeomorph_annihilatorLiouvilleForm`);
* changing the contact form to $`\beta = f \alpha` changes the trivialization by the lift
  $`(t, x) \mapsto (t - \log f(x), x)` of the identity when $`f > 0`
  ({forward}`TauCeti.SmoothForm.symplectizationToAnnihilator_symplectizationLift`), and exchanges
  the two halves when $`f < 0`
  ({forward}`TauCeti.SmoothForm.symplectizationToAnnihilator_symplectizationLift_neg`).

In the coordinate $`r = e^t` on the fibres, these are the trivializations of the punctured dual
contact line $`L^* \setminus 0` with positive fibre coordinate $`r` in which $`\theta = r \alpha`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Springer, 1989,
  Appendix 4 (the symplectification of a contact manifold).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1 and Appendix B (symplectization of a contact structure).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped Manifold ContDiff

namespace TauCeti

open CotangentBundle

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ξ : Π x : M, Submodule ℝ (TangentSpace I x)} {α : SmoothForm I M ℝ 1}

/-- The covector $`e^t \alpha_x` annihilates $`\xi x` when $`\xi = \ker \alpha`. -/
private theorem exp_smul_degreeOneEquiv_mem_annihilatorSpace (hα : α.kerDistribution = ξ)
    (p : ℝ × M) : Real.exp p.1 • degreeOneEquiv α p.2 ∈ annihilatorSpace I ξ p.2 := by
  rw [mem_annihilatorSpace_iff]
  intro v hv
  rw [← hα, mem_kerDistribution] at hv
  simp [hv]

/-- The *contact-form trivialization* $`\kappa_{\alpha} : \mathbb{R} \times M \to \xi^0`,
$`(t, x) \mapsto e^t \alpha_x`, of the annihilator line of the hyperplane field
$`\xi = \ker \alpha`. It pulls the tautological one-form back to $`e^t \alpha`
({forward}`TauCeti.SmoothForm.mpullback_symplectizationToAnnihilator_annihilatorLiouvilleForm`). For
a contact form {lean}`α` on a boundaryless manifold it is an injective local diffeomorphism
({forward}`TauCeti.SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator`), hence a
diffeomorphism of the symplectization $`\mathbb{R} \times M` onto one half of $`\xi^0 \setminus 0`
({forward}`TauCeti.SmoothForm.symplectizationAnnihilatorDiffeomorph`). -/
def symplectizationToAnnihilator (α : SmoothForm I M ℝ 1) (hα : α.kerDistribution = ξ)
    (p : ℝ × M) : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x :=
  TotalSpace.mk' (Fin 1 → ℝ) p.2 ⟨_, exp_smul_degreeOneEquiv_mem_annihilatorSpace hα p⟩

variable (hα : α.kerDistribution = ξ)

/-- The covector $`\kappa_{\alpha}(t, x) = e^t \alpha_x` lies over $`x`. -/
@[simp]
theorem proj_symplectizationToAnnihilator (p : ℝ × M) :
    (α.symplectizationToAnnihilator hα p).proj = p.2 :=
  (rfl)

/-- The covector $`\kappa_{\alpha}(t, x)` evaluates a tangent vector {lean}`v` to
$`e^t \alpha_x(v)`. -/
@[simp]
theorem symplectizationToAnnihilator_snd_apply (p : ℝ × M)
    (v : TangentSpace I (α.symplectizationToAnnihilator hα p).proj) :
    ((α.symplectizationToAnnihilator hα p).snd :
        TangentSpace I (α.symplectizationToAnnihilator hα p).proj →L[ℝ] ℝ) v =
      Real.exp p.1 * α.val p.2 ![v] := by
  -- The base point `(κ_α p).proj` is `p.2` by definition, so `v` is a tangent vector at `p.2`.
  have key (w : TangentSpace I p.2) :
      (Real.exp p.1 • degreeOneEquiv α p.2) w = Real.exp p.1 * α.val p.2 ![w] := by
    rw [_root_.smul_apply, degreeOneEquiv_apply_apply_vec, smul_eq_mul]
  exact key v

/-- Followed by the inclusion $`\xi^0 \to T\cdot M`, the trivialization $`\kappa_{\alpha}` is the
map $`(t, x) \mapsto e^t \alpha_x` into the cotangent bundle. -/
@[simp]
theorem annihilatorInclusion_symplectizationToAnnihilator (p : ℝ × M) :
    annihilatorInclusion I ξ (Fin 1 → ℝ) (α.symplectizationToAnnihilator hα p) =
      α.symplectizationToCotangent p := by
  rw [annihilatorInclusion_apply]
  exact CotangentBundle.ext (by simp) fun v ↦ (symplectizationToAnnihilator_snd_apply hα p v).trans
    (symplectizationToCotangent_snd_apply α p v).symm

/-- Followed by the inclusion $`\xi^0 \to T\cdot M`, the trivialization $`\kappa_{\alpha}` is the
map $`(t, x) \mapsto e^t \alpha_x` into the cotangent bundle. -/
theorem annihilatorInclusion_comp_symplectizationToAnnihilator :
    annihilatorInclusion I ξ (Fin 1 → ℝ) ∘ α.symplectizationToAnnihilator hα =
      α.symplectizationToCotangent :=
  funext <| annihilatorInclusion_symplectizationToAnnihilator hα

/-- A covector of $`\xi^0` lies in the image of $`\kappa_{\alpha}` exactly when, as a covector of
$`T\cdot M`, it lies in the image of $`(t, x) \mapsto e^t \alpha_x`. -/
private theorem mem_range_symplectizationToAnnihilator_iff_mk
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x} :
    z ∈ range (α.symplectizationToAnnihilator hα) ↔
      (⟨z.proj, z.snd⟩ : CotangentBundle I M) ∈ range α.symplectizationToCotangent := by
  rw [← annihilatorInclusion_apply, ← annihilatorInclusion_comp_symplectizationToAnnihilator hα,
    range_comp, (annihilatorInclusion_injective I ξ (Fin 1 → ℝ)).mem_set_image]

/-- For a nowhere vanishing one-form {lean}`α`, the trivialization $`\kappa_{\alpha}` is injective.
-/
theorem symplectizationToAnnihilator_injective (hα₀ : ∀ x, α.val x ≠ 0) :
    Injective (α.symplectizationToAnnihilator hα) := fun _ _ h ↦
  symplectizationToCotangent_injective hα₀ <| by
    simpa using congrArg (annihilatorInclusion I ξ (Fin 1 → ℝ)) h

/-- A covector of $`\xi^0` lies in the image of $`\kappa_{\alpha}` exactly when it is a positive
multiple of the value of {lean}`α` at its base point. -/
theorem mem_range_symplectizationToAnnihilator_iff
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x} :
    z ∈ range (α.symplectizationToAnnihilator hα) ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ v, (z.snd : TangentSpace I z.proj →L[ℝ] ℝ) v = c * α.val z.proj ![v] := by
  rw [mem_range_symplectizationToAnnihilator_iff_mk, mem_range_symplectizationToCotangent_iff]

/-- For a nowhere vanishing one-form {lean}`α`, the images of the trivializations $`\kappa_{\alpha}`
and $`\kappa_{-\alpha}` are disjoint. -/
theorem disjoint_range_symplectizationToAnnihilator_neg (hα₀ : ∀ x, α.val x ≠ 0) :
    Disjoint (range (α.symplectizationToAnnihilator hα))
      (range ((-α).symplectizationToAnnihilator (kerDistribution_neg.trans hα))) := by
  rw [← disjoint_image_iff (annihilatorInclusion_injective I ξ (Fin 1 → ℝ)), ← range_comp,
    ← range_comp, annihilatorInclusion_comp_symplectizationToAnnihilator,
    annihilatorInclusion_comp_symplectizationToAnnihilator]
  exact disjoint_range_symplectizationToCotangent_neg hα₀

/-- *The two halves of the symplectization.* For a nowhere vanishing one-form {lean}`α` with kernel
{lean}`ξ`, a covector of $`\xi^0` lies in the image of $`\kappa_{\alpha}` or in that of
$`\kappa_{-\alpha}` exactly when it is nonzero. So the images of the two trivializations are the two
halves of $`\xi^0 \setminus 0`. -/
theorem mem_range_symplectizationToAnnihilator_or_neg_iff (hα₀ : ∀ x, α.val x ≠ 0)
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x} :
    z ∈ range (α.symplectizationToAnnihilator hα) ∨
        z ∈ range ((-α).symplectizationToAnnihilator (kerDistribution_neg.trans hα)) ↔
      z.snd ≠ 0 := by
  rw [mem_range_symplectizationToAnnihilator_iff_mk, mem_range_symplectizationToAnnihilator_iff_mk,
    mem_range_symplectizationToCotangent_or_neg_iff (hα₀ z.proj)]
  -- Every covector of `ξ⁰` vanishes on `ker α = ξ`.
  refine ⟨fun h h0 ↦ h.1 (by rw [h0, ZeroMemClass.coe_zero]), fun h ↦
    ⟨fun h0 ↦ h (Subtype.ext h0), fun v hv ↦ ?_⟩⟩
  exact mem_annihilatorSpace_iff.1 z.snd.property v
    (by rw [← congrFun hα z.proj, mem_kerDistribution]; exact hv)

/-- For a nowhere vanishing one-form {lean}`α`, the trivialization $`\kappa_{\alpha}` takes values
in $`\xi^0 \setminus 0`. -/
theorem symplectizationToAnnihilator_snd_ne_zero (hα₀ : ∀ x, α.val x ≠ 0) (p : ℝ × M) :
    (α.symplectizationToAnnihilator hα p).snd ≠ 0 :=
  (mem_range_symplectizationToAnnihilator_or_neg_iff hα hα₀).1 (.inl ⟨p, rfl⟩)

/-! ### Change of contact form -/

/-- *Change of contact form.* If $`\beta = f \alpha` for a positive function {lean}`f`, the
trivializations of $`\xi^0` by {lean}`α` and by {lean}`β` differ by the lift
$`(t, x) \mapsto (t - \log f(x), x)` of the identity:
$`\kappa_{\beta}(t - \log f(x), x) = \kappa_{\alpha}(t, x)`. -/
theorem symplectizationToAnnihilator_symplectizationLift {β : SmoothForm I M ℝ 1} {f : M → ℝ}
    (hf : ∀ x, 0 < f x) (hβ : ∀ x, β.val x = f x • α.val x) (p : ℝ × M) :
    β.symplectizationToAnnihilator ((kerDistribution_of_eq_smul (fun x ↦ (hf x).ne') hβ).trans hα)
        (symplectizationLift id f p) =
      α.symplectizationToAnnihilator hα p := by
  rw [symplectizationLift_apply]
  refine annihilatorInclusion_injective I ξ (Fin 1 → ℝ) ?_
  rw [annihilatorInclusion_symplectizationToAnnihilator,
    annihilatorInclusion_symplectizationToAnnihilator]
  refine CotangentBundle.ext (by simp) fun v ↦ (symplectizationToCotangent_snd_apply β _ v).trans
    (Eq.trans ?_ (symplectizationToCotangent_snd_apply α p v).symm)
  simp only [id, hβ, _root_.smul_apply, smul_eq_mul, Real.exp_sub,
    Real.exp_log (hf p.2)]
  field_simp [(hf p.2).ne']

/-- *Change of contact form reversing the coorientation.* If $`\beta = f \alpha` for a negative
function {lean}`f`, the trivialization of $`\xi^0` by {lean}`β` restricts to the half of $`-\alpha`:
$`\kappa_{\beta}(t - \log(-f(x)), x) = \kappa_{-\alpha}(t, x)`. -/
theorem symplectizationToAnnihilator_symplectizationLift_neg {β : SmoothForm I M ℝ 1} {f : M → ℝ}
    (hf : ∀ x, f x < 0) (hβ : ∀ x, β.val x = f x • α.val x) (p : ℝ × M) :
    β.symplectizationToAnnihilator ((kerDistribution_of_eq_smul (fun x ↦ (hf x).ne) hβ).trans hα)
        (symplectizationLift id (-f) p) =
      (-α).symplectizationToAnnihilator (kerDistribution_neg.trans hα) p :=
  symplectizationToAnnihilator_symplectizationLift (kerDistribution_neg.trans hα)
    (fun x ↦ neg_pos.2 (hf x)) (fun x ↦ by simp [hβ]) p

/-! ### Smoothness and the symplectic forms -/

section Smooth

variable [FiniteDimensional ℝ E] [Nonempty M] (hξ : IsContactDistribution I ∞ ξ)

/-- $`C^{\infty + 1}` charts, needed by the annihilator bundle construction of
{name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness $`\infty`. -/
local instance : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)

omit [Nonempty M] in
/-- The trivialization $`\kappa_{\alpha}` of the annihilator line of a smooth corank-one
distribution $`\xi = \ker \alpha` is smooth, for the manifold structure of the annihilator bundle.
-/
theorem contMDiff_symplectizationToAnnihilator {k : ℕ} (hD : IsContMDiffDistribution I ∞ k ξ)
    (hk : k + 1 = finrank ℝ E) :
    letI := hD.annihilatorFiberBundle hk
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ (α.symplectizationToAnnihilator hα) :=
  letI := hD.annihilatorFiberBundle hk
  fun p ↦ by
  -- The inclusion `ξ⁰ → T*M` is a smooth embedding, and its composite with `κ_α` is smooth.
  have hj := hD.isSmoothEmbedding_annihilatorInclusion (n := ∞) hk
  have hκ := α.contMDiff_symplectizationToCotangent
  rw [ContMDiffAt.iff_comp_isImmersionAt (hj.isImmersion.isImmersionAt _),
    hj.isEmbedding.isInducing.continuousAt_iff,
    annihilatorInclusion_comp_symplectizationToAnnihilator]
  exact ⟨hκ.continuous.continuousAt, hκ p⟩

/-- *The trivialization is tautological.* The trivialization $`\kappa_{\alpha}` of the annihilator
line of a contact structure $`\xi = \ker \alpha` pulls the tautological one-form $`\theta` back to
the symplectization form $`e^t \alpha`. -/
@[simp]
theorem mpullback_symplectizationToAnnihilator_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    mpullback (α.symplectizationToAnnihilator hα)
        (contMDiff_symplectizationToAnnihilator hα hξ.isContMDiffDistribution
          hξ.finrank_sub_one_add_one) hξ.annihilatorLiouvilleForm =
      α.symplectization :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  -- `θ` is the pullback of the Liouville form along `ξ⁰ → T*M`, whose composite with `κ_α` is
  -- `(t, x) ↦ eᵗ α_x`.
  rw [IsContactDistribution.annihilatorLiouvilleForm_def, mpullback_mpullback]
  apply Subtype.ext
  rw [coe_mpullback, annihilatorInclusion_comp_symplectizationToAnnihilator,
    ← coe_mpullback _ α.contMDiff_symplectizationToCotangent,
    mpullback_symplectizationToCotangent_liouvilleForm]

/-- *The trivialization is symplectic.* The trivialization $`\kappa_{\alpha}` of the annihilator
line of a contact structure $`\xi = \ker \alpha` pulls the symplectic form $`d\theta` of
$`\xi^0 \setminus 0` back to the exterior derivative $`d(e^t \alpha)` of the symplectization form.
-/
theorem mpullback_symplectizationToAnnihilator_mextDerivₗ_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    mpullback (α.symplectizationToAnnihilator hα)
        (contMDiff_symplectizationToAnnihilator hα hξ.isContMDiffDistribution
          hξ.finrank_sub_one_add_one)
        (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm) =
      mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by rw [← mextDerivₗ_mpullback, mpullback_symplectizationToAnnihilator_annihilatorLiouvilleForm]

/-- For a one-form {lean}`α` whose kernel is a contact structure {lean}`ξ`, the differential of the
trivialization $`\kappa_{\alpha}` is injective at every point. -/
theorem injective_mfderiv_symplectizationToAnnihilator (p : ℝ × M) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    Injective (mfderiv (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Fin 1 → ℝ))
      (α.symplectizationToAnnihilator hα) p) :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  by
  have hκ := (contMDiff_symplectizationToAnnihilator hα hξ.isContMDiffDistribution
    hξ.finrank_sub_one_add_one p).mdifferentiableAt (by simp)
  have hj := (hξ.isContMDiffDistribution.contMDiff_annihilatorInclusion (n := ∞)
    hξ.finrank_sub_one_add_one (α.symplectizationToAnnihilator hα p)).mdifferentiableAt (by simp)
  have hαc : α.IsContactForm :=
    isContactForm_iff_isContactDistribution_kerDistribution.2 (hα ▸ hξ)
  have h := hαc.injective_mfderiv_symplectizationToCotangent p
  rw [← annihilatorInclusion_comp_symplectizationToAnnihilator hα, mfderiv_comp p hj hκ,
    ContinuousLinearMap.coe_comp] at h
  exact h.of_comp

/-- *The trivialization is a local diffeomorphism.* On a boundaryless manifold, the trivialization
$`\kappa_{\alpha}` of the annihilator line by a one-form {lean}`α` whose kernel is a contact
structure {lean}`ξ` is a local diffeomorphism. Since it is injective
({name}`TauCeti.SmoothForm.symplectizationToAnnihilator_injective`), it is a diffeomorphism from
$`\mathbb{R} \times M` onto its open image
({forward}`TauCeti.SmoothForm.symplectizationAnnihilatorDiffeomorph`), the half of
$`\xi^0 \setminus 0` described by
{name}`TauCeti.SmoothForm.mem_range_symplectizationToAnnihilator_iff`. -/
theorem isLocalDiffeomorph_symplectizationToAnnihilator [BoundarylessManifold I M] :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    IsLocalDiffeomorph (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
      (α.symplectizationToAnnihilator hα) :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  fun p ↦ isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiff_symplectizationToAnnihilator hα hξ.isContMDiffDistribution
      hξ.finrank_sub_one_add_one).contMDiffOn isOpen_univ (mem_univ p)
    BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_symplectizationToAnnihilator hα hξ p)
    (by simp [Module.finrank_prod, add_comm])

/-! ### The trivialization as a diffeomorphism onto one half -/

section Diffeomorph

variable [BoundarylessManifold I M]

/-- *The contact-form trivialization as a diffeomorphism.* On a boundaryless manifold, the
trivialization $`\kappa_{\alpha} : (t, x) \mapsto e^t \alpha_x` of the annihilator line of a contact
structure $`\xi = \ker \alpha` is a diffeomorphism from the symplectization $`\mathbb{R} \times M`
onto its image. This image is the open half of $`\xi^0 \setminus 0` consisting of the positive
multiples of {lean}`α` ({name}`TauCeti.SmoothForm.mem_range_symplectizationToAnnihilator_iff`), and
it is a connected component of $`\xi^0 \setminus 0` when {lean}`M` is preconnected. -/
def symplectizationAnnihilatorDiffeomorph :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    (ℝ × M) ≃ₘ⟮𝓘(ℝ).prod I, I.prod 𝓘(ℝ, Fin 1 → ℝ)⟯
      (isLocalDiffeomorph_symplectizationToAnnihilator hα hξ).image :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  (isLocalDiffeomorph_symplectizationToAnnihilator hα hξ).diffeomorphOfInjective
    (symplectizationToAnnihilator_injective hα
      (isContactForm_iff_isContactDistribution_kerDistribution.2 (hα ▸ hξ)).apply_ne_zero)

/-- The diffeomorphism onto the image of $`\kappa_{\alpha}` evaluates as $`\kappa_{\alpha}`. -/
@[simp]
theorem coe_symplectizationAnnihilatorDiffeomorph_apply (p : ℝ × M) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    (symplectizationAnnihilatorDiffeomorph hα hξ p :
        TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x) =
      α.symplectizationToAnnihilator hα p :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply _ _ p

/-- The trivialization $`\kappa_{\alpha}` undoes the inverse of the diffeomorphism onto its image:
every covector {lean}`z` of the image is $`\kappa_{\alpha}` of its preimage. -/
@[simp]
theorem symplectizationToAnnihilator_symplectizationAnnihilatorDiffeomorph_symm
    (z : letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
      haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
      haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
        hξ.finrank_sub_one_add_one
      (isLocalDiffeomorph_symplectizationToAnnihilator hα hξ).image) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    α.symplectizationToAnnihilator hα ((symplectizationAnnihilatorDiffeomorph hα hξ).symm z) =
      z :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  IsLocalDiffeomorph.apply_diffeomorphOfInjective_symm _ _ z

/-- The image of the trivialization $`\kappa_{\alpha}` lies in the symplectization
$`\xi^0 \setminus 0`. -/
theorem image_isLocalDiffeomorph_symplectizationToAnnihilator_le_annihilatorPunctured :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    (isLocalDiffeomorph_symplectizationToAnnihilator hα hξ).image ≤ hξ.annihilatorPunctured :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  rintro _ ⟨p, rfl⟩
  exact hξ.mem_annihilatorPunctured.2 (symplectizationToAnnihilator_snd_ne_zero hα
    (isContactForm_iff_isContactDistribution_kerDistribution.2 (hα ▸ hξ)).apply_ne_zero p)

/-- *The diffeomorphism onto one half is tautological.* The diffeomorphism from
$`\mathbb{R} \times M` onto the image of $`\kappa_{\alpha}` pulls the tautological one-form
$`\theta`, restricted to that image, back to the symplectization form $`e^t \alpha`. -/
@[simp]
theorem mpullback_symplectizationAnnihilatorDiffeomorph_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    mpullback (symplectizationAnnihilatorDiffeomorph hα hξ)
        (symplectizationAnnihilatorDiffeomorph hα hξ).contMDiff
        (mpullback (Subtype.val :
            (isLocalDiffeomorph_symplectizationToAnnihilator hα hξ).image → _)
          contMDiff_subtypeVal hξ.annihilatorLiouvilleForm) =
      α.symplectization :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  -- The composite of the diffeomorphism with the inclusion of the image is `κ_α`.
  have hcomp : Subtype.val ∘ ⇑(symplectizationAnnihilatorDiffeomorph hα hξ) =
      α.symplectizationToAnnihilator hα :=
    funext <| coe_symplectizationAnnihilatorDiffeomorph_apply hα hξ
  simp only [mpullback_mpullback, hcomp]
  exact mpullback_symplectizationToAnnihilator_annihilatorLiouvilleForm hα hξ

/-- *The diffeomorphism onto one half is symplectic.* The diffeomorphism from $`\mathbb{R} \times M`
onto the image of $`\kappa_{\alpha}` pulls the symplectic form $`d\theta`, restricted to that image,
back to $`d(e^t \alpha)`. -/
theorem mpullback_symplectizationAnnihilatorDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    mpullback (symplectizationAnnihilatorDiffeomorph hα hξ)
        (symplectizationAnnihilatorDiffeomorph hα hξ).contMDiff
        (mpullback (Subtype.val :
            (isLocalDiffeomorph_symplectizationToAnnihilator hα hξ).image → _)
          contMDiff_subtypeVal
          (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm)) =
      mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  rw [← mextDerivₗ_mpullback, ← mextDerivₗ_mpullback,
    mpullback_symplectizationAnnihilatorDiffeomorph_annihilatorLiouvilleForm]

end Diffeomorph

end Smooth

end SmoothForm

end TauCeti
