/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Symplectization.Annihilator
public import TauCeti.Geometry.Contact.Symplectization.Trivialization
public import TauCeti.Geometry.Manifold.Diffeomorph.Annihilator
import TauCeti.Geometry.Contact.Symplectization.Components
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting contactomorphisms to the symplectization

Let $`\xi` on $`M` and $`\xi'` on $`N` be contact structures, with no defining one-forms or
coorientations chosen, and let $`h : M \to N` be a *contactomorphism*: a smooth diffeomorphism whose
differential carries $`\xi` onto $`\xi'`. The symplectization of $`\xi` is the complement
$`\xi^0 \setminus 0` of the zero section in the annihilator line $`\xi^0 \subset T\cdot M`, with the
tautological one-form $`\theta_z(v) = z(d\pi\, v)`
({name}`TauCeti.IsContactDistribution.annihilatorLiouvilleForm`), whose exterior derivative is
symplectic there.

The lift of $`h` to the annihilator lines is the diffeomorphism {name}`Diffeomorph.annihilatorLift`,
$`(x, p) \mapsto (h x, p \circ (dh_x)^{-1})`, the restriction of the cotangent lift of $`h`. This
file proves that it is the lift of $`h` to the symplectizations:

* it preserves the tautological one-form, $`\Phi^* \theta' = \theta`
  ({forward}`Diffeomorph.mpullback_annihilatorLift_annihilatorLiouvilleForm`), hence the symplectic
  form $`d\theta`
  ({forward}`Diffeomorph.mpullback_annihilatorLift_mextDerivₗ_annihilatorLiouvilleForm`);
* it maps the symplectization $`\xi^0 \setminus 0` onto $`\xi'^0 \setminus 0`
  ({forward}`Diffeomorph.annihilatorLift_mem_annihilatorPunctured_iff`);
* it is the only smooth map covering $`h` that preserves the tautological one-form
  ({forward}`Diffeomorph.eq_annihilatorLift_of_mpullback_annihilatorLiouvilleForm`); pointwise, a
  map differentiable at $`z`, covering $`h` near $`z` and preserving $`\theta` at $`z` agrees with
  the lift at $`z` ({forward}`Diffeomorph.apply_eq_annihilatorLift_of_annihilatorLiouvilleForm`).

No coorientation enters: the statements hold equally for contactomorphisms reversing a chosen
coorientation, which exchange the two halves of the punctured line over each point, and for
contact structures that are not the kernel of any global one-form.

In the trivializations $`\kappa_{\alpha} : (t, x) \mapsto e^t \alpha_x` of the annihilator lines by
one-forms $`\alpha` and $`\alpha'` with kernels $`\xi` and $`\xi'`
({name}`TauCeti.SmoothForm.symplectizationToAnnihilator`), the lift of a diffeomorphism $`h` with
$`h^* \alpha' = f \alpha`, written $`\Phi`, is explicit. Where $`f > 0` it is the lift
$`(t, x) \mapsto (t - \log f(x), h x)` of {name}`TauCeti.symplectizationLift`:

$`\Phi (\kappa_{\alpha} (t, x)) = \kappa_{\alpha}' (t - \log f(x), h x)`

({forward}`Diffeomorph.annihilatorLift_symplectizationToAnnihilator`), so on the positive halves
$`\Phi` is the lift of the cooriented symplectizations, which pulls $`e^t \alpha'` back to
$`e^t \alpha` ({name}`TauCeti.SmoothForm.mpullback_symplectizationLift_symplectization`). Where
$`f < 0` the lift reverses the coorientation and lands in the other half,

$`\Phi (\kappa_{\alpha} (t, x)) = \kappa_{-\alpha'} (t - \log(-f(x)), h x)`

({forward}`Diffeomorph.annihilatorLift_symplectizationToAnnihilator_of_neg`). These identities only
use that $`\xi` and $`\xi'` are smooth hyperplane fields. So for $`f > 0` the lift maps the image of
$`\kappa_{\alpha}` onto that of $`\kappa_{\alpha}'`, and for $`f < 0` onto that of
$`\kappa_{-\alpha'}`
({forward}`Diffeomorph.image_annihilatorLift_range_symplectizationToAnnihilator`,
{forward}`Diffeomorph.image_annihilatorLift_range_symplectizationToAnnihilator_of_neg`).

On a connected manifold these images are the two connected components of $`\xi^0 \setminus 0`
({name}`TauCeti.IsContactDistribution.connectedComponentIn_annihilatorPunctured_eq_range`). Hence a
contactomorphism $`g` of $`\xi = \ker \alpha` with $`g^* \alpha = f \alpha`, $`f < 0`, exchanges the
two components: its lift sends every covector of $`\xi^0 \setminus 0` to the component not
containing it ({forward}`Diffeomorph.disjoint_connectedComponentIn_annihilatorLift`), while it still
preserves $`\theta`. In the trivialization by $`\alpha`, by contrast, no map
$`(t, x) \mapsto (\varphi(t, x), g x)` covering $`g` preserves $`e^t \alpha`
({name}`TauCeti.SmoothForm.eq_symplectizationLift_of_mpullback_symplectization_eq`).

On the standard contact space $`V \times V \times \mathbb{R}` with
$`\alpha = dz - \langle p, dq \rangle`, the diffeomorphism $`e : (q, p, z) \mapsto (q, c p, c z)`
pulls $`\alpha` back to $`c \alpha`. A map $`(t, x) \mapsto (\varphi(t, x), e x)` preserves
$`e^t \alpha` exactly when $`c > 0` and $`\varphi(t, x) = t - \log c`
({forward}`TauCeti.mpullback_symplectization_innerProductContactForm_eq_iff_of_coe_eq`), and for
$`c < 0` the lift of $`e` exchanges the components of $`\xi^0 \setminus 0`
({forward}`TauCeti.disjoint_connectedComponentIn_annihilatorLift_innerProductContactForm_of_coe_eq`).
For $`V = \mathbb{R}` and $`c = -1` this is the map $`(x, y, z) \mapsto (-x, y, -z)` of
$`\mathbb{R}^3` with the form $`dz - x\, dy`, in the coordinates $`(q, p, z) = (y, x, z)` of
{name}`TauCeti.mpullback_innerProductContactForm_real`.

The preservation of $`\theta` is the naturality of the Liouville form under cotangent lifts
({name}`Diffeomorph.mpullback_cotangent_liouvilleForm`), pulled back along the inclusions of the
annihilator lines. Uniqueness holds because $`\theta` determines a covector $`z` from its values
$`\theta_z(v) = z(d\pi\, v)`, the derivative of the projection being surjective.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Springer, 1989,
  Appendix 4 (the symplectification of a contact manifold, and the lift of contact
  diffeomorphisms to it).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1 and Appendix B (symplectization of a contact structure).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped Manifold ContDiff

open TauCeti TauCeti.CotangentBundle

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Nonempty M] {ξ : Π x : M, Submodule ℝ (TangentSpace I x)}
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [Nonempty N] {ξ' : Π y : N, Submodule ℝ (TangentSpace J y)}
  (h : M ≃ₘ⟮I, J⟯ N) (hhξ : ∀ x v, v ∈ ξ x ↔ mfderiv I J h x v ∈ ξ' (h x))
  (hξ : IsContactDistribution I ∞ ξ) (hξ' : IsContactDistribution J ∞ ξ')

/-- $`C^{\infty + 1}` charts, needed by the annihilator bundle construction of
{name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness $`\infty`. -/
local instance instIsManifoldSymplectizationLiftSource : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- $`C^{\infty + 1}` charts on the target, as for the source. -/
local instance instIsManifoldSymplectizationLiftTarget : IsManifold J ((∞ : WithTop ℕ∞) + 1) N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- *The lift of a contactomorphism preserves the tautological one-form.* The lift of {lean}`h` to
the annihilator lines pulls the tautological one-form $`\theta'` of $`\xi'^0` back to that of
$`\xi^0`. -/
theorem mpullback_annihilatorLift_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    SmoothForm.mpullback
        (h.annihilatorLift hhξ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one)
        (h.annihilatorLift hhξ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one).contMDiff
        hξ'.annihilatorLiouvilleForm =
      hξ.annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  by
  rw [IsContactDistribution.annihilatorLiouvilleForm_def,
    IsContactDistribution.annihilatorLiouvilleForm_def,
    SmoothForm.mpullback_mpullback_of_comp_eq _ _
      (hξ.isContMDiffDistribution.contMDiff_annihilatorInclusion hξ.finrank_sub_one_add_one)
      h.cotangent.contMDiff
      (by rw [coe_annihilatorLift]; exact funext (h.annihilatorInclusion_annihilatorMap _ hhξ)),
    mpullback_cotangent_liouvilleForm]

/-- *The lift of a contactomorphism is symplectic.* The lift of {lean}`h` to the annihilator lines
pulls the exterior derivative $`d\theta'` of the tautological one-form of $`\xi'^0`, the symplectic
form of the symplectization of {lean}`ξ'`, back to $`d\theta`. -/
theorem mpullback_annihilatorLift_mextDerivₗ_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    SmoothForm.mpullback
        (h.annihilatorLift hhξ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one)
        (h.annihilatorLift hhξ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one).contMDiff
        (mextDerivₗ (J.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ'.annihilatorLiouvilleForm) =
      mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  by
  rw [← SmoothForm.mextDerivₗ_mpullback,
    h.mpullback_annihilatorLift_annihilatorLiouvilleForm hhξ hξ hξ']

/-- *The lift of a contactomorphism maps the symplectization onto the symplectization.* A
covector annihilating {lean}`ξ` is nonzero exactly when its lift is. -/
theorem annihilatorLift_mem_annihilatorPunctured_iff
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x} :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    h.annihilatorLift hhξ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
        hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one z ∈ hξ'.annihilatorPunctured ↔
      z ∈ hξ.annihilatorPunctured := by
  simp

/-- *The lift of a contactomorphism is determined pointwise by the tautological one-form.* Let
$`G : \xi^0 \to \xi'^0` be differentiable at {lean}`z`, cover {lean}`h` near {lean}`z`, and pull the
tautological one-form $`\theta'` of $`\xi'^0` back at {lean}`z` to that of $`\xi^0`. Then
{lean}`G z` is the lift of {lean}`h` at {lean}`z`. Only the behaviour of {lean}`G` near {lean}`z`
enters, so this also applies to lifts defined on the symplectization $`\xi^0 \setminus 0` alone. -/
theorem apply_eq_annihilatorLift_of_annihilatorLiouvilleForm
    {G : (TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x) →
      TotalSpace (Fin 1 → ℝ) fun y ↦ annihilatorSpace J ξ' y}
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x} :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    MDifferentiableAt (I.prod 𝓘(ℝ, Fin 1 → ℝ)) (J.prod 𝓘(ℝ, Fin 1 → ℝ)) G z →
      TotalSpace.proj ∘ G =ᶠ[nhds z] h ∘ TotalSpace.proj →
      (∀ v, hξ'.annihilatorLiouvilleForm.val (G z)
          ![mfderiv (I.prod 𝓘(ℝ, Fin 1 → ℝ)) (J.prod 𝓘(ℝ, Fin 1 → ℝ)) G z v] =
        hξ.annihilatorLiouvilleForm.val z ![v]) →
      G z = h.annihilatorLift hhξ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
        hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one z :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  by
  intro hG hproj hθ
  have hGz : (G z).proj = h z.proj := hproj.eq_of_nhds
  -- `θ' (dG v) = θ v` reads `(G z) (dh (dπ v)) = z (dπ v)`, since `π' ∘ G = h ∘ π` near `z`.
  have key (v : TangentSpace (I.prod 𝓘(ℝ, Fin 1 → ℝ)) z) :
      ((G z).snd : TangentSpace J (G z).proj →L[ℝ] ℝ)
          (mfderiv I J h z.proj (mfderiv (I.prod 𝓘(ℝ, Fin 1 → ℝ)) I TotalSpace.proj z v)) =
        (z.snd : TangentSpace I z.proj →L[ℝ] ℝ)
          (mfderiv (I.prod 𝓘(ℝ, Fin 1 → ℝ)) I TotalSpace.proj z v) := by
    have hπ' := mfderiv_comp_apply z
      ((contMDiff_proj (fun y ↦ annihilatorSpace J ξ' y) (G z)).mdifferentiableAt one_ne_zero)
      hG v
    have hπ := mfderiv_comp_apply z (h.mdifferentiable (by simp) z.proj)
      ((contMDiff_proj (fun x ↦ annihilatorSpace I ξ x) z).mdifferentiableAt one_ne_zero) v
    have hchain := hπ'.symm.trans ((DFunLike.congr_fun hproj.mfderiv_eq v).trans hπ)
    have hz := hθ v
    rw [IsContactDistribution.annihilatorLiouvilleForm_apply,
      IsContactDistribution.annihilatorLiouvilleForm_apply] at hz
    rw [← hz, ← hchain]
  rw [coe_annihilatorLift]
  refine totalSpace_annihilatorSpace_ext (hGz.trans (proj_annihilatorMap _ h hhξ z).symm)
    fun w ↦ ?_
  -- Every tangent vector at `h x` is `dh (dπ v)` for some tangent vector `v` of `ξ⁰` at `z`.
  obtain ⟨v, hv⟩ := mfderiv_proj_surjective (IB := I) z (mfderiv J I h.symm (h z.proj) w)
  have hw : mfderiv I J h z.proj (mfderiv (I.prod 𝓘(ℝ, Fin 1 → ℝ)) I TotalSpace.proj z v) = w := by
    rw [hv]
    exact h.mfderiv_apply_mfderiv_symm_apply (by simp) z.proj w
  rw [← hw, key, annihilatorMap_snd_apply_mfderiv]

/-- *The lift of a contactomorphism is the unique lift preserving the tautological one-form.* A
smooth map $`\Psi : \xi^0 \to \xi'^0` covering {lean}`h` and pulling the tautological one-form
$`\theta'` of $`\xi'^0` back to that of $`\xi^0` is the lift of {lean}`h` to the annihilator lines.
In particular, there is no freedom to rescale the fibres. -/
theorem eq_annihilatorLift_of_mpullback_annihilatorLiouvilleForm
    {Ψ : (TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x) →
      TotalSpace (Fin 1 → ℝ) fun y ↦ annihilatorSpace J ξ' y}
    (hproj : ∀ z, (Ψ z).proj = h z.proj) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    ∀ hΨ : ContMDiff (I.prod 𝓘(ℝ, Fin 1 → ℝ)) (J.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ Ψ,
      SmoothForm.mpullback Ψ hΨ hξ'.annihilatorLiouvilleForm = hξ.annihilatorLiouvilleForm →
        Ψ = h.annihilatorLift hhξ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  fun hΨ hθ ↦ funext fun z ↦
    h.apply_eq_annihilatorLift_of_annihilatorLiouvilleForm hhξ hξ hξ'
      ((hΨ z).mdifferentiableAt (by simp)) (Filter.Eventually.of_forall hproj) fun v ↦ by
        rw [← SmoothForm.mpullback_apply_one Ψ hΨ, hθ]

/-! ### The lift in contact-form trivializations -/

section Trivialization

variable {k k' : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {D' : Π y : N, Submodule ℝ (TangentSpace J y)}
  (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x)) (hD : IsContMDiffDistribution I ∞ k D)
  (hD' : IsContMDiffDistribution J ∞ k' D') (hk : k + 1 = finrank ℝ E) (hk' : k' + 1 = finrank ℝ F)
  {α : SmoothForm I M ℝ 1} {α' : SmoothForm J N ℝ 1} (hα : α.kerDistribution = D)
  (hα' : α'.kerDistribution = D') {f : M → ℝ}
  (hf : ∀ x, (SmoothForm.mpullback h h.contMDiff α').val x = f x • α.val x)

omit [Nonempty M] [Nonempty N] in
include hf in
/-- *The lift of a contactomorphism in contact-form trivializations.* If {lean}`h` pulls {lean}`α'`
back to $`f \alpha`, then at a point where {lean}`f` is positive the lift of {lean}`h` to the
annihilator lines sends the covector $`\kappa_{\alpha} (t, x) = e^t \alpha_x` to
$`\kappa_{\alpha}' (t - \log f(x), h x)`: in the trivializations by {lean}`α` and {lean}`α'` it is
the lift {name}`TauCeti.symplectizationLift` of the cooriented symplectizations. -/
theorem annihilatorLift_symplectizationToAnnihilator {p : ℝ × M} (hp : 0 < f p.2) :
    letI := hD.annihilatorFiberBundle hk
    letI := hD'.annihilatorFiberBundle hk'
    h.annihilatorLift hDD' hD hD' hk hk' (α.symplectizationToAnnihilator hα p) =
      α'.symplectizationToAnnihilator hα' (symplectizationLift h f p) :=
  letI := hD.annihilatorFiberBundle hk
  letI := hD'.annihilatorFiberBundle hk'
  annihilatorInclusion_injective J D' (Fin 1 → ℝ) <| by
    rw [coe_annihilatorLift, annihilatorInclusion_annihilatorMap,
      SmoothForm.annihilatorInclusion_symplectizationToAnnihilator,
      SmoothForm.annihilatorInclusion_symplectizationToAnnihilator]
    exact cotangent_symplectizationToCotangent hf hp

omit [Nonempty M] [Nonempty N] in
include hf in
/-- *The lift of a coorientation-reversing contactomorphism in contact-form trivializations.* If
{lean}`h` pulls {lean}`α'` back to $`f \alpha`, then at a point where {lean}`f` is negative the lift
of {lean}`h` to the annihilator lines sends the covector $`\kappa_{\alpha} (t, x) = e^t \alpha_x` to
$`\kappa_{-\alpha'} (t - \log(-f(x)), h x)`, in the other half of the annihilator line of $`\xi'`.
-/
theorem annihilatorLift_symplectizationToAnnihilator_of_neg {p : ℝ × M} (hp : f p.2 < 0) :
    letI := hD.annihilatorFiberBundle hk
    letI := hD'.annihilatorFiberBundle hk'
    h.annihilatorLift hDD' hD hD' hk hk' (α.symplectizationToAnnihilator hα p) =
      (-α').symplectizationToAnnihilator (SmoothForm.kerDistribution_neg.trans hα')
        (symplectizationLift h (-f) p) :=
  annihilatorLift_symplectizationToAnnihilator h hDD' hD hD' hk hk' hα
    (SmoothForm.kerDistribution_neg.trans hα')
    (fun x ↦ SmoothForm.mpullback_neg_apply_eq_neg_smul (hf x)) (neg_pos.2 hp)

omit [Nonempty M] [Nonempty N] in
include hf in
/-- *The lift of a coorientation-preserving contactomorphism is the lift of the cooriented
symplectizations.* If {lean}`h` pulls {lean}`α'` back to $`f \alpha` for an everywhere positive
{lean}`f`, then the lift of {lean}`h` to the annihilator lines restricts, through the
trivializations $`\kappa_{\alpha}` and $`\kappa_{\alpha}'`, to the map
$`(t, x) \mapsto (t - \log f(x), h x)` of {name}`TauCeti.symplectizationLift`. -/
theorem annihilatorLift_comp_symplectizationToAnnihilator (hf₀ : ∀ x, 0 < f x) :
    letI := hD.annihilatorFiberBundle hk
    letI := hD'.annihilatorFiberBundle hk'
    h.annihilatorLift hDD' hD hD' hk hk' ∘ α.symplectizationToAnnihilator hα =
      α'.symplectizationToAnnihilator hα' ∘ symplectizationLift h f :=
  funext fun p ↦
    annihilatorLift_symplectizationToAnnihilator h hDD' hD hD' hk hk' hα hα' hf (hf₀ p.2)

omit [Nonempty M] [Nonempty N] in
include hf in
/-- *The lift of a coorientation-preserving contactomorphism maps half onto half.* If {lean}`h`
pulls {lean}`α'` back to $`f \alpha` for an everywhere positive {lean}`f`, then the lift of
{lean}`h` to the annihilator lines maps the image of $`\kappa_{\alpha}`, the covectors that are
positive multiples of {lean}`α`, onto the image of $`\kappa_{\alpha}'`. -/
theorem image_annihilatorLift_range_symplectizationToAnnihilator (hf₀ : ∀ x, 0 < f x) :
    letI := hD.annihilatorFiberBundle hk
    letI := hD'.annihilatorFiberBundle hk'
    h.annihilatorLift hDD' hD hD' hk hk' '' range (α.symplectizationToAnnihilator hα) =
      range (α'.symplectizationToAnnihilator hα') := by
  let := hD.annihilatorFiberBundle hk
  let := hD'.annihilatorFiberBundle hk'
  rw [← Set.range_comp,
    annihilatorLift_comp_symplectizationToAnnihilator h hDD' hD hD' hk hk' hα hα' hf hf₀,
    Set.range_comp, (symplectizationLift_surjective (F := h) h.surjective f).range_eq, image_univ]

omit [Nonempty M] [Nonempty N] in
include hf in
/-- *The lift of a coorientation-reversing contactomorphism maps half onto the opposite half.* If
{lean}`h` pulls {lean}`α'` back to $`f \alpha` for an everywhere negative {lean}`f`, then the lift
of {lean}`h` to the annihilator lines maps the image of $`\kappa_{\alpha}`, the covectors that are
positive multiples of {lean}`α`, onto the image of $`\kappa_{-\alpha'}`, the covectors that are
negative multiples of {lean}`α'`. -/
theorem image_annihilatorLift_range_symplectizationToAnnihilator_of_neg (hf₀ : ∀ x, f x < 0) :
    letI := hD.annihilatorFiberBundle hk
    letI := hD'.annihilatorFiberBundle hk'
    h.annihilatorLift hDD' hD hD' hk hk' '' range (α.symplectizationToAnnihilator hα) =
      range ((-α').symplectizationToAnnihilator (SmoothForm.kerDistribution_neg.trans hα')) :=
  image_annihilatorLift_range_symplectizationToAnnihilator h hDD' hD hD' hk hk' hα
    (SmoothForm.kerDistribution_neg.trans hα')
    (fun x ↦ SmoothForm.mpullback_neg_apply_eq_neg_smul (hf x)) fun x ↦ neg_pos.2 (hf₀ x)

end Trivialization

/-! ### Exchange of the two halves -/

section Exchange

variable [BoundarylessManifold I M] [PreconnectedSpace M] {g : M ≃ₘ⟮I, I⟯ M}
  (hgξ : ∀ x v, v ∈ ξ x ↔ mfderiv I I g x v ∈ ξ (g x)) {α : SmoothForm I M ℝ 1}
  (hα : α.kerDistribution = ξ) {f : M → ℝ}
  (hf : ∀ x, (SmoothForm.mpullback g g.contMDiff α).val x = f x • α.val x)

include hα hf in
/-- *A coorientation-reversing contactomorphism exchanges the two components of the
symplectization.* Let $`\xi = \ker \alpha` be a contact structure on a preconnected manifold and let
{lean}`g` be a contactomorphism of {lean}`ξ` pulling {lean}`α` back to $`f \alpha` with {lean}`f`
everywhere negative. Then the lift of {lean}`g` to the symplectization $`\xi^0 \setminus 0` sends
every covector to the connected component not containing it: the component of $`\kappa_{\alpha}` to
that of $`\kappa_{-\alpha}`, and conversely. -/
theorem disjoint_connectedComponentIn_annihilatorLift (hf₀ : ∀ x, f x < 0)
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x}
    (hz : z ∈ hξ.annihilatorPunctured) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    Disjoint (connectedComponentIn (hξ.annihilatorPunctured : Set _) z)
      (connectedComponentIn (hξ.annihilatorPunctured : Set _)
        (g.annihilatorLift hgξ hξ.isContMDiffDistribution hξ.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ.finrank_sub_one_add_one z)) := by
  let := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  have hα₀ : ∀ x, α.val x ≠ 0 :=
    (SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution.2 (hα ▸ hξ)).apply_ne_zero
  have hneg := SmoothForm.kerDistribution_neg.trans hα
  have hdisj := SmoothForm.disjoint_range_symplectizationToAnnihilator_neg hα hα₀
  rcases (SmoothForm.mem_range_symplectizationToAnnihilator_or_neg_iff hα hα₀).2
    (hξ.mem_annihilatorPunctured.1 hz) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · -- The half of `α` goes to the half of `-α`.
    rw [hξ.connectedComponentIn_annihilatorPunctured_eq_range hα p,
      annihilatorLift_symplectizationToAnnihilator_of_neg g hgξ _ _ _ _ hα hα hf (hf₀ p.2),
      hξ.connectedComponentIn_annihilatorPunctured_eq_range hneg]
    exact hdisj
  · -- The half of `-α` goes to the half of `α`, since `g^* α = (-f) (-α)` with `-f > 0`.
    have hf' (x : M) : (SmoothForm.mpullback g g.contMDiff α).val x = -f x • (-α).val x := by
      rw [hf x, NegMemClass.coe_neg, Pi.neg_apply, neg_smul_neg]
    rw [hξ.connectedComponentIn_annihilatorPunctured_eq_range hneg p,
      annihilatorLift_symplectizationToAnnihilator g hgξ _ _ _ _ hneg hα hf' (neg_pos.2 (hf₀ p.2)),
      hξ.connectedComponentIn_annihilatorPunctured_eq_range hα]
    exact hdisj.symm

end Exchange

end Diffeomorph

/-! ### The standard contact space -/

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- *The scalings of the standard contact space and the symplectization.* Let {lean}`e` be the
diffeomorphism $`(q, p, z) \mapsto (q, c p, c z)` of $`V \times V \times \mathbb{R}`, which pulls
the standard contact form $`\alpha = dz - \langle p, dq \rangle` back to $`c \alpha`. A map
$`(t, x) \mapsto (\varphi(t, x), e x)` covering {lean}`e` pulls the symplectization form
$`e^t \alpha` back to itself exactly when $`c > 0` and $`\varphi(t, x) = t - \log c`. In particular,
for $`c < 0`, such as for $`(q, p, z) \mapsto (q, -p, -z)`, no map covering {lean}`e` preserves
$`e^t \alpha`. -/
theorem mpullback_symplectization_innerProductContactForm_eq_iff_of_coe_eq {c : ℝ}
    {e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ)} (he : ⇑e = fun x ↦ (x.1, c • x.2))
    {φ : ℝ × (V × V × ℝ) → ℝ} (hφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, V × V × ℝ)) 𝓘(ℝ) ∞ φ) :
    SmoothForm.mpullback (fun p ↦ (φ p, e p.2)) (hφ.prodMk (e.contMDiff.comp contMDiff_snd))
        (innerProductContactForm V).symplectization =
      (innerProductContactForm V).symplectization ↔
        0 < c ∧ φ = fun p ↦ p.1 - Real.log c := by
  have hpull := mpullback_innerProductContactForm_apply_of_coe_eq he
  constructor
  · intro h
    obtain ⟨hc, hφe⟩ := SmoothForm.eq_symplectizationLift_of_mpullback_symplectization_eq
      e.contMDiff hpull (isContactForm_innerProductContactForm V).apply_ne_zero hφ h
    exact ⟨hc 0, funext fun p ↦ by simpa using congrArg Prod.fst (congrFun hφe p)⟩
  · rintro ⟨hc, rfl⟩
    -- The map `(t, x) ↦ (t - log c, e x)` is the lift `symplectizationLift e (fun _ ↦ c)`.
    convert SmoothForm.mpullback_symplectizationLift_symplectization e.contMDiff contMDiff_const
      (fun _ ↦ hc) hpull <;> simp

/-- *The scalings with negative factor exchange the components of the symplectization.* For
$`c < 0`, the diffeomorphism $`(q, p, z) \mapsto (q, c p, c z)` of $`V \times V \times \mathbb{R}`,
such as $`(q, p, z) \mapsto (q, -p, -z)`, is a contactomorphism of the standard contact structure
$`\ker \alpha`, $`\alpha = dz - \langle p, dq \rangle`, reversing its coorientation. Its lift to the
symplectization $`\xi^0 \setminus 0` of $`\xi = \ker \alpha` preserves the tautological one-form
({name}`Diffeomorph.mpullback_annihilatorLift_annihilatorLiouvilleForm`) and sends every covector to
the connected component not containing it. -/
theorem disjoint_connectedComponentIn_annihilatorLift_innerProductContactForm_of_coe_eq
    [FiniteDimensional ℝ V] {c : ℝ} (hc : c < 0) {e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ)}
    (he : ⇑e = fun x ↦ (x.1, c • x.2))
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦
      annihilatorSpace 𝓘(ℝ, V × V × ℝ) (innerProductContactForm V).kerDistribution x}
    (hz : z ∈ IsContactDistribution.annihilatorPunctured
      ((isContactForm_innerProductContactForm V).isContactDistribution_kerDistribution (n := ∞))) :
    let hξ : IsContactDistribution 𝓘(ℝ, V × V × ℝ) ∞ (innerProductContactForm V).kerDistribution :=
      (isContactForm_innerProductContactForm V).isContactDistribution_kerDistribution
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    Disjoint (connectedComponentIn (hξ.annihilatorPunctured : Set _) z)
      (connectedComponentIn (hξ.annihilatorPunctured : Set _)
        (e.annihilatorLift (fun x v ↦ (Diffeomorph.isContactomorphism_iff.1
            (isContactomorphism_innerProductContactForm_of_coe_eq hc.ne he) x v).symm)
          hξ.isContMDiffDistribution hξ.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ.finrank_sub_one_add_one z)) :=
  Diffeomorph.disjoint_connectedComponentIn_annihilatorLift _ _ rfl
    (mpullback_innerProductContactForm_apply_of_coe_eq he) (fun _ ↦ hc) hz

end TauCeti
