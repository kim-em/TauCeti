/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ContactElements
public import TauCeti.Geometry.Contact.Symplectization.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Symplectization
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectization of the space of contact elements of the plane

The space of contact elements of the plane is $`M = \mathbb{R}^2 \times \mathbb{R}P^1`, modelled as
$`\mathbb{R}^2 \times \operatorname{AddCircle}(\pi)`, with the contact structure $`\xi` of tangent
vectors whose $`\mathbb{R}^2`-component lies on the contact element at their base point
({name}`TauCeti.contactElementDistribution`). This contact structure is not coorientable, so its
symplectization is not a product $`\mathbb{R} \times M` trivialized by a contact form: it is the
complement $`\xi^0 \setminus 0` of the zero section in the annihilator line of $`\xi`
({name}`TauCeti.IsContactDistribution.annihilatorPunctured`), with the tautological one-form
$`\theta`. This file identifies it with the punctured cotangent bundle
$`T\cdot\mathbb{R}^2 \setminus 0` of the plane, carrying $`\theta` to the Liouville form
$`p_1 dx + p_2 dy`.

A nonzero covector $`p` of $`\mathbb{R}^2` determines the line $`\ker p`, a contact element of the
plane. Its angle class $`\operatorname{contactElementOfCovector}(p) \in \mathbb{R} / \pi\mathbb{Z}`
is the class of the argument of $`(p(1, 0), p(0, 1))`, so that
$`\operatorname{contactElementLine}(\operatorname{contactElementOfCovector}(p)) = \ker p`
({forward}`TauCeti.contactElementLine_contactElementOfCovector`). It depends smoothly on $`p \ne 0`
({forward}`TauCeti.contMDiffAt_contactElementOfCovector`): near a covector the class is that of a
local smooth branch of the argument of either $`(p(1, 0), p(0, 1))` or its negative, and the two
branches differ by $`\pi`, which is zero in $`\mathbb{R} / \pi\mathbb{Z}`.

The map $`\Phi` ({forward}`TauCeti.cotangentToContactElementAnnihilator`) sends a nonzero covector
$`p` at $`q` to the covector $`(u, w) \mapsto p(u)` at the contact element $`(q, \ker p)`. This
covector vanishes on $`\xi`, since $`\xi` consists of the vectors whose $`\mathbb{R}^2`-component
lies on $`\ker p`; it is the pullback of $`p` along the projection $`M \to \mathbb{R}^2`. The map
$`\Phi` is smooth, and it pulls $`\theta` back to the Liouville form $`\lambda` of
$`T\cdot\mathbb{R}^2`
({forward}`TauCeti.mpullback_cotangentToContactElementAnnihilator_annihilatorLiouvilleForm`):
$`\theta` evaluates a covector on the projection of a tangent vector to $`M`, and the projection of
$`\Phi` followed by the projection $`M \to \mathbb{R}^2` is the projection of $`T\cdot\mathbb{R}^2`.
So $`\Phi` pulls $`d\theta` back to $`d\lambda`, which is nondegenerate, and its differential is
injective, hence bijective between these four-dimensional spaces. The map is injective, and its
image is all of $`\xi^0 \setminus 0`
({forward}`TauCeti.range_cotangentToContactElementAnnihilator`): a nonzero covector $`z`
annihilating $`\xi` at $`(q, \theta)` vanishes on the fibre direction, so it is the pullback of the
covector $`p = z(\cdot, 0)` of $`\mathbb{R}^2`, and $`\ker p` contains, hence is, the contact
element $`\theta`. Therefore $`\Phi` is a diffeomorphism
$`T\cdot\mathbb{R}^2 \setminus 0 \simeq \xi^0 \setminus 0`
({forward}`TauCeti.contactElementSymplectizationDiffeomorph`) carrying $`\theta` to the Liouville
form and $`d\theta` to $`d\lambda = -\omega`.

## Main definitions

* {forward}`TauCeti.contactElementOfCovector`: the contact element $`\ker p` of a covector $`p` of
  $`\mathbb{R}^2`, as an angle class.
* {forward}`TauCeti.cotangentToContactElementAnnihilator`: the map
  $`T\cdot\mathbb{R}^2 \setminus 0 \to \xi^0`, $`p_q \mapsto (p \circ d\pi)_{(q, \ker p)}`.
* {forward}`TauCeti.contactElementSymplectizationDiffeomorph`: the diffeomorphism
  $`T\cdot\mathbb{R}^2 \setminus 0 \simeq \xi^0 \setminus 0`.

## Main results

* {forward}`TauCeti.contactElementLine_contactElementOfCovector`: the contact element of $`p` is
  $`\ker p`.
* {forward}`TauCeti.contMDiffAt_contactElementOfCovector`: it depends smoothly on $`p \ne 0`.
* {forward}`TauCeti.contMDiff_cotangentToContactElementAnnihilator`,
  {forward}`TauCeti.cotangentToContactElementAnnihilator_injective`: $`\Phi` is smooth and
  injective.
* {forward}`TauCeti.coe_contactElementSymplectizationDiffeomorph_symm_apply`: the inverse
  diffeomorphism sends a covector $`w` of $`\xi^0 \setminus 0` over $`(q, \theta)` to the covector
  $`u \mapsto w(u, 0)` at $`q`.
* {forward}`TauCeti.mpullback_cotangentToContactElementAnnihilator_annihilatorLiouvilleForm`:
  $`\Phi^* \theta = \lambda`.
* {forward}`TauCeti.range_cotangentToContactElementAnnihilator`: the image of $`\Phi` is
  $`\xi^0 \setminus 0`.
* {forward}`TauCeti.mpullback_contactElementSymplectizationDiffeomorph_annihilatorLiouvilleForm`,
  {forward}`TauCeti.mpullback_contactElementSymplectizationDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm`:
  the diffeomorphism carries $`\theta` to the Liouville form of $`T\cdot\mathbb{R}^2` and $`d\theta`
  to $`d\lambda = -\omega`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Springer GTM 60 (1989),
  Appendix 4 (the symplectification of the manifold of contact elements as the cotangent bundle
  with the zero section removed).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 (the space of contact elements).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

open CotangentBundle Real

local instance : Fact (0 < π) := ⟨pi_pos⟩

/-! ### The contact element of a covector -/

/-- The *contact element of a covector* {lean}`p` of the plane, as an angle class: the class in
$`\mathbb{R} / \pi\mathbb{Z}` of the argument of $`(p(1, 0), p(0, 1))`. For $`p \ne 0` it is the
class of the contact element $`\ker p`
({forward}`TauCeti.contactElementLine_contactElementOfCovector`), and this characterizes it
({forward}`TauCeti.contactElementOfCovector_eq_iff`). The zero covector gets the junk value $`0`. -/
def contactElementOfCovector (p : (ℝ × ℝ) →L[ℝ] ℝ) : AddCircle π :=
  (Complex.arg ⟨p (1, 0), p (0, 1)⟩ : ℝ)

/-- *The contact element of a nonzero covector is its kernel.* -/
theorem contactElementLine_contactElementOfCovector {p : (ℝ × ℝ) →L[ℝ] ℝ} (hp : p ≠ 0) :
    contactElementLine (contactElementOfCovector p) = LinearMap.ker (p : (ℝ × ℝ) →ₗ[ℝ] ℝ) := by
  set c : ℂ := ⟨p (1, 0), p (0, 1)⟩
  have hc₀ : c ≠ 0 := fun h ↦ hp <| p.eq_zero_of_apply_one_zero_of_apply_zero_one
    (congrArg Complex.re h) (congrArg Complex.im h)
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc₀
  ext ⟨a, b⟩
  rw [contactElementOfCovector, mem_contactElementLine_coe, Complex.cos_arg hc₀, Complex.sin_arg,
    ContinuousLinearMap.mk_mem_ker_iff]
  dsimp only
  -- `(cos τ, sin τ)` is `(p(1, 0), p(0, 1))` divided by its norm.
  have hre : c.re = p (1, 0) := rfl
  have him : c.im = p (0, 1) := rfl
  have key : c.re / ‖c‖ * a + c.im / ‖c‖ * b = (a * p (1, 0) + b * p (0, 1)) / ‖c‖ := by
    rw [hre, him]
    ring
  rw [key, div_eq_zero_iff, or_iff_left hn]

/-- The contact element of a nonzero covector {lean}`p` is the angle class {lean}`θ` exactly when
the contact element {lean}`contactElementLine θ` is the kernel of {lean}`p`. -/
theorem contactElementOfCovector_eq_iff {p : (ℝ × ℝ) →L[ℝ] ℝ} (hp : p ≠ 0) {θ : AddCircle π} :
    contactElementOfCovector p = θ ↔
      contactElementLine θ = LinearMap.ker (p : (ℝ × ℝ) →ₗ[ℝ] ℝ) := by
  rw [← contactElementLine_contactElementOfCovector hp, contactElementLine_injective.eq_iff,
    eq_comm]

/-- *The contact element of a covector depends smoothly on the covector* away from zero. -/
theorem contMDiffAt_contactElementOfCovector {p : (ℝ × ℝ) →L[ℝ] ℝ} (hp : p ≠ 0)
    {n : WithTop ℕ∞} : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ) 𝓘(ℝ) n contactElementOfCovector p := by
  -- The coordinates `(p(1, 0), p(0, 1))` of a covector, as a complex number.
  let C : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).prod
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)))
  have hC₀ : C p ≠ 0 := fun h ↦ hp <| p.eq_zero_of_apply_one_zero_of_apply_zero_one
    (congrArg Complex.re h) (congrArg Complex.im h)
  have hcoe := AddCircle.contMDiff_coe (p := π) n
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hC₀ with h | h
  · exact (hcoe _).comp p ((Complex.contDiffAt_arg h).comp p C.contDiff.contDiffAt).contMDiffAt
  · -- Off the slit plane, use the argument of `-C q`, which differs by `π`, zero in `ℝ / πℤ`.
    have h' : ContDiffAt ℝ n (fun q ↦ Complex.arg (-C q) + π) p :=
      ((Complex.contDiffAt_arg h).comp p C.contDiff.contDiffAt.neg).add contDiffAt_const
    have hper : Function.Periodic ((↑) : ℝ → AddCircle π) (2 * π) := fun x ↦ by
      rw [two_mul, ← add_assoc, AddCircle.coe_add_period, AddCircle.coe_add_period]
    refine ((hcoe _).comp p h'.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage C.continuous).mem_nhds hC₀] with q hq
    exact hper.apply_arg_eq_apply_arg_neg_add_pi hq

/-! ### The map from the punctured cotangent bundle of the plane -/

/-- $`C^{\infty + 1}` charts, needed by the annihilator bundle construction of
{name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness $`\infty`. -/
local instance : IsManifold (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((∞ : WithTop ℕ∞) + 1)
    ((ℝ × ℝ) × AddCircle π) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The annihilator line $`\xi^0` of the contact structure of the space of contact elements, as a
fibre bundle of rank one ({name}`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle`). -/
local instance instFiberBundleAnnihilatorSpaceContactElementDistribution :
    FiberBundle (Fin 1 → ℝ) fun x : (ℝ × ℝ) × AddCircle π ↦
      annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x :=
  (isContactDistribution_contactElementDistribution (n := ∞)).isContMDiffDistribution
    |>.annihilatorFiberBundle
      (isContactDistribution_contactElementDistribution (n := ∞)).finrank_sub_one_add_one

/-- The annihilator line $`\xi^0` of the contact structure of the space of contact elements is a
vector bundle ({name}`TauCeti.IsContMDiffDistribution.annihilatorVectorBundle`). -/
local instance instVectorBundleAnnihilatorSpaceContactElementDistribution :
    VectorBundle ℝ (Fin 1 → ℝ) fun x : (ℝ × ℝ) × AddCircle π ↦
      annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x :=
  (isContactDistribution_contactElementDistribution (n := ∞)).isContMDiffDistribution
    |>.annihilatorVectorBundle
      (isContactDistribution_contactElementDistribution (n := ∞)).finrank_sub_one_add_one

/-- The annihilator line $`\xi^0` of the contact structure of the space of contact elements is a
smooth vector bundle ({name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle`). -/
local instance instContMDiffVectorBundleAnnihilatorSpaceContactElementDistribution :
    ContMDiffVectorBundle ∞ (Fin 1 → ℝ) (fun x : (ℝ × ℝ) × AddCircle π ↦
      annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) :=
  (isContactDistribution_contactElementDistribution (n := ∞)).isContMDiffDistribution
    |>.annihilatorContMDiffVectorBundle
      (isContactDistribution_contactElementDistribution (n := ∞)).finrank_sub_one_add_one

variable (z : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))

/-- The covector $`(u, w) \mapsto p(u)` at the contact element $`(q, \ker p)` annihilates the
contact structure, for a nonzero covector $`p` at $`q`. -/
private theorem comp_fst_mem_annihilatorSpace :
    (z.val.snd ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :
        TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
          ((z.val.proj, contactElementOfCovector z.val.snd) : (ℝ × ℝ) × AddCircle π) →L[ℝ] ℝ) ∈
      annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution
        (z.val.proj, contactElementOfCovector z.val.snd) := by
  rw [mem_annihilatorSpace_iff]
  intro v hv
  rw [mem_contactElementDistribution,
    contactElementLine_contactElementOfCovector (mem_punctured.1 z.property),
    LinearMap.mem_ker] at hv
  -- The covector `p ∘ fst` evaluates `v` to `p(v₁)`.
  exact (ContinuousLinearMap.comp_apply _ _ v).trans hv

/-- The map $`T\cdot\mathbb{R}^2 \setminus 0 \to \xi^0` from the punctured cotangent bundle of the
plane to the annihilator line of the contact structure of its space of contact elements: a nonzero
covector $`p` at $`q` goes to the covector $`(u, w) \mapsto p(u)` at the contact element
$`(q, \ker p)`, the pullback of $`p` along the projection to $`\mathbb{R}^2`. It is a diffeomorphism
onto the symplectization $`\xi^0 \setminus 0`
({forward}`TauCeti.contactElementSymplectizationDiffeomorph`). -/
def cotangentToContactElementAnnihilator :
    TotalSpace (Fin 1 → ℝ) fun x : (ℝ × ℝ) × AddCircle π ↦
      annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x :=
  TotalSpace.mk' (Fin 1 → ℝ) (z.val.proj, contactElementOfCovector z.val.snd)
    ⟨_, comp_fst_mem_annihilatorSpace z⟩

/-- The image of a nonzero covector $`p` at $`q` lies over the contact element $`(q, \ker p)`. -/
@[simp]
theorem proj_cotangentToContactElementAnnihilator :
    (cotangentToContactElementAnnihilator z).proj =
      (z.val.proj, contactElementOfCovector z.val.snd) :=
  (rfl)

/-- The image of a nonzero covector $`p` evaluates a tangent vector $`(u, w)` to $`p(u)`. -/
@[simp]
theorem cotangentToContactElementAnnihilator_snd_apply
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (cotangentToContactElementAnnihilator z).proj) :
    ((cotangentToContactElementAnnihilator z).snd :
        TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (cotangentToContactElementAnnihilator z).proj →L[ℝ] ℝ)
        v = z.val.snd v.1 :=
  (rfl)

/-- The base point $`(q, \ker p)` of the image of a nonzero covector $`p` at $`q` depends smoothly
on the covector. -/
private theorem contMDiff_proj_cotangentToContactElementAnnihilator :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞
      fun z : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (z.val.proj, contactElementOfCovector z.val.snd) := by
  intro z
  have hval : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (Subtype.val : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    contMDiff_subtypeVal
  -- The fibre coordinate of `T*ℝ² = ℝ² × (ℝ²)*` is smooth.
  have hsnd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ) ∞
      fun z : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (modelSpaceDiffeomorph (ℝ × ℝ) z.val).2 :=
    (contDiff_snd.contMDiff.comp (modelSpaceDiffeomorph (ℝ × ℝ)).contMDiff).comp hval
  simp only [modelSpaceDiffeomorph_apply] at hsnd
  have hθ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ contactElementOfCovector z.val.snd) z :=
    ContMDiffAt.comp (g := contactElementOfCovector)
      (f := fun z : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (z.val.snd : (ℝ × ℝ) →L[ℝ] ℝ)) z
      (contMDiffAt_contactElementOfCovector (mem_punctured.1 z.property)) (hsnd z)
  exact (((contMDiff_proj _).comp hval) z).prodMk hθ

/-- Followed by the inclusion $`\xi^0 \to T\cdot M`, the map is the pullback of covectors along the
projection $`M \to \mathbb{R}^2`. -/
private theorem annihilatorInclusion_cotangentToContactElementAnnihilator :
    annihilatorInclusion (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution (Fin 1 → ℝ)
        (cotangentToContactElementAnnihilator z) =
      TotalSpace.mk' ((ℝ × ℝ) × ℝ →L[ℝ] ℝ) (z.val.proj, contactElementOfCovector z.val.snd)
        (z.val.snd ∘L mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) Prod.fst
          (z.val.proj, contactElementOfCovector z.val.snd)) := by
  rw [cotangentToContactElementAnnihilator, annihilatorInclusion_mk', mfderiv_fst]
  -- Both covectors are `p ∘ fst`; they differ only in how the tangent space is written.
  rfl

/-- *The map is smooth.* -/
theorem contMDiff_cotangentToContactElementAnnihilator :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      ((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ cotangentToContactElementAnnihilator :=
  fun z ↦ by
  have hξ := isContactDistribution_contactElementDistribution (n := ∞)
  -- The inclusion `ξ⁰ → T*M` is a smooth embedding, and its composite with the map is smooth.
  have hj := hξ.isContMDiffDistribution.isSmoothEmbedding_annihilatorInclusion (n := ∞)
    hξ.finrank_sub_one_add_one
  have hκ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      ((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, (ℝ × ℝ) × ℝ →L[ℝ] ℝ)) ∞
      (annihilatorInclusion (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution (Fin 1 → ℝ) ∘
        cotangentToContactElementAnnihilator) := by
    have h := contMDiff_mk_comp_mfderiv (f := Prod.fst) (Ψ := Subtype.val)
      (g := fun z : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦
        (z.val.proj, contactElementOfCovector z.val.snd)) (fun _ ↦ rfl) contMDiff_subtypeVal
      contMDiff_proj_cotangentToContactElementAnnihilator contMDiff_fst (m := ∞) (n := ∞) (by simp)
    exact h.congr fun z ↦ annihilatorInclusion_cotangentToContactElementAnnihilator z
  rw [ContMDiffAt.iff_comp_isImmersionAt (hj.isImmersion.isImmersionAt _),
    hj.isEmbedding.isInducing.continuousAt_iff]
  exact ⟨hκ.continuous.continuousAt, hκ z⟩

/-- *The map is tautological.* It pulls the tautological one-form $`\theta` of the annihilator line
back to the Liouville form $`\lambda` of the plane, $`p_1 dx + p_2 dy`, restricted to
$`T\cdot\mathbb{R}^2 \setminus 0`. -/
theorem mpullback_cotangentToContactElementAnnihilator_annihilatorLiouvilleForm :
    SmoothForm.mpullback cotangentToContactElementAnnihilator
        contMDiff_cotangentToContactElementAnnihilator
        (isContactDistribution_contactElementDistribution (n := ∞)).annihilatorLiouvilleForm =
      SmoothForm.mpullback (Subtype.val : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → _) contMDiff_subtypeVal
        (liouvilleForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  have hξ := isContactDistribution_contactElementDistribution (n := ∞)
  have hΦ := contMDiff_cotangentToContactElementAnnihilator
  have hg := contMDiff_proj_cotangentToContactElementAnnihilator
  apply Subtype.ext
  funext z
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have hval : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      (Subtype.val : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) z :=
    (contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero
  -- The projection of `ξ⁰` after the map is the base point map `p_q ↦ (q, ker p)`.
  have hproj := mfderiv_comp_apply z
    ((contMDiff_proj (n := 1) (fun x : (ℝ × ℝ) × AddCircle π ↦
      annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x)
        (cotangentToContactElementAnnihilator z)).mdifferentiableAt one_ne_zero)
    ((hΦ z).mdifferentiableAt (by simp)) (v 0)
  -- Its first component is the derivative of the base point `q` of the covector.
  have hfst := mfderiv_comp_apply z mdifferentiableAt_fst ((hg z).mdifferentiableAt (by simp))
    (v 0)
  rw [mfderiv_fst] at hfst
  rw [hv, SmoothForm.mpullback_apply_one, hξ.annihilatorLiouvilleForm_apply, ← hproj,
    SmoothForm.coe_mpullback, mpullback_liouvilleForm_apply_of_proj_comp_eq
      (g := fun z : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ z.val.proj) (fun _ ↦ rfl) hval,
    Matrix.cons_val_zero]
  exact (cotangentToContactElementAnnihilator_snd_apply z _).trans (congrArg z.val.snd hfst.symm)

/-- *The map is injective*: the image of a nonzero covector $`p` at $`q` determines $`q` as its base
point and $`p` by its values on the vectors $`(u, 0)`. -/
theorem cotangentToContactElementAnnihilator_injective :
    Injective cotangentToContactElementAnnihilator := by
  intro z z' h
  refine Subtype.ext (CotangentBundle.ext (congrArg (fun w ↦ w.proj.1) h) fun u ↦ ?_)
  have hu := congrArg (fun w : TotalSpace (Fin 1 → ℝ) fun x : (ℝ × ℝ) × AddCircle π ↦
      annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x ↦
    (w.snd : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.proj →L[ℝ] ℝ) ((u, 0) : (ℝ × ℝ) × ℝ)) h
  -- The image of `p` takes the value `p(u)` on `(u, 0)`.
  exact (cotangentToContactElementAnnihilator_snd_apply z (u, 0)).symm.trans
    (hu.trans (cotangentToContactElementAnnihilator_snd_apply z' (u, 0)))

/-- *The image of the map is the symplectization.* The nonzero covectors annihilating the
contact structure of the space of contact elements are exactly the images of the nonzero
covectors of the plane. -/
theorem range_cotangentToContactElementAnnihilator :
    range cotangentToContactElementAnnihilator =
      ((isContactDistribution_contactElementDistribution (n := ∞)).annihilatorPunctured :
        Set (TotalSpace (Fin 1 → ℝ) fun x : (ℝ × ℝ) × AddCircle π ↦
          annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x)) := by
  ext w
  rw [SetLike.mem_coe, IsContactDistribution.mem_annihilatorPunctured]
  constructor
  · rintro ⟨z, rfl⟩ h₀
    refine mem_punctured.1 z.property (ContinuousLinearMap.ext fun u ↦ ?_)
    -- The image of `p` takes the value `p(u)` on `(u, 0)`.
    have hu : ((cotangentToContactElementAnnihilator z).snd :
        TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (cotangentToContactElementAnnihilator z).proj →L[ℝ] ℝ)
          ((u, 0) : (ℝ × ℝ) × ℝ) = 0 := by
      rw [h₀, ZeroMemClass.coe_zero]
      exact zero_apply _
    exact (cotangentToContactElementAnnihilator_snd_apply z (u, 0)).symm.trans
      (hu.trans rfl)
  · intro hw
    -- The covector `w` at `x`, read on `ℝ² × ℝ`, is the pullback of `P = w(·, 0)` on `ℝ²`.
    let W : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
      (w.snd : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.proj →L[ℝ] ℝ)
    let P : (ℝ × ℝ) →L[ℝ] ℝ := W ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
    have hann (v : (ℝ × ℝ) × ℝ) (hv : v.1 ∈ contactElementLine w.proj.2) : W v = 0 :=
      mem_annihilatorSpace_iff.1 w.snd.property v (mem_contactElementDistribution.2 hv)
    have hW (v : (ℝ × ℝ) × ℝ) : W v = P v.1 := by
      -- The vertical vector `(0, v₂)` lies in the contact structure.
      have hvert : W.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) v.2 = 0 :=
        hann (0, v.2) (Submodule.zero_mem _)
      rw [← W.comp_inl_add_comp_inr v, hvert, add_zero]
    have hP : P ≠ 0 := fun hP₀ ↦ hw <| Subtype.ext
      (ContinuousLinearMap.ext fun v ↦ by rw [hW v, hP₀, zero_apply, zero_apply] : W = 0)
    have hline : contactElementLine w.proj.2 = LinearMap.ker (P : (ℝ × ℝ) →ₗ[ℝ] ℝ) :=
      contactElementLine_eq_ker_of_le hP fun u hu ↦ by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        exact hann (u, 0) hu
    refine ⟨⟨TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) w.proj.1 P, mem_punctured.2 hP⟩, ?_⟩
    refine totalSpace_annihilatorSpace_ext ?_ fun v ↦ ?_
    · exact Prod.ext rfl ((contactElementOfCovector_eq_iff hP).2 hline)
    · -- The image of `P` takes the value `P(v₁)` on `v`.
      rw [cotangentToContactElementAnnihilator_snd_apply]
      exact (hW v).symm

/-- The differential of the map is injective: the map pulls $`d\theta` back to $`d\lambda`, which is
minus the nondegenerate canonical symplectic form of $`T\cdot\mathbb{R}^2`. -/
private theorem injective_mfderiv_cotangentToContactElementAnnihilator :
    Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      ((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ)) cotangentToContactElementAnnihilator z) := by
  have hd := congrArg (mextDerivₗ _ 1)
    mpullback_cotangentToContactElementAnnihilator_annihilatorLiouvilleForm
  rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mpullback] at hd
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    (strongDualCotangentSymplecticForm (V := ℝ × ℝ)).nondegenerate.1 v
      fun (w : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) z) ↦ ?_
  -- Evaluate `Φ^* dθ = dλ` on `(v, w)`: the left side vanishes because `dΦ v = 0`.
  have h₁ := SmoothForm.eval₂_mpullback _ contMDiff_cotangentToContactElementAnnihilator
    (mextDerivₗ _ 1 (isContactDistribution_contactElementDistribution
      (n := ∞)).annihilatorLiouvilleForm) z v w
  rw [hv, SmoothBundleForm.eval₂_zero_left, hd, SmoothBundleForm.eval₂_apply,
    SmoothForm.coe_mpullback, mpullback_subtype_val_apply] at h₁
  -- The right side is `-ω(v, w)`.
  have hω := symplecticForm_apply (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) z.val ![v, w]
  rw [symplecticForm_eq_neg_mextDeriv, Pi.neg_apply, _root_.neg_apply,
    ← mextDerivₗ_apply] at hω
  -- `v` and `w` are tangent vectors at `z` of `T*ℝ² ∖ 0`, hence at `z` of `T*ℝ²`.
  have h₂ := (congrArg Neg.neg h₁).symm.trans hω
  rw [neg_zero] at h₂
  exact h₂.symm

/-- The map, with values in the symplectization $`\xi^0 \setminus 0`. -/
private def toAnnihilatorPunctured :
    (isContactDistribution_contactElementDistribution (n := ∞)).annihilatorPunctured :=
  ⟨cotangentToContactElementAnnihilator z, by
    rw [← SetLike.mem_coe, ← range_cotangentToContactElementAnnihilator]
    exact mem_range_self z⟩

/-- The map into $`\xi^0 \setminus 0` is the map into $`\xi^0`, with its codomain restricted. -/
private theorem coe_toAnnihilatorPunctured :
    (toAnnihilatorPunctured z : TotalSpace (Fin 1 → ℝ) fun x : (ℝ × ℝ) × AddCircle π ↦
        annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x) =
      cotangentToContactElementAnnihilator z :=
  rfl

/-- The map into $`\xi^0 \setminus 0` is a local diffeomorphism, by the inverse function theorem. -/
private theorem isLocalDiffeomorph_toAnnihilatorPunctured :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      ((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ toAnnihilatorPunctured := fun z ↦ by
  have hcont : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      ((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ toAnnihilatorPunctured :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_cotangentToContactElementAnnihilator
  -- The differential of the map into `ξ⁰` factors through that of the map into `ξ⁰ ∖ 0`.
  have hinj := injective_mfderiv_cotangentToContactElementAnnihilator z
  have hcomp : cotangentToContactElementAnnihilator = Subtype.val ∘ toAnnihilatorPunctured :=
    funext fun y ↦ (coe_toAnnihilatorPunctured y).symm
  rw [hcomp, mfderiv_comp z ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero)
      ((hcont z).mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp] at hinj
  refine isLocalDiffeomorphAt_of_injective_mfderiv hcont.contMDiffOn isOpen_univ (mem_univ z)
    BoundarylessManifold.isInteriorPoint (by simp) hinj.of_comp ?_
  rw [finrank_prod, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ℝ × ℝ) (F' := ℝ)).finrank_eq]
  simp [finrank_prod]

/-- The map into $`\xi^0 \setminus 0` is bijective. -/
private theorem bijective_toAnnihilatorPunctured :
    Bijective toAnnihilatorPunctured :=
  ⟨fun _ _ h ↦ cotangentToContactElementAnnihilator_injective (congrArg Subtype.val h), fun w ↦ by
    obtain ⟨z, hz⟩ :
        (w : TotalSpace (Fin 1 → ℝ) _) ∈ range cotangentToContactElementAnnihilator := by
      rw [range_cotangentToContactElementAnnihilator]
      exact w.property
    exact ⟨z, Subtype.ext hz⟩⟩

/-- *The symplectization of the space of contact elements of the plane is the punctured cotangent
bundle of the plane.* The map sending a nonzero covector $`p` at $`q` to the covector
$`(u, w) \mapsto p(u)` at the contact element $`(q, \ker p)` is a diffeomorphism from
$`T\cdot\mathbb{R}^2 \setminus 0` onto the complement $`\xi^0 \setminus 0` of the zero section in
the annihilator line of the contact structure. It carries the tautological one-form $`\theta` to the
Liouville form of $`T\cdot\mathbb{R}^2`
({forward}`TauCeti.mpullback_contactElementSymplectizationDiffeomorph_annihilatorLiouvilleForm`). -/
def contactElementSymplectizationDiffeomorph :
    punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ),
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ)⟯
      (isContactDistribution_contactElementDistribution (n := ∞)).annihilatorPunctured :=
  isLocalDiffeomorph_toAnnihilatorPunctured.diffeomorphOfBijective
    bijective_toAnnihilatorPunctured

/-- The diffeomorphism sends a nonzero covector $`p` at $`q` to the covector $`(u, w) \mapsto p(u)`
at the contact element $`(q, \ker p)`. -/
@[simp]
theorem coe_contactElementSymplectizationDiffeomorph_apply :
    (contactElementSymplectizationDiffeomorph z :
        TotalSpace (Fin 1 → ℝ) fun x : (ℝ × ℝ) × AddCircle π ↦
          annihilatorSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDistribution x) =
      cotangentToContactElementAnnihilator z := by
  rw [contactElementSymplectizationDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective,
    coe_toAnnihilatorPunctured]

/-- The inverse of the diffeomorphism sends a nonzero covector {lean}`w` of $`\xi^0` over
$`(q, \theta)` to the covector $`u \mapsto w(u, 0)` at $`q`. -/
@[simp]
theorem coe_contactElementSymplectizationDiffeomorph_symm_apply
    (w : (isContactDistribution_contactElementDistribution (n := ∞)).annihilatorPunctured) :
    (contactElementSymplectizationDiffeomorph.symm w : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) w.val.proj.1
        ((w.val.snd : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.val.proj →L[ℝ] ℝ) ∘L
          ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) := by
  obtain ⟨z, rfl⟩ : ∃ z, contactElementSymplectizationDiffeomorph z = w :=
    contactElementSymplectizationDiffeomorph.surjective w
  rw [Diffeomorph.symm_apply_apply, coe_contactElementSymplectizationDiffeomorph_apply]
  refine CotangentBundle.ext rfl fun u ↦ ?_
  -- The image of `p` takes the value `p(u)` on `(u, 0)`.
  exact (cotangentToContactElementAnnihilator_snd_apply z (u, 0)).symm

/-- *The symplectization of the space of contact elements carries the Liouville form.* The
diffeomorphism $`T\cdot\mathbb{R}^2 \setminus 0 \simeq \xi^0 \setminus 0` pulls the tautological
one-form $`\theta`, restricted to $`\xi^0 \setminus 0`, back to the Liouville form
$`p_1 dx + p_2 dy` of $`T\cdot\mathbb{R}^2`, restricted to $`T\cdot\mathbb{R}^2 \setminus 0`. -/
theorem mpullback_contactElementSymplectizationDiffeomorph_annihilatorLiouvilleForm :
    SmoothForm.mpullback contactElementSymplectizationDiffeomorph
        contactElementSymplectizationDiffeomorph.contMDiff
        (SmoothForm.mpullback (Subtype.val : (isContactDistribution_contactElementDistribution
          (n := ∞)).annihilatorPunctured → _) contMDiff_subtypeVal
          (isContactDistribution_contactElementDistribution (n := ∞)).annihilatorLiouvilleForm) =
      SmoothForm.mpullback (Subtype.val : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → _) contMDiff_subtypeVal
        (liouvilleForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  rw [SmoothForm.mpullback_mpullback,
    ← mpullback_cotangentToContactElementAnnihilator_annihilatorLiouvilleForm]
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact congrArg (fun f ↦ TauCeti.mpullback _ _ f _)
    (funext coe_contactElementSymplectizationDiffeomorph_apply)

/-- *The diffeomorphism is symplectic for $`d\lambda = -\omega`.* The diffeomorphism
$`T\cdot\mathbb{R}^2 \setminus 0 \simeq \xi^0 \setminus 0` pulls the symplectic form $`d\theta` of
the symplectization back to the exterior derivative $`d\lambda = -\omega` of the Liouville form of
$`T\cdot\mathbb{R}^2`, where $`\omega` is the canonical symplectic form: it is a symplectomorphism
from $`(T\cdot\mathbb{R}^2 \setminus 0, -\omega)` to $`(\xi^0 \setminus 0, d\theta)`. -/
theorem mpullback_contactElementSymplectizationDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm :
    SmoothForm.mpullback contactElementSymplectizationDiffeomorph
        contactElementSymplectizationDiffeomorph.contMDiff
        (SmoothForm.mpullback (Subtype.val : (isContactDistribution_contactElementDistribution
          (n := ∞)).annihilatorPunctured → _) contMDiff_subtypeVal
          (mextDerivₗ _ 1
            (isContactDistribution_contactElementDistribution (n := ∞)).annihilatorLiouvilleForm)) =
      -SmoothForm.mpullback (Subtype.val : punctured 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → _) contMDiff_subtypeVal
        (symplecticForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  rw [← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_contactElementSymplectizationDiffeomorph_annihilatorLiouvilleForm,
    SmoothForm.mextDerivₗ_mpullback, symplecticForm_eq_neg_mextDerivₗ, map_neg, neg_neg]

end TauCeti
