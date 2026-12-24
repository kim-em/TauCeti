/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ContactElements
public import TauCeti.Geometry.Contact.Contactomorphism
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cooriented double cover of the space of contact elements

The space of contact elements of the plane, $`\mathbb{R}^2 \times \mathbb{R}P^1` =
{lean}`(ℝ × ℝ) × AddCircle Real.pi`, carries a contact structure $`\xi` that is not coorientable
({name}`TauCeti.not_exists_isCoorientation_contactElementDistribution`): the one-form
$`\alpha = \cos \tau dx + \sin \tau dy` on $`\mathbb{R}^2 \times \mathbb{R}`
({name}`TauCeti.contactElementForm`) defines $`\xi` on the cover, but the deck transformation
$`\tau \mapsto \tau + \pi` sends it to $`-\alpha`. This file shows that the obstruction disappears
on the double cover $`\mathbb{R}^2 \times S^1` = {lean}`(ℝ × ℝ) × AddCircle (2 * Real.pi)`, the
space of _cooriented_ contact elements, a line of the tangent plane together with a choice of unit
normal $`(\cos \tau, \sin \tau)`.

* The form $`\alpha` is $`2\pi`-periodic in $`\tau`, so it descends to a one-form on
  $`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)`
  ({forward}`TauCeti.contactElementCircleForm`): the unique smooth form whose pullback along the
  quotient map $`((x, y), \tau) \mapsto ((x, y), [\tau])` is $`\alpha`
  ({forward}`TauCeti.mpullback_contactElementCircleForm`,
  {forward}`TauCeti.eq_contactElementCircleForm_iff`), with value $`\cos \tau a + \sin \tau b` on a
  tangent vector $`((a, b), c)` at $`((x, y), [\tau])`
  ({forward}`TauCeti.contactElementCircleForm_apply_coe`). It is a contact form
  ({forward}`TauCeti.isContactForm_contactElementCircleForm`), because the quotient map is a
  surjective local diffeomorphism.
* The double cover $`(q, [\tau]_{2\pi}) \mapsto (q, [\tau]_{\pi})`
  ({forward}`TauCeti.contactElementDoubleCover`) is a surjective local diffeomorphism with
  derivative the identity in the real tangent coordinates. Its two-point fibres are exchanged by the
  deck involution $`(q, \theta) \mapsto (q, \theta + \pi)` ({forward}`TauCeti.contactElementDeck`,
  {forward}`TauCeti.contactElementDoubleCover_eq_iff`).
* The double cover pulls $`\xi` back to the kernel of the global contact form
  {forward (full := TauCeti.contactElementCircleForm)}`contactElementCircleForm`
  ({forward}`TauCeti.comap_mfderiv_contactElementDistribution_contactElementDoubleCover`). Hence the
  pulled-back contact structure is coorientable
  ({forward}`TauCeti.exists_isCoorientation_comap_contactElementDistribution`), while $`\xi` itself
  is not.
* The deck involution pulls
  {forward (full := TauCeti.contactElementCircleForm)}`contactElementCircleForm` back to its
  negative ({forward}`TauCeti.mpullback_contactElementDeck_contactElementCircleForm`). So it is a
  contactomorphism of the pulled-back contact structure
  ({forward}`TauCeti.isContactomorphism_contactElementDeck`) that reverses its coorientation
  ({forward}`TauCeti.not_preservesCoorientation_contactElementDeck`): the coorientation of
  {forward (full := TauCeti.contactElementCircleForm)}`contactElementCircleForm` is not invariant
  under the deck involution, matching the absence of any coorientation on the space of contact
  elements.

## Main definitions

* {forward}`TauCeti.contactElementCircleForm`: the contact form $`\cos \tau dx + \sin \tau dy` on
  $`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)`.
* {forward}`TauCeti.contactElementDoubleCover`: the double cover
  $`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi) \to \mathbb{R}^2 \times \operatorname{AddCircle}(\pi)`.
* {forward}`TauCeti.contactElementDeck`: its deck involution
  $`(q, \theta) \mapsto (q, \theta + \pi)`.

## Main results

* {forward}`TauCeti.isContactForm_contactElementCircleForm`: $`\cos \tau dx + \sin \tau dy` is a
  contact form on $`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)`.
* {forward}`TauCeti.comap_mfderiv_contactElementDistribution_contactElementDoubleCover`: the double
  cover pulls the contact structure of the space of contact elements back to its kernel.
* {forward}`TauCeti.exists_isCoorientation_comap_contactElementDistribution`: the pulled-back
  contact structure is coorientable.
* {forward}`TauCeti.mpullback_contactElementDeck_contactElementCircleForm`,
  {forward}`TauCeti.not_preservesCoorientation_contactElementDeck`: the deck involution sends the
  form to its negative and reverses the coorientation.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 (the spaces of contact elements and of cooriented contact elements) and
  Section 2.1 (coorientability).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Springer GTM 60 (1989),
  Appendix 4 (contact elements and the contact structure of their space).
-/

public section

noncomputable section

open Function Real
open scoped Manifold ContDiff

namespace TauCeti

local instance contactElementDoubleCoverPiPos : Fact (0 < π) := ⟨pi_pos⟩

local instance contactElementDoubleCoverTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### The contact form on $`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)` -/

/-- The translation of $`\mathbb{R}^2 \times \mathbb{R}` by $`2\pi k` in the angle $`\tau`. -/
private def periodVec (k : ℤ) : (ℝ × ℝ) × ℝ := (0, k * (2 * π))

/-- The form $`\cos \tau dx + \sin \tau dy` is the pullback of a smooth form on
$`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)`, since it is invariant under the translations
of $`\tau` by integer multiples of $`2\pi`, which act transitively on the fibres of the quotient
map. -/
private theorem exists_mpullback_eq_contactElementForm :
    ∃ β : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (2 * π)) ℝ 1,
      SmoothForm.mpullback (Prod.map id ((↑) : ℝ → AddCircle (2 * π)))
        (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff β =
        contactElementForm := by
  refine ((AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).exists_smoothForm_mpullback_eq_iff
    (surjective_id.prodMap QuotientAddGroup.mk_surjective) (σ := fun k p ↦ p + periodVec k)
    (fun k ↦ (contDiff_id.add contDiff_const).contMDiff) (fun k ↦ funext fun p ↦ ?_)
    (fun p p' h ↦ .inr ?_)).2 fun k ↦ SmoothBundleForm.ext_eval₁ fun p v ↦ ?_
  · refine Prod.ext (by simp [periodVec])
      ((QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * π))).2 ⟨-k, ?_⟩)
    simp [periodVec, zsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * π))).1 h₂
    refine ⟨k, Prod.ext (by simpa [periodVec] using h₁) ?_⟩
    simp only [zsmul_eq_mul] at hk
    simp only [periodVec, Prod.snd_add]
    linarith
  · rw [SmoothForm.coe_mpullback, mpullback_apply_one,
      ((hasFDerivAt_add_const_iff (f := fun x ↦ x) (periodVec k)).2
        (hasFDerivAt_id p)).hasMFDerivAt.mfderiv, contactElementForm_apply p v]
    -- The derivative of the translation is the identity, which leaves `v` unchanged.
    refine (contactElementForm_apply (p + periodVec k) v).trans ?_
    simp [periodVec, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The contact form $`\cos \tau dx + \sin \tau dy` on
$`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)`, with coordinates $`((x, y), [\tau])`: the
descent of {name}`TauCeti.contactElementForm` along the quotient map
$`\mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)`
({forward}`TauCeti.mpullback_contactElementCircleForm`). Its kernel at $`((x, y), [\tau])` consists
of the tangent vectors whose $`\mathbb{R}^2`-component is perpendicular to
$`(\cos \tau, \sin \tau)`. -/
def contactElementCircleForm :
    SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (2 * π)) ℝ 1 :=
  exists_mpullback_eq_contactElementForm.choose

/-- The quotient map
$`\mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)` pulls
{name}`contactElementCircleForm` back to $`\cos \tau dx + \sin \tau dy`. -/
theorem mpullback_contactElementCircleForm :
    SmoothForm.mpullback (Prod.map id ((↑) : ℝ → AddCircle (2 * π)))
      (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff
      contactElementCircleForm = contactElementForm :=
  exists_mpullback_eq_contactElementForm.choose_spec

/-- {name}`contactElementCircleForm` is the unique smooth one-form on
$`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)` whose pullback along the quotient map from
$`\mathbb{R}^2 \times \mathbb{R}` is $`\cos \tau dx + \sin \tau dy`. -/
theorem eq_contactElementCircleForm_iff
    {β : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (2 * π)) ℝ 1} :
    β = contactElementCircleForm ↔
      SmoothForm.mpullback (Prod.map id ((↑) : ℝ → AddCircle (2 * π)))
        (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff β =
        contactElementForm := by
  refine ⟨fun h ↦ h ▸ mpullback_contactElementCircleForm, fun h ↦ ?_⟩
  have hf := AddCircle.isLocalDiffeomorph_prodMap_id_coe (E := ℝ × ℝ) (2 * π) ∞
  refine SmoothForm.mpullback_injective_of_surjective hf.contMDiff
    (surjective_id.prodMap QuotientAddGroup.mk_surjective)
    (fun p ↦ (hf.isInvertible_mfderiv (by simp) p).surjective) ?_
  rw [h, mpullback_contactElementCircleForm]

/-- The form {name}`contactElementCircleForm` evaluates a tangent vector $`v = ((a, b), c)` at
$`((x, y), [\tau])` as $`\cos \tau a + \sin \tau b`. -/
@[simp]
theorem contactElementCircleForm_apply_coe (q : ℝ × ℝ) (τ : ℝ)
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      ((q, (τ : AddCircle (2 * π))) : (ℝ × ℝ) × AddCircle (2 * π))) :
    contactElementCircleForm.val (q, τ) ![v] = cos τ * v.1.1 + sin τ * v.1.2 := by
  -- Read the pullback identity on a tangent vector `w` of the cover at `(q, τ)`.
  have key (w : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) (q, τ)) :
      contactElementCircleForm.val (Prod.map id ((↑) : ℝ → AddCircle (2 * π)) (q, τ))
        ![mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
          (Prod.map id ((↑) : ℝ → AddCircle (2 * π))) (q, τ) w] =
        cos τ * w.1.1 + sin τ * w.1.2 := by
    rw [← mpullback_apply_one, ← SmoothForm.coe_mpullback _
      (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff,
      mpullback_contactElementCircleForm, contactElementForm_apply]
  -- The differential of the quotient map is the identity, read in the charts of the circle.
  exact (congrArg (fun w ↦ contactElementCircleForm.val (q, τ) ![w])
    (AddCircle.mfderiv_prodMap_id_coe_apply (2 * π) (q, τ) v).symm).trans (key v)

/-- The value of {name}`contactElementCircleForm` at a point given as $`(q, [\tau])`. -/
private theorem contactElementCircleForm_apply_of_eq {z : (ℝ × ℝ) × AddCircle (2 * π)}
    {q : ℝ × ℝ} {τ : ℝ} (hz : z = (q, (τ : AddCircle (2 * π))))
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :
    contactElementCircleForm.val z ![v] = cos τ * v.1.1 + sin τ * v.1.2 := by
  subst hz
  exact contactElementCircleForm_apply_coe q τ v

/-- *The form $`\cos \tau dx + \sin \tau dy` is a contact form on
$`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)`.* -/
theorem isContactForm_contactElementCircleForm : contactElementCircleForm.IsContactForm := by
  have hf := AddCircle.isLocalDiffeomorph_prodMap_id_coe (E := ℝ × ℝ) (2 * π) ∞
  have h := isContactForm_contactElementForm
  rw [← mpullback_contactElementCircleForm] at h
  exact (SmoothForm.isContactForm_mpullback_iff _
    (fun p ↦ (hf.isInvertible_mfderiv (by simp) p).bijective)
    (surjective_id.prodMap QuotientAddGroup.mk_surjective) _).1 h

/-! ### The double cover of the space of contact elements -/

/-- $`2\pi` is an integer multiple of $`\pi`, so {lean}`AddCircle (2 * π)` covers
{lean}`AddCircle π`. -/
private theorem two_pi_mem_zmultiples_pi : 2 * π ∈ AddSubgroup.zmultiples π :=
  ⟨2, by simp [zsmul_eq_mul]⟩

/-- The *double cover*
$`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi) \to \mathbb{R}^2 \times \operatorname{AddCircle}(\pi)`
of the space of contact elements of the plane, $`(q, [\tau]_{2\pi}) \mapsto (q, [\tau]_{\pi})`. It
sends a cooriented contact element, a line of $`\mathbb{R}^2` with the unit normal
$`(\cos \tau, \sin \tau)`, to the line it contains. -/
def contactElementDoubleCover : (ℝ × ℝ) × AddCircle (2 * π) → (ℝ × ℝ) × AddCircle π :=
  Prod.map id (AddCircle.coverMap two_pi_mem_zmultiples_pi)

/-- The double cover reduces the angle modulo $`\pi`. -/
@[simp]
theorem contactElementDoubleCover_mk_coe (q : ℝ × ℝ) (τ : ℝ) :
    contactElementDoubleCover (q, (τ : AddCircle (2 * π))) = (q, (τ : AddCircle π)) :=
  Prod.ext rfl (AddCircle.coverMap_coe _ τ)

/-- The double cover does not move the point of the plane. -/
@[simp]
theorem fst_contactElementDoubleCover (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    (contactElementDoubleCover z).1 = z.1 :=
  (rfl)

/-- The double cover is surjective. -/
theorem contactElementDoubleCover_surjective : Surjective contactElementDoubleCover :=
  surjective_id.prodMap (AddCircle.coverMap_surjective _)

/-- The double cover is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_contactElementDoubleCover (n : ℕ∞ω) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) n
      contactElementDoubleCover :=
  (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) n).isLocalDiffeomorph.prodMap
    (AddCircle.isLocalDiffeomorph_coverMap _ n)

/-- The double cover has derivative the identity, the tangent spaces of both circles being read
in their charts. -/
@[simp]
theorem mfderiv_contactElementDoubleCover (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDoubleCover z =
      ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ) := by
  rw [contactElementDoubleCover, mfderiv_prodMap mdifferentiableAt_id
    (AddCircle.hasMFDerivAt_coverMap two_pi_mem_zmultiples_pi z.2).mdifferentiableAt, mfderiv_id,
    AddCircle.mfderiv_coverMap]
  -- The product tangent model is `(ℝ × ℝ) × ℝ`; both factor derivatives are identities.
  exact ContinuousLinearMap.coe_injective LinearMap.prodMap_id

/-- The differential of the double cover sends each tangent vector to itself, the tangent spaces
of both circles being read in their charts. -/
theorem mfderiv_contactElementDoubleCover_apply (z : (ℝ × ℝ) × AddCircle (2 * π))
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDoubleCover z v = v :=
  congr($(mfderiv_contactElementDoubleCover z) v)

/-- *The double cover pulls the contact structure of the space of contact elements back to the
kernel of $`\cos \tau dx + \sin \tau dy`.* -/
theorem comap_mfderiv_contactElementDistribution_contactElementDoubleCover :
    (fun z ↦ (contactElementDistribution (contactElementDoubleCover z)).comap
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
        contactElementDoubleCover z).toLinearMap) =
      contactElementCircleForm.kerDistribution := by
  ext ⟨q, θ⟩ v
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, mem_contactElementDistribution,
    mfderiv_contactElementDoubleCover_apply, SmoothForm.mem_kerDistribution,
    contactElementCircleForm_apply_coe, contactElementDoubleCover_mk_coe,
    mem_contactElementLine_coe]

/-- *The space of cooriented contact elements is cooriented.* The contact structure that the
double cover pulls back from the space of contact elements has a coorientation, that of the
global contact form {name}`contactElementCircleForm`, although the contact structure of the space of
contact elements itself has none
({name}`TauCeti.not_exists_isCoorientation_contactElementDistribution`). -/
theorem exists_isCoorientation_comap_contactElementDistribution :
    ∃ o, IsCoorientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (fun z ↦ (contactElementDistribution (contactElementDoubleCover z)).comap
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
          contactElementDoubleCover z).toLinearMap) o := by
  rw [comap_mfderiv_contactElementDistribution_contactElementDoubleCover]
  exact ⟨_, SmoothForm.isCoorientation_coorientation fun z ↦
    ⟨isContactForm_contactElementCircleForm.apply_ne_zero z,
      (SmoothForm.kerDistribution_eq_ker _ z).symm⟩⟩

/-! ### The deck involution -/

/-- The *deck involution* $`(q, \theta) \mapsto (q, \theta + \pi)` of the double cover of the space
of contact elements: it reverses the unit normal of a cooriented contact element and keeps its line.
-/
def contactElementDeck :
    ((ℝ × ℝ) × AddCircle (2 * π)) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)⟯
      ((ℝ × ℝ) × AddCircle (2 * π)) where
  toEquiv := (Equiv.refl (ℝ × ℝ)).prodCongr (Equiv.addRight ((π : ℝ) : AddCircle (2 * π)))
  contMDiff_toFun := contMDiff_id.prodMap contMDiff_add_right
  contMDiff_invFun := contMDiff_id.prodMap contMDiff_add_right

/-- The deck involution adds $`\pi` to the angle. -/
theorem contactElementDeck_apply (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    contactElementDeck z = (z.1, z.2 + (π : ℝ)) :=
  (rfl)

/-- The deck involution is an involution. -/
@[simp]
theorem contactElementDeck_contactElementDeck (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    contactElementDeck (contactElementDeck z) = z := by
  obtain ⟨q, θ⟩ := z
  rw [contactElementDeck_apply, contactElementDeck_apply, add_assoc, ← AddCircle.coe_add,
    show π + π = 2 * π by ring, AddCircle.coe_period, add_zero]

/-- The deck involution is its own inverse. -/
@[simp]
theorem contactElementDeck_symm : contactElementDeck.symm = contactElementDeck :=
  Diffeomorph.ext fun z ↦ by
    rw [← contactElementDeck_contactElementDeck (contactElementDeck.symm z),
      Diffeomorph.apply_symm_apply]

/-- The deck involution lies over the double cover. -/
@[simp]
theorem contactElementDoubleCover_contactElementDeck (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    contactElementDoubleCover (contactElementDeck z) = contactElementDoubleCover z := by
  obtain ⟨q, θ⟩ := z
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  rw [contactElementDeck_apply, ← AddCircle.coe_add, contactElementDoubleCover_mk_coe,
    contactElementDoubleCover_mk_coe, AddCircle.coe_add_period]

/-- *The fibres of the double cover.* Two points of
$`\mathbb{R}^2 \times \operatorname{AddCircle}(2\pi)` have the same image in the space of contact
elements exactly when they are equal or exchanged by the deck involution. -/
theorem contactElementDoubleCover_eq_iff {z z' : (ℝ × ℝ) × AddCircle (2 * π)} :
    contactElementDoubleCover z = contactElementDoubleCover z' ↔
      z' = z ∨ z' = contactElementDeck z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨q, θ⟩ := z
    obtain ⟨q', θ'⟩ := z'
    obtain ⟨hq, hθ⟩ := Prod.ext_iff.1 h
    -- `θ' - θ` lies in the kernel of the covering map, so it is `k • [π]` for some `k : ℤ`.
    have hker : θ' - θ ∈ (AddCircle.coverMap two_pi_mem_zmultiples_pi).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      exact hθ.symm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (AddCircle.ker_coverMap _ ▸ hker)
    -- As `2 • [π] = [2π] = 0`, even `k` gives `θ' = θ` and odd `k` gives `θ' = θ + π`.
    have h2 : (2 : ℤ) • ((π : ℝ) : AddCircle (2 * π)) = 0 := by
      rw [two_zsmul, ← AddCircle.coe_add, ← two_mul, AddCircle.coe_period]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [mul_zsmul', h2, zsmul_zero, eq_comm, sub_eq_zero] at hk
      exact .inl (Prod.ext hq.symm hk)
    · rw [add_zsmul, mul_zsmul', h2, zsmul_zero, zero_add, one_zsmul,
        eq_comm, sub_eq_iff_eq_add'] at hk
      rw [contactElementDeck_apply]
      exact .inr (Prod.ext hq.symm hk)
  · rintro (rfl | rfl)
    · rfl
    · exact (contactElementDoubleCover_contactElementDeck z).symm

/-- The deck involution has derivative the identity, the tangent spaces of the circle being read
in its charts. -/
@[simp]
theorem mfderiv_contactElementDeck (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDeck z =
      ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ) := by
  -- As a map, the deck involution is the product of the identity and the translation by `π`.
  have hdeck : ⇑contactElementDeck =
      Prod.map id (· + ((π : ℝ) : AddCircle (2 * π))) := funext contactElementDeck_apply
  rw [hdeck, mfderiv_prodMap mdifferentiableAt_id mdifferentiableAt_add_right, mfderiv_id,
    AddCircle.mfderiv_add_right]
  -- The product tangent model is `(ℝ × ℝ) × ℝ`; both factor derivatives are identities.
  exact ContinuousLinearMap.coe_injective LinearMap.prodMap_id

/-- The differential of the deck involution sends each tangent vector to itself, the tangent
spaces of the circle being read in its charts. -/
theorem mfderiv_contactElementDeck_apply (z : (ℝ × ℝ) × AddCircle (2 * π))
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDeck z v = v :=
  congr($(mfderiv_contactElementDeck z) v)

/-- *The deck involution reverses the contact form.* It pulls $`\cos \tau dx + \sin \tau dy` back to
$`-(\cos \tau dx + \sin \tau dy)`, since $`\cos (\tau + \pi) = -\cos \tau` and
$`\sin (\tau + \pi) = -\sin \tau`. -/
theorem mpullback_contactElementDeck_contactElementCircleForm :
    SmoothForm.mpullback contactElementDeck contactElementDeck.contMDiff contactElementCircleForm =
      -contactElementCircleForm := by
  refine SmoothBundleForm.ext_eval₁ fun ⟨q, θ⟩ v ↦ ?_
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  have hz : contactElementDeck ((q, (τ : AddCircle (2 * π))) : (ℝ × ℝ) × AddCircle (2 * π)) =
      (q, ((τ + π : ℝ) : AddCircle (2 * π))) := by
    rw [contactElementDeck_apply, AddCircle.coe_add]
  rw [SmoothForm.coe_mpullback, mpullback_apply_one, contactElementCircleForm_apply_of_eq hz,
    mfderiv_contactElementDeck_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply, _root_.neg_apply,
    contactElementCircleForm_apply_coe, cos_add_pi, sin_add_pi]
  ring

/-- The deck involution is a contactomorphism of the kernel of {name}`contactElementCircleForm`. -/
theorem isContactomorphism_contactElementDeck :
    contactElementDeck.IsContactomorphism contactElementCircleForm contactElementCircleForm := by
  rw [Diffeomorph.isContactomorphism_def, mpullback_contactElementDeck_contactElementCircleForm,
    SmoothForm.kerDistribution_neg]

/-- *The deck involution reverses the coorientation* of the kernel of
{name}`contactElementCircleForm`: it pulls the form back to a negative, not a positive, multiple of
itself. -/
theorem not_preservesCoorientation_contactElementDeck :
    ¬ contactElementDeck.PreservesCoorientation contactElementCircleForm
      contactElementCircleForm := by
  intro h
  obtain ⟨c, hc, hcx⟩ := Diffeomorph.preservesCoorientation_def.1 h (0, 0)
  rw [mpullback_contactElementDeck_contactElementCircleForm, SmoothForm.neg_toRoughForm,
    Pi.neg_apply] at hcx
  have hzero : (1 + c) • contactElementCircleForm.val (0, 0) = 0 := by
    rw [add_smul, one_smul, ← hcx, add_neg_cancel]
  exact isContactForm_contactElementCircleForm.apply_ne_zero _
    ((smul_eq_zero.1 hzero).resolve_left (by linarith))

end TauCeti
