/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ConformalSymplecticNormal
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.Standard
public import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Contact.Standard.Front
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Legendrian curves in the standard contact space $`\mathbb{R}^3`

This file works out the Legendrian curves of the three-dimensional standard contact space, in its
two coordinate presentations: $`\mathbb{R} \times \mathbb{R} \times \mathbb{R}` with coordinates
$`(q, p, z)` and the one-jet form $`dz - p\,dq` ({lean}`TauCeti.innerProductContactForm ℝ`), and
with coordinates $`(x, y, z)` and the form $`dz - x\,dy` ({name}`TauCeti.standardContactForm`).

*Fronts.* A differentiable curve $`t \mapsto (q t, p t, z t)` is tangent to $`\ker(dz - p\,dq)`
exactly when $`z' = p q'` ({name}`TauCeti.isHorizontalMap_innerProductContactForm_real_iff`, in
{module}`TauCeti.Geometry.Contact.Standard.Front`). Its *front* is its projection
$`t \mapsto (q t, z t)` to the $`(q, z)`-plane. For a Legendrian curve the front is immersed at $`t`
exactly when $`q' \ne 0` ({forward}`TauCeti.deriv_prodMk_ne_zero_iff_of_deriv_eq_mul`), and there
the curve is recovered from its front as the slope $`p = z' / q'`. Where the front is the graph of
$`z = f(q)`, the curve is the one-jet $`(q, f'(q), f(q))` of $`f`
({forward}`TauCeti.eq_deriv_of_deriv_eq_mul_of_eventuallyEq_comp`). Hence two Legendrian curves with
the same front and continuous momenta agree wherever the front is immersed on a dense set of times
({forward}`TauCeti.eqOn_of_deriv_eq_mul_of_subset_closure`), in particular when the front is
immersed outside a set of isolated times ({forward}`TauCeti.eqOn_of_deriv_eq_mul_of_eventually_ne`).
The hypothesis cannot be dropped: the lines $`t \mapsto (0, t, 0)` and $`t \mapsto (0, 2 t, 0)` are
different Legendrian embeddings with the same front, a single point
({forward}`TauCeti.exists_isLegendrianEmbedding_ne_and_front_eq`, from
{name}`TauCeti.isLegendrianEmbedding_innerProductContactForm_momentumLine`).

*The $`y`-axis.* In $`(\mathbb{R}^3, dz - x dy)` the $`y`-axis $`\{x = z = 0\}` is a Legendrian
embedding of $`\mathbb{R}` ({forward}`TauCeti.isLegendrianEmbedding_standardContactForm_yAxis`). The
coordinate swap $`(q, p, z) \mapsto (p, q, z)` carries the zero section $`\{p = z = 0\}` of the
one-jet space onto it and is a strict contactomorphism: it pulls $`dz - x\,dy` back to $`dz - p\,dq`
exactly ({forward}`TauCeti.mpullback_standardContactForm_swap`). The map
$`(q, p, z) \mapsto (-p, q, z)` also carries the zero section onto the $`y`-axis, but it pulls
$`dz - x\,dy` back to $`dz + p\,dq`
({forward}`TauCeti.mpullback_standardContactForm_neg_swap_apply`), so it is not strict for these
forms ({forward}`TauCeti.mpullback_standardContactForm_neg_swap_ne`). Likewise, for the contact form
$`e^x (dz - x\,dy)`, which has the same kernel, the swap pulls the form back to $`e^p (dz - p\,dq)`
({forward}`TauCeti.mpullback_swap_apply_of_eq_smul_standardContactForm`, for any rescaling of
$`dz - x\,dy`), a contactomorphism of the kernels that is not strict
({forward}`TauCeti.mpullback_swap_ne_of_eq_exp_smul_standardContactForm`). Strictness is a property
of the chosen contact forms, not of the contact structures.

*Isotropic submanifolds are curves.* A smooth map into $`(\mathbb{R}^3, \ker(dz - x(dy)))` that is
tangent to the contact structure and immersive at some point has a source of dimension at most one:
no surface is tangent to the standard contact structure
({forward}`TauCeti.IsHorizontalMap.finrank_le_one_of_standardContactForm`). A curve tangent to it
has zero conformal symplectic normal space wherever it is immersive
({forward}`TauCeti.IsHorizontalMap.subsingleton_conformalSymplecticNormal_of_standardContactForm`),
whereas that of a point is the whole contact plane.

## References

* H. Geiges, _Contact geometry_, in _Handbook of Differential Geometry_, Vol. II, Elsevier, 2006,
  315–382 (arXiv:math/0307242), Lemma 2.45 (Legendrian curves and their fronts, in the
  coordinates $`(x, y) = (-p, q)`).
* A. Kriegl, P. W. Michor, _The Convenient Setting of Global Analysis_, Mathematical Surveys and
  Monographs 53, American Mathematical Society, 1997, Section 43.
-/

public section

noncomputable section

open Set Filter Function Module
open scoped Manifold Topology ContDiff

namespace TauCeti

/-! ### Fronts of Legendrian curves -/

/-- *The front of a Legendrian curve is immersed exactly where $`q' \ne 0`.* If $`z' = p q'` at
{lean}`t`, the front $`s \mapsto (q s, z s)` has nonzero velocity at {lean}`t` exactly when
$`q' \ne 0` there: a vertical front velocity $`(0, z')` with $`z' \ne 0` is impossible. -/
theorem deriv_prodMk_ne_zero_iff_of_deriv_eq_mul {q p z : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hz : DifferentiableAt ℝ z t)
    (h : deriv z t = p t * deriv q t) :
    deriv (fun s ↦ (q s, z s)) t ≠ 0 ↔ deriv q t ≠ 0 := by
  rw [(HasDerivAt.prodMk hq.hasDerivAt hz.hasDerivAt).deriv, Ne, Prod.mk_eq_zero, h]
  constructor
  · rintro h' hq0
    exact h' ⟨hq0, by rw [hq0, mul_zero]⟩
  · exact fun hq0 h' ↦ hq0 h'.1

/-- *Where the front is a graph, a Legendrian curve is a one-jet.* If $`z' = p q'` at {lean}`t`,
$`q' \ne 0` there, and near {lean}`t` the front lies on the graph of a function {lean}`f`
differentiable at {lean}`q t`, that is $`z = f \circ q` near {lean}`t`, then $`p(t) = f'(q(t))`: the
point {lean}`(q t, p t, z t)` of the curve is the one-jet $`(q(t), f'(q(t)), f(q(t)))` of {lean}`f`.
-/
theorem eq_deriv_of_deriv_eq_mul_of_eventuallyEq_comp {q p z f : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hf : DifferentiableAt ℝ f (q t)) (hzf : z =ᶠ[𝓝 t] f ∘ q)
    (h : deriv z t = p t * deriv q t) (hq0 : deriv q t ≠ 0) : p t = deriv f (q t) := by
  have hz : deriv z t = deriv f (q t) * deriv q t := by
    rw [hzf.deriv_eq, deriv_comp t hf hq]
  exact mul_right_cancel₀ hq0 (h.symm.trans hz)

/-- *A Legendrian curve is determined by its front.* Let $`(q, p_1, z)` and $`(q, p_2, z)` be curves
with the same front $`(q, z)`, both satisfying $`z' = p_i q'` on a set {lean}`U`, with {lean}`p₁`
and {lean}`p₂` continuous on {lean}`U`. If the times of {lean}`U` where the front is immersed,
$`q' \ne 0`, are dense in {lean}`U`, then $`p_1 = p_2` on {lean}`U`: the momentum is the slope
$`z' / q'` of the front there, and extends by continuity. -/
theorem eqOn_of_deriv_eq_mul_of_subset_closure {q p₁ p₂ z : ℝ → ℝ} {U : Set ℝ}
    (h₁ : ∀ t ∈ U, deriv z t = p₁ t * deriv q t) (h₂ : ∀ t ∈ U, deriv z t = p₂ t * deriv q t)
    (hp₁ : ContinuousOn p₁ U) (hp₂ : ContinuousOn p₂ U)
    (hU : U ⊆ closure {t ∈ U | deriv q t ≠ 0}) : EqOn p₁ p₂ U :=
  Set.EqOn.of_subset_closure (s := {t ∈ U | deriv q t ≠ 0})
    (fun t ht ↦ mul_right_cancel₀ ht.2 ((h₁ t ht.1).symm.trans (h₂ t ht.1))) hp₁ hp₂
    (fun _ ht ↦ ht.1) hU

/-- *A Legendrian curve is determined by its front when the front is immersed outside isolated
times.* Let $`(q, p_1, z)` and $`(q, p_2, z)` be curves with the same front $`(q, z)`, both
satisfying $`z' = p_i q'` on an open set {lean}`U`, with {lean}`p₁` and {lean}`p₂` continuous on
{lean}`U`. If every time of {lean}`U` where the front fails to be immersed, $`q' = 0`, is isolated
among such times, then $`p_1 = p_2` on {lean}`U`. -/
theorem eqOn_of_deriv_eq_mul_of_eventually_ne {q p₁ p₂ z : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h₁ : ∀ t ∈ U, deriv z t = p₁ t * deriv q t) (h₂ : ∀ t ∈ U, deriv z t = p₂ t * deriv q t)
    (hp₁ : ContinuousOn p₁ U) (hp₂ : ContinuousOn p₂ U)
    (hq : ∀ t ∈ U, deriv q t = 0 → ∀ᶠ s in 𝓝[≠] t, deriv q s ≠ 0) : EqOn p₁ p₂ U := by
  refine eqOn_of_deriv_eq_mul_of_subset_closure h₁ h₂ hp₁ hp₂ fun t ht ↦ ?_
  by_cases ht0 : deriv q t = 0
  · -- Near a critical time, the front is immersed at every other time of `U`.
    have hU' : ∀ᶠ s in 𝓝[≠] t, s ∈ U := nhdsWithin_le_nhds (hU.mem_nhds ht)
    have hev : ∀ᶠ s in 𝓝[≠] t, s ∈ {s ∈ U | deriv q s ≠ 0} := hU'.and (hq t ht ht0)
    exact mem_closure_iff_frequently.2 (hev.frequently.filter_mono nhdsWithin_le_nhds)
  · exact subset_closure ⟨ht, ht0⟩

/-! ### Lines through the origin -/

/-- A line $`t \mapsto t \cdot v` of $`\mathbb{R} \times \mathbb{R} \times \mathbb{R}`, with
$`v \ne 0`, along which {lean}`v` lies in the kernel of a contact form, is a Legendrian embedding of
$`\mathbb{R}` for that kernel. -/
private theorem isLegendrianEmbedding_smul {α : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1}
    (hα : α.IsContactForm) {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (hvα : ∀ t : ℝ, (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (t • v)) ∈ α.kerDistribution (t • v)) :
    IsLegendrianEmbedding 𝓘(ℝ, ℝ) α.kerDistribution (fun t : ℝ ↦ t • v) := by
  -- The line is the injective continuous linear map `t ↦ t • v`, hence a smooth embedding.
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ L :=
    L.isSmoothEmbedding_of_injective (smul_left_injective ℝ hv)
  refine (isLegendrianEmbedding_iff_of_isSmoothEmbedding hemb).2
    ⟨hα.isContactDistribution_kerDistribution, hemb.isImmersion, isHorizontalMap_iff.2
      fun t (s : ℝ) ↦ ?_, by simp [Module.finrank_prod]⟩
  -- The differential is `L` itself, sending `s` to `s • v`, a multiple of the kernel vector `v`.
  rw [L.mfderiv_eq, ContinuousLinearMap.toSpanSingleton_apply]
  exact Submodule.smul_mem _ s (hvα t)

/-- *Fronts do not determine Legendrian curves without an immersion condition.* The lines
$`t \mapsto (0, t, 0)` and $`t \mapsto (0, 2 t, 0)` of
$`\mathbb{R} \times \mathbb{R} \times \mathbb{R}` are Legendrian embeddings of $`\mathbb{R}` for the
kernel of $`dz - p\,dq`, with the same front $`t \mapsto (q, z) = (0, 0)`, a single point, but they
are different curves. Their fronts are immersed at no time. -/
theorem exists_isLegendrianEmbedding_ne_and_front_eq :
    ∃ γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ,
      IsLegendrianEmbedding 𝓘(ℝ, ℝ) (innerProductContactForm ℝ).kerDistribution γ₁ ∧
      IsLegendrianEmbedding 𝓘(ℝ, ℝ) (innerProductContactForm ℝ).kerDistribution γ₂ ∧
      (∀ t, (γ₁ t).1 = (γ₂ t).1 ∧ (γ₁ t).2.2 = (γ₂ t).2.2) ∧ γ₁ ≠ γ₂ :=
  ⟨_, _, isLegendrianEmbedding_innerProductContactForm_momentumLine one_ne_zero,
    isLegendrianEmbedding_innerProductContactForm_momentumLine two_ne_zero, fun _ ↦ ⟨rfl, rfl⟩,
    fun h ↦ by simpa using congrArg (fun γ ↦ (γ 1).2.1) h⟩

/-- *The $`y`-axis is Legendrian.* In $`(\mathbb{R}^3, dz - x dy)`, the $`y`-axis
$`t \mapsto (0, t, 0)` is a Legendrian embedding of $`\mathbb{R}` for the standard contact
structure, the kernel of $`dz - x\,dy` ({name}`TauCeti.kerDistribution_standardContactForm`). -/
theorem isLegendrianEmbedding_standardContactForm_yAxis :
    IsLegendrianEmbedding 𝓘(ℝ, ℝ) standardContactForm.kerDistribution
      (fun t : ℝ ↦ ((0 : ℝ), t, (0 : ℝ))) := by
  have h : (fun t : ℝ ↦ ((0 : ℝ), t, (0 : ℝ))) = fun t : ℝ ↦ t • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    funext t
    simp
  rw [h]
  exact isLegendrianEmbedding_smul isContactForm_standardContactForm (by simp) fun t ↦
    SmoothForm.mem_kerDistribution.2 ((standardContactForm_apply _ _).trans (by simp))

/-! ### Strict and non-strict models of the $`y`-axis -/

/-- The map $`(q, p, z) \mapsto (-p, q, z)` as a continuous linear map. -/
private def negSwapCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

private theorem coe_negSwapCLM : ⇑negSwapCLM = fun x : ℝ × ℝ × ℝ ↦ (-x.2.1, x.1, x.2.2) := by
  funext x
  simp [negSwapCLM]

/-- *A strict model of the $`y`-axis.* The coordinate swap $`(q, p, z) \mapsto (p, q, z)`, which
carries the zero section $`\{p = z = 0\}` of the one-jet space onto the $`y`-axis, pulls the
standard contact form $`dz - x\,dy` back to the one-jet form $`dz - p\,dq` exactly: it is a strict
contactomorphism. -/
theorem mpullback_standardContactForm_swap :
    mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.1, x.2.2))
      standardContactForm.val = (innerProductContactForm ℝ).val := by
  -- The swap is an involution, and pulls `dz - p dq` back to `dz - x dy`.
  have hs : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.1, x.2.2)) :=
    (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd) :
      ContDiff ℝ 1 _).contMDiff.mdifferentiable one_ne_zero
  rw [← mpullback_innerProductContactForm_real, ← mpullback_comp hs hs]
  exact mpullback_id _

/-- The map $`(q, p, z) \mapsto (-p, q, z)`, which also carries the zero section of the one-jet
space onto the $`y`-axis, pulls the standard contact form $`dz - x\,dy` back to $`dz + p\,dq`. -/
theorem mpullback_standardContactForm_neg_swap_apply (x : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ × ℝ ↦ (-x.2.1, x.1, x.2.2))
      standardContactForm.val x ![v] = v.2.2 + x.2.1 * v.1 := by
  have hd : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ (-x.2.1, x.1, x.2.2)) x v : ℝ × ℝ × ℝ) = (-v.2.1, v.1, v.2.2) := by
    rw [← coe_negSwapCLM]
    refine (negSwapCLM.hasFDerivAt.mfderiv_apply v).trans ?_
    rw [NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_apply]
    exact congrFun coe_negSwapCLM v
  rw [mpullback_apply_one, standardContactForm_apply, hd]
  ring

/-- The map $`(q, p, z) \mapsto (-p, q, z)` is not a strict contactomorphism from $`dz - p\,dq` to
$`dz - x\,dy`: it pulls $`dz - x\,dy` back to $`dz + p\,dq`, not to $`dz - p\,dq`. -/
theorem mpullback_standardContactForm_neg_swap_ne :
    mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ × ℝ ↦ (-x.2.1, x.1, x.2.2))
      standardContactForm.val ≠ (innerProductContactForm ℝ).val := by
  intro h
  -- Evaluate both forms on `∂_q` at the point `(0, 1, 0)`.
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) ((0, 1, 0) : ℝ × ℝ × ℝ),
      v = ((1, 0, 0) : ℝ × ℝ × ℝ) := ⟨_, rfl⟩
  have h' : mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ × ℝ ↦ (-x.2.1, x.1, x.2.2))
      standardContactForm.val (0, 1, 0) ![v] = (innerProductContactForm ℝ).val (0, 1, 0) ![v] := by
    rw [h]
  rw [mpullback_standardContactForm_neg_swap_apply, innerProductContactForm_apply,
    Real.inner_apply, hv] at h'
  norm_num at h'

/-- *Strictness depends on the contact form.* For a rescaled form $`\beta = g \cdot (dz - x dy)`,
such as the contact form $`e^x (dz - x\,dy)`, which has the same kernel as $`dz - x\,dy`, the
coordinate swap $`(q, p, z) \mapsto (p, q, z)` pulls {lean}`β` back to
$`(g \circ \operatorname{swap}) \cdot (dz - p\,dq)`, so $`e^x (dz - x\,dy)` to $`e^p (dz - p\,dq)`.
Here {lean}`β` is given through its values. -/
theorem mpullback_swap_apply_of_eq_smul_standardContactForm
    {β : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1} {g : ℝ × ℝ × ℝ → ℝ}
    (hβ : ∀ y : ℝ × ℝ × ℝ, β.val y = g y • standardContactForm.val y)
    (x : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.1, x.2.2)) β.val x
      ![v] = g (x.2.1, x.1, x.2.2) * (innerProductContactForm ℝ).val x ![v] := by
  have h : mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.1, x.2.2)) standardContactForm.val x ![v] =
        (innerProductContactForm ℝ).val x ![v] := by
    rw [mpullback_standardContactForm_swap]
  rw [mpullback_apply_one] at h ⊢
  rw [hβ, _root_.smul_apply, smul_eq_mul, h]

/-- For the contact form $`\beta = e^x (dz - x\,dy)`, the coordinate swap
$`(q, p, z) \mapsto (p, q, z)` is a contactomorphism of the kernels which is not strict: it does not
pull {lean}`β` back to $`dz - p\,dq`. Here {lean}`β` is given through its values. -/
theorem mpullback_swap_ne_of_eq_exp_smul_standardContactForm
    {β : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1}
    (hβ : ∀ y : ℝ × ℝ × ℝ, β.val y = Real.exp y.1 • standardContactForm.val y) :
    mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.1, x.2.2))
      β.val ≠ (innerProductContactForm ℝ).val := by
  intro h
  -- Evaluate both forms on `∂_z` at the point `(0, 1, 0)`, where `eᵖ = e ≠ 1`.
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) ((0, 1, 0) : ℝ × ℝ × ℝ),
      v = ((0, 0, 1) : ℝ × ℝ × ℝ) := ⟨_, rfl⟩
  have h' : mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.1, x.2.2))
      β.val (0, 1, 0) ![v] = (innerProductContactForm ℝ).val (0, 1, 0) ![v] := by
    rw [h]
  rw [mpullback_swap_apply_of_eq_smul_standardContactForm hβ, innerProductContactForm_apply,
    Real.inner_apply, hv] at h'
  norm_num at h'

/-! ### Isotropic submanifolds of $`\mathbb{R}^3` -/

/-- *No surface is tangent to the standard contact structure of $`\mathbb{R}^3`.* A map into
$`\mathbb{R}^3` that is tangent to $`\ker(dz - x\,dy)`, of class $`C^2` at {lean}`y` and with
injective differential at {lean}`y`, has a source of dimension at most one. -/
theorem IsHorizontalMap.finrank_le_one_of_standardContactForm {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {f : N → ℝ × ℝ × ℝ} (hf : IsHorizontalMap J standardContactForm.kerDistribution f) {y : N}
    (hfy : ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) 2 f y)
    (hinj : Injective (mfderiv J 𝓘(ℝ, ℝ × ℝ × ℝ) f y)) : finrank ℝ E' ≤ 1 := by
  have h := hf.two_mul_finrank_add_one_le (n := 1)
    isContactForm_standardContactForm.isContactDistribution_kerDistribution le_rfl hfy hinj
  simp only [Module.finrank_prod, Module.finrank_self] at h
  omega

/-- *Curves tangent to the standard contact structure of $`\mathbb{R}^3` have zero conformal
symplectic normal spaces.* A map from a one-dimensional manifold into $`\mathbb{R}^3` that is
tangent to $`\ker(dz - x\,dy)`, of class $`C^2` at {lean}`y` and with injective differential at
{lean}`y`, has zero conformal symplectic normal space at {lean}`y`. By contrast, the conformal
symplectic normal space of a point is the whole contact plane
({name}`TauCeti.conformalSymplecticNormalEquivOfDisjoint`). -/
theorem IsHorizontalMap.subsingleton_conformalSymplecticNormal_of_standardContactForm
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {f : N → ℝ × ℝ × ℝ} (hf : IsHorizontalMap J standardContactForm.kerDistribution f) {y : N}
    (hfy : ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) 2 f y)
    (hinj : Injective (mfderiv J 𝓘(ℝ, ℝ × ℝ × ℝ) f y)) (hN : finrank ℝ E' = 1) :
    Subsingleton (ConformalSymplecticNormal J standardContactForm.kerDistribution f y) :=
  hf.subsingleton_conformalSymplecticNormal_of_two_mul_finrank_add_one (n := 1)
    isContactForm_standardContactForm.isContactDistribution_kerDistribution le_rfl hfy hinj
    (by simp [hN])

end TauCeti
