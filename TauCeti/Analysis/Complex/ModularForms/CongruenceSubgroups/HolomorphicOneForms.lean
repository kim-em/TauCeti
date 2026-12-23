/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Twist
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Existence
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import scripts.DocRoles

set_option doc.verso true

/-!
# Cusp forms of weight two are the holomorphic differentials

Let $`H \le \operatorname{SL}(2, \mathbb{Z})` have finite index, and let
$`\pi : \mathbb{H} \to X(H)` be the projection to its modular curve. Sending a cusp form $`f` of
weight $`2` on $`H` to the holomorphic $`1`-form $`\eta` on $`X(H)` with
$`\pi^* \eta = f(\tau) \, d\tau` is a linear equivalence
({forward}`Subgroup.cuspFormEquivHolomorphicOneForms`); its inverse sends $`\eta` to the coefficient
of $`\pi^* \eta` ({forward}`Subgroup.coe_cuspFormEquivHolomorphicOneForms_symm`).

For a $`1`-form $`\omega` on $`X(H)`, meromorphic and of finite order everywhere, with
$`\pi^* \omega = f_{\omega}(\tau) \, d\tau`, dividing by $`f_{\omega}` identifies the cusp forms of
weight $`2` with the global sections of $`\mathcal{O}(D_2 - C)`
({name}`Subgroup.cuspFormEquivDivisorSections`), where $`D_2 - C = \operatorname{div}(\omega)`
({name}`Subgroup.CompactifiedQuotient.automorphyDivisor_one_sub_cuspDivisor`), and multiplying by
$`\omega` identifies these with the holomorphic $`1`-forms
({name}`TauCeti.RiemannSurface.holomorphicOneFormsEquivDivisorSections`). The composite sends $`f`
to $`(f / f_{\omega}) \omega`, which pulls back to $`f(\tau) \, d\tau` for every $`\omega`
({forward}`Subgroup.pullbackCoeff_cuspFormEquivHolomorphicOneForms`).

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, Section 3.3.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace TauCeti TauCeti.RiemannSurface
  Subgroup.CompactifiedQuotient
open scoped Manifold MatrixGroups UpperHalfPlane

namespace Subgroup

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

section OneForm

variable {H} {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient}
  (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)

/-- The cusp forms of weight $`2` as holomorphic $`1`-forms, through a $`1`-form {lean}`ω`: a cusp
form $`f` goes to $`(f / f_{\omega}) \omega`, where $`\pi^* \omega = f_{\omega}(\tau) \, d\tau`. -/
private def cuspFormEquivHolomorphicOneFormsOf :
    CuspForm H (2 * (1 : ℕ)) ≃ₗ[ℂ]
      holomorphicOneForms (H.map sl2zToPSL2R).CompactifiedQuotient :=
  (cuspFormEquivDivisorSections hω hω₀ 1).trans <|
    (LinearEquiv.ofEq _ _ (by rw [automorphyDivisor_one_sub_cuspDivisor])).trans
      (holomorphicOneFormsEquivDivisorSections ω hω hω₀).symm

/-- Off a closed discrete set, the $`1`-form attached to a cusp form {lean}`f` is $`s \omega`, for
the global section $`s = f / f_{\omega}` of $`\mathcal{O}(D_2 - C)`. -/
private theorem eventually_smul_eq_cuspFormEquivHolomorphicOneFormsOf
    (f : CuspForm H (2 * (1 : ℕ))) (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    ∀ᶠ y in 𝓝[≠] x, (cuspFormEquivDivisorSections hω hω₀ 1 f).val ⟨y, trivial⟩ • ω y =
      (cuspFormEquivHolomorphicOneFormsOf hω hω₀ f :
        OneForm (H.map sl2zToPSL2R).CompactifiedQuotient) y := by
  have h := holomorphicOneFormsEquivDivisorSections_smul hω hω₀
    (cuspFormEquivHolomorphicOneFormsOf hω hω₀ f)
  rw [cuspFormEquivHolomorphicOneFormsOf, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply] at h
  have hx : Tendsto
      (fun y ↦ (⟨y, trivial⟩ : (⊤ : Opens (H.map sl2zToPSL2R).CompactifiedQuotient)))
      (𝓝[≠] x) (𝓝[≠] ⟨x, trivial⟩) :=
    (continuous_id.subtype_mk _).continuousAt.tendsto_nhdsNE
      fun _ _ hxy ↦ congrArg Subtype.val hxy
  exact hx.eventually (eventually_codiscrete_iff_forall_eventually_nhdsNE.1 h _)

/-- The $`1`-form attached to a cusp form {lean}`f` pulls back to $`f(\tau) \, d\tau`, whatever
{lean}`ω` is.
-/
private theorem pullbackCoeff_cuspFormEquivHolomorphicOneFormsOf
    (f : CuspForm H (2 * (1 : ℕ))) :
    pullbackCoeff (cuspFormEquivHolomorphicOneFormsOf hω hω₀ f :
      OneForm (H.map sl2zToPSL2R).CompactifiedQuotient) = f := by
  -- `f` is the lift `(s ∘ π) f_ω` of the global section `s = f / f_ω` of `𝒪(D_2 - C)`
  have hf := coe_cuspFormEquivDivisorSections_symm_apply hω hω₀ 1
    (cuspFormEquivDivisorSections hω hω₀ 1 f)
  rw [LinearEquiv.symm_apply_apply] at hf
  have hη := eventually_smul_eq_cuspFormEquivHolomorphicOneFormsOf hω hω₀ f
  generalize cuspFormEquivDivisorSections hω hω₀ 1 f = s at hf hη
  generalize cuspFormEquivHolomorphicOneFormsOf hω hω₀ f = η at hη ⊢
  funext τ
  have hπ := tendsto_ofQuotient_mk_nhdsNE (H.map sl2zToPSL2R) τ
  -- both sides are continuous at `τ`, and they agree on a punctured neighbourhood of `τ`
  have hc₁ : ContinuousAt
      (pullbackCoeff (η : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient)) τ :=
    (mdifferentiableAt_pullbackCoeff _ (mem_holomorphicOneForms.1 η.property _)).continuousAt
  have hc₂ : ContinuousAt f τ := (CuspFormClass.holo f τ).continuousAt
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] τ)
    (hc₁.tendsto.mono_left nhdsWithin_le_nhds) (hc₂.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [hπ.eventually (hη _),
    hπ.eventually (divisorSections.finitePart_toMeromorphic_eventuallyEq s _),
    hπ.eventually ((divisorSections.toMeromorphic _ s).eventually_ne_infty _),
    eventually_pullbackCoeff_ne_zero_and_continuousAt ω hω hω₀ τ] with σ h₁ h₂ h₃ h₄
  rw [pullbackCoeff_eq_mul_of_apply_eq_smul ω h₁.symm, hf, meromorphicLift_apply ω hω _ h₃ h₄.2,
    pow_one, h₂]

end OneForm

/-- *The cusp forms of weight $`2` are the holomorphic differentials.* For
$`H \le \operatorname{SL}(2, \mathbb{Z})` of finite index, a cusp form $`f` of weight $`2` on
{lean}`H` goes to the holomorphic $`1`-form $`\eta` on $`X(H)` with $`\pi^* \eta = f(\tau) \, d\tau`
({forward}`Subgroup.pullbackCoeff_cuspFormEquivHolomorphicOneForms`). -/
def cuspFormEquivHolomorphicOneForms :
    CuspForm H 2 ≃ₗ[ℂ] holomorphicOneForms (H.map sl2zToPSL2R).CompactifiedQuotient :=
  have hω := exists_oneForm_meromorphicAt_order_ne_top
    (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
  cuspFormEquivHolomorphicOneFormsOf hω.choose_spec.1 hω.choose_spec.2

/-- The holomorphic $`1`-form attached to a cusp form {lean}`f` of weight $`2` pulls back to
$`f(\tau) \, d\tau`. -/
@[simp]
theorem pullbackCoeff_cuspFormEquivHolomorphicOneForms (f : CuspForm H 2) :
    pullbackCoeff (cuspFormEquivHolomorphicOneForms H f :
      OneForm (H.map sl2zToPSL2R).CompactifiedQuotient) = f :=
  pullbackCoeff_cuspFormEquivHolomorphicOneFormsOf _ _ f

/-- The cusp form attached to a holomorphic $`1`-form {lean}`η` is the coefficient $`f` of
$`\pi^* \eta = f(\tau) \, d\tau`. -/
@[simp]
theorem coe_cuspFormEquivHolomorphicOneForms_symm
    (η : holomorphicOneForms (H.map sl2zToPSL2R).CompactifiedQuotient) :
    ⇑((cuspFormEquivHolomorphicOneForms H).symm η) =
      pullbackCoeff (η : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  rw [← pullbackCoeff_cuspFormEquivHolomorphicOneForms, LinearEquiv.apply_symm_apply]

end Subgroup
