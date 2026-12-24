/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Geometry.Contact.Standard.Legendrian
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import scripts.DocRoles

set_option doc.verso true

/-!
# The one-jet space of an inner product space is the standard contact space

Let $`V` be a real inner product space, complete so that the Riesz map
{name}`InnerProductSpace.toDual` $`V \simeq (V \to_{L[\mathbb{R}]} \mathbb{R})` is available.
Its space of one-jets
$`J^1V = T^*V \times \mathbb{R}` carries the contact form $`dz - \lambda`, the contactization of the
Liouville form $`\lambda` of $`T\cdot V` ({name}`TauCeti.SmoothForm.contactization`). This file
identifies it with the standard contact space
$`(V \times V \times \mathbb{R}, dz - \langle p, dq\rangle)`
({name}`TauCeti.innerProductContactForm`).

The diffeomorphism

$`J^1V \simeq V \times V \times \mathbb{R}`,  $`(p \in T^*_q V, z) \mapsto (q, p^\sharp, z)`

({forward}`TauCeti.CotangentBundle.oneJetModelSpaceDiffeomorph` applied to $`V`) reads a covector
$`p` at $`q` through the global coordinates
$`T^*V \simeq V \times (V \to_{L[\mathbb{R}]} \mathbb{R})`
({name}`TauCeti.CotangentBundle.modelSpaceDiffeomorph`) and replaces it by the vector $`p^\sharp`
with $`\langle p^\sharp, u\rangle = p(u)`. Its differential sends a tangent vector
$`((\delta q, \delta p), \delta z)` to $`(\delta q, \delta p^\sharp, \delta z)`
({forward}`TauCeti.CotangentBundle.mfderiv_oneJetModelSpaceDiffeomorph_apply`). Since the Liouville
form evaluates $`((\delta q, \delta p), \delta z)` at $`(p, z)` to
$`p(\delta q) = \langle p^\sharp, \delta q\rangle`, the diffeomorphism pulls the standard contact
form back to $`dz - \lambda`
({forward}`TauCeti.CotangentBundle.mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm`):
it is a strict contactomorphism. In particular its differential carries the contact structure
$`\ker(dz - \lambda)` onto $`\ker(dz - \langle p, dq\rangle)`, by
{name (scope := "TauCeti.Geometry.Contact.Pullback")}`TauCeti.SmoothForm.kerDistribution_mpullback`.

For the line $`V = \mathbb{R}`, where $`p^\sharp = p(1)`, reordering the coordinates to
$`(p(1), q, z)` gives the diffeomorphism $`J^1\mathbb{R} \simeq \mathbb{R}^3`
({forward}`TauCeti.CotangentBundle.oneJetLineDiffeomorph`), which pulls the standard contact form
$`dz - x\,dy` of $`\mathbb{R}^3` ({name}`TauCeti.standardContactForm`) back to $`dz - \lambda`
({forward}`TauCeti.CotangentBundle.mpullback_oneJetLineDiffeomorph_standardContactForm`). So
$`J^1\mathbb{R}`, with $`dz - p\,dq`, is $`(\mathbb{R}^3, dz - x dy)` in the coordinates
$`(x, y, z) = (p, q, z)`.

## Main definitions

* {forward}`TauCeti.CotangentBundle.oneJetModelSpaceDiffeomorph` applied to $`V`: the diffeomorphism
  $`T\cdot V \times \mathbb{R} \simeq V \times V \times \mathbb{R}`,
  $`(p, z) \mapsto (q, p^\sharp, z)`.
* {forward}`TauCeti.CotangentBundle.oneJetLineDiffeomorph`: the diffeomorphism
  $`T\cdot\mathbb{R} \times \mathbb{R} \simeq \mathbb{R}^3`, $`(p, z) \mapsto (p 1, q, z)`.

## Main results

* {forward}`TauCeti.CotangentBundle.mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm`:
  the one-jet space of $`V` is strictly contactomorphic to
  $`(V \times V \times \mathbb{R}, dz - \langle p, dq\rangle)`.
* {forward}`TauCeti.CotangentBundle.mpullback_oneJetLineDiffeomorph_standardContactForm`: the
  one-jet space of the line is strictly contactomorphic to $`(\mathbb{R}^3, dz - x dy)`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Example 2.1.3 and Section 2.8 (the standard contact structure and the space of
  one-jets).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer (1989), Appendix 4.
-/

public section

noncomputable section

open Bundle InnerProductSpace
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti.CotangentBundle

variable (V : Type*) [NormedAddCommGroup V]

section NormedSpace

variable [NormedSpace ℝ V]

/-- The global coordinates $`(q, p)` of the covector of a one-jet depend smoothly on the one-jet. -/
private theorem contMDiff_modelSpaceDiffeomorph_fst :
    ContMDiff ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) ∞
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ modelSpaceDiffeomorph V x.1) :=
  (modelSpaceDiffeomorph V).contMDiff.comp contMDiff_fst

/-- The derivative of the global coordinates $`(q, p)` of the covector of a one-jet is the covector
component $`(\delta q, \delta p)` of a tangent vector $`((\delta q, \delta p), \delta z)`. -/
private theorem mfderiv_modelSpaceDiffeomorph_fst_apply (x : CotangentBundle 𝓘(ℝ, V) V × ℝ)
    (v : TangentSpace ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) x) :
    mfderiv ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V × (V →L[ℝ] ℝ))
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ modelSpaceDiffeomorph V x.1) x v = v.1 := by
  have hcomp := mfderiv_comp_apply (I' := 𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)) x
    ((modelSpaceDiffeomorph V).mdifferentiable (by simp) x.1) mdifferentiableAt_fst v
  rw [Function.comp_def] at hcomp
  rw [hcomp, mfderiv_fst_apply]
  exact mfderiv_modelSpaceDiffeomorph_apply V x.1 v.1

end NormedSpace

variable [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The map $`(p, z) \mapsto (q, p^\sharp, z)`, written through the global coordinates of
$`T\cdot V`. -/
private theorem oneJetModelSpaceFun_eq :
    (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ (x.1.proj, (toDual ℝ V).symm x.1.snd, x.2)) =
      fun x ↦ ((modelSpaceDiffeomorph V x.1).1,
        (toDual ℝ V).symm.toContinuousLinearEquiv (modelSpaceDiffeomorph V x.1).2, x.2) := by
  funext x
  simp

/-- *The one-jet space of an inner product space.* The diffeomorphism
$`J^1V = T^*V \times \mathbb{R} \simeq V \times V \times \mathbb{R}` sending a one-jet $`(p, z)`,
with $`p` a covector at $`q`, to $`(q, p^\sharp, z)`, where $`p^\sharp` is the vector with
$`\langle p^\sharp, u\rangle = p(u)`. It pulls the standard contact form
$`dz - \langle p, dq\rangle` back to the contact form $`dz - \lambda` of the one-jet space
({forward}`TauCeti.CotangentBundle.mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm`).
-/
def oneJetModelSpaceDiffeomorph :
    (CotangentBundle 𝓘(ℝ, V) V × ℝ) ≃ₘ⟮(𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ),
      𝓘(ℝ, V × V × ℝ)⟯ (V × V × ℝ) where
  toFun x := (x.1.proj, (toDual ℝ V).symm x.1.snd, x.2)
  invFun y := ((TotalSpace.mk' (V →L[ℝ] ℝ) y.1 (toDual ℝ V y.2.1) : CotangentBundle 𝓘(ℝ, V) V),
    y.2.2)
  left_inv x := Prod.ext (TotalSpace.ext rfl
    (heq_of_eq ((toDual ℝ V).apply_symm_apply (x.1.snd : V →L[ℝ] ℝ)))) rfl
  right_inv y := by simp
  contMDiff_toFun := by
    have h := contMDiff_modelSpaceDiffeomorph_fst V
    -- The three coordinates are the base point, the Riesz vector of the covector, and `z`.
    have h' : ContMDiff ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V × V × ℝ) ∞
        fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ ((modelSpaceDiffeomorph V x.1).1,
          (toDual ℝ V).symm.toContinuousLinearEquiv (modelSpaceDiffeomorph V x.1).2, x.2) :=
      (contDiff_fst.contMDiff.comp h).prodMk_space
        ((((toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd).contMDiff.comp
          h).prodMk_space contMDiff_snd)
    rw [← oneJetModelSpaceFun_eq] at h'
    exact h'
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun y : V × V × ℝ ↦ (y.1, toDual ℝ V y.2.1) :=
      contDiff_fst.prodMk ((toDual ℝ V).toContinuousLinearEquiv.contDiff.comp
        (contDiff_fst.comp contDiff_snd))
    -- The covector is read through the inverse of the global coordinates of `T*V`.
    have h' := ((modelSpaceDiffeomorph V).symm.contMDiff.comp h.contMDiff).prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff
    simpa [Function.comp_def] using h'

/-- {name}`oneJetModelSpaceDiffeomorph` sends a one-jet $`(p, z)` at $`q` to $`(q, p^\sharp, z)`. -/
@[simp]
theorem oneJetModelSpaceDiffeomorph_apply (x : CotangentBundle 𝓘(ℝ, V) V × ℝ) :
    oneJetModelSpaceDiffeomorph V x = (x.1.proj, (toDual ℝ V).symm x.1.snd, x.2) :=
  (rfl)

/-- The inverse of {name}`oneJetModelSpaceDiffeomorph` sends $`(q, u, z)` to the one-jet
$`(\langle u, \cdot\rangle, z)` at $`q`. -/
@[simp]
theorem oneJetModelSpaceDiffeomorph_symm_apply (y : V × V × ℝ) :
    (oneJetModelSpaceDiffeomorph V).symm y =
      ((TotalSpace.mk' (V →L[ℝ] ℝ) y.1 (toDual ℝ V y.2.1) : CotangentBundle 𝓘(ℝ, V) V), y.2.2) :=
  (rfl)

/-- The differential of {name}`oneJetModelSpaceDiffeomorph` sends a tangent vector
$`((\delta q, \delta p), \delta z)` to $`(\delta q, \delta p^\sharp, \delta z)`. -/
@[simp]
theorem mfderiv_oneJetModelSpaceDiffeomorph_apply (x : CotangentBundle 𝓘(ℝ, V) V × ℝ)
    (v : TangentSpace ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) x) :
    mfderiv ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V × V × ℝ)
        (oneJetModelSpaceDiffeomorph V) x v = (v.1.1, (toDual ℝ V).symm v.1.2, v.2) := by
  have h := contMDiff_modelSpaceDiffeomorph_fst V
  have hd := h.mdifferentiableAt (x := x) (by simp)
  have hq : MDifferentiableAt ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ (modelSpaceDiffeomorph V x.1).1) x :=
    (contDiff_fst.contMDiff.comp h).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦
        (toDual ℝ V).symm.toContinuousLinearEquiv (modelSpaceDiffeomorph V x.1).2) x :=
    ((toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
      contDiff_snd).contMDiff.comp h |>.mdifferentiableAt (by simp)
  have hz : MDifferentiableAt ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ x.2) x :=
    mdifferentiableAt_snd
  -- Differentiate the three components `q`, `p♯` and `z` of the map separately.
  have hfun : ⇑(oneJetModelSpaceDiffeomorph V) = _ := oneJetModelSpaceFun_eq V  -- by definition
  have hpR := (toDual ℝ V).symm.toContinuousLinearEquiv.mvfderiv_comp_apply
    (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ (modelSpaceDiffeomorph V x.1).2) x v
  rw [Function.comp_def] at hpR
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, hfun]
  simp only [hq.mvfderiv_prodMk_apply (hp.prodMk_space hz), hp.mvfderiv_prodMk_apply hz, hpR,
    hd.mvfderiv_fst_apply, hd.mvfderiv_snd_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  rw [mfderiv_modelSpaceDiffeomorph_fst_apply, mfderiv_snd_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- *The one-jet space of an inner product space is the standard contact space.* The diffeomorphism
$`J^1V \simeq V \times V \times \mathbb{R}`, $`(p, z) \mapsto (q, p^\sharp, z)`, pulls the standard
contact form $`dz - \langle p, dq\rangle` back to the contact form $`dz - \lambda` of the one-jet
space $`J^1V = T^*V \times \mathbb{R}`: it is a strict contactomorphism. -/
theorem mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm :
    SmoothForm.mpullback (oneJetModelSpaceDiffeomorph V) (oneJetModelSpaceDiffeomorph V).contMDiff
        (innerProductContactForm V) =
      (liouvilleForm 𝓘(ℝ, V) V).contactization := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  -- Both sides evaluate `((δq, δp), δz)` at `(p, z)` to `δz - p δq`, since `⟪p♯, δq⟫ = p δq`.
  rw [SmoothForm.mpullback_apply_one, innerProductContactForm_apply,
    SmoothForm.contactization_apply, liouvilleForm_apply]
  simp only [mfderiv_oneJetModelSpaceDiffeomorph_apply, oneJetModelSpaceDiffeomorph_apply,
    Manifold.tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply, Matrix.cons_val_zero,
    Bundle.mfderiv_proj]
  -- The `z`-components agree on the nose; the Riesz identity compares the other terms.
  exact congrArg (v.2 - ·) (toDual_symm_apply (x := v.1.1) (y := (x.1.snd : V →L[ℝ] ℝ)))

/-- The coordinate swap $`(a, b, c) \mapsto (b, a, c)` of $`\mathbb{R}^3`. -/
private def swapFstSnd : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- *The one-jet space of the line is $`\mathbb{R}^3`.* The diffeomorphism
$`J^1\mathbb{R} = T^*\mathbb{R} \times \mathbb{R} \simeq \mathbb{R} \times \mathbb{R} \times \mathbb{R}`
sending a one-jet $`(p, z)`, with $`p` a covector at $`q`, to $`(p(1), q, z)`. It pulls the standard
contact form $`dz - x\,dy` of $`\mathbb{R}^3` back to the contact form $`dz - \lambda` of the
one-jet space
({forward}`TauCeti.CotangentBundle.mpullback_oneJetLineDiffeomorph_standardContactForm`). -/
def oneJetLineDiffeomorph :
    (CotangentBundle 𝓘(ℝ) ℝ × ℝ) ≃ₘ⟮(𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ),
      𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
  (oneJetModelSpaceDiffeomorph ℝ).trans swapFstSnd.toDiffeomorph

/-- {name}`oneJetLineDiffeomorph` sends a one-jet $`(p, z)` at $`q` to $`(p(1), q, z)`. -/
@[simp]
theorem oneJetLineDiffeomorph_apply (x : CotangentBundle 𝓘(ℝ) ℝ × ℝ) :
    oneJetLineDiffeomorph x = (x.1.snd (1 : ℝ), x.1.proj, x.2) := by
  rw [oneJetLineDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    ContinuousLinearEquiv.coe_toDiffeomorph, oneJetModelSpaceDiffeomorph_apply]
  exact congrArg (fun a ↦ (a, x.1.proj, x.2)) ((toDual_self_symm_apply _).trans (conj_trivial _))

/-- The inverse of {name}`oneJetLineDiffeomorph` sends $`(a, q, z)` to the one-jet
$`(u \mapsto u a, z)` at $`q`. -/
@[simp]
theorem oneJetLineDiffeomorph_symm_apply (y : ℝ × ℝ × ℝ) :
    oneJetLineDiffeomorph.symm y =
      ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) y.2.1 (ContinuousLinearMap.toSpanSingleton ℝ y.1) :
        CotangentBundle 𝓘(ℝ) ℝ), y.2.2) := by
  rw [oneJetLineDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply,
    oneJetModelSpaceDiffeomorph_symm_apply]
  -- The covector `⟪a, ·⟫` of the line is `u ↦ u a`.
  have h : toDual ℝ ℝ y.1 = ContinuousLinearMap.toSpanSingleton ℝ y.1 := by
    ext
    simp
  exact congrArg (fun p : ℝ →L[ℝ] ℝ ↦
    ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) y.2.1 p : CotangentBundle 𝓘(ℝ) ℝ), y.2.2)) h

/-- *The one-jet space of the line is the standard contact $`\mathbb{R}^3`.* The diffeomorphism
$`J^1\mathbb{R} \simeq \mathbb{R}^3`, $`(p, z) \mapsto (p 1, q, z)`, pulls the standard contact form
$`dz - x\,dy` of $`\mathbb{R}^3` back to the contact form $`dz - \lambda = dz - p\,dq` of the
one-jet space $`J^1\mathbb{R} = T^*\mathbb{R} \times \mathbb{R}`: it is a strict contactomorphism.
-/
theorem mpullback_oneJetLineDiffeomorph_standardContactForm :
    SmoothForm.mpullback oneJetLineDiffeomorph oneJetLineDiffeomorph.contMDiff
        standardContactForm =
      (liouvilleForm 𝓘(ℝ) ℝ).contactization := by
  -- The swap `(a, b, c) ↦ (b, a, c)` pulls `dz - x dy` back to `dz - p dq`.
  have hswap : SmoothForm.mpullback swapFstSnd (swapFstSnd.contDiff (n := ∞)).contMDiff
      standardContactForm = innerProductContactForm ℝ :=
    Subtype.ext (by rw [SmoothForm.coe_mpullback]; exact mpullback_standardContactForm_swap)
  rw [← mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm, ← hswap,
    SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (by rw [oneJetLineDiffeomorph, Diffeomorph.coe_trans,
    ContinuousLinearEquiv.coe_toDiffeomorph]) _

end TauCeti.CotangentBundle
