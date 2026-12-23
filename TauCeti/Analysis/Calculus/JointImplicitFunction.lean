/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import TauCeti.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The implicit function theorem with a moving level

Let $`f : E_1 \times E_2 \to F` be strictly differentiable at $`u` with invertible partial
derivative $`\partial_2 f(u)`, a continuous $`\mathbb{k}`-linear map from $`E_2` to $`F`. Mathlib's
{name}`HasStrictFDerivAt.implicitFunctionOfProdDomain` solves $`f(z, v) = f(u)` for $`v` as a
function of $`z`, at the fixed level $`f(u)`. Here the level $`w` varies as well: the *joint
implicit function* $`\psi (z, w)` solves $`f (z, \psi (z, w)) = w` for $`(z, w)` near
$`(u_1, f(u))`. For each $`z` it is a local inverse of $`v \mapsto f (z, v)`, and it depends jointly
on the parameter $`z` and the value $`w`.

The construction applies Mathlib's {name}`ImplicitFunctionData` for $`f` and {name}`Prod.fst`
({name}`HasStrictFDerivAt.implicitFunctionDataOfProdDomain`), that is, the local inverse of
$`(z, v) \mapsto (f (z, v), z)`, and reads off the second coordinate. So $`\psi` inherits the joint
regularity of that local inverse: it is strictly differentiable, $`C^n` when $`f` is (over
$`\mathbb{R}` or $`\mathbb{C}`), and analytic when $`f` is. Over $`\mathbb{C}` in finite dimensions
this gives the holomorphic implicit map of a holomorphic equation, see
{module -checked}`TauCeti.Analysis.Complex.ImplicitFunction`.

## Main results

* {forward}`HasStrictFDerivAt.jointImplicitFunctionOfProdDomain`: the joint implicit function
  $`\psi`.
* {forward}`HasStrictFDerivAt.jointImplicitFunctionOfProdDomain_apply_self`:
  $`\psi(u_1, f(u)) = u_2`.
* {forward}`HasStrictFDerivAt.eventually_apply_jointImplicitFunctionOfProdDomain`: near
  $`(u_1, f(u))`, $`f (z, \psi (z, w)) = w`.
* {forward}`HasStrictFDerivAt.eventually_jointImplicitFunctionOfProdDomain_apply`: near $`u`,
  $`\psi (z, f (z, v)) = v`.
* {forward}`HasStrictFDerivAt.toOpenPartialHomeomorph_symm_implicitFunctionDataOfProdDomain`:
  pointwise formula $`(z, \psi (z, w))` for the inverse chart on its target.
* {forward}`HasStrictFDerivAt.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain`: near
  $`(u, f(u))`, $`f (z, v) = w \leftrightarrow \psi (z, w) = v`.
* {forward}`HasStrictFDerivAt.exists_nhds_bijOn_jointImplicitFunctionOfProdDomain`: given
  $`S \in \mathcal{N} u`, provides neighbourhoods $`U \in \mathcal{N} u` ($`U \subseteq S`) and
  $`V \in \mathcal{N}(u_1, f(u))` where $`(z, v) \mapsto (z, f (z, v))` and
  $`(z, w) \mapsto (z, \psi (z, w))` are mutually inverse bijections.
* {forward}`HasStrictFDerivAt.eventuallyEq_jointImplicitFunctionOfProdDomain`,
  {forward}`HasStrictFDerivAt.eventuallyEq_jointImplicitFunctionOfProdDomain_of_continuousAt` and
  {forward}`HasStrictFDerivAt.eventuallyEq_jointImplicitFunctionOfProdDomain_of_continuousWithinAt`:
  local uniqueness of $`\psi`, from a left-inverse identity, or from a right-inverse identity
  together with continuity and the value at the base point, near the base point or within a set.
* {forward}`HasStrictFDerivAt.hasStrictFDerivAt_jointImplicitFunctionOfProdDomain`: the derivative
  of $`\psi` at $`(u_1, f(u))` is $`(z, w) \mapsto \partial_2 f(u)^{-1}(w - \partial_1 f(u)(z))`.
* {forward}`HasStrictFDerivAt.contDiffAt_jointImplicitFunctionOfProdDomain` and
  {forward}`HasStrictFDerivAt.analyticAt_jointImplicitFunctionOfProdDomain`: $`\psi` is as regular
  as $`f`.
* {forward}`TauCeti.eventually_mul_deriv_snd_eq`: pullback identity
  $`f(\alpha, w(\alpha, t)) \partial w/\partial t (\alpha, t) = q(\alpha, t)` for the transformed
  amplitude $`f(\alpha, u) = q(\alpha, T(\alpha, u)) \partial T/\partial u (\alpha, u)` of a
  supplied local inverse $`T`.
* {forward}`AnalyticAt.exists_analyticAt_mul_deriv_eq`: for a scalar analytic coordinate
  $`w : E \times \mathbb{k} \to \mathbb{k}` with $`\partial w/\partial t \ne 0` and analytic
  amplitude $`q`, constructs the analytic local inverse $`T` and transformed amplitude
  $`f(\alpha, u) = q(\alpha, T(\alpha, u)) \partial T/\partial u (\alpha, u)` satisfying
  $`f(\alpha, w(\alpha, t)) \partial w/\partial t (\alpha, t) = q(\alpha, t)`.

## References

* R. C. Gunning, H. Rossi, _Analytic Functions of Several Complex Variables_, Prentice-Hall
  (1965), Chapter I (the holomorphic inverse and implicit function theorems).
-/

public section

open Filter
open scoped Topology

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

namespace HasStrictFDerivAt

variable {u : E₁ × E₂} {f : E₁ × E₂ → F} {f'u : E₁ × E₂ →L[𝕜] F}

/-- The joint implicit function $`\psi : E_1 \times F \to E_2` of $`f : E_1 \times E_2 \to F` at
{lean}`u`, defined near {lean}`(u.1, f u)` by $`f (z, \psi (z, w)) = w`. It is the second coordinate
of the local inverse of $`(z, v) \mapsto (f (z, v), z)` given by
{name}`HasStrictFDerivAt.implicitFunctionDataOfProdDomain`. -/
noncomputable def jointImplicitFunctionOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    E₁ × F → E₂ :=
  fun p ↦ ((dfu.implicitFunctionDataOfProdDomain if₂u).implicitFunction p.2 p.1).2

theorem jointImplicitFunctionOfProdDomain_def
    {dfu : HasStrictFDerivAt f f'u u} {if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible} :
    dfu.jointImplicitFunctionOfProdDomain if₂u =
      fun p ↦ ((dfu.implicitFunctionDataOfProdDomain if₂u).implicitFunction p.2 p.1).2 := by
  rfl

/-- At the fixed level {lean}`f u`, the joint implicit function is Mathlib's implicit function. -/
theorem implicitFunctionOfProdDomain_eq_jointImplicitFunctionOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    dfu.implicitFunctionOfProdDomain if₂u =
      fun z ↦ dfu.jointImplicitFunctionOfProdDomain if₂u (z, f u) := by
  rw [implicitFunctionOfProdDomain_def, jointImplicitFunctionOfProdDomain_def]

/-- On the target of the underlying implicit-function chart, the local inverse computes
$`(z, \psi (z, w))` from $`(w, z)`. -/
theorem toOpenPartialHomeomorph_symm_implicitFunctionDataOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible)
    {y : F × E₁}
    (hy : y ∈ (dfu.implicitFunctionDataOfProdDomain if₂u).toOpenPartialHomeomorph.target) :
    (dfu.implicitFunctionDataOfProdDomain if₂u).toOpenPartialHomeomorph.symm y =
      (y.2, dfu.jointImplicitFunctionOfProdDomain if₂u y.swap) := by
  have hD := (dfu.implicitFunctionDataOfProdDomain if₂u).toOpenPartialHomeomorph.right_inv hy
  have h1 :
      ((dfu.implicitFunctionDataOfProdDomain if₂u).toOpenPartialHomeomorph.symm y).1 = y.2 := by
    simpa using congrArg Prod.snd hD
  refine Prod.ext h1 ?_
  simp [jointImplicitFunctionOfProdDomain_def, ImplicitFunctionData.implicitFunction_apply]

/-- The joint implicit function, written through the uncurried implicit function of
{name}`implicitFunctionDataOfProdDomain`, whose variables are $`(w, z)`. -/
private theorem jointImplicitFunctionOfProdDomain_eq_comp
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    dfu.jointImplicitFunctionOfProdDomain if₂u =
      Prod.snd ∘ (dfu.implicitFunctionDataOfProdDomain if₂u).implicitFunction.uncurry ∘
        Prod.swap := by
  rw [jointImplicitFunctionOfProdDomain_def]
  rfl

/-- The base point of the implicit function data, {lean}`(f u, u.1)`, is {lean}`(u.1, f u)` swapped.
-/
private theorem prodFun_pt_implicitFunctionDataOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    (dfu.implicitFunctionDataOfProdDomain if₂u).prodFun
      (dfu.implicitFunctionDataOfProdDomain if₂u).pt = Prod.swap (u.1, f u) := by
  simp

/-- {name}`Prod.swap` carries the neighbourhoods of {lean}`(u.1, f u)` into those of the base point
of the implicit function data, where its local inverse is defined. -/
private theorem tendsto_swap_prodFun_pt
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    Tendsto Prod.swap (𝓝 (u.1, f u))
      (𝓝 ((dfu.implicitFunctionDataOfProdDomain if₂u).prodFun
        (dfu.implicitFunctionDataOfProdDomain if₂u).pt)) := by
  rw [prodFun_pt_implicitFunctionDataOfProdDomain]
  exact continuous_swap.continuousAt

/-- Near {lean}`(u.1, f u)`, the joint implicit function solves $`f (z, \psi (z, w)) = w`. -/
theorem eventually_apply_jointImplicitFunctionOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∀ᶠ p in 𝓝 (u.1, f u), f (p.1, dfu.jointImplicitFunctionOfProdDomain if₂u p) = p.2 := by
  filter_upwards [(dfu.tendsto_swap_prodFun_pt if₂u).eventually
    (dfu.implicitFunctionDataOfProdDomain if₂u).prodFun_implicitFunction] with p hp
  simp only [ImplicitFunctionData.prodFun_apply, leftFun_implicitFunctionDataOfProdDomain,
    rightFun_implicitFunctionDataOfProdDomain, Prod.swap, Prod.mk.injEq] at hp
  rw [jointImplicitFunctionOfProdDomain_def, ← hp.2]
  exact hp.1

/-- Near {lean}`u`, the joint implicit function inverts $`v \mapsto f (z, v)`:
$`\psi (z, f (z, v)) = v`. -/
theorem eventually_jointImplicitFunctionOfProdDomain_apply
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∀ᶠ v in 𝓝 u, dfu.jointImplicitFunctionOfProdDomain if₂u (v.1, f v) = v.2 := by
  have h := (dfu.implicitFunctionDataOfProdDomain if₂u).implicitFunction_apply_image
  simp only [pt_implicitFunctionDataOfProdDomain, leftFun_implicitFunctionDataOfProdDomain,
    rightFun_implicitFunctionDataOfProdDomain] at h
  filter_upwards [h] with v hv
  rw [jointImplicitFunctionOfProdDomain_def]
  exact congrArg Prod.snd hv

/-- The joint implicit function takes the value {lean}`u.2` at {lean}`(u.1, f u)`. -/
@[simp]
theorem jointImplicitFunctionOfProdDomain_apply_self
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    dfu.jointImplicitFunctionOfProdDomain if₂u (u.1, f u) = u.2 :=
  (dfu.eventually_jointImplicitFunctionOfProdDomain_apply if₂u).self_of_nhds

/-- *Local uniqueness of solutions.* For $`(z, v)` near {lean}`u` and $`w` near {lean}`f u`, the
equation $`f(z, v) = w` holds exactly when $`v = \psi (z, w)`. -/
theorem eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∀ᶠ q in 𝓝 (u, f u),
      f q.1 = q.2 ↔ dfu.jointImplicitFunctionOfProdDomain if₂u (q.1.1, q.2) = q.1.2 := by
  have hleft := (continuous_fst.tendsto (u, f u)).eventually
    (dfu.eventually_jointImplicitFunctionOfProdDomain_apply if₂u)
  have hright := (((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto
    (u, f u)).eventually (dfu.eventually_apply_jointImplicitFunctionOfProdDomain if₂u)
  filter_upwards [hleft, hright] with q hl hr
  constructor
  · intro h
    rw [← h]
    exact hl
  · intro h
    simpa [h] using hr

/-- *Local uniqueness of the joint implicit function*, left-inverse form: a function {lean}`φ` with
$`\varphi (z, f (z, v)) = v` for $`(z, v)` near {lean}`u` agrees with $`\psi` near
{lean}`(u.1, f u)`. -/
theorem eventuallyEq_jointImplicitFunctionOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible)
    {φ : E₁ × F → E₂} (hφ : ∀ᶠ v in 𝓝 u, φ (v.1, f v) = v.2) :
    φ =ᶠ[𝓝 (u.1, f u)] dfu.jointImplicitFunctionOfProdDomain if₂u := by
  set D := dfu.implicitFunctionDataOfProdDomain if₂u
  have h : ∀ᶠ x in 𝓝 D.pt, (fun w z ↦ (z, φ (z, w))) (D.leftFun x) (D.rightFun x) = x := by
    simp only [D, pt_implicitFunctionDataOfProdDomain, leftFun_implicitFunctionDataOfProdDomain,
      rightFun_implicitFunctionDataOfProdDomain]
    filter_upwards [hφ] with x hx
    exact Prod.ext rfl hx
  filter_upwards [(dfu.tendsto_swap_prodFun_pt if₂u).eventually
    (D.eventuallyEq_implicitFunction (ψ := fun w z ↦ (z, φ (z, w))) h)] with p hp
  rw [jointImplicitFunctionOfProdDomain_def]
  exact congrArg Prod.snd hp

/-- *Local uniqueness of the joint implicit function*, right-inverse form within a set: a function
{lean}`φ`, continuous within {lean}`s` at {lean}`(u.1, f u)` with value {lean}`u.2` there and with
$`f (z, \varphi (z, w)) = w` for $`(z, w)` in {lean}`s` near {lean}`(u.1, f u)`, agrees with $`\psi`
on {lean}`s` near {lean}`(u.1, f u)`. -/
theorem eventuallyEq_jointImplicitFunctionOfProdDomain_of_continuousWithinAt
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible)
    {φ : E₁ × F → E₂} {s : Set (E₁ × F)} (hφc : ContinuousWithinAt φ s (u.1, f u))
    (hφu : φ (u.1, f u) = u.2) (hφ : ∀ᶠ p in 𝓝[s] (u.1, f u), f (p.1, φ p) = p.2) :
    φ =ᶠ[𝓝[s] (u.1, f u)] dfu.jointImplicitFunctionOfProdDomain if₂u := by
  have htendsto : Tendsto (fun p : E₁ × F ↦ ((p.1, φ p), p.2)) (𝓝[s] (u.1, f u))
      (𝓝 (u, f u)) := by
    simpa [hφu] using ((continuousWithinAt_fst.prodMk hφc).prodMk continuousWithinAt_snd).tendsto
  filter_upwards [htendsto.eventually
    (dfu.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain if₂u), hφ] with p hp hφp
  exact (hp.1 hφp).symm

/-- *Local uniqueness of the joint implicit function*, right-inverse form: a function {lean}`φ`,
continuous at {lean}`(u.1, f u)` with value {lean}`u.2` there and with $`f (z, \varphi (z, w)) = w`
near {lean}`(u.1, f u)`, agrees with $`\psi` near {lean}`(u.1, f u)`. -/
theorem eventuallyEq_jointImplicitFunctionOfProdDomain_of_continuousAt
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible)
    {φ : E₁ × F → E₂} (hφc : ContinuousAt φ (u.1, f u)) (hφu : φ (u.1, f u) = u.2)
    (hφ : ∀ᶠ p in 𝓝 (u.1, f u), f (p.1, φ p) = p.2) :
    φ =ᶠ[𝓝 (u.1, f u)] dfu.jointImplicitFunctionOfProdDomain if₂u := by
  rw [← nhdsWithin_univ] at hφ ⊢
  exact dfu.eventuallyEq_jointImplicitFunctionOfProdDomain_of_continuousWithinAt if₂u
    hφc.continuousWithinAt hφu hφ

/-- The joint implicit function is strictly differentiable at {lean}`(u.1, f u)`, with derivative
$`(z, w) \mapsto \partial_2 f(u)^{-1}(w - \partial_1 f(u)(z))`. -/
theorem hasStrictFDerivAt_jointImplicitFunctionOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    HasStrictFDerivAt (dfu.jointImplicitFunctionOfProdDomain if₂u)
      ((f'u ∘L .inr 𝕜 E₁ E₂).inverse ∘L
        (.snd 𝕜 E₁ F - f'u ∘L .inl 𝕜 E₁ E₂ ∘L .fst 𝕜 E₁ F)) (u.1, f u) := by
  set D := dfu.implicitFunctionDataOfProdDomain if₂u
  set L := D.leftDeriv.equivProdOfSurjectiveOfIsCompl D.rightDeriv D.range_leftDeriv
    D.range_rightDeriv D.isCompl_ker
  -- the uncurried implicit function is the local inverse of `x ↦ (f x, x.1)`
  have hinv : HasStrictFDerivAt D.implicitFunction.uncurry (L.symm : F × E₁ →L[𝕜] E₁ × E₂)
      (D.prodFun D.pt) := by
    rw [ImplicitFunctionData.implicitFunction_def, Function.uncurry_curry,
      ← HasStrictFDerivAt.localInverse_def]
    exact D.hasStrictFDerivAt.to_localInverse
  rw [prodFun_pt_implicitFunctionDataOfProdDomain] at hinv
  have hcomp := hasStrictFDerivAt_snd.comp (u.1, f u)
    (hinv.comp (u.1, f u) (ContinuousLinearEquiv.prodComm 𝕜 E₁ F).hasStrictFDerivAt)
  rw [jointImplicitFunctionOfProdDomain_eq_comp]
  refine hcomp.congr_fderiv ?_
  -- the derivatives recorded in `D` are those of `f` and `Prod.fst`, by uniqueness
  have hl : D.leftDeriv = f'u := by
    have h := D.hasStrictFDerivAt_leftFun
    simp only [D, leftFun_implicitFunctionDataOfProdDomain,
      pt_implicitFunctionDataOfProdDomain] at h
    exact h.hasFDerivAt.unique dfu.hasFDerivAt
  have hr : D.rightDeriv = .fst 𝕜 E₁ E₂ := by
    have h := D.hasStrictFDerivAt_rightFun
    simp only [D, rightFun_implicitFunctionDataOfProdDomain,
      pt_implicitFunctionDataOfProdDomain] at h
    exact h.hasFDerivAt.unique hasFDerivAt_fst
  -- identify `snd ∘ L⁻¹ ∘ swap` with the stated derivative
  refine ContinuousLinearMap.ext fun p ↦ ?_
  set x := L.symm p.swap
  have hx : L x = p.swap := L.apply_symm_apply _
  simp only [L, ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply, hl, hr,
    ContinuousLinearMap.coe_fst', Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at hx
  have hsplit : f'u x = f'u (x.1, 0) + (f'u ∘L .inr 𝕜 E₁ E₂) x.2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
      add_zero, zero_add]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodComm_apply]
  rw [eq_comm, if₂u.inverse_apply_eq, ← hx.1, hsplit, ← hx.2, add_sub_cancel_left]

/-- The joint implicit function of an analytic equation is analytic. -/
theorem analyticAt_jointImplicitFunctionOfProdDomain (dfu : HasStrictFDerivAt f f'u u)
    (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) (hf : AnalyticAt 𝕜 f u) :
    AnalyticAt 𝕜 (dfu.jointImplicitFunctionOfProdDomain if₂u) (u.1, f u) := by
  set D := dfu.implicitFunctionDataOfProdDomain if₂u
  have h := D.analyticAt_implicitFunction (by simpa [D] using hf)
    (by simpa [D] using analyticAt_fst)
  rw [prodFun_pt_implicitFunctionDataOfProdDomain] at h
  rw [jointImplicitFunctionOfProdDomain_eq_comp]
  exact analyticAt_snd.comp (h.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl)

/-- For any neighbourhood {lean}`S ∈ 𝓝 u`, there exist neighbourhoods $`U \in \mathcal{N} u` with
$`U \subseteq S` and $`V \in \mathcal{N}(u_1, f(u))` on which $`p \mapsto (p_1, \psi(p))` (where
$`\psi` is the joint implicit function) maps $`V` into $`U` ({name}`Set.MapsTo`),
{lean}`fun q : E₁ × E₂ ↦ (q.1, f q)` and $`p \mapsto (p_1, \psi(p))` are mutually inverse
({name}`Set.InvOn`), and {lean}`fun q : E₁ × E₂ ↦ (q.1, f q)` forms a bijection from $`U` to $`V`
({name}`Set.BijOn`). -/
theorem exists_nhds_bijOn_jointImplicitFunctionOfProdDomain
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible)
    {S : Set (E₁ × E₂)} (hS : S ∈ 𝓝 u) :
    ∃ U ∈ 𝓝 u, ∃ V ∈ 𝓝 (u.1, f u), U ⊆ S ∧
      Set.MapsTo (fun p : E₁ × F ↦ (p.1, dfu.jointImplicitFunctionOfProdDomain if₂u p)) V U ∧
      Set.InvOn (fun p : E₁ × F ↦ (p.1, dfu.jointImplicitFunctionOfProdDomain if₂u p))
        (fun q : E₁ × E₂ ↦ (q.1, f q)) U V ∧
      Set.BijOn (fun q : E₁ × E₂ ↦ (q.1, f q)) U V := by
  set D := dfu.implicitFunctionDataOfProdDomain if₂u
  set ψ : E₁ × F → E₂ := dfu.jointImplicitFunctionOfProdDomain if₂u
  obtain ⟨S₀, hS₀_sub, hS₀_open, huS₀⟩ := _root_.mem_nhds_iff.1 hS
  set e₀ : OpenPartialHomeomorph (E₁ × E₂) (E₁ × F) :=
    D.toOpenPartialHomeomorph.transHomeomorph (Homeomorph.prodComm F E₁)
  set e : OpenPartialHomeomorph (E₁ × E₂) (E₁ × F) := e₀.restrOpen S₀ hS₀_open
  have he_coe : ⇑e = fun q : E₁ × E₂ ↦ (q.1, f q) := by
    ext q <;> simp [e, OpenPartialHomeomorph.coe_restrOpen, e₀,
      OpenPartialHomeomorph.transHomeomorph_apply, D]
  have he_src : e.source = D.toOpenPartialHomeomorph.source ∩ S₀ := by
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.transHomeomorph_source]
  have he_tgt : e.target = e₀.target ∩ e₀.symm ⁻¹' S₀ :=
    (congrArg PartialEquiv.target (e₀.restrOpen_toPartialEquiv S₀ hS₀_open)).trans
      (e₀.toPartialEquiv.restr_target S₀)
  have he_tgt_sub : e.target ⊆ e₀.target := he_tgt ▸ Set.inter_subset_left
  have he_symm : Set.EqOn e.symm (fun p : E₁ × F ↦ (p.1, ψ p)) e.target := fun p hp ↦ by
    have hp₀ : p.swap ∈ D.toOpenPartialHomeomorph.target := by
      simpa [e₀, OpenPartialHomeomorph.transHomeomorph_target] using he_tgt_sub hp
    rw [OpenPartialHomeomorph.coe_restrOpen_symm, OpenPartialHomeomorph.transHomeomorph_symm_apply]
    simpa [ψ, D] using dfu.toOpenPartialHomeomorph_symm_implicitFunctionDataOfProdDomain if₂u hp₀
  have hu_src : u ∈ e.source :=
    he_src ▸ ⟨by simpa [D] using D.pt_mem_toOpenPartialHomeomorph_source, huS₀⟩
  have hU_sub : e.source ⊆ S := fun q hq ↦ hS₀_sub (he_src ▸ hq).2
  have hU_mem : e.source ∈ 𝓝 u := e.open_source.mem_nhds hu_src
  have hV_mem : e.target ∈ 𝓝 (u.1, f u) :=
    e.open_target.mem_nhds (by simpa [he_coe] using e.map_source hu_src)
  have hU_maps : Set.MapsTo (fun q : E₁ × E₂ ↦ (q.1, f q)) e.source e.target := he_coe ▸ e.mapsTo
  have hV_maps : Set.MapsTo (fun p : E₁ × F ↦ (p.1, ψ p)) e.target e.source :=
    he_symm.mapsTo_iff.1 e.mapsTo_symm
  have hinv_UV : Set.InvOn (fun p : E₁ × F ↦ (p.1, ψ p)) (fun q : E₁ × E₂ ↦ (q.1, f q))
      e.source e.target := by
    have hleft : Set.LeftInvOn e.symm (fun q : E₁ × E₂ ↦ (q.1, f q)) e.source := by
      simpa [he_coe] using e.leftInvOn
    have hright : Set.RightInvOn e.symm (fun q : E₁ × E₂ ↦ (q.1, f q)) e.target := by
      simpa [he_coe] using e.rightInvOn
    exact ⟨hleft.congr_left hU_maps he_symm, hright.congr_left he_symm⟩
  have hbij : Set.BijOn (fun q : E₁ × E₂ ↦ (q.1, f q)) e.source e.target := he_coe ▸ e.bijOn
  exact ⟨e.source, hU_mem, e.target, hV_mem, hU_sub, hV_maps, hinv_UV, hbij⟩

end HasStrictFDerivAt

end NontriviallyNormedField

namespace TauCeti

/-- *Pullback identity for a local inverse* (DLMF 2.4.20). If
$`w, T : E \times \mathbb{k} \to \mathbb{k}` satisfy $`T (\alpha, w (\alpha, t)) = t` near
$`(\alpha_0, t_0)` and the vertical slices $`t \mapsto w (\alpha, t)` (at $`t`) and
$`s \mapsto T (\alpha, s)` (at $`w (\alpha, t)`) are differentiable for $`(\alpha, t)` near
$`(\alpha_0, t_0)`, then for any amplitude $`q : E \times \mathbb{k} \to \mathbb{k}`, the
transformed amplitude $`f(u) = q(u_1, T(u)) \cdot \partial T/\partial u(u)` satisfies
$`f(\alpha, w(\alpha, t)) \cdot \partial w/\partial t(\alpha, t) = q(\alpha, t)` near
$`(\alpha_0, t_0)`. -/
theorem eventually_mul_deriv_snd_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace E]
    {w T : E × 𝕜 → 𝕜} (q : E × 𝕜 → 𝕜) {α₀ : E} {t₀ : 𝕜}
    (hw : ∀ᶠ x in 𝓝 (α₀, t₀), DifferentiableAt 𝕜 (fun t => w (x.1, t)) x.2)
    (hT : ∀ᶠ x in 𝓝 (α₀, t₀), DifferentiableAt 𝕜 (fun s => T (x.1, s)) (w x))
    (hT_left : ∀ᶠ x in 𝓝 (α₀, t₀), T (x.1, w x) = x.2) :
    ∀ᶠ x in 𝓝 (α₀, t₀),
      (q (x.1, T (x.1, w x)) * deriv (fun s => T (x.1, s)) (w x)) *
        deriv (fun t => w (x.1, t)) x.2 = q x := by
  filter_upwards [hT_left.eventually_nhds, hw, hT] with x hx_nhds hwt hTs
  have hx_eq : T (x.1, w x) = x.2 := hx_nhds.self_of_nhds
  have hchain := (hTs.hasDerivAt.comp x.2 hwt.hasDerivAt).deriv
  simp only [Function.comp_def] at hchain
  have hid : (fun t => T (x.1, w (x.1, t))) =ᶠ[𝓝 x.2] id :=
    ((continuous_const.prodMk continuous_id).tendsto x.2).eventually hx_nhds
  have hjac : deriv (fun s => T (x.1, s)) (w x) * deriv (fun t => w (x.1, t)) x.2 = 1 := by
    rw [← hchain, hid.deriv_eq, deriv_id]
  rw [hx_eq, mul_assoc, hjac, mul_one]

end TauCeti

namespace AnalyticAt

/-- *Analytic inverse coordinate and transformed amplitude* (DLMF 2.4.20). Given a coordinate
$`w : E \times \mathbb{k} \to \mathbb{k}` analytic at $`(\alpha_0, t_0)` with
$`\partial w/\partial t (\alpha_0, t_0) \ne 0` and an amplitude
$`q : E \times \mathbb{k} \to \mathbb{k}` analytic at $`(\alpha_0, t_0)` (over complete normed
spaces $`E, \mathbb{k}`), there exist analytic functions $`T` and $`f` at {lean}`(α₀, w (α₀, t₀))`
such that $`T(\alpha_0, w(\alpha_0, t_0)) = t_0`, $`w(\alpha, T(\alpha, u)) = u` and
$`f(\alpha, u) = q(\alpha, T(\alpha, u)) \partial T/\partial u (\alpha, u)` near
{lean}`(α₀, w (α₀, t₀))`, while $`T(\alpha, w(\alpha, t)) = t` and
$`f(\alpha, w(\alpha, t)) \partial w/\partial t (\alpha, t) = q(\alpha, t)` near $`(\alpha_0, t_0)`.
-/
theorem exists_analyticAt_mul_deriv_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {w q : E × 𝕜 → 𝕜} {α₀ : E} {t₀ : 𝕜}
    (hw : AnalyticAt 𝕜 w (α₀, t₀))
    (hdw : deriv (fun t => w (α₀, t)) t₀ ≠ 0)
    (hq : AnalyticAt 𝕜 q (α₀, t₀)) :
    ∃ T f : E × 𝕜 → 𝕜,
      AnalyticAt 𝕜 T (α₀, w (α₀, t₀)) ∧ AnalyticAt 𝕜 f (α₀, w (α₀, t₀)) ∧
      T (α₀, w (α₀, t₀)) = t₀ ∧
      (∀ᶠ u in 𝓝 (α₀, w (α₀, t₀)),
        w (u.1, T u) = u.2 ∧ f u = q (u.1, T u) * deriv (fun s => T (u.1, s)) u.2) ∧
      ∀ᶠ x in 𝓝 (α₀, t₀),
        T (x.1, w x) = x.2 ∧ f (x.1, w x) * deriv (fun t => w (x.1, t)) x.2 = q x := by
  have df : HasStrictFDerivAt w (fderiv 𝕜 w (α₀, t₀)) (α₀, t₀) := hw.hasStrictFDerivAt
  have hinv : (fderiv 𝕜 w (α₀, t₀) ∘L .inr 𝕜 E 𝕜).IsInvertible :=
    hw.differentiableAt.isInvertible_fderiv_comp_inr_iff.2 hdw
  set T : E × 𝕜 → 𝕜 := df.jointImplicitFunctionOfProdDomain hinv
  have hTa : AnalyticAt 𝕜 T (α₀, w (α₀, t₀)) :=
    df.analyticAt_jointImplicitFunctionOfProdDomain hinv hw
  have hT0 : T (α₀, w (α₀, t₀)) = t₀ := df.jointImplicitFunctionOfProdDomain_apply_self hinv
  have hT_left : ∀ᶠ x in 𝓝 (α₀, t₀), T (x.1, w x) = x.2 :=
    df.eventually_jointImplicitFunctionOfProdDomain_apply hinv
  have hwt : ∀ᶠ x in 𝓝 (α₀, t₀), DifferentiableAt 𝕜 (fun t => w (x.1, t)) x.2 :=
    hw.eventually_analyticAt.mono fun _ h => h.curry_right.differentiableAt
  have hTs : ∀ᶠ x in 𝓝 (α₀, t₀), DifferentiableAt 𝕜 (fun s => T (x.1, s)) (w x) :=
    ((continuousAt_fst.prodMk hw.continuousAt).eventually hTa.eventually_analyticAt).mono
      fun _ h => h.curry_right.differentiableAt
  exact ⟨T, fun u => q (u.1, T u) * deriv (fun s => T (u.1, s)) u.2, hTa,
    (hq.comp_of_eq (analyticAt_fst.prod hTa) (by simp [hT0])).fun_mul hTa.deriv_snd, hT0,
    (df.eventually_apply_jointImplicitFunctionOfProdDomain hinv).mono fun _ hu => ⟨hu, rfl⟩,
    hT_left.and (TauCeti.eventually_mul_deriv_snd_eq q hwt hTs hT_left)⟩

end AnalyticAt

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The joint implicit function of a $`C^n` equation is $`C^n`. -/
theorem HasStrictFDerivAt.contDiffAt_jointImplicitFunctionOfProdDomain {u : E₁ × E₂}
    {f : E₁ × E₂ → F} {f'u : E₁ × E₂ →L[𝕜] F} (dfu : HasStrictFDerivAt f f'u u)
    (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) {n : WithTop ℕ∞} (hf : ContDiffAt 𝕜 n f u) :
    ContDiffAt 𝕜 n (dfu.jointImplicitFunctionOfProdDomain if₂u) (u.1, f u) := by
  set D := dfu.implicitFunctionDataOfProdDomain if₂u
  rcases eq_or_ne n 0 with rfl | hn
  · -- `C^0`: the local inverse is continuous on its open target
    have ht : D.toOpenPartialHomeomorph.target ∈ 𝓝 (D.prodFun D.pt) :=
      D.toOpenPartialHomeomorph.open_target.mem_nhds
        (D.prodFun_apply _ ▸ D.map_pt_mem_toOpenPartialHomeomorph_target)
    have hsymm : D.implicitFunction.uncurry = D.toOpenPartialHomeomorph.symm :=
      funext fun _ ↦ D.implicitFunction_apply
    rw [contDiffAt_zero, jointImplicitFunctionOfProdDomain_eq_comp, hsymm]
    exact ⟨_, dfu.tendsto_swap_prodFun_pt if₂u ht, continuous_snd.comp_continuousOn
      (D.toOpenPartialHomeomorph.continuousOn_symm.comp continuous_swap.continuousOn
        (Set.mapsTo_preimage _ _))⟩
  have h := D.contDiffAt_implicitFunction (by simpa [D] using hf)
    (by simpa [D] using contDiffAt_fst) hn
  rw [prodFun_pt_implicitFunctionDataOfProdDomain] at h
  rw [jointImplicitFunctionOfProdDomain_eq_comp]
  exact contDiffAt_snd.comp _ (h.comp _ (contDiffAt_snd.prodMk contDiffAt_fst))

end RCLike
