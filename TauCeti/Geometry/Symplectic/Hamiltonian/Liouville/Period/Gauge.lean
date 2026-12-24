/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Calculus.DifferentialForm.SimplyConnected
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The angle gauge of global action–angle coordinates is a gradient

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M`, let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) and let $`p > 0`. Two
action–angle charts $`\Phi, \Phi' : M \to T^*(\iota \to \mathbb{R}/p\mathbb{Z})` with actions
$`a \circ \pi` and $`a' \circ \pi`, injective on the fibres of $`\pi` over a preconnected base,
differ by an integral affine change of the actions and an angle gauge: $`a' = P a + b_0` with
$`P \in \operatorname{GL}(\iota, \mathbb{Z})`, and at a point with
$`\Phi x = \kappa(\theta, a(\pi x))`,

$`\Phi' x = \kappa(\theta P^{-1} + g(\pi x), a'(\pi x))`,

for angles $`g` that are smooth modulo $`p \mathbb{Z}^{\iota}` and closed in the actions,
$`\sum_i dg_i \wedge da'_i = 0`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle)}`IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle`).
This file removes the two ambiguities left in this statement, the choice of representatives of the
angles $`g` and the passage from a closed one-form to an exact one, and proves the uniqueness
statement in the form $`(\theta, I) \mapsto (P^{-T} \theta + \nabla S(I'), P I + b_0)`.

* *Real gauge.* On a simply connected base the torus-valued map $`[g]` lifts to a smooth map
  $`g : B \to \mathbb{R}^{\iota}`
  ({name}`AddCircle.exists_contMDiff_lift_pi_of_simplyConnectedSpace`), and the closedness condition
  holds for this real lift, since the projection
  $`\mathbb{R}^{\iota} \to (\mathbb{R}/p\mathbb{Z})^{\iota}` has the identity as differential
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle_of_simplyConnectedSpace)}`exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle_of_simplyConnectedSpace`).
* *Gradient gauge.* If $`\Phi'` is injective and the base is simply connected, the gauge is the
  gradient of a smooth function $`S` of the actions. Thus $`g(b) = \nabla S(a'(b))` and
  $`\Phi' x = \kappa(\theta P^{-1} + \nabla S(a'(\pi x)), a'(\pi x))`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle)}`exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle`).
  The actions $`a'` are a homeomorphism of the base onto the open set $`a'(B)`, with smooth inverse
  $`c \mapsto \pi(\Phi'^{-1}(\kappa(0, c)))`, so $`a'(B)` is simply connected. Read on $`a'(B)`
  through this inverse, the closedness condition says that the derivative of $`g \circ a'^{-1}` is
  symmetric, and the Poincaré lemma on the simply connected open set $`a'(B)`
  ({name}`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm`) gives
  $`S`. This applies in particular over a star-convex set of actions, a ball of actions for
  instance, for then the base is contractible
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle_of_starConvex)}`exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle_of_starConvex`).

Simple connectivity cannot be dropped from the gradient form. Over an annulus of actions in
$`\mathbb{R}^2`, the angle form $`(-c_2, c_1) / \|c\|^2` is a closed real gauge, smooth in the
actions, which is not the gradient of any function on the annulus; in general the gauge is only a
closed one-form of the actions modulo the lattice.

In the conventions of Duistermaat, writing $`\theta' = P^{-T} (\theta + \nabla\varphi(I))` with
$`\varphi(I) = S(P I + b_0)`, this is the change of coordinates
$`(\theta, I) \mapsto (P^{-T} (\theta + \nabla\varphi(I)), P I + b_0)`: the integral affine change
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.IntegralAffine")}`TauCeti.CotangentBundle.integralAffineDiffeomorph`
composed with the angle gauge of a function of the actions.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle_of_simplyConnectedSpace)}`exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle_of_simplyConnectedSpace`:
  over a simply connected base, two fibrewise injective charts differ by an integral affine change
  and a smooth real angle gauge $`g` with $`\sum_i dg_i \wedge da'_i = 0`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle)}`exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle`:
  over a simply connected base with $`\Phi'` injective, the angle gauge is the gradient of a
  function of the actions.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle_of_starConvex)}`exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle_of_starConvex`:
  the same over a star-convex set of actions.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the ambiguity of action-angle coordinates).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (action-angle variables).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle Matrix

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a a' : B → ι → ℝ}
  {Φ Φ' : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}

variable (h : hσ.IsLagrangianTorusFibration J π)
  (hΦ : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
  (hΦσ : SmoothForm.mpullback Φ hΦ.contMDiff
    (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      σ)
  (hΦa : ∀ y, torusActions p (Φ y) = a (π y))
  (hΦ' : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ')
  (hΦ'σ : SmoothForm.mpullback Φ' hΦ'.contMDiff
    (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      σ)
  (hΦ'a : ∀ y, torusActions p (Φ' y) = a' (π y))

include h hΦσ hΦa hΦ'σ hΦ'a

/-- *Uniqueness of action–angle coordinates over a simply connected base.* Let {lean}`Φ` and
{lean}`Φ'` be fibrewise injective action–angle charts with period {lean}`p` and actions
$`a \circ \pi` and $`a' \circ \pi` for the same fibration over a simply connected base. Then there
are $`P \in \operatorname{GL}(\iota, \mathbb{Z})`, $`b_0 : \iota \to \mathbb{R}` and a smooth real
angle gauge $`g : B \to \mathbb{R}^{\iota}` such that $`a' = P a + b_0`, the gauge is closed in the
actions, $`dg(v) \cdot da'(w) = dg(w) \cdot da'(v)`, that is $`\sum_i dg_i \wedge da'_i = 0`, and at
every point with coordinates $`\Phi x = \kappa(\theta, a(\pi x))`,

$`\Phi' x = \kappa(\theta P^{-1} + g(\pi x), a'(\pi x))`. -/
theorem exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle_of_simplyConnectedSpace
    [SimplyConnectedSpace B] (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b}))
    (hΦ'i : ∀ b, InjOn Φ' (π ⁻¹' {b})) :
    ∃ (P : GL ι ℤ) (b₀ : ι → ℝ) (g : B → ι → ℝ),
      (∀ b, a' b = (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) ∧
      ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ g ∧
      (∀ b v w,
        mfderiv J 𝓘(ℝ, ι → ℝ) g b v ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a' b w =
          mfderiv J 𝓘(ℝ, ι → ℝ) g b w ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a' b v) ∧
      ∀ x θ, Φ x = actionAngleCover p (θ, a (π x)) →
        Φ' x = actionAngleCover p
          (θ ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑) + g (π x), a' (π x)) := by
  obtain ⟨P, b₀, g₀, hP, hg₀, hsym, hΦ'x⟩ :=
    h.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦσ hΦa hΦ' hΦ'σ
      hΦ'a hΦi hΦ'i
  -- Lift the torus-valued gauge to a smooth real one.
  obtain ⟨g, hg, hgg₀⟩ := AddCircle.exists_contMDiff_lift_pi_of_simplyConnectedSpace hg₀
  -- The projection `ℝ^ι → (ℝ/pℤ)^ι` has the identity as differential, so the gauges have the same
  -- differential.
  have hdg (b : B) (v : TangentSpace J b) :
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b i ↦ (g₀ b i : AddCircle p)) b v =
        mfderiv J 𝓘(ℝ, ι → ℝ) g b v := by
    have hd : HasMFDerivAt J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (fun b i ↦ (g₀ b i : AddCircle p)) b (mfderiv J 𝓘(ℝ, ι → ℝ) g b) :=
      ((AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ p) (g b)).comp b
        ((hg b).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun b ↦ (hgg₀ b).symm)
    rw [hd.mfderiv]
    -- The two sides differ only in the point at which the target tangent space is read.
    rfl
  refine ⟨P, b₀, g, hP, hg, fun b v w ↦ by rw [← hdg, ← hdg]; exact hsym b v w,
    fun x θ hx ↦ (hΦ'x x θ hx).trans (actionAngleCover_congr_coe p ?_ _)⟩
  funext i
  simp only [Pi.add_apply, AddCircle.coe_add]
  rw [← congrFun (hgg₀ (π x)) i]

/-- *Gradient gauge over a simply connected base.* Let {lean}`Φ` and {lean}`Φ'` be action–angle
charts with period {lean}`p` and actions $`a \circ \pi` and $`a' \circ \pi` over a simply connected
base. Assume {lean}`Φ` is fibrewise injective and {lean}`Φ'` is injective. Then there are
$`P \in \operatorname{GL}(\iota, \mathbb{Z})`, $`b_0 : \iota \to \mathbb{R}` and a smooth function
$`S` of the actions such that $`a' = P a + b_0` and, at every point with coordinates
$`\Phi x = \kappa(\theta, a(\pi x))`,

$`\Phi' x = \kappa(\theta P^{-1} + \nabla S(a'(\pi x)), a'(\pi x))`,

that is, $`(\theta, I) \mapsto (P^{-T} \theta + \nabla S(I'), P I + b_0)` in action–angle
coordinates, where $`\nabla S(c) = (\partial S/\partial c_i)_i`: an integral affine change of the
actions and the angle gauge of a function of the actions. -/
theorem exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle
    [SimplyConnectedSpace B] (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) (hΦ'i : Injective Φ') :
    ∃ (P : GL ι ℤ) (b₀ : ι → ℝ) (S : (ι → ℝ) → ℝ),
      (∀ b, a' b = (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) ∧
      ContDiffOn ℝ ∞ S (range a') ∧
      ∀ x θ, Φ x = actionAngleCover p (θ, a (π x)) →
        Φ' x = actionAngleCover p
          (θ ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑) +
            (fun i ↦ fderiv ℝ S (a' (π x)) (Pi.single i 1)), a' (π x)) := by
  have : Nonempty M := h.surjective.nonempty
  have ha' := h.isSubmersion.contMDiff_of_actionAngle p hΦ'a h.surjective hΦ'.contMDiff
  obtain ⟨hVo, e, he, hea'⟩ :=
    h.isOpen_range_and_exists_contMDiffOn_apply_eq_of_actionAngle p hΦ' hΦ'a h.surjective
      h.isCompact_preimage_singleton hΦ'i
  -- The set of actions is homeomorphic to the base, hence simply connected.
  let eB := (h.isOpenEmbedding_of_actionAngle p hΦ' hΦ'a h.surjective
    h.isCompact_preimage_singleton hΦ'i).toIsEmbedding.toHomeomorph
  -- `IsSimplyConnected s` is by definition `SimplyConnectedSpace s`.
  have hsc : IsSimplyConnected (range a') := eB.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨P, b₀, g, hP, hg, hsym, hΦ'x⟩ :=
    h.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle_of_simplyConnectedSpace p
      hΦ hΦσ hΦa hΦ' hΦ'σ hΦ'a hΦi fun _ ↦ hΦ'i.injOn
  -- Read the gauge on `a'(B)` through the inverse of the actions.
  have hge : ContDiffOn ℝ ∞ (g ∘ e) (range a') :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn he)
  have hgea' : (g ∘ e) ∘ a' = g := funext fun b ↦ by simp [hea']
  -- Its derivative is symmetric, as `dg = d(g ∘ e) ∘ da'` and `da'` is onto.
  have hdge (b : B) (v : TangentSpace J b) :
      fderiv ℝ (g ∘ e) (a' b) (mfderiv J 𝓘(ℝ, ι → ℝ) a' b v) = mfderiv J 𝓘(ℝ, ι → ℝ) g b v := by
    have hd : DifferentiableAt ℝ (g ∘ e) (a' b) :=
      (hge.differentiableOn (by simp) (a' b) ⟨b, rfl⟩).differentiableAt
        (hVo.mem_nhds ⟨b, rfl⟩)
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hd ((ha' b).mdifferentiableAt (by simp)) v
    rw [hgea'] at hcomp
    simpa only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply] using hcomp.symm
  have hsym' : ∀ c ∈ range a', ∀ v w,
      fderiv ℝ (g ∘ e) c v ⬝ᵥ w = fderiv ℝ (g ∘ e) c w ⬝ᵥ v := by
    rintro _ ⟨b, rfl⟩ v w
    have hb := (h.bijective_mfderiv_of_actionAngle p hΦ' hΦ'a b (h.surjective b)).2
    obtain ⟨v, rfl⟩ := hb v
    obtain ⟨w, rfl⟩ := hb w
    rw [hdge, hdge]
    exact hsym b v w
  -- The Poincaré lemma on the simply connected open set `a'(B)`.
  obtain ⟨S, hS, hSd⟩ := hsc.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm hVo
    (r := ⊤) le_top hge hsym'
  refine ⟨P, b₀, S, hP, by simpa using hS, fun x θ hx ↦ ?_⟩
  have hgrad : (fun i ↦ fderiv ℝ S (a' (π x)) (Pi.single i 1)) = g (π x) := by
    funext i
    rw [(hSd _ ⟨π x, rfl⟩).fderiv]
    simp [Pi.single_apply, hea']
  rw [hgrad]
  exact hΦ'x x θ hx

/-- *Gradient gauge over a ball of actions.* Let {lean}`Φ` and {lean}`Φ'` be action–angle charts
with period {lean}`p` and actions $`a \circ \pi` and $`a' \circ \pi` for the same fibration. Assume
{lean}`Φ` is fibrewise injective, {lean}`Φ'` is injective and $`a'(B)` is star-convex, for instance
a ball. Then there are $`P \in \operatorname{GL}(\iota, \mathbb{Z})`, $`b_0 : \iota \to \mathbb{R}`
and a smooth function $`S` of the actions such that $`a' = P a + b_0` and, at every point with
coordinates $`\Phi x = \kappa(\theta, a(\pi x))`,

$`\Phi' x = \kappa(\theta P^{-1} + \nabla S(a'(\pi x)), a'(\pi x))`,

that is, $`(\theta, I) \mapsto (P^{-T} \theta + \nabla S(I'), P I + b_0)` in action–angle
coordinates, where $`\nabla S(c) = (\partial S/\partial c_i)_i`: an integral affine change of the
actions and the angle gauge of a function of the actions. -/
theorem exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle_of_starConvex
    {c₀ : ι → ℝ} (hst : StarConvex ℝ c₀ (range a'))
    (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) (hΦ'i : Injective Φ') :
    ∃ (P : GL ι ℤ) (b₀ : ι → ℝ) (S : (ι → ℝ) → ℝ),
      (∀ b, a' b = (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) ∧
      ContDiffOn ℝ ∞ S (range a') ∧
      ∀ x θ, Φ x = actionAngleCover p (θ, a (π x)) →
        Φ' x = actionAngleCover p
          (θ ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑) +
            (fun i ↦ fderiv ℝ S (a' (π x)) (Pi.single i 1)), a' (π x)) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨1, 0, 0, isEmptyElim, by simp [range_eq_empty], fun x ↦ isEmptyElim (π x)⟩
  -- A nonempty star-convex set of actions is contractible, and the base is homeomorphic to it.
  let eB := (h.isOpenEmbedding_of_actionAngle p hΦ' hΦ'a h.surjective
    h.isCompact_preimage_singleton hΦ'i).toIsEmbedding.toHomeomorph
  have : ContractibleSpace (range a') := hst.contractibleSpace ⟨a' hB.some, hB.some, rfl⟩
  have : SimplyConnectedSpace B := eB.toHomotopyEquiv.simplyConnectedSpace
  exact h.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_fderiv_of_actionAngle p
    hΦ hΦσ hΦa hΦ' hΦ'σ hΦ'a hΦi hΦ'i

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
