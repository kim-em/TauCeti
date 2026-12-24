/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about manifold derivatives

This file collects general facts about {name}`mfderiv` that need nothing beyond Mathlib's basic
manifold-derivative API and the derivatives of extended charts.

## Main results

* {forward}`TauCeti.mfderiv_comp_of_apply_eq_self`: the chain rule at a fixed point $`f(x) = x` of
  the inner map, with both derivatives taken at $`x`, so no cast between $`T_{f x} M` and $`T_x M`
  is needed.
* {forward}`TauCeti.mfderiv_apply_mfderiv_of_apply_eq_self_of_eventuallyEq`: if
  $`f \circ \varphi = R \circ f` near a fixed point $`x` of $`\varphi`, with $`R` continuous linear,
  then $`df_x \circ d\varphi_x = R \circ df_x`.
* {forward}`HasMFDerivAt.iterate`: the chain rule for iterates at a fixed point,
  $`d(f^n)_x = (df_x)^n`.
* {forward}`TauCeti.mdifferentiableAt_iterate`: if $`f` is differentiable at the first $`n` points
  of the orbit of $`x`, then $`f^n` is differentiable at $`x`.
* {forward}`TauCeti.surjective_mfderiv_id`: the identity map has surjective differential.
* {forward}`MDifferentiableOn.eventually_mdifferentiableAt`: a map differentiable on a neighbourhood
  of $`x` is differentiable at every point near $`x`.
* {forward}`TauCeti.mfderiv_injective_of_leftInverse`: a map with a left inverse differentiable
  along its image has injective derivative.
* {forward}`TauCeti.mfderiv_apply_mfderiv_of_eventuallyEq_comp`: if $`\Phi \circ \Psi = \kappa` near
  $`x`, then $`d\Phi` takes $`d\Psi(u)` to $`d\kappa(u)`.
* {forward}`MDifferentiableAt.mfderiv_apply_mfderiv_of_eventuallyEq_id`,
  {forward}`MDifferentiableAt.surjective_mfderiv_of_eventuallyEq_id`: if
  $`g \circ f = \operatorname{id}` near $`x`, then $`dg_{f x} (df_x v) = v` and $`dg_{f x}` is
  surjective.
* {forward}`TauCeti.surjective_mfderiv_of_comp_eq`: a map $`k` with $`i_2 \circ k = \pi \circ j`
  along immersions $`i_1`, $`i_2` has surjective derivative when $`d\pi` is surjective and every
  tangent vector whose image under $`d\pi` is tangent to the image of $`i_2` is carried by $`di_1`
  into the image of $`d(i_1 \circ j)`.
* {forward}`TauCeti.mfderiv_comp_const_add_smul_apply`: the chain rule for the affine
  reparametrization $`w \mapsto c + \varepsilon \cdot w` of a map from a normed space,
  $`d(u(c + \varepsilon \cdot))_w = \varepsilon \cdot du_{c + \varepsilon \cdot w}`, with no
  differentiability hypothesis.
* {forward}`TauCeti.finiteDimensional_of_injective_mfderiv`: a map into a finite-dimensional
  manifold whose differential is injective at some point has a finite-dimensional source model.
* {forward}`TauCeti.injective_mfderiv_of_injective_mfderiv_comp`: if $`d(g \circ f)_x` is injective
  and $`f`, $`g` are differentiable at $`x`, $`f(x)`, then $`df_x` is injective.
* {forward}`TauCeti.injective_mfderiv_comp`: if $`df_x` and $`dg_{f x}` are injective, so is
  $`d(g \circ f)_x`.
* {forward}`TauCeti.surjective_mfderiv_comp`: if $`f` and $`g` are differentiable at $`x` and
  $`f(x)` with surjective differentials, then $`d(g \circ f)_x` is surjective.
* {forward}`TauCeti.range_mfderiv_comp`: the range of $`d(g \circ f)_x` is the image under
  $`dg_{f x}` of the range of $`df_x`.
* {forward}`TauCeti.mfderiv_comp_eq_zero_iff_of_injective`: if $`dg_{f x}` is injective,
  $`d(g \circ f)_x` vanishes exactly when $`df_x` does.
* {forward}`TauCeti.mfderiv_ne_zero_of_injective`: an injective differential out of a manifold with
  a nontrivial model space is nonzero.
* {forward}`TauCeti.injective_mfderiv_of_eventuallyEq_comp_extChartAt`: a map agreeing near $`x`
  with $`g \circ \operatorname{extChartAt}(I, x)` has injective differential at $`x` when $`g` does
  at the chart image of $`x`.
-/

public section

open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {x : M}

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- The chain rule at a fixed point: if {lean}`f x = x`, the derivative of $`g \circ f` at {lean}`x`
is the composite of the derivatives of {lean}`g` and {lean}`f` at {lean}`x`, the tangent space at
{lean}`f x` being that at {lean}`x`. -/
theorem mfderiv_comp_of_apply_eq_self {f : M → M} {g : M → N} (hg : MDifferentiableAt I J g x)
    (hf : MDifferentiableAt I I f x) (hfx : f x = x) :
    mfderiv I J (g ∘ f) x = (mfderiv I J g x).comp (mfderiv I I f x) := by
  have h := mfderiv_comp_of_eq hg hf hfx
  -- `mfderiv_comp_of_eq` takes the derivative of `g` at `f x`; replace that point by `x`.
  generalize hz : f x = z at h
  obtain rfl : z = x := hz.symm.trans hfx
  exact h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
/-- *Linearizing a conjugacy at a fixed point.* If $`f \circ \varphi = R \circ f` near a fixed point
{lean}`x` of {lean}`φ`, for a map {lean}`f` into a normed space and a continuous linear map
{lean}`R`, then the differential of {lean}`f` at {lean}`x` intertwines the differential of {lean}`φ`
at {lean}`x` with {lean}`R`. -/
theorem mfderiv_apply_mfderiv_of_apply_eq_self_of_eventuallyEq {φ : M → M} {f : M → F}
    {R : F →L[𝕜] F} (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) (hφ : MDifferentiableAt I I φ x)
    (hx : φ x = x) (hfφ : f ∘ φ =ᶠ[𝓝 x] R ∘ f) (v : TangentSpace I x) :
    mfderiv I 𝓘(𝕜, F) f x (mfderiv I I φ x v) = R (mfderiv I 𝓘(𝕜, F) f x v) := by
  have h := congr($(hfφ.mfderiv_eq (I := I) (I' := 𝓘(𝕜, F))) v)
  rwa [mfderiv_comp_of_apply_eq_self hf hφ hx, ContinuousLinearMap.comp_apply,
    mfderiv_comp_apply x R.mdifferentiableAt hf, R.mfderiv_eq] at h

/-- *The chain rule for iterates at a fixed point.* If {lean}`f x = x` and {lean}`f` has
differential {lean}`f'` at {lean}`x`, an endomorphism of $`T_x M`, then $`f^n` has differential
$`f'^n` at {lean}`x`. This is the manifold version of {name}`HasFDerivAt.iterate`. -/
theorem _root_.HasMFDerivAt.iterate {f : M → M} {f' : TangentSpace I x →L[𝕜] TangentSpace I x}
    (hf : HasMFDerivAt I I f x f') (hx : f x = x) (n : ℕ) :
    HasMFDerivAt I I f^[n] x (f' ^ n) := by
  induction n with
  | zero => exact hasMFDerivAt_id x
  | succ n ihn =>
    rw [Function.iterate_succ, pow_succ]
    -- Move the derivative of `f^[n]` to the point `f x`, where the chain rule evaluates it.
    have ihn' : HasMFDerivAt I I f^[n] (f x) (f' ^ n) := by rw [hx]; exact ihn
    exact ihn'.comp x hf

/-- *Iterates of a map differentiable along an orbit.* If {lean}`f` is differentiable at the points
$`f^m x`, $`m < n`, of the orbit of {lean}`x`, then $`f^n` is differentiable at {lean}`x`. -/
theorem mdifferentiableAt_iterate {f : M → M} {n : ℕ}
    (hf : ∀ m < n, MDifferentiableAt I I f (f^[m] x)) : MDifferentiableAt I I f^[n] x := by
  induction n with
  | zero => exact mdifferentiableAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (hf n n.lt_succ_self).comp x (ih fun m hm ↦ hf m (hm.trans n.lt_succ_self))

/-- The identity map of a manifold has surjective differential at every point. -/
theorem surjective_mfderiv_id : Function.Surjective (mfderiv I I (@id M) x) := by
  rw [mfderiv_id]
  exact Function.surjective_id

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map differentiable on a neighbourhood {lean}`s` of {lean}`x` is differentiable at every point
near {lean}`x`. This is the manifold version of
{name}`DifferentiableOn.eventually_differentiableAt`. -/
theorem _root_.MDifferentiableOn.eventually_mdifferentiableAt {f : M → N} {s : Set M}
    (h : MDifferentiableOn I J f s) (hs : s ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y :=
  (eventually_eventually_nhds.2 hs).mono fun _ => h.mdifferentiableAt

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map {lean}`f` with a left inverse {lean}`g` has injective derivative at every point {lean}`x`
where {lean}`f` is differentiable and {lean}`g` is differentiable at {lean}`f x`: by the chain rule,
$`dg_{f x}` is a left inverse of $`df_x`. -/
theorem mfderiv_injective_of_leftInverse {f : M → N} {g : N → M}
    (hg : MDifferentiableAt J I g (f x)) (hf : MDifferentiableAt I J f x)
    (hgf : Function.LeftInverse g f) : Function.Injective (mfderiv I J f x) := by
  have h := mfderiv_comp x hg hf
  rw [hgf.comp_eq_id, mfderiv_id] at h
  exact Function.LeftInverse.injective (g := mfderiv J I g (f x)) fun v ↦
    (DFunLike.congr_fun h v).symm

variable {E' H' N E'' H'' P : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] in
/-- If $`\Phi \circ \Psi = \kappa` on a neighbourhood of {lean}`x`, the differential of {lean}`Φ` at
{lean}`Ψ x` takes $`d\Psi(u)` to $`d\kappa(u)`. -/
theorem mfderiv_apply_mfderiv_of_eventuallyEq_comp {Ψ : M → N} {Φ : N → P} {κ : M → P}
    (hΦΨ : Φ ∘ Ψ =ᶠ[𝓝 x] κ) (hΦ : MDifferentiableAt J K Φ (Ψ x))
    (hΨ : MDifferentiableAt I J Ψ x) (u : TangentSpace I x) :
    mfderiv J K Φ (Ψ x) (mfderiv I J Ψ x u) = mfderiv I K κ x u := by
  rw [← mfderiv_comp_apply x hΦ hΨ, hΦΨ.mfderiv_eq]
  -- The cast between the tangent spaces at `(Φ ∘ Ψ) x` and `κ x` is definitionally the identity.
  rfl

section EventuallyEqId

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- If {lean}`g ∘ f =ᶠ[𝓝 x] id` and both maps are differentiable, then $`dg_{f x} (df_x v) = v`. -/
theorem _root_.MDifferentiableAt.mfderiv_apply_mfderiv_of_eventuallyEq_id {f : M → N} {g : N → M}
    (hg : MDifferentiableAt J I g (f x)) (hf : MDifferentiableAt I J f x)
    (hgf : g ∘ f =ᶠ[𝓝 x] id) (v : TangentSpace I x) :
    mfderiv J I g (f x) (mfderiv I J f x v) = v := by
  simpa using mfderiv_apply_mfderiv_of_eventuallyEq_comp hgf hg hf v

/-- If {lean}`g ∘ f =ᶠ[𝓝 x] id` and both maps are differentiable, then $`dg_{f x}` is surjective. -/
theorem _root_.MDifferentiableAt.surjective_mfderiv_of_eventuallyEq_id {f : M → N} {g : N → M}
    (hg : MDifferentiableAt J I g (f x)) (hf : MDifferentiableAt I J f x)
    (hgf : g ∘ f =ᶠ[𝓝 x] id) : Function.Surjective (mfderiv J I g (f x)) :=
  fun v ↦ ⟨mfderiv I J f x v, hg.mfderiv_apply_mfderiv_of_eventuallyEq_id hf hgf v⟩

end EventuallyEqId

variable {E₁ H₁ M₁ E₂ H₂ M₂ F H' N F₂ H₂' N₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [TopologicalSpace H₂'] {J₂ : ModelWithCorners 𝕜 F₂ H₂'}
  [TopologicalSpace N₂] [ChartedSpace H₂' N₂] in
/-- *Surjectivity of a derivative by a diagram chase.* Let $`k : M \to M_2` cover $`\pi \circ j`,
for maps $`j : M \to M_1` and $`\pi : M_1 \to N_2`, along $`i_2 : M_2 \to N_2`, that is
$`i_2 \circ k = \pi \circ j`, and let $`i_1 : M_1 \to N` and {lean}`i₂` have injective derivatives.
Suppose $`d\pi` is surjective at {lean}`j x`, and every tangent vector $`v` of {lean}`M₁` at
{lean}`j x` with $`d\pi(v)` in the image of $`di_2` has $`di_1 v` in the image of $`d(i_1 \circ j)`.
Then $`dk` is surjective at {lean}`x`. -/
theorem surjective_mfderiv_of_comp_eq {i₁ : M₁ → N} {i₂ : M₂ → N₂} {π : M₁ → N₂} {j : M → M₁}
    {k : M → M₂} (hj : MDifferentiableAt I I₁ j x) (hk : MDifferentiableAt I I₂ k x)
    (hi₁ : MDifferentiableAt I₁ J i₁ (j x)) (hi₂ : MDifferentiableAt I₂ J₂ i₂ (k x))
    (hπ : MDifferentiableAt I₁ J₂ π (j x)) (hik : i₂ ∘ k = π ∘ j)
    (hi₁inj : Function.Injective (mfderiv I₁ J i₁ (j x)))
    (hi₂inj : Function.Injective (mfderiv I₂ J₂ i₂ (k x)))
    (hπsurj : Function.Surjective (mfderiv I₁ J₂ π (j x)))
    (hkey : ∀ v w, mfderiv I₂ J₂ i₂ (k x) w = mfderiv I₁ J₂ π (j x) v →
      ∃ u, mfderiv I J (i₁ ∘ j) x u = mfderiv I₁ J i₁ (j x) v) :
    Function.Surjective (mfderiv I I₂ k x) := by
  intro w
  obtain ⟨v, hv⟩ := hπsurj (mfderiv I₂ J₂ i₂ (k x) w)
  obtain ⟨u, hu⟩ := hkey v w hv.symm
  -- `di₁ (dj u) = d(i₁ ∘ j) u = di₁ v`, so `dj u = v`, and then
  -- `di₂ (dk u) = dπ (dj u) = dπ v = di₂ w`.
  have hju : mfderiv I I₁ j x u = v := hi₁inj <| by
    rw [← mfderiv_comp_apply x hi₁ hj]
    exact hu
  refine ⟨u, hi₂inj ?_⟩
  rw [← mfderiv_comp_apply x hi₂ hk, hik, mfderiv_comp_apply x hπ hj, hju, hv]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
/-- *The derivative of an affine reparametrization.* For a map {lean}`u` from a normed space, the
derivative of $`w \mapsto u (c + \varepsilon \cdot w)` at {lean}`w` is {lean}`ε` times the
derivative of {lean}`u` at $`c + \varepsilon \cdot w`. No differentiability is needed: for
$`\varepsilon \ne 0` the reparametrization is invertible, so both maps are differentiable or neither
is, and for $`\varepsilon = 0` the reparametrized map is constant. This is the manifold version of
{name}`fderiv_comp_smul` and {name}`fderiv_comp_add_left`. -/
theorem mfderiv_comp_const_add_smul_apply (u : F → M) (c w : F) (ε : 𝕜) (v : F) :
    mfderiv 𝓘(𝕜, F) I (fun w ↦ u (c + ε • w)) w v =
      ε • mfderiv 𝓘(𝕜, F) I u (c + ε • w) v := by
  rcases eq_or_ne ε 0 with rfl | hε
  · have h : (fun w ↦ u (c + (0 : 𝕜) • w)) = fun _ ↦ u c := by simp
    rw [h, mfderiv_const]
    exact (zero_smul 𝕜 (mfderiv 𝓘(𝕜, F) I u (c + (0 : 𝕜) • w) v)).symm
  have hφ : HasMFDerivAt 𝓘(𝕜, F) 𝓘(𝕜, F) (fun w ↦ c + ε • w) w
      (ε • ContinuousLinearMap.id 𝕜 F) :=
    (((hasFDerivAt_id (𝕜 := 𝕜) w).const_smul ε).const_add c).hasMFDerivAt
  by_cases hu : MDifferentiableAt 𝓘(𝕜, F) I u (c + ε • w)
  · have h := (hu.hasMFDerivAt.comp w hφ).mfderiv
    rw [Function.comp_def] at h
    rw [h]
    exact map_smul (mfderiv 𝓘(𝕜, F) I u (c + ε • w)) ε v
  -- Otherwise neither map is differentiable: `u` is the reparametrized map composed with the
  -- inverse affine map `y ↦ ε⁻¹ • (y - c)`.
  have hu' : ¬MDifferentiableAt 𝓘(𝕜, F) I (fun w ↦ u (c + ε • w)) w := fun h ↦ by
    have hψ : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, F) (fun y ↦ ε⁻¹ • (y - c)) (c + ε • w) :=
      ((differentiableAt_id.sub_const c).const_smul ε⁻¹).mdifferentiableAt
    have h' : MDifferentiableAt 𝓘(𝕜, F) I (fun w ↦ u (c + ε • w))
        (ε⁻¹ • ((c + ε • w) - c)) := by
      simpa [smul_smul, hε] using h
    exact hu (by simpa [Function.comp_def, smul_smul, hε] using h'.comp (c + ε • w) hψ)
  rw [mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hu']
  exact (smul_zero ε).symm

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map into a finite-dimensional manifold whose differential is injective at some point has a
finite-dimensional model space. -/
theorem finiteDimensional_of_injective_mfderiv {f : M → N}
    (hinj : Function.Injective (mfderiv I J f x)) : FiniteDimensional 𝕜 E := by
  have : FiniteDimensional 𝕜 (TangentSpace I x) :=
    Module.Finite.of_injective (mfderiv I J f x).toLinearMap hinj
  exact (tangentSpaceCastModel I x).toLinearEquiv.finiteDimensional

section Comp

variable {E' H' N E'' H'' P : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]

/-- If $`g \circ f` has injective differential at {lean}`x`, where {lean}`f` is differentiable at
{lean}`x` and {lean}`g` at {lean}`f x`, then {lean}`f` has injective differential at {lean}`x`: by
the chain rule, $`d(g \circ f)_x = dg_{f x} \circ df_x`. -/
theorem injective_mfderiv_of_injective_mfderiv_comp {f : M → N} {g : N → P}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x)
    (hinj : Function.Injective (mfderiv I K (g ∘ f) x)) :
    Function.Injective (mfderiv I J f x) := by
  rw [mfderiv_comp x hg hf, ContinuousLinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- If {lean}`f` has injective differential at {lean}`x` and {lean}`g` has injective differential at
{lean}`f x`, then $`g \circ f` has injective differential at {lean}`x`: both maps are then
differentiable there, and by the chain rule $`d(g \circ f)_x = dg_{f x} \circ df_x`. -/
theorem injective_mfderiv_comp {f : M → N} {g : N → P}
    (hg : Function.Injective (mfderiv J K g (f x))) (hf : Function.Injective (mfderiv I J f x)) :
    Function.Injective (mfderiv I K (g ∘ f) x) := by
  rw [mfderiv_comp x (mdifferentiableAt_of_mfderiv_injective hg)
    (mdifferentiableAt_of_mfderiv_injective hf), ContinuousLinearMap.coe_comp]
  exact hg.comp hf

/-- If {lean}`f` is differentiable at {lean}`x` with surjective differential and {lean}`g` is
differentiable at {lean}`f x` with surjective differential, then $`g \circ f` has surjective
differential at {lean}`x`: by the chain rule $`d(g \circ f)_x = dg_{f x} \circ df_x`. -/
theorem surjective_mfderiv_comp {f : M → N} {g : N → P}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x)
    (hgs : Function.Surjective (mfderiv J K g (f x)))
    (hfs : Function.Surjective (mfderiv I J f x)) :
    Function.Surjective (mfderiv I K (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf, ContinuousLinearMap.coe_comp]
  exact hgs.comp hfs

/-- The range of the differential of $`g \circ f` at {lean}`x`, where {lean}`f` is differentiable at
{lean}`x` and {lean}`g` at {lean}`f x`, is the image under $`dg_{f x}` of the range of $`df_x`. -/
theorem range_mfderiv_comp {f : M → N} {g : N → P}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x) :
    LinearMap.range (mfderiv I K (g ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv I J f x).toLinearMap).map
        (mfderiv J K g (f x) : TangentSpace J (f x) →ₗ[𝕜] TangentSpace K (g (f x))) := by
  rw [mfderiv_comp x hg hf]
  exact LinearMap.range_comp _ _

/-- If {lean}`g` has injective differential at {lean}`f x` and {lean}`f` is differentiable at
{lean}`x`, then $`g \circ f` and {lean}`f` have the same critical points:
$`d(g \circ f)_x = dg_{f x} \circ df_x` vanishes exactly when $`df_x` does. -/
theorem mfderiv_comp_eq_zero_iff_of_injective {f : M → N} {g : N → P}
    (hg : Function.Injective (mfderiv J K g (f x))) (hf : MDifferentiableAt I J f x) :
    mfderiv I K (g ∘ f) x = 0 ↔ mfderiv I J f x = 0 := by
  rw [mfderiv_comp x (mdifferentiableAt_of_mfderiv_injective hg) hf]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ hg ?_, fun h ↦ ?_⟩
  · simpa using congr($h v)
  · rw [h, ContinuousLinearMap.comp_zero]

end Comp

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map out of a manifold modelled on a nontrivial space whose differential at {lean}`x` is
injective has nonzero differential at {lean}`x`. -/
theorem mfderiv_ne_zero_of_injective [Nontrivial E] {f : M → N}
    (hinj : Function.Injective (mfderiv I J f x)) : mfderiv I J f x ≠ 0 := by
  -- The tangent space at `x` is the nontrivial model space, so the zero map is not injective.
  have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  exact ContinuousLinearMap.ne_zero_of_injective hinj

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map agreeing near {lean}`x` with $`g \circ \varphi`, for the extended chart $`\varphi` at
{lean}`x` and a map {lean}`g` on the model space with injective differential at $`\varphi x`, has
injective differential at {lean}`x`: the differential of $`\varphi` at {lean}`x` is invertible. -/
theorem injective_mfderiv_of_eventuallyEq_comp_extChartAt [IsManifold I 1 M] {f : M → N}
    {g : E → N} (hgd : MDifferentiableAt 𝓘(𝕜, E) J g (extChartAt I x x))
    (hg : Function.Injective (mfderiv 𝓘(𝕜, E) J g (extChartAt I x x)))
    (hev : f =ᶠ[𝓝 x] g ∘ extChartAt I x) : Function.Injective (mfderiv I J f x) := by
  have hφ := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).hasMFDerivAt
  rw [((hgd.hasMFDerivAt.comp x hφ).congr_of_eventuallyEq hev).mfderiv,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  refine (tangentSpaceCast _ _ _).injective.comp (hg.comp ?_)
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  rw [← hA]
  exact A.injective

end TauCeti
