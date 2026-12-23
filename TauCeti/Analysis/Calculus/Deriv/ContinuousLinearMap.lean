/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear images of curves

A curve whose derivative on a closed interval is killed by a continuous linear map has constant
image under that map on that interval. The derivative of the image of a curve under a continuous
linear equivalence is the image of its derivative, with no differentiability hypothesis. The
{name}`HasDerivAt` chain rule for a continuous linear map applied to a curve holds in seminormed
spaces. Bordering a curve of operators by fixed maps differentiates through the curve, and the curve
of products $`e \mapsto (T(t) e, g(t) e)` of two curves of operators differentiates factorwise.
Running a curve $`G` of operators backwards in time and extending it off the range of a projection
$`P` by $`1 - P` turns the operator ODE $`G' = K G` at time $`1 - u` into another operator ODE at
$`u`.

## Main results

* {forward}`ContinuousLinearMap.apply_eq_apply_left_of_hasDerivWithinAt`: the image under a
  continuous linear map of such a curve agrees with its value at the left endpoint.
* {forward}`ContinuousLinearEquiv.comp_deriv`:
  $`\operatorname{deriv}(L \circ f, x) = L(\operatorname{deriv}(f, x))` for a continuous linear
  equivalence $`L`, whether or not $`f` is differentiable at $`x`.
* {forward}`ContinuousLinearMap.comp_hasDerivAt`: the {name}`HasDerivAt` chain rule for a continuous
  linear map applied to a curve, valid for seminormed groups.
* {forward}`HasDerivWithinAt.clm_apply_derivWithin_eq`: derivatives within a set agree after
  applying a continuous linear map into a Hausdorff space.
* {forward}`HasDerivAt.clm_prod_coprod_const`: the derivative of the bordered operators
  $`(e, w) \mapsto (T(t) e + \sigma w, q (e, w))` of a curve of operators $`T`, for fixed $`\sigma`
  and $`q`.
* {forward}`HasDerivAt.clm_prod`: the derivative $`e \mapsto (T' e, g' e)` of the curve of operators
  $`e \mapsto (T(t) e, g(t) e)`, for instance of operators $`T` augmented by fixed conditions.
* {forward}`HasDerivAt.clm_comp_add_one_sub`: if $`G' = K G` and $`P(G(P(w))) = G(P(w))` at time
  $`1 - u`, for a projection $`P` and a fixed operator $`K`, then
  $`A = G (1 - \cdot) \circ P + (1 - P)` has derivative $`(-K \circ P) A (u)` at $`u`.
-/

public section

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A curve whose derivative on a closed interval is sent to zero by a continuous linear map
{lean}`L` has constant image under {lean}`L` on that interval. -/
theorem ContinuousLinearMap.apply_eq_apply_left_of_hasDerivWithinAt (L : E →L[ℝ] F)
    {γ γ' : ℝ → E} {a b : ℝ} (h : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (h₁ : ∀ t ∈ Icc a b, L (γ' t) = 0) {t : ℝ} (ht : t ∈ Icc a b) : L (γ t) = L (γ a) := by
  rcases lt_or_ge a b with hab | hab
  · have hβ : ∀ t ∈ Icc a b, HasDerivWithinAt (L ∘ γ) 0 (Icc a b) t := fun t ht => by
      simpa [h₁ t ht] using L.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    exact constant_of_derivWithin_zero (fun t ht => (hβ t ht).differentiableWithinAt)
      (fun t ht => (hβ t (Ico_subset_Icc_self ht)).derivWithin
        ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt (Ico_subset_Icc_self ht))) t ht
  · rw [le_antisymm (ht.2.trans hab) ht.1]

/-- The derivative of the image of a curve under a continuous linear equivalence {lean}`L` is
{lean}`L` applied to its derivative, whether or not the curve is differentiable. -/
theorem ContinuousLinearEquiv.comp_deriv {𝕜 G G' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
    (L : G ≃L[𝕜] G') (f : 𝕜 → G) (x : 𝕜) : deriv (L ∘ f) x = L (deriv f x) := by
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv, L.comp_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- Chain rule for a continuous linear map composed with a {name}`HasDerivAt` function between
seminormed spaces (where Mathlib's {name}`HasFDerivAt.comp_hasDerivAt` requires
{lean}`[NormedAddCommGroup]`). -/
theorem ContinuousLinearMap.comp_hasDerivAt {𝕜 G G' : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']
    {g : 𝕜 → G} {c : G} {t : 𝕜} (φ : G →L[𝕜] G') (hg : HasDerivAt g c t) :
    HasDerivAt (fun s ↦ φ (g s)) (φ c) t := by
  have h : HasFDerivAt (φ ∘ g) (φ ∘L ContinuousLinearMap.toSpanSingleton 𝕜 c) t :=
    .of_isLittleOTVS <| by
      simpa [Function.comp_def] using φ.isBigOTVS_comp.trans_isLittleOTVS hg.isLittleOTVS
  simpa [Function.comp_def] using h.hasDerivAt

/-- The source {lean}`G` need not be Hausdorff, so its derivatives may not be unique. Their images
under {lean}`L` in the Hausdorff target {lean}`G'` agree if {lean}`s` has unique directions at
{lean}`x`. -/
theorem HasDerivWithinAt.clm_apply_derivWithin_eq {𝕜 G G' : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
    {f : 𝕜 → G} {y : G} {s : Set 𝕜} {x : 𝕜} (h : HasDerivWithinAt f y s x)
    (L : G →L[𝕜] G') (hs : UniqueDiffWithinAt 𝕜 s x) : L (_root_.derivWithin f s x) = L y := by
  have hchosen : HasDerivWithinAt (L ∘ f) (L (_root_.derivWithin f s x)) s x :=
    (L.comp_hasFDerivWithinAt
      h.hasFDerivWithinAt.differentiableWithinAt.hasFDerivWithinAt).hasDerivWithinAt
  have hgiven : HasDerivWithinAt (L ∘ f) (L y) s x := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
      using (L.comp_hasFDerivWithinAt h.hasFDerivWithinAt).hasDerivWithinAt
  exact hs.eq_deriv s hchosen hgiven

open ContinuousLinearMap in
/-- The bordered operators $`(e, w) \mapsto (T(t) e + \sigma w, q (e, w))` of a curve of operators
{lean}`T` with derivative {lean}`T'` at {lean}`t₀`, for fixed {lean}`σ` and {lean}`q`, have there
the derivative $`(e, w) \mapsto (T' e, 0)`. -/
theorem HasDerivAt.clm_prod_coprod_const {𝕜 G H V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {T : 𝕜 → G →L[𝕜] H} {T' : G →L[𝕜] H} {t₀ : 𝕜} (hT : HasDerivAt T T' t₀) (σ : V →L[𝕜] H)
    (q : G × V →L[𝕜] W) :
    HasDerivAt (fun t ↦ ((T t).coprod σ).prod q)
      (inl 𝕜 H W ∘L (T' ∘L fst 𝕜 G V)) t₀ := by
  -- `S ↦ inl ∘ S ∘ fst` is a continuous linear map of operators, and the bordered operator is
  -- its value at `T(t)` plus a constant `D`.
  set Φ : (G →L[𝕜] H) →L[𝕜] (G × V →L[𝕜] H × W) :=
    ((compL 𝕜 (G × V) G (H × W)).flip (fst 𝕜 G V)).comp (compL 𝕜 G H (H × W) (inl 𝕜 H W))
  have hΦ (S : G →L[𝕜] H) : Φ S = inl 𝕜 H W ∘L (S ∘L fst 𝕜 G V) := by
    ext x <;> simp [Φ]
  set D : G × V →L[𝕜] H × W := ((0 : G →L[𝕜] H).coprod σ).prod q
  have hC : (fun t ↦ ((T t).coprod σ).prod q) = fun t ↦ Φ (T t) + D := by
    funext t
    ext x <;> simp [hΦ, D]
  rw [hC, ← hΦ]
  exact (Φ.hasFDerivAt.comp_hasDerivAt t₀ hT).add_const D

open ContinuousLinearMap in
/-- Curves of operators {lean}`T` and {lean}`g` on a common space with derivatives {lean}`T'` and
{lean}`g'` at {lean}`t₀` give the curve of operators {lean}`fun t ↦ (T t).prod (g t)` with
derivative {lean}`T'.prod g'` there. -/
theorem HasDerivAt.clm_prod {𝕜 G H W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {T : 𝕜 → G →L[𝕜] H} {T' : G →L[𝕜] H}
    {g : 𝕜 → G →L[𝕜] W} {g' : G →L[𝕜] W} {t₀ : 𝕜} (hT : HasDerivAt T T' t₀)
    (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ (T t).prod (g t)) (T'.prod g') t₀ :=
  (((prodₗᵢ 𝕜).toContinuousLinearEquiv : ((G →L[𝕜] H) × (G →L[𝕜] W)) ≃L[𝕜] (G →L[𝕜] H × W))
    : ((G →L[𝕜] H) × (G →L[𝕜] W)) →L[𝕜] (G →L[𝕜] H × W)).hasFDerivAt.comp_hasDerivAt t₀
      (hT.prodMk hg)

/-- Let $`G' = K G` at time $`1 - u` for a family {lean}`G` of operators on {lean}`V` and a fixed
operator {lean}`K`, and let {lean}`P` be a projection with
{lean}`∀ w, P (G (1 - u) (P w)) = G (1 - u) (P w)`. Then $`A u = G (1 - u) \circ P + (1 - P)`
satisfies $`A' = (-K \circ P) A` at {lean}`u`. -/
theorem HasDerivAt.clm_comp_add_one_sub {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {G : 𝕜 → V →L[𝕜] V} {K P : V →L[𝕜] V} {u : 𝕜}
    (hG : HasDerivAt G (K.comp (G (1 - u))) (1 - u)) (hPP : ∀ w, P (P w) = P w)
    (hGP : ∀ w, P (G (1 - u) (P w)) = G (1 - u) (P w)) :
    HasDerivAt (fun u ↦ (G (1 - u)).comp P + (1 - P))
      (((-K).comp P).comp ((G (1 - u)).comp P + (1 - P))) u := by
  have h₁ : HasDerivAt (fun u ↦ G (1 - u)) (-K.comp (G (1 - u))) u :=
    hG.comp_const_sub 1 u
  refine ((h₁.clm_comp (hasDerivAt_const u P)).add_const (1 - P)).congr_deriv ?_
  ext w
  -- Evaluate both operators at `w`; `simp` does not unfold the applications of these composites.
  change -(K (G (1 - u) (P w))) + G (1 - u) 0 = -(K (P (G (1 - u) (P w) + (w - P w))))
  rw [map_zero, add_zero, map_add, map_sub, hGP, hPP, sub_self, add_zero]
