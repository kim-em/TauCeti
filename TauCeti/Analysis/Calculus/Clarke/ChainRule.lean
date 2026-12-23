/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Calculus.Clarke.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Calculus.Clarke.SmoothConvex
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Topology.Instances.EReal
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain rule for Clarke's generalized gradient

Let $`F : E \to Y` be strictly differentiable at $`x` with derivative $`A`, and let
$`g : Y \to \mathbb{R}` be Lipschitz near $`F(x)`. Every generalized gradient of $`g \circ F` at
$`x` is $`\zeta \circ A` for a generalized gradient $`\zeta` of $`g` at $`F(x)`, and equality holds
when $`A` is surjective between Banach spaces (F. Clarke, _Functional Analysis, Calculus of
Variations and Optimal Control_, GTM 264, Springer 2013, Theorem 10.19, p. 202, stated there for
$`F` continuously differentiable near $`x`).

The proof is Clarke's, using $`F` only through its strict differentiability: as $`y \to x` and
$`t \downarrow 0`, the point $`F (y + t \cdot v)` is $`F y + t \cdot A v` up to $`o(t)`, so the
difference quotient of $`g \circ F` at $`(y, t)` in the direction $`v` is that of $`g` at
$`(F(y), t)` in the direction $`A(v)`, up to a term tending to $`0`. Hence
$`(g \circ F)^\circ(x; v)` is the upper limit of the quotients of $`g` in the direction $`A(v)`
along the filter $`\operatorname{map}(F, \mathcal{N}(x)) \times \mathcal{N}_{>}(0)`. Since
$`\operatorname{map}(F, \mathcal{N}(x)) \le \mathcal{N}(F(x))`, this gives
$`(g \circ F)^\circ(x; v) \le g^\circ(F(x); A(v))`, with equality when $`F` maps neighbourhoods of
$`x` onto neighbourhoods of $`F(x)`, which is the case for a surjective $`A` between Banach spaces
by the open mapping theorem ({name}`HasStrictFDerivAt.map_nhds_eq_of_surj`). The inclusion of the
generalized gradients then follows by the Hahn–Banach theorem: a linear functional below
$`g^\circ(F(x); A(\cdot))` is the pullback along $`A` of one below $`g^\circ(F(x); \cdot)`
({name}`TauCeti.exists_linearMap_le_sublinear_comp_eq`).

## Main results

* {forward}`HasStrictFDerivAt.clarkeDirDeriv_comp_le`,
  {forward}`HasStrictFDerivAt.clarkeDirDeriv_comp_eq`:
  $`(g \circ F)^\circ(x; v) \le g^\circ(F(x); A(v))`, with equality when
  $`\operatorname{map}(F, \mathcal{N}(x)) = \mathcal{N}(F(x))`.
* {forward}`HasStrictFDerivAt.clarkeSubdiff_comp_subset`,
  {forward}`HasStrictFDerivAt.clarkeSubdiff_comp_eq`: the generalized gradients of $`g \circ F` at
  $`x` are among the $`\zeta \circ A` for generalized gradients $`\zeta` of $`g` at $`F(x)`, and are
  all of them when $`\operatorname{map}(F, \mathcal{N}(x)) = \mathcal{N}(F(x))`.
* {forward}`HasStrictFDerivAt.clarkeSubdiff_comp_subset_and_eq`: the chain rule, with equality for a
  surjective derivative between Banach spaces (Clarke, Theorem 10.19, p. 202).
-/

public section

noncomputable section

open Filter Topology Set TauCeti
open scoped NNReal

namespace HasStrictFDerivAt

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {F : E → Y} {A : E →L[ℝ] Y} {g : Y → ℝ} {x : E} {K : ℝ≥0} {U : Set Y}

/-- The difference quotient of $`g \circ F` at $`(y, t)` in the direction {lean}`v` differs from
that of {lean}`g` at $`(F(y), t)` in the direction {lean}`A v` by a term tending to $`0` as
$`y \to x` and $`t \downarrow 0`. -/
private theorem tendsto_clarke_slope_comp_sub (hF : HasStrictFDerivAt F A x) (hU : U ∈ 𝓝 (F x))
    (hg : LipschitzOnWith K g U) (v : E) :
    Tendsto (fun p : E × ℝ => (g (F (p.1 + p.2 • v)) - g (F p.1)) / p.2 -
      (g (F p.1 + p.2 • A v) - g (F p.1)) / p.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hPF : Tendsto (Prod.map F id) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (F x) ×ˢ 𝓝[>] (0 : ℝ)) :=
    hF.continuousAt.tendsto.prodMap tendsto_id
  have h₁ : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), F (p.1 + p.2 • v) ∈ U :=
    (hF.continuousAt.tendsto.comp
      (tendsto_fst.comp (tendsto_add_smul_fst_nhds_prod_nhdsGT x v))).eventually_mem hU
  have h₂ : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), F p.1 + p.2 • A v ∈ U :=
    (tendsto_fst.comp ((tendsto_add_smul_fst_nhds_prod_nhdsGT (F x) (A v)).comp
      hPF)).eventually_mem hU
  have h₃ : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), 0 < p.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  -- The difference is at most `K ‖t⁻¹ • (F (y + t • v) - F y) - A v‖`, which tends to `0`.
  refine squeeze_zero_norm' ?_ (by simpa using
    (tendsto_iff_norm_sub_tendsto_zero.1 (hF.tendsto_inv_smul_clarke_slope v)).const_mul (K : ℝ))
  filter_upwards [h₁, h₂, h₃] with p hp₁ hp₂ hp₃
  have hL := hg.dist_le_mul _ hp₁ _ hp₂
  have heq : F (p.1 + p.2 • v) - (F p.1 + p.2 • A v) =
      p.2 • (p.2⁻¹ • (F (p.1 + p.2 • v) - F p.1) - A v) := by
    rw [smul_sub, smul_inv_smul₀ hp₃.ne']
    abel
  rw [Real.dist_eq, dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hp₃.le] at hL
  rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp₃, div_le_iff₀ hp₃,
    sub_sub_sub_cancel_right]
  linarith

/-- $`(g \circ F)^\circ(x; v)` is the upper limit of the difference quotients of {lean}`g` in the
direction {lean}`A v` along {lean}`map F (𝓝 x) ×ˢ 𝓝[>] 0`. -/
private theorem clarkeDirDeriv_comp_eq_limsup (hF : HasStrictFDerivAt F A x) (hU : U ∈ 𝓝 (F x))
    (hg : LipschitzOnWith K g U) (v : E) :
    clarkeDirDeriv (g ∘ F) x v =
      limsup (fun q : Y × ℝ => (((g (q.1 + q.2 • A v) - g q.1) / q.2 : ℝ) : EReal))
        (map F (𝓝 x) ×ˢ 𝓝[>] (0 : ℝ)) := by
  set D : E × ℝ → ℝ := fun p => (g (F (p.1 + p.2 • v)) - g (F p.1)) / p.2 -
    (g (F p.1 + p.2 • A v) - g (F p.1)) / p.2
  have hD : Tendsto (fun p => (D p : EReal)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp (tendsto_clarke_slope_comp_sub hF hU hg v)
  have key : (fun p : E × ℝ => ((((g ∘ F) (p.1 + p.2 • v) - (g ∘ F) p.1) / p.2 : ℝ) : EReal)) =
      (fun q : Y × ℝ => (((g (q.1 + q.2 • A v) - g q.1) / q.2 : ℝ) : EReal)) ∘ Prod.map F id +
        fun p => (D p : EReal) := by
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Pi.add_apply,
      ← EReal.coe_add, D]
    congr 1
    ring
  rw [clarkeDirDeriv_def, key, EReal.limsup_add_of_right_tendsto hD (.inr (EReal.coe_ne_top 0))
    (.inr (EReal.coe_ne_bot 0)), EReal.coe_zero, add_zero, limsup_comp, prod_map_left]

/-- *The chain rule for Clarke's derivative*: for {lean}`F` strictly differentiable at {lean}`x`
with derivative {lean}`A` and {lean}`g` Lipschitz near {lean}`F x`,
$`(g \circ F)^\circ(x; v) \le g^\circ(F(x); A(v))`.
-/
theorem clarkeDirDeriv_comp_le (hF : HasStrictFDerivAt F A x) (hU : U ∈ 𝓝 (F x))
    (hg : LipschitzOnWith K g U) (v : E) :
    clarkeDirDeriv (g ∘ F) x v ≤ clarkeDirDeriv g (F x) (A v) := by
  rw [clarkeDirDeriv_comp_eq_limsup hF hU hg, clarkeDirDeriv_def]
  exact limsup_le_limsup_of_le (prod_mono hF.continuousAt.tendsto le_rfl)

/-- For {lean}`F` strictly differentiable at {lean}`x` with derivative {lean}`A` and mapping
neighbourhoods of {lean}`x` onto neighbourhoods of {lean}`F x`, and {lean}`g` Lipschitz near
{lean}`F x`, $`(g \circ F)^\circ(x; v) = g^\circ(F(x); A(v))`. -/
theorem clarkeDirDeriv_comp_eq (hF : HasStrictFDerivAt F A x) (hmap : map F (𝓝 x) = 𝓝 (F x))
    (hU : U ∈ 𝓝 (F x)) (hg : LipschitzOnWith K g U) (v : E) :
    clarkeDirDeriv (g ∘ F) x v = clarkeDirDeriv g (F x) (A v) := by
  rw [clarkeDirDeriv_comp_eq_limsup hF hU hg, hmap, clarkeDirDeriv_def]

/-- *The chain rule for Clarke's gradient*: for {lean}`F` strictly differentiable at {lean}`x` with
derivative {lean}`A` and {lean}`g` Lipschitz near {lean}`F x`, every generalized gradient of
$`g \circ F` at {lean}`x` is $`\zeta \circ A` for a generalized gradient $`\zeta` of {lean}`g` at
{lean}`F x`. -/
theorem clarkeSubdiff_comp_subset (hF : HasStrictFDerivAt F A x)
    (hg : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (F x), LipschitzOnWith K g U) :
    clarkeSubdiff (g ∘ F) x ⊆ (fun ζ : StrongDual ℝ Y => ζ.comp A) '' clarkeSubdiff g (F x) := by
  obtain ⟨K, U, hU, hgU⟩ := hg
  obtain ⟨φ, hφ, -, hφsmul, hφadd, -⟩ := clarkeDirDeriv_spec hU hgU
  intro ζ hζ
  obtain ⟨ℓ, hℓ, hcomp⟩ := exists_linearMap_le_sublinear_comp_eq (A : E →ₗ[ℝ] Y) φ
    (fun c hc w => hφsmul w c hc.le) hφadd (ζ : E →ₗ[ℝ] ℝ) fun v => by
      rw [← EReal.coe_le_coe_iff, ← hφ]
      exact (hζ v).trans (clarkeDirDeriv_comp_le hF hU hgU v)
  obtain ⟨η, hη, rfl⟩ := exists_mem_clarkeSubdiff_toLinearMap_eq hU hgU (ℓ := ℓ)
    fun w => by rw [hφ]; exact EReal.coe_le_coe_iff.2 (hℓ w)
  exact ⟨η, hη, ContinuousLinearMap.ext fun v => by simpa using LinearMap.congr_fun hcomp v⟩

/-- For {lean}`F` strictly differentiable at {lean}`x` with derivative {lean}`A` and mapping
neighbourhoods of {lean}`x` onto neighbourhoods of {lean}`F x`, and {lean}`g` Lipschitz near
{lean}`F x`, the generalized gradients of $`g \circ F` at {lean}`x` are exactly the $`\zeta \circ A`
for generalized gradients $`\zeta` of {lean}`g` at {lean}`F x`. -/
theorem clarkeSubdiff_comp_eq (hF : HasStrictFDerivAt F A x) (hmap : map F (𝓝 x) = 𝓝 (F x))
    (hg : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (F x), LipschitzOnWith K g U) :
    clarkeSubdiff (g ∘ F) x = (fun ζ : StrongDual ℝ Y => ζ.comp A) '' clarkeSubdiff g (F x) := by
  refine (hF.clarkeSubdiff_comp_subset hg).antisymm ?_
  obtain ⟨K, U, hU, hgU⟩ := hg
  rintro _ ⟨η, hη, rfl⟩ v
  rw [hF.clarkeDirDeriv_comp_eq hmap hU hgU]
  exact hη (A v)

/-- *Clarke's chain rule* (Clarke, Theorem 10.19, p. 202): on Banach spaces, for {lean}`F` strictly
differentiable at {lean}`x` with derivative {lean}`A` and {lean}`g` Lipschitz near {lean}`F x`,
every generalized gradient of $`g \circ F` at {lean}`x` is $`\zeta \circ A` for a generalized
gradient $`\zeta` of {lean}`g` at {lean}`F x`, and every such $`\zeta \circ A` is one when {lean}`A`
is surjective. -/
theorem clarkeSubdiff_comp_subset_and_eq [CompleteSpace E] [CompleteSpace Y]
    (hF : HasStrictFDerivAt F A x) (hg : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (F x), LipschitzOnWith K g U) :
    clarkeSubdiff (g ∘ F) x ⊆ (fun ζ : StrongDual ℝ Y => ζ.comp A) '' clarkeSubdiff g (F x) ∧
      (Function.Surjective A →
        clarkeSubdiff (g ∘ F) x =
          (fun ζ : StrongDual ℝ Y => ζ.comp A) '' clarkeSubdiff g (F x)) :=
  ⟨hF.clarkeSubdiff_comp_subset hg, fun hA =>
    hF.clarkeSubdiff_comp_eq (hF.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hA)) hg⟩

end HasStrictFDerivAt
