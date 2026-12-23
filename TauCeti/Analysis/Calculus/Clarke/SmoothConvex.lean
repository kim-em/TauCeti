/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.Calculus.Clarke.Basic
public import TauCeti.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Clarke's generalized gradient of smooth and of convex functions

Clarke's generalized directional derivative $`f^\circ(x; v)` is an upper limit over the base points
$`y \to x` and the steps $`t \downarrow 0`; restricting to the base point $`y = x` gives a smaller
upper limit. Hence a one-sided derivative $`d` of $`f` at $`x` in the direction $`v` satisfies
$`d \le f^\circ(x; v)`, and a Fréchet derivative $`f'` of $`f` at $`x` is a generalized gradient,
with no Lipschitz hypothesis. If $`f` is strictly differentiable at $`x`, the difference quotients
converge to $`f'(v)` as $`(y, t) \to (x, 0^+)`, so $`f^\circ(x; v) = f'(v)` and $`f'` is the only
generalized gradient (F. Clarke, _Functional Analysis, Calculus of Variations and Optimal Control_,
GTM 264, Springer 2013, Exercise 10.4 and Theorem 10.8, pp. 196-197).

For a real convex function $`f` continuous at $`x`, $`f^\circ(x; v)` is the one-sided directional
derivative {name}`TauCeti.dirDeriv`, and Clarke's generalized gradient is the convex subdifferential
(Clarke, Theorem 10.8, p. 197). The proof is Clarke's: the convex difference quotient
$`(f (y + t \cdot v) - f y) / t` is nondecreasing in $`t > 0`, and $`f` is continuous everywhere, so
the quotient at a fixed step $`s` is continuous in $`y`; a quotient at $`x` below a bound $`c` stays
below $`c` for every $`y` near $`x` and every $`t \in (0, s]`.

## Main results

* {forward}`TauCeti.limsup_slope_le_clarkeDirDeriv`: the upper limit of the difference quotients at
  $`x` is at most $`f^\circ(x; v)`.
* {forward}`TauCeti.le_clarkeDirDeriv_of_tendsto`, {forward}`HasLineDerivAt.le_clarkeDirDeriv`: a
  limit of the difference quotients at $`x` is at most $`f^\circ(x; v)`.
* {forward}`TauCeti.mem_clarkeSubdiff_of_forall_hasLineDerivAt`,
  {forward}`HasFDerivAt.mem_clarkeSubdiff`: a Gâteaux derivative, in particular a Fréchet
  derivative, is a generalized gradient.
* {forward}`HasStrictFDerivAt.tendsto_inv_smul_clarke_slope`,
  {forward}`HasStrictFDerivAt.tendsto_clarke_slope`: for a strict derivative $`A`, the difference
  quotients tend to $`A(v)` as $`(y, t) \to (x, 0^+)`.
* {forward}`HasStrictFDerivAt.clarkeDirDeriv_eq`, {forward}`HasStrictFDerivAt.clarkeSubdiff_eq`: for
  a strict derivative $`f'`, $`f^\circ(x; v) = f'(v)` and the generalized gradient is $`\{f'\}`.
* {forward}`TauCeti.mem_clarkeSubdiff_of_hasFDerivAt_and_eq_of_hasStrictFDerivAt`: both statements.
* {forward}`ConvexOn.clarkeDirDeriv_eq_dirDeriv`,
  {forward}`ConvexOn.clarkeSubdiff_eq_subdifferential`: for a convex function continuous at $`x`,
  $`f^\circ(x; \cdot)` is the directional derivative and the generalized gradient is the convex
  subdifferential.
* {forward}`TauCeti.clarkeSubdiff_eq_subdifferential_of_convexOn`: both statements.
-/

public section

noncomputable section

open Filter Topology Set

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f : E → ℝ} {x v : E}

/-- The upper limit of the difference quotients $`(f (x + t \cdot v) - f x) / t` as
$`t \downarrow 0` is at most Clarke's generalized directional derivative $`f^\circ(x; v)`. -/
theorem TauCeti.limsup_slope_le_clarkeDirDeriv :
    limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0) ≤
      TauCeti.clarkeDirDeriv f x v := by
  have hφ : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  rw [TauCeti.clarkeDirDeriv_def]
  exact hφ.limsup_comp_le_limsup
    (u := fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))

/-- A limit {lean}`d` of the difference quotients $`(f (x + t \cdot v) - f x) / t` as
$`t \downarrow 0` is at most Clarke's generalized directional derivative $`f^\circ(x; v)`. -/
theorem TauCeti.le_clarkeDirDeriv_of_tendsto {d : EReal}
    (h : Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0) (𝓝 d)) :
    d ≤ TauCeti.clarkeDirDeriv f x v :=
  h.limsup_eq ▸ TauCeti.limsup_slope_le_clarkeDirDeriv

/-- A line derivative {lean}`d` of {lean}`f` at {lean}`x` in the direction {lean}`v` is at most
Clarke's generalized directional derivative $`f^\circ(x; v)`. -/
theorem HasLineDerivAt.le_clarkeDirDeriv {d : ℝ} (h : HasLineDerivAt ℝ f d x v) :
    (d : EReal) ≤ TauCeti.clarkeDirDeriv f x v :=
  TauCeti.le_clarkeDirDeriv_of_tendsto <| (continuous_coe_real_ereal.tendsto d).comp <|
    h.tendsto_slope_zero_right.congr fun t ↦ by rw [smul_eq_mul, div_eq_inv_mul]

/-- A Gâteaux derivative is a generalized gradient: if {lean}`f` has line derivative {lean}`f' v` at
{lean}`x` in every direction {lean}`v`, then $`f' \in \partial f(x)`. No Lipschitz hypothesis is
needed. -/
theorem TauCeti.mem_clarkeSubdiff_of_forall_hasLineDerivAt {f' : StrongDual ℝ E}
    (h : ∀ v, HasLineDerivAt ℝ f (f' v) x v) : f' ∈ TauCeti.clarkeSubdiff f x :=
  fun v ↦ (h v).le_clarkeDirDeriv

end TopologicalVectorSpace

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
  {f' : StrongDual ℝ E}

/-- *A Fréchet derivative is a generalized gradient* (Clarke, Exercise 10.4, p. 196). No
Lipschitz hypothesis is needed. -/
theorem HasFDerivAt.mem_clarkeSubdiff (hf : HasFDerivAt f f' x) :
    f' ∈ TauCeti.clarkeSubdiff f x :=
  TauCeti.mem_clarkeSubdiff_of_forall_hasLineDerivAt fun v ↦ hf.hasLineDerivAt v

/-- For {lean}`F` strictly differentiable at {lean}`x` with derivative {lean}`A`, the difference
quotients $`t^{-1} \cdot (F (y + t \cdot v) - F y)` tend to {lean}`A v` as $`y \to x` and
$`t \downarrow 0`.
-/
theorem HasStrictFDerivAt.tendsto_inv_smul_clarke_slope {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : E → Y} {A : E →L[ℝ] Y} (hF : HasStrictFDerivAt F A x) (v : E) :
    Tendsto (fun p : E × ℝ ↦ p.2⁻¹ • (F (p.1 + p.2 • v) - F p.1)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (A v)) := by
  have hψ : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
    refine Tendsto.mono_left ?_ (prod_mono le_rfl nhdsWithin_le_nhds)
    rw [← nhds_prod_eq]
    exact ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
      continuous_fst).tendsto' _ _ (by simp)
  have ho : (fun p : E × ℝ ↦ F (p.1 + p.2 • v) - F p.1 - p.2 • A v) =o[𝓝 x ×ˢ 𝓝[>] (0 : ℝ)]
      fun p ↦ p.2 := by
    refine ((hF.isLittleO.comp_tendsto hψ).congr_left fun p ↦ ?_).trans_isBigO
      (Asymptotics.isBigO_of_le' (c := ‖v‖) _ fun p ↦ ?_)
    · simp [map_smul]
    · simp [norm_smul, mul_comm]
  have hpos : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), p.2 ≠ 0 :=
    (eventually_mem_nhdsWithin.prod_inr (𝓝 x)).mono fun _ hp ↦ (mem_Ioi.1 hp).ne'
  have := ho.tendsto_inv_smul_nhds_zero.const_add (A v)
  rw [add_zero] at this
  refine this.congr' (hpos.mono fun p hp ↦ ?_)
  rw [smul_sub, inv_smul_smul₀ hp]
  abel

/-- For {lean}`f` strictly differentiable at {lean}`x` with derivative {lean}`f'`, the difference
quotients $`(f (y + t \cdot v) - f y) / t` tend to {lean}`f' v` as $`y \to x` and $`t \downarrow 0`.
-/
theorem HasStrictFDerivAt.tendsto_clarke_slope (hf : HasStrictFDerivAt f f' x) (v : E) :
    Tendsto (fun p : E × ℝ ↦ (f (p.1 + p.2 • v) - f p.1) / p.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (f' v)) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using hf.tendsto_inv_smul_clarke_slope v

/-- For {lean}`f` strictly differentiable at {lean}`x` with derivative {lean}`f'`, Clarke's
generalized directional derivative is $`f^\circ(x; v) = f'(v)` (Clarke, Theorem 10.8, p. 197). -/
theorem HasStrictFDerivAt.clarkeDirDeriv_eq (hf : HasStrictFDerivAt f f' x) (v : E) :
    TauCeti.clarkeDirDeriv f x v = f' v := by
  rw [TauCeti.clarkeDirDeriv_def]
  exact ((continuous_coe_real_ereal.tendsto _).comp (hf.tendsto_clarke_slope v)).limsup_eq

/-- *The generalized gradient of a strictly differentiable function* is its derivative alone
(Clarke, Theorem 10.8, p. 197). -/
theorem HasStrictFDerivAt.clarkeSubdiff_eq (hf : HasStrictFDerivAt f f' x) :
    TauCeti.clarkeSubdiff f x = {f'} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hf.hasFDerivAt.mem_clarkeSubdiff, fun ζ hζ ↦ ?_⟩
  ext v
  have h₁ := hζ v
  have h₂ := hζ (-v)
  rw [hf.clarkeDirDeriv_eq, EReal.coe_le_coe_iff] at h₁ h₂
  rw [map_neg, map_neg, neg_le_neg_iff] at h₂
  exact le_antisymm h₁ h₂

/-- A Fréchet derivative is a generalized gradient, with no Lipschitz hypothesis, and a strict
derivative is the only one (Clarke, Exercise 10.4 and Theorem 10.8, pp. 196-197). -/
theorem TauCeti.mem_clarkeSubdiff_of_hasFDerivAt_and_eq_of_hasStrictFDerivAt :
    (HasFDerivAt f f' x → f' ∈ TauCeti.clarkeSubdiff f x) ∧
      (HasStrictFDerivAt f f' x → TauCeti.clarkeSubdiff f x = {f'}) :=
  ⟨HasFDerivAt.mem_clarkeSubdiff, HasStrictFDerivAt.clarkeSubdiff_eq⟩

/-- *Clarke's derivative of a convex function* continuous at {lean}`x` is its one-sided directional
derivative (Clarke, Theorem 10.8, p. 197). -/
theorem ConvexOn.clarkeDirDeriv_eq_dirDeriv (hf : ConvexOn ℝ univ f) (hc : ContinuousAt f x)
    (v : E) : TauCeti.clarkeDirDeriv f x v = TauCeti.dirDeriv (fun y ↦ (f y : EReal)) x v := by
  set F : E → EReal := fun y ↦ (f y : EReal)
  have hepi : Convex ℝ {p : E × ℝ | F p.1 ≤ p.2} := hf.convex_epigraph_coe
  have hq (y : E) (t : ℝ) : ((t⁻¹ : ℝ) : EReal) * ((f (y + t • v) : EReal) - f y) =
      (((f (y + t • v) - f y) / t : ℝ) : EReal) := by
    rw [← EReal.coe_sub, ← EReal.coe_mul, div_eq_inv_mul]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc' ↦ ?_)
    (TauCeti.le_clarkeDirDeriv_of_tendsto (hf.tendsto_slope_dirDeriv x v))
  -- A quotient at `x` lies below `c`; it stays below `c` near `x` and for smaller steps.
  rw [TauCeti.dirDeriv_def, iInf_lt_iff] at hc'
  obtain ⟨⟨s, hs⟩, hsc⟩ := hc'
  rw [hq] at hsc
  have hcont : Continuous f := continuousOn_univ.1 <|
    ((hf.continuousOn_tfae isOpen_univ univ_nonempty).out 3 2).1
      (⟨x, mem_univ x, hc⟩ : ∃ x₀ ∈ univ, ContinuousAt f x₀)
  have hnear : ∀ᶠ y in 𝓝 x, (((f (y + s • v) - f y) / s : ℝ) : EReal) < c :=
    ((continuous_coe_real_ereal.comp (((hcont.comp (continuous_id.add continuous_const)).sub
      hcont).div_const s)).tendsto x).eventually_lt_const hsc
  rw [TauCeti.clarkeDirDeriv_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hnear.prod_mk (Ioc_mem_nhdsGT hs)] with p ⟨hp, ht⟩
  have := hepi.monotoneOn_ray_slope p.1 v ht.1 (mem_Ioi.2 hs) ht.2
  simp only [F, hq] at this
  exact (this.trans_lt hp).le

/-- *The generalized gradient of a convex function* continuous at {lean}`x` is its convex
subdifferential (Clarke, Theorem 10.8, p. 197). -/
theorem ConvexOn.clarkeSubdiff_eq_subdifferential (hf : ConvexOn ℝ univ f)
    (hc : ContinuousAt f x) :
    TauCeti.clarkeSubdiff f x =
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (f y : EReal)) x := by
  ext ζ
  rw [TauCeti.mem_subdifferential_iff_forall_le_dirDeriv, TauCeti.mem_clarkeSubdiff_iff]
  simp only [hf.clarkeDirDeriv_eq_dirDeriv hc, LinearMap.flip_apply, topDualPairing_apply]

/-- For a real convex function continuous at {lean}`x`, the generalized gradient is the convex
subdifferential and the generalized directional derivative is the directional derivative
(Clarke, Theorem 10.8, p. 197). -/
theorem TauCeti.clarkeSubdiff_eq_subdifferential_of_convexOn (hf : ConvexOn ℝ univ f)
    (hc : ContinuousAt f x) :
    TauCeti.clarkeSubdiff f x =
        TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (f y : EReal)) x ∧
      ∀ v, TauCeti.clarkeDirDeriv f x v = TauCeti.dirDeriv (fun y ↦ (f y : EReal)) x v :=
  ⟨hf.clarkeSubdiff_eq_subdifferential hc, hf.clarkeDirDeriv_eq_dirDeriv hc⟩

end Normed
