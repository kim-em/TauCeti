/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak product rules for symmetric bilinear forms

Let $`B : V \times V \to \mathbb{R}` be a continuous symmetric bilinear form on a real Banach space
$`V`, and let $`u : E \to V` be square integrable on an open set $`\Omega` of a finite-dimensional
space $`E`. Suppose that the $`V^*`-valued function $`x \mapsto B(u(x))` has a weak derivative $`u'`
in a direction $`v`, square integrable on $`\Omega`. This file proves the product rule

$`\partial_v B(u, u) = 2 u'(u)` weakly on $`\Omega`

({forward}`TauCeti.HasWeakLineDerivOn.bilin_self`). Neither $`u` itself nor $`x \mapsto B(u x, u x)`
is assumed to be differentiable in any sense: only the image of $`u` in $`V^*` has a derivative, and
it is paired back with $`u`.

Polarization gives the mixed rule $`\partial_v B(u, w) = u'(w) + w'(u)`
({forward}`TauCeti.HasWeakLineDerivOn.bilin`).

The case of interest is a Gelfand triple $`V \hookrightarrow H \hookrightarrow V^*` given by a
continuous linear map $`\iota : V \to H`, with $`B(x, y) = \langle \iota x, \iota y \rangle`. Then
the rule reads $`\partial_v \|\iota u\|^2 = 2 u'(u)`
({forward}`TauCeti.HasWeakLineDerivOn.norm_sq_of_gelfandDual`). For $`E = \mathbb{R}` and $`v = 1`
this is the identity $`\frac{d}{dt} \|u(t)\|_H^2 = 2 \langle u'(t), u(t) \rangle` for
$`u \in L^2(0, T; V)` with $`u' \in L^2(0, T; V^*)`, the energy identity behind existence and
uniqueness for linear parabolic equations.

If the weak derivative of $`\operatorname{gelfandDual}(\iota) \circ \iota \circ u` is
$`d + \operatorname{gelfandDual}(\iota) \circ g` with $`d \in L^2(\Omega; V^*)` and $`g` only in
$`L^1(\Omega; H)`, the product $`\langle g, \iota u \rangle` need not be integrable. The function
$`N = \sqrt{1 + \|\iota u\|^2}` still has the integrable weak derivative
$`N^{-1} (d(u) + \langle g, \iota u \rangle)`
({forward}`TauCeti.HasWeakLineDerivOn.sqrt_one_add_norm_sq_of_gelfandDual_add`).

## Main declarations

* {forward}`TauCeti.HasWeakLineDerivOn.bilin`: the mixed product rule for two functions.
* {forward}`TauCeti.HasWeakLineDerivOn.bilin_self`: the weak product rule
  $`\partial_v B(u, u) = 2 u'(u)`.
* {forward}`TauCeti.HasWeakLineDerivOn.norm_sq_of_gelfandDual`: its Gelfand-triple form
  $`\partial_v \|\iota u\|^2 = 2 u'(u)`.
* {forward}`TauCeti.HasWeakLineDerivOn.sqrt_one_add_norm_sq_of_gelfandDual_add`: the weak derivative
  of $`\sqrt{1 + \|\iota u\|^2}` when that of
  $`\operatorname{gelfandDual}(\iota) \circ \iota \circ u` lies in
  $`L^2(\Omega; V^*) + L^1(\Omega; H)`, with
  {forward}`TauCeti.integrable_inv_sqrt_one_add_norm_sq_mul_add_inner` for its integrability.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.9.2, Theorem 3.
* E. Zeidler, _Nonlinear Functional Analysis and its Applications II/A_, Chapter 23.
-/

public section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped Convolution ContDiff ENNReal Topology InnerProductSpace

namespace TauCeti

variable {E V : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {Ω : Opens E} {v : E}

/-- *The product rule for a mollified quadratic form.* Let {lean}`U` be locally integrable, let the
$`V^*`-valued function {lean}`fun y ↦ B (U y)` have weak derivative {lean}`U'` on {lean}`Ω`, and let
{lean}`ρ` be a smooth compactly supported kernel with
$`x - \operatorname{tsupport}(\rho) \subseteq \Omega`. Then $`g = \rho \star U` satisfies
$`\partial_v B(g, g) = 2 (\rho \star U')(g)` at {lean}`x`. -/
private theorem hasLineDerivAt_bilin_self_convolution {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.flip = B)
    {U : E → V} {U' : E → StrongDual ℝ V} (hind : HasWeakLineDerivOn μ Ω (fun y ↦ B (U y)) U' v)
    (hU : LocallyIntegrable U μ) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    {x : E} (hx : ∀ y ∈ tsupport ρ, x - y ∈ Ω) :
    HasLineDerivAt ℝ
      (fun y ↦ B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y))
      (2 * (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') x
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)) x v := by
  have hkx := hind.convolution_eq_apply_fderiv_convolution hU hρ hρc hx
  set g := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U
  have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hρc.contDiff_convolution_left _ (hρ.of_le (by simp)) hU :
      ContDiff ℝ 1 g).differentiable one_ne_zero x).hasFDerivAt
  convert (B.hasFDerivAt_of_bilinear hgd hgd).hasLineDerivAt v using 1
  have hsymm : B (g x) (fderiv ℝ g x v) = B (fderiv ℝ g x v) (g x) := by
    rw [← ContinuousLinearMap.flip_apply B, hB]
  simp [hkx, hsymm, two_mul]

/-- *The mollified quadratic form is weakly differentiable on a subdomain.* Let {lean}`U` be locally
integrable and {lean}`U'` locally integrable, let {lean}`fun y ↦ B (U y)` have weak derivative
{lean}`U'` on {lean}`Ω`, and let {lean}`ρ` be a normalized bump kernel with
$`x - \operatorname{tsupport}(\rho) \subseteq \Omega` for every $`x \in W`. Then
$`y \mapsto B(g(y))(g(y))` has weak derivative $`2 (\rho \star U')(g)` on {lean}`W`, where
$`g = \rho \star U`. -/
private theorem hasWeakLineDerivOn_bilin_self_convolution {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : B.flip = B) {U : E → V} {U' : E → StrongDual ℝ V}
    (hind : HasWeakLineDerivOn μ Ω (fun y ↦ B (U y)) U' v)
    (hUloc : LocallyIntegrable U μ) (hU'loc : LocallyIntegrable U' μ) {W : Opens E}
    {ρ : ContDiffBump (0 : E)}
    (hsupp : ∀ x ∈ (W : Set E), ∀ y ∈ tsupport (ρ.normed μ), x - y ∈ Ω) :
    HasWeakLineDerivOn μ W
      (fun y ↦ B ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)
        ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y))
      (fun y ↦ 2 * (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') y
        ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)) v := by
  have hgc : Continuous (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hUloc
  have hkc : Continuous (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hU'loc
  refine hasWeakLineDerivOn_of_hasLineDerivAt ?_ ?_ fun x hx ↦
    hasLineDerivAt_bilin_self_convolution hB hind hUloc ρ.contDiff_normed
      ρ.hasCompactSupport_normed (hsupp x hx)
  · exact (B.continuous₂.comp (hgc.prodMk hgc)).locallyIntegrable.locallyIntegrableOn _
  · exact (continuous_const.mul ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp
      (hkc.prodMk hgc))).locallyIntegrable.locallyIntegrableOn _

/-- *The weak product rule for a quadratic form.* Let {lean}`B` be a continuous symmetric bilinear
form on {lean}`V`, and let $`u \in L^2(\Omega; V)`. If the $`V^*`-valued function
$`x \mapsto B(u(x))` has weak derivative $`u' \in L^2(\Omega; V^*)` in the direction {lean}`v` on
{lean}`Ω`, then {lean}`fun x ↦ B (u x) (u x)` has weak derivative $`x \mapsto 2 u'(x)(u x)` in the
direction {lean}`v` on {lean}`Ω`. -/
theorem HasWeakLineDerivOn.bilin_self {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.flip = B) {u : E → V}
    {u' : E → StrongDual ℝ V} (h : HasWeakLineDerivOn μ Ω (fun x ↦ B (u x)) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ B (u x) (u x)) (fun x ↦ 2 * u' x (u x)) v := by
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  -- Extend `u` and `u'` by zero; the extensions are `L²` on the whole space.
  set U : E → V := (Ω : Set E).indicator u
  set U' : E → StrongDual ℝ V := (Ω : Set E).indicator u'
  have hU : MemLp U 2 μ := (memLp_indicator_iff_restrict (f := u) hΩm).2 hu
  have hU' : MemLp U' 2 μ := (memLp_indicator_iff_restrict (f := u') hΩm).2 hu'
  have hUloc : LocallyIntegrable U μ := hU.locallyIntegrable one_le_two
  have hU'loc : LocallyIntegrable U' μ := hU'.locallyIntegrable one_le_two
  have hBU : (fun x ↦ B (U x)) = (Ω : Set E).indicator fun x ↦ B (u x) := by
    ext1 x
    by_cases hx : x ∈ (Ω : Set E) <;> simp [U, hx]
  have hind : HasWeakLineDerivOn μ Ω (fun x ↦ B (U x)) U' v := by
    rw [hBU]
    exact h.indicator
  -- The limits are integrable on `Ω`.
  have hlim : IntegrableOn (fun x ↦ B (u x) (u x)) Ω μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hu hu)
  have hlim' : IntegrableOn (fun x ↦ 2 * u' x (u x)) Ω μ :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1
      hu' hu)).const_mul 2
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hWΩ' : (W : Set E) ⊆ Ω := subset_closure.trans hWΩ
  have hWμ : μ (W : Set E) < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  obtain ⟨φ, hφ, hsupp⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hWc (Ω.isOpen.mem_nhdsSet.2 hWΩ)
  -- Each mollified quadratic form has its classical derivative as weak derivative on `W`.
  set g : ℕ → E → V := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U
  set k : ℕ → E → StrongDual ℝ V := fun n ↦
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U'
  have hweak (n : ℕ) : HasWeakLineDerivOn μ W (fun y ↦ B (g n y) (g n y))
      (fun y ↦ 2 * k n y (g n y)) v :=
    hasWeakLineDerivOn_bilin_self_convolution hB hind hUloc hU'loc
      (fun x hx ↦ hsupp n x (subset_closure hx))
  -- The mollifications converge in `L²`, so the forms and their derivatives converge in `L¹(W)`.
  have hgLp (n : ℕ) : normedBumpLp ENNReal.ofNat_ne_top (φ n) μ (hU.toLp U) =ᵐ[μ] g n :=
    normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hU
  have hkLp (n : ℕ) : normedBumpLp ENNReal.ofNat_ne_top (φ n) μ (hU'.toLp U') =ᵐ[μ] k n :=
    normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hU'
  have hgt := tendsto_normedBumpLp (mu := μ) ENNReal.ofNat_ne_top hφ (hU.toLp U)
  have hkt := tendsto_normedBumpLp (mu := μ) ENNReal.ofNat_ne_top hφ (hU'.toLp U')
  have hext := hU.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hext' := hU'.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hlim.mono_set hWΩ').locallyIntegrableOn (hlim'.mono_set hWΩ').locallyIntegrableOn hweak
    (tendsto_setLIntegral_enorm_bilin_sub (r := 1) B hWμ hgt hgt hgLp hext hgLp hext) ?_
  refine (tendsto_setLIntegral_enorm_bilin_sub (r := 1)
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (StrongDual ℝ V)) hWμ hkt hgt hkLp hext' hgLp hext).congr
    fun n ↦ ?_
  simp

/-- *The mixed weak product rule for a symmetric bilinear form.* For square-integrable {lean}`u` and
{lean}`w`, if $`B u` and $`B w` have square-integrable weak derivatives {lean}`u'` and {lean}`w'`,
then $`B(u, w)` has weak derivative $`u'(w) + w'(u)`. Only the dual-valued images need to be weakly
differentiable. -/
theorem HasWeakLineDerivOn.bilin {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.flip = B)
    {u w : E → V} {u' w' : E → StrongDual ℝ V}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ B (u x)) u' v)
    (hw : HasWeakLineDerivOn μ Ω (fun x ↦ B (w x)) w' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω))
    (hwL : MemLp w 2 (μ.restrict Ω)) (hw' : MemLp w' 2 (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ B (u x) (w x))
      (fun x ↦ u' x (w x) + w' x (u x)) v := by
  have hsum : HasWeakLineDerivOn μ Ω (fun x ↦ B ((u + w) x)) (u' + w') v := by
    exact (h.add hw).congr_ae (.of_forall fun x ↦ (map_add B (u x) (w x)).symm)
  have huws : MemLp (u + w) 2 (μ.restrict Ω) := hu.add hwL
  have huws' : MemLp (u' + w') 2 (μ.restrict Ω) := MemLp.add (ε := StrongDual ℝ V) hu' hw'
  have hsum_prod := HasWeakLineDerivOn.bilin_self (μ := μ) (Ω := Ω) (v := v)
    (B := B) (u := u + w) (u' := u' + w') hB hsum huws huws'
  have hu_prod := HasWeakLineDerivOn.bilin_self (B := B) (u := u) (u' := u') hB h hu hu'
  have hw_prod := HasWeakLineDerivOn.bilin_self (B := B) (u := w) (u' := w') hB hw hwL hw'
  have hpolar := ((hsum_prod.sub hu_prod).sub hw_prod).const_smul (1 / 2 : ℝ)
  have hsymm (x : E) : B (w x) (u x) = B (u x) (w x) := by
    rw [← ContinuousLinearMap.flip_apply, hB]
  refine (hpolar.congr_ae (.of_forall fun x ↦ ?_)).congr_ae_deriv (.of_forall fun x ↦ ?_)
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, map_add,
      add_apply, hsymm]
    ring
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
      add_apply, map_add]
    ring

/-- *The weak derivative of $`\|\iota u\|^2` in a Gelfand triple.* Let {lean}`ι : V →L[ℝ] H` and
$`u \in L^2(\Omega; V)`. If the $`V^*`-valued function {lean}`fun x ↦ ι.gelfandDual (ι (u x))`, that
is {lean}`u` viewed in $`V^*` through $`V \to H \to V^*`, has weak derivative
$`u' \in L^2(\Omega; V^*)` in the direction {lean}`v` on {lean}`Ω`, then
$`x \mapsto \|\iota(u(x))\|^2` has weak derivative $`x \mapsto 2 u'(x)(u x)` in the direction
{lean}`v` on {lean}`Ω`. -/
theorem HasWeakLineDerivOn.norm_sq_of_gelfandDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {u : E → V} {u' : E → StrongDual ℝ V}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι (u x))) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ ‖ι (u x)‖ ^ 2) (fun x ↦ 2 * u' x (u x)) v := by
  simpa using HasWeakLineDerivOn.bilin_self (B := ι.gelfandDual.comp ι)
    ι.flip_gelfandDual_comp h hu hu'

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [CompleteSpace V] in
/-- A weak derivative of the image of {lean}`f` in $`V^*` under {lean}`ι.gelfandDual` is one of its
image under {lean}`(ι.comp (ContinuousLinearMap.id ℝ V)).gelfandDual`. This is the form in which the
case $`V_0 = V` of the statements with derivatives tested on a subspace $`V_0 \to V` takes its
hypothesis. -/
theorem HasWeakLineDerivOn.gelfandDual_comp_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {f : E → H} {u' : E → StrongDual ℝ V}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (f x)) u' v) :
    HasWeakLineDerivOn μ Ω
      (fun x ↦ (ι.comp (ContinuousLinearMap.id ℝ V)).gelfandDual (f x)) u' v := by
  simpa only [ContinuousLinearMap.comp_id] using h

/-- The factor $`1 / \sqrt{1 + \|q\|^2}` makes the product of an integrable {lean}`z` and an
arbitrary measurable {lean}`q` integrable, since $`\|q\| \le \sqrt{1 + \|q\|^2}`. This is the
integrability of the weak derivative in
{forward}`TauCeti.HasWeakLineDerivOn.sqrt_one_add_norm_sq_of_gelfandDual_add`. -/
theorem integrable_inv_sqrt_one_add_norm_sq_mul_add_inner {α H : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : α → ℝ} {z q : α → H}
    (hp : Integrable p ν) (hz : Integrable z ν) (hq : AEStronglyMeasurable q ν) :
    Integrable (fun t ↦ (√(1 + ‖q t‖ ^ 2))⁻¹ * (p t + ⟪z t, q t⟫_ℝ)) ν := by
  refine (hp.norm.add hz.norm).mono'
    ((continuous_inv_sqrt_one_add_norm_sq.comp_aestronglyMeasurable hq).mul
      (hp.1.add (hz.1.inner hq))) (.of_forall fun t ↦ ?_)
  have h₁ := Real.one_le_sqrt_one_add_sq ‖q t‖
  have h₂ := norm_le_sqrt_one_add_norm_sq (q t)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  calc ‖p t + ⟪z t, q t⟫_ℝ‖ ≤ ‖p t‖ + ‖z t‖ * ‖q t‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_inner_le_norm _ _) _)
    _ ≤ √(1 + ‖q t‖ ^ 2) * ‖p t‖ + √(1 + ‖q t‖ ^ 2) * ‖z t‖ := by
        rw [mul_comm ‖z t‖]
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg _) h₁
    _ = √(1 + ‖q t‖ ^ 2) * (‖p t‖ + ‖z t‖) := (mul_add _ _ _).symm

/-- If $`p_n \to p` and $`z_n \to z` in $`L^1` and $`q_n \to q` almost everywhere, then
$`(p_n + \langle z_n, q_n \rangle) / \sqrt{1 + \|q_n\|^2}` converges in $`L^1`: the factors
$`1 / \sqrt{1 + \|q_n\|^2}` and $`q_n / \sqrt{1 + \|q_n\|^2}` are bounded by $`1`. -/
private theorem tendsto_lintegral_enorm_inv_sqrt_mul_add_sub {α H : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℕ → α → ℝ} {p₀ : α → ℝ}
    {z q : ℕ → α → H} {z₀ q₀ : α → H} (hq : ∀ n, AEStronglyMeasurable (q n) ν)
    (hlim : ∀ᵐ t ∂ν, Tendsto (fun n ↦ q n t) atTop (𝓝 (q₀ t)))
    (hp : ∀ n, AEStronglyMeasurable (p n) ν) (hp₀ : Integrable p₀ ν) (hz₀ : Integrable z₀ ν)
    (hpt : Tendsto (fun n ↦ ∫⁻ t, ‖p n t - p₀ t‖ₑ ∂ν) atTop (𝓝 0))
    (hzt : Tendsto (fun n ↦ ∫⁻ t, ‖z n t - z₀ t‖ₑ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ t, ‖(√(1 + ‖q n t‖ ^ 2))⁻¹ * (p n t + ⟪z n t, q n t⟫_ℝ) -
      (√(1 + ‖q₀ t‖ ^ 2))⁻¹ * (p₀ t + ⟪z₀ t, q₀ t⟫_ℝ)‖ₑ ∂ν) atTop (𝓝 0) := by
  have hψ := continuous_inv_sqrt_one_add_norm_sq (E := H)
  have hκ : Continuous fun x : H ↦ (√(1 + ‖x‖ ^ 2))⁻¹ • x := hψ.smul continuous_id
  have hψ₁ (x : H) : ‖(√(1 + ‖x‖ ^ 2))⁻¹‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt_one_add_sq _)
  have hκ₁ (x : H) : ‖(√(1 + ‖x‖ ^ 2))⁻¹ • x‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
    exact norm_le_sqrt_one_add_norm_sq x
  have h₁ := tendsto_lintegral_enorm_smul_sub (c := fun n t ↦ (√(1 + ‖q n t‖ ^ 2))⁻¹)
    (fun n ↦ hψ.comp_aestronglyMeasurable (hq n)) hp₀.1 (fun n ↦ .of_forall fun t ↦ hψ₁ (q n t))
    (hlim.mono fun t ht ↦ (hψ.tendsto _).comp ht) hp₀.2.ne hpt
  have h₂ : Tendsto (fun n ↦ ∫⁻ t, ‖⟪z n t, (√(1 + ‖q n t‖ ^ 2))⁻¹ • q n t⟫_ℝ -
      ⟪z₀ t, (√(1 + ‖q₀ t‖ ^ 2))⁻¹ • q₀ t⟫_ℝ‖ₑ ∂ν) atTop (𝓝 0) := by
    refine tendsto_lintegral_zero_of_le_enorm_sub_mul_add
      (c := fun n t ↦ (√(1 + ‖q n t‖ ^ 2))⁻¹ • q n t)
      (fun n ↦ hκ.comp_aestronglyMeasurable (hq n)) hz₀.1 (fun n ↦ .of_forall fun t ↦ hκ₁ (q n t))
      (hlim.mono fun t ht ↦ (hκ.tendsto _).comp ht) hz₀.2.ne hzt fun n ↦ .of_forall fun t ↦ ?_
    have hsplit (x x₀ y y₀ : H) : ⟪x, y⟫_ℝ - ⟪x₀, y₀⟫_ℝ = ⟪x₀, y - y₀⟫_ℝ + ⟪x - x₀, y⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left]
      ring
    rw [hsplit]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (eNorm_inner_le_eNorm _ _).trans_eq (mul_comm _ _)
    · rw [mul_comm]
      exact (eNorm_inner_le_eNorm _ _).trans (mul_le_mul_right (eNorm_le_coe.2 (hκ₁ _)) _)
  refine tendsto_lintegral_zero_of_le_add (.of_forall fun n ↦ .of_forall fun t ↦ ?_)
    (.of_forall fun n ↦ ?_) h₁ h₂
  · simp only [Pi.add_apply, smul_eq_mul, inner_smul_right, mul_add, add_sub_add_comm]
    exact eNorm_add_le _ _
  · exact (((hψ.comp_aestronglyMeasurable (hq n)).smul (hp n)).sub
      ((hψ.comp_aestronglyMeasurable
        (aestronglyMeasurable_of_tendsto_ae atTop hq hlim)).smul hp₀.1)).eNorm

/-- *The mollified $`\sqrt{1 + \|\iota u\|^2}` is weakly differentiable on a subdomain.* This is
{forward}`TauCeti.HasWeakLineDerivOn.sqrt_one_add_norm_sq_of_gelfandDual_add` for the mollifications
by a normalized bump kernel {lean}`ρ` with $`x - \operatorname{tsupport}(\rho) \subseteq \Omega` for
every $`x \in W`. -/
private theorem hasWeakLineDerivOn_sqrt_one_add_norm_sq_convolution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : V →L[ℝ] H} {U : E → V}
    {D : E → StrongDual ℝ V} {G : E → H}
    (hind : HasWeakLineDerivOn μ Ω (fun y ↦ ι.gelfandDual (ι (U y)))
      (fun y ↦ D y + ι.gelfandDual (G y)) v)
    (hU : LocallyIntegrable U μ) (hD : LocallyIntegrable D μ) (hG : LocallyIntegrable G μ)
    {W : Opens E} {ρ : ContDiffBump (0 : E)}
    (hsupp : ∀ x ∈ (W : Set E), ∀ y ∈ tsupport (ρ.normed μ), x - y ∈ Ω) :
    HasWeakLineDerivOn μ W
      (fun y ↦ √(1 + ‖ι ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)‖ ^ 2))
      (fun y ↦ (√(1 + ‖ι ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)‖ ^ 2))⁻¹ *
        ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] D) y
          ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y) +
        ⟪(ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G) y,
          ι ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)⟫_ℝ)) v := by
  have hρ := ρ.hasCompactSupport_normed (μ := μ)
  have hgc := hρ.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hU
  have hDc := hρ.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hD
  have hGc := hρ.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hG
  have hN : Continuous fun y ↦
      √(1 + ‖ι ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)‖ ^ 2) := by fun_prop
  refine hasWeakLineDerivOn_of_hasLineDerivAt (hN.locallyIntegrable.locallyIntegrableOn _)
    (((hN.inv₀ fun y ↦ by positivity).mul ((hDc.clm_apply hgc).add
      (hGc.inner (ι.continuous.comp hgc)))).locallyIntegrable.locallyIntegrableOn _)
    fun x hx ↦ ?_
  -- Mollification commutes with `ι.gelfandDual` and with sums.
  have hconv : (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      fun y ↦ D y + ι.gelfandDual (G y)) x =
      (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] D) x +
        ι.gelfandDual ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G) x) :=
    ι.gelfandDual.convolution_lsmul_add_comp_comm
      (hρ.convolutionExists_left _ ρ.continuous_normed hD x)
      (hρ.convolutionExists_left _ ρ.continuous_normed hG x)
  have h := hasLineDerivAt_bilin_self_convolution (B := ι.gelfandDual.comp ι)
    ι.flip_gelfandDual_comp hind hU ρ.contDiff_normed ρ.hasCompactSupport_normed (hsupp x hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    real_inner_self_eq_norm_sq, hconv, add_apply] at h
  rw [HasLineDerivAt] at h ⊢
  convert (h.const_add 1).sqrt (by positivity) using 1
  simp only [zero_smul, add_zero]
  field_simp

/-- The case of {forward}`TauCeti.HasWeakLineDerivOn.sqrt_one_add_norm_sq_of_gelfandDual_add` in
which the functions are integrable on the whole space, on an open set with compact closure in
{lean}`Ω`. -/
private theorem hasWeakLineDerivOn_sqrt_one_add_norm_sq_of_isCompact_closure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : V →L[ℝ] H} {u : E → V}
    {d : E → StrongDual ℝ V} {g : E → H}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι (u x)))
      (fun x ↦ d x + ι.gelfandDual (g x)) v)
    (hu : MemLp u 2 μ) (hd : MemLp d 2 μ) (hg : Integrable g μ) {W : Opens E}
    (hWc : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    HasWeakLineDerivOn μ W (fun x ↦ √(1 + ‖ι (u x)‖ ^ 2))
      (fun x ↦ (√(1 + ‖ι (u x)‖ ^ 2))⁻¹ * (d x (u x) + ⟪g x, ι (u x)⟫_ℝ)) v := by
  have hWμ : μ (W : Set E) < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  have : IsFiniteMeasure (μ.restrict (W : Set E)) := isFiniteMeasure_restrict.2 hWμ.ne
  have huloc := hu.locallyIntegrable one_le_two
  have hdloc := hd.locallyIntegrable one_le_two
  have hιu : MemLp (fun x ↦ ι (u x)) 2 (μ.restrict W) := ι.comp_memLp' (hu.restrict W)
  obtain ⟨φ, hφ, hsupp⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hWc (Ω.isOpen.mem_nhdsSet.2 hWΩ)
  set x : ℕ → E → V := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  set y : ℕ → E → StrongDual ℝ V := fun n ↦
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] d
  have hxc (n : ℕ) : Continuous (x n) := (φ n).hasCompactSupport_normed.continuous_convolution_left
    _ (φ n).continuous_normed huloc
  have hyc (n : ℕ) : Continuous (y n) := (φ n).hasCompactSupport_normed.continuous_convolution_left
    _ (φ n).continuous_normed hdloc
  have hιx (n : ℕ) : AEStronglyMeasurable (fun t ↦ ι (x n t)) (μ.restrict W) :=
    (ι.continuous.comp (hxc n)).aestronglyMeasurable
  -- Along a subsequence, `ι` of the mollifications of `u` converges almost everywhere on `W`.
  have hxL : Tendsto (fun n ↦ ∫⁻ t in W, ‖ι (x n t) - ι (u t)‖ₑ ∂μ) atTop (𝓝 0) := by
    refine ι.lipschitzWith.tendsto_lintegral_enorm_comp_sub ?_
    simpa using tendsto_setLIntegral_enorm_normed_convolution_indicator_sub (U := univ) hφ
      (by simpa using huloc) hWc (subset_univ _)
  obtain ⟨ns, hns, hae⟩ :=
    exists_subseq_ae_tendsto_of_tendsto_lintegral_enorm_sub hιx hιu.aestronglyMeasurable hxL
  have hdx := (ContinuousLinearMap.tendsto_setLIntegral_enorm_bilin_normedBump_sub (r := 1)
    (.id ℝ (StrongDual ℝ V)) ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hd hu hφ hWμ
    (ae_restrict_of_ae hd.coeFn_toLp) (ae_restrict_of_ae hu.coeFn_toLp)).comp hns.tendsto_atTop
  have hgz := (tendsto_setLIntegral_enorm_normed_convolution_indicator_sub (U := univ) hφ
    (by simpa using hg.locallyIntegrable) hWc (subset_univ _)).comp hns.tendsto_atTop
  simp only [indicator_univ] at hgz
  have hN := lipschitzWith_sqrt_one_add_norm_sq (E := H)
  -- The classical identities for the mollifications pass to the limit in `L¹(W)`.
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1
      ((hN.comp_memLp_of_isFiniteMeasure hιu).mono_exponent one_le_two)))
    (IntegrableOn.locallyIntegrableOn (integrable_inv_sqrt_one_add_norm_sq_mul_add_inner
      ((hd.restrict W).integrable_apply (hu.restrict W)) hg.integrableOn hιu.aestronglyMeasurable))
    (fun n ↦ hasWeakLineDerivOn_sqrt_one_add_norm_sq_convolution h huloc hdloc
      hg.locallyIntegrable (fun x hx ↦ hsupp (ns n) x (subset_closure hx)))
    (hN.tendsto_lintegral_enorm_comp_sub (hxL.comp hns.tendsto_atTop))
    (tendsto_lintegral_enorm_inv_sqrt_mul_add_sub (fun n ↦ hιx (ns n)) hae
      (fun n ↦ ((hyc (ns n)).clm_apply (hxc (ns n))).aestronglyMeasurable)
      ((hd.restrict W).integrable_apply (hu.restrict W)) hg.integrableOn hdx hgz)

/-- *The weak derivative of $`\sqrt{1 + \|\iota u\|^2}` in a Gelfand triple.* Let
{lean}`ι : V →L[ℝ] H` with {lean}`H` a Hilbert space, and let $`u \in L^2(\Omega; V)`. Suppose that
{lean}`fun x ↦ ι.gelfandDual (ι (u x))` has weak derivative {lean}`d + ι.gelfandDual ∘ g` in the
direction {lean}`v` on {lean}`Ω`, with $`d \in L^2(\Omega; V^*)` and $`g \in L^1(\Omega; H)`. Then
$`N = \sqrt{1 + \|\iota u\|^2}` has weak derivative $`N^{-1} (d(u) + \langle g, \iota u \rangle)`.

No bound on $`\iota u` is assumed. Without the factor $`N^{-1}`, the product
$`\langle g, \iota u \rangle` need not be integrable, but $`N^{-1} \langle g, \iota u \rangle`
always is, since $`\|\iota u\| \le N`. On an interval it follows that $`N`, and with it $`\iota u`,
is bounded. -/
theorem HasWeakLineDerivOn.sqrt_one_add_norm_sq_of_gelfandDual_add {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : V →L[ℝ] H} {u : E → V}
    {d : E → StrongDual ℝ V} {g : E → H}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι (u x)))
      (fun x ↦ d x + ι.gelfandDual (g x)) v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hd : MemLp d 2 (μ.restrict Ω)) (hg : IntegrableOn g Ω μ) :
    HasWeakLineDerivOn μ Ω (fun x ↦ √(1 + ‖ι (u x)‖ ^ 2))
      (fun x ↦ (√(1 + ‖ι (u x)‖ ^ 2))⁻¹ * (d x (u x) + ⟪g x, ι (u x)⟫_ℝ)) v := by
  -- Extend `u`, `d` and `g` by zero, and work on open sets `W` with compact closure in `Ω`.
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  have hind : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι ((Ω : Set E).indicator u x)))
      (fun x ↦ (Ω : Set E).indicator d x + ι.gelfandDual ((Ω : Set E).indicator g x)) v := by
    refine (h.congr_ae ?_).congr_ae_deriv ?_ <;>
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      simp [hx]
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hW := hasWeakLineDerivOn_sqrt_one_add_norm_sq_of_isCompact_closure hind
    ((memLp_indicator_iff_restrict hΩm).2 hu) ((memLp_indicator_iff_restrict hΩm).2 hd)
    ((integrable_indicator_iff₀ hΩm).2 hg) hWc hWΩ
  refine (hW.congr_ae ?_).congr_ae_deriv ?_ <;>
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    simp [show x ∈ (Ω : Set E) from hWΩ (subset_closure hx)]

end TauCeti
