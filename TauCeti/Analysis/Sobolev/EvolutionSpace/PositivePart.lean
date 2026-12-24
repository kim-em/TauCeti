/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.UnifTight
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak derivative of truncations in a Gelfand triple over $`L^2`

Let $`\iota`, a continuous $`\mathbb{R}`-linear map from $`V` to $`L^2(\nu)`, be a continuous linear
map from a real Banach space into a real $`L^2` space, so that
$`V \hookrightarrow L^2(\nu) \hookrightarrow V^*` through the Gelfand dual map of $`\iota`. Let
$`k \ge 0`, and suppose that $`V` carries a truncation $`P : V \to V` compatible with the truncation
$`f \mapsto (f - k)^+` of $`L^2(\nu)` ({name}`MeasureTheory.Lp.posPartAbove`),
$`\iota (P w) = (\iota w - k)^+`, which is continuous and does not increase the norm. The model is
$`V = H^1_0(\Omega)` with its value map
{name (scope := "TauCeti.Analysis.Sobolev.W1p.Zero")}`TauCeti.W1p0.valueL` into $`L^2(\Omega)` and
$`P` = {name (scope := "TauCeti.Analysis.Sobolev.W1p.Truncation")}`TauCeti.W1p0.posPartAbove`; at
the level $`k = 0` it is the positive part $`P` =
{name (scope := "TauCeti.Analysis.Sobolev.W1p.Truncation")}`TauCeti.W1p0.posPart`.

Let $`u \in L^2(\Omega'; V)` be indexed by an open set $`\Omega'` of a finite-dimensional space, and
suppose that its image in $`V^*` has a weak derivative $`u' \in L^2(\Omega'; V^*)` in a direction
$`v`. This file proves the chain rule

$`\partial_v \|(\iota u - k)^+\|^2_{L^2(\nu)} = 2 u'(P(u))` weakly on $`\Omega'`

({forward}`TauCeti.HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual`), and its case $`k = 0`
for the positive part ({forward}`TauCeti.HasWeakLineDerivOn.norm_posPart_sq_of_gelfandDual`). For
$`\Omega' \subseteq \mathbb{R}`, $`v = 1` and $`V = H^1_0(\Omega)` it is the identity
$`\frac{d}{dt} \|(u(t) - k)^+\|^2 = 2 \langle u'(t), (u(t) - k)^+ \rangle` for
$`u \in L^2(0, T; H^1_0(\Omega))` with $`u' \in L^2(0, T; H^{-1}(\Omega))`, the truncated
counterpart of the energy identity ({name}`TauCeti.HasWeakLineDerivOn.norm_sq_of_gelfandDual`).
Testing a parabolic equation against $`(u - k)^+` with this identity is how weak maximum principles
for parabolic equations are proved.

## Derivatives tested on a subspace

The chain rule holds more generally when the derivative of $`u` is only known against a smaller
space of test functions, as for a parabolic equation with nonzero values on the lateral boundary.
There $`u(t)` lies in $`V = H^1(\Omega)`, the equation is tested against $`V_0 = H^1_0(\Omega)`, so
that $`u' \in L^2(0, T; H^{-1}(\Omega))` pairs only with $`H^1_0(\Omega)`, and the boundary
condition $`u \le k` on $`\partial\Omega` says that the truncation $`(u(t) - k)^+` lies in
$`H^1_0(\Omega)`. Abstractly, let $`j`, a continuous $`\mathbb{R}`-linear map from $`V_0` to $`V`,
and $`\pi`, a continuous $`\mathbb{R}`-linear map from $`V` to $`V_0`,, such as the inclusion of a
closed subspace of a Hilbert space and the orthogonal projection onto it, and suppose that
$`j(\pi(P(w))) = P(w)`, so that $`P(w)` lies in the image of $`j`, whenever
$`\iota(P(w)) \le \iota(j(w_0))` for some $`w_0 \in V_0`. For $`H^1_0(\Omega) \subseteq H^1(\Omega)`
this is the fact that a function between $`0` and an element of $`H^1_0(\Omega)` lies in
$`H^1_0(\Omega)`
({name (scope := "TauCeti.Analysis.Sobolev.W1p.Truncation")}`TauCeti.W1p.mem_w1p0Submodule_of_nonneg_of_le`).
If the image of $`u` in $`V_0^*` has a weak derivative $`u' \in L^2(\Omega'; V_0^*)` and $`P(u(x))`
lies in the image of $`j` for almost every $`x`, then

$`\partial_v \|(\iota u - k)^+\|^2_{L^2(\nu)} = 2 u'(\pi(P(u)))` weakly on $`\Omega'`

({forward}`TauCeti.HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual_comp`). The case
$`V_0 = V` is the chain rule above.

## The argument

Mollify $`u` in the variable of $`\Omega'`: the mollifications $`g = \rho \star u` are smooth
$`V`-valued, and $`\rho \star u'` is the derivative of $`\iota g` paired through the triple
({name}`TauCeti.HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution`). The map
$`f \mapsto \|(f - k)^+\|^2` is differentiable on $`L^2(\nu)` with derivative
$`2 \langle (f - k)^+, \cdot \rangle` ({name}`MeasureTheory.Lp.hasFDerivAt_norm_posPartAbove_sq`),
and $`(\iota g - k)^+ = \iota (P g)`, so the classical chain rule gives
$`\partial_v \|(\iota g - k)^+\|^2 = 2 (\rho \star u')(\pi(P(g)))` as soon as $`P(g)` lies in the
image of $`j`. It does: $`g(x)` is an average of the values of $`u` against the probability density
$`\rho(x - \cdot)`, so by Jensen's inequality ({name}`MeasureTheory.Lp.posPartAbove_integral_le`)
$`(\iota g(x) - k)^+` lies below the average of the $`(\iota u - k)^+ = \iota (P u)`, which is the
image of an element of $`V_0`. As the kernels shrink, $`g \to u` in $`L^2(\Omega'; V)`. Since $`P`
is continuous and does not increase the norm, Vitali's convergence theorem gives $`P g \to P u` in
$`L^2(\Omega'; V)` as well ({name}`MeasureTheory.tendsto_eLpNorm_comp_sub_comp_of_tendsto`). Both
sides of the mollified chain rule are bilinear expressions in $`P(g)` and $`\rho \star u'`, so they
converge in $`L^1` on relatively compact subdomains, and the weak derivative passes to the limit.

## References

* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier *15* (1965), for truncation in Sobolev spaces.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.9.2, Theorem 3, whose mollification
  proof of the energy identity is adapted here.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Convolution ContDiff ENNReal Topology InnerProductSpace

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {v : E}
  {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  {ι : V →L[ℝ] Lp ℝ 2 ν} {j : V₀ →L[ℝ] V} {π : V →L[ℝ] V₀} {P : V → V} {k : ℝ}

omit [CompleteSpace V] in
/-- The squared $`L^2` norm of $`(\iota w - k)^+` is the Gelfand-triple quadratic form at
{lean}`P w`. -/
private theorem norm_posPartAbove_sq_eq_gelfandDual (hk : 0 ≤ k)
    (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) (w : V) :
    ‖Lp.posPartAbove hk (ι w)‖ ^ 2 = (ι.gelfandDual.comp ι) (P w) (P w) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply, hιP,
    real_inner_self_eq_norm_sq]

/-- *The chain rule for a mollified family.* Let {lean}`U` be locally integrable with values in
{lean}`V`, let its image in $`V_0^*` have weak derivative {lean}`U'` on $`\Omega'`, and let
{lean}`ρ` be a smooth compactly supported kernel with
$`x - \operatorname{tsupport}(\rho) \subseteq \Omega'`. If $`g = \rho \star U` has $`P(g(x))` in the
image of {lean}`j`, then $`\partial_v \|(\iota g - k)^+\|^2 = 2 (\rho \star U')(\pi(P(g)))` at
{lean}`x`. -/
private theorem hasLineDerivAt_norm_posPartAbove_sq_convolution (hk : 0 ≤ k)
    (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) {U : E → V} {U' : E → StrongDual ℝ V₀}
    (hind : HasWeakLineDerivOn μ Ω (fun y ↦ (ι.comp j).gelfandDual (ι (U y))) U' v)
    (hU : LocallyIntegrable U μ) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    {x : E} (hx : ∀ y ∈ tsupport ρ, x - y ∈ Ω)
    (hjπ : j (π (P ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))) =
      P ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)) :
    HasLineDerivAt ℝ
      (fun y ↦ ‖Lp.posPartAbove hk (ι ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y))‖ ^ 2)
      (2 * (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') x
        (π (P ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)))) x v := by
  have hkx := HasWeakLineDerivOn.convolution_eq_apply_fderiv_convolution
    (L := (ι.comp j).gelfandDual.comp ι) hind hU hρ hρc hx
  have hgd : HasFDerivAt (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U)
      (fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x) x :=
    ((hρc.contDiff_convolution_left _ (hρ.of_le (by simp)) hU :
      ContDiff ℝ 1 (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U)).differentiable one_ne_zero
        x).hasFDerivAt
  have hF := (Lp.hasFDerivAt_norm_posPartAbove_sq hk
    (ι ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))).comp x (ι.hasFDerivAt.comp x hgd)
  rw [hkx]
  convert hF.hasLineDerivAt v using 1
  · rfl
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply, hjπ, hιP,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm]

/-- *The mollified chain rule holds weakly on a subdomain.* Let {lean}`U` and {lean}`U'` be locally
integrable, let the image of {lean}`U` in $`V_0^*` have weak derivative {lean}`U'` on $`\Omega'`,
and let {lean}`ρ` be a normalized bump kernel with
$`x - \operatorname{tsupport}(\rho) \subseteq \Omega'` for every $`x \in W`. If $`P(g(x))` lies in
the image of {lean}`j` for every $`x \in W`, where $`g = \rho \star U`, then
$`y \mapsto \|(\iota(g(y)) - k)^+\|^2` has weak derivative $`2 (\rho \star U')(\pi(P(g(y))))` on
{lean}`W`. -/
private theorem hasWeakLineDerivOn_norm_posPartAbove_sq_convolution (hk : 0 ≤ k)
    (hP : Continuous P)
    (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) {U : E → V} {U' : E → StrongDual ℝ V₀}
    (hind : HasWeakLineDerivOn μ Ω (fun y ↦ (ι.comp j).gelfandDual (ι (U y))) U' v)
    (hUloc : LocallyIntegrable U μ) (hU'loc : LocallyIntegrable U' μ) {W : Opens E}
    {ρ : ContDiffBump (0 : E)}
    (hsupp : ∀ x ∈ (W : Set E), ∀ y ∈ tsupport (ρ.normed μ), x - y ∈ Ω)
    (hjπ : ∀ x ∈ (W : Set E),
      j (π (P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))) =
        P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)) :
    HasWeakLineDerivOn μ W
      (fun y ↦
        ‖Lp.posPartAbove hk (ι ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y))‖ ^ 2)
      (fun y ↦ 2 * (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') y
        (π (P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)))) v := by
  have hgc : Continuous (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hUloc
  have hkc : Continuous (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hU'loc
  refine hasWeakLineDerivOn_of_hasLineDerivAt ?_ ?_ fun x hx ↦
    hasLineDerivAt_norm_posPartAbove_sq_convolution hk hιP hind hUloc ρ.contDiff_normed
      ρ.hasCompactSupport_normed (hsupp x hx) (hjπ x hx)
  · exact (((Lp.continuous_posPartAbove hk).comp (ι.continuous.comp hgc)).norm.pow 2
      ).locallyIntegrable.locallyIntegrableOn _
  · exact (continuous_const.mul ((ContinuousLinearMap.id ℝ (StrongDual ℝ V₀)).continuous₂.comp
      (hkc.prodMk (π.continuous.comp (hP.comp hgc))))).locallyIntegrable.locallyIntegrableOn _

/-- *Truncations of mollifications stay in the subspace.* If $`P(U(y))` lies in the image of
{lean}`j` for almost every $`y`, then so does $`P(g(x))` for the mollification $`g = \rho \star U`
and every {lean}`x`: by Jensen's inequality, $`\iota(P(g(x)))` lies below $`\iota(j(w_0))`, where
$`w_0` is the average of the $`\pi (P (U (x - \cdot)))` against the probability density {lean}`ρ`.
-/
private theorem retraction_posPartAbove_convolution_eq (hk : 0 ≤ k) (hP : Continuous P)
    (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w))
    (hPj : ∀ w w₀, ι (P w) ≤ ι (j w₀) → j (π (P w)) = P w) {U : E → V}
    (hU : LocallyIntegrable U μ) (hUj : ∀ᵐ y ∂μ, j (π (P (U y))) = P (U y))
    (ρ : ContDiffBump (0 : E)) (x : E) :
    j (π (P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x))) =
      P ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x) := by
  -- Integrals against the probability measure `ρ.normedMeasure μ` are mollifications at `x`.
  have hint {G : E → V} (hG : LocallyIntegrable G μ) :
      Integrable (fun t ↦ G (x - t)) (ρ.normedMeasure μ) := by
    simpa only [ρ.integrable_normedMeasure_iff, ContinuousLinearMap.lsmul_apply] using
      (ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.continuous_normed hG x).integrable
  have hconv : (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x =
      ∫ t, U (x - t) ∂ρ.normedMeasure μ := by
    rw [convolution_lsmul, ρ.integral_normedMeasure]
  have hPU : LocallyIntegrable (fun y ↦ P (U y)) μ :=
    hU.mono (hP.comp_aestronglyMeasurable hU.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ hPb (U y))
  refine hPj _ (π (∫ t, P (U (x - t)) ∂ρ.normedMeasure μ)) ?_
  rw [hιP, hconv, ← ι.integral_comp_comm (hint hU)]
  refine (Lp.posPartAbove_integral_le hk (ι.integrable_comp (hint hU))).trans_eq ?_
  rw [← ContinuousLinearMap.comp_apply j π, ← (j.comp π).integral_comp_comm (hint hPU),
    ← ι.integral_comp_comm ((j.comp π).integrable_comp (hint hPU)), ρ.integral_normedMeasure,
    ρ.integral_normedMeasure]
  -- Almost every value `P (U (x - t))` lies in the image of `j`.
  refine integral_congr_ae ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant μ x).ae hUj] with t ht
  rw [ContinuousLinearMap.comp_apply, ht, hιP]

/-- *The mollified chain rule passes to the limit on a relatively compact subdomain.* Let
$`U \in L^2(E; V)` and $`U' \in L^2(E; V_0^*)`, let the image of {lean}`U` in $`V_0^*` have weak
derivative {lean}`U'` on $`\Omega'`, and let $`P(U(y))` lie in the image of {lean}`j` for almost
every $`y`. On every open {lean}`W` with compact closure in $`\Omega'`, the mollified chain rules
converge to the chain rule for {lean}`U`. -/
private theorem hasWeakLineDerivOn_norm_posPartAbove_sq_of_isCompact_closure (hk : 0 ≤ k)
    (hP : Continuous P) (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w))
    (hPj : ∀ w w₀, ι (P w) ≤ ι (j w₀) → j (π (P w)) = P w) {U : E → V}
    {U' : E → StrongDual ℝ V₀} (hU : MemLp U 2 μ) (hU' : MemLp U' 2 μ)
    (hind : HasWeakLineDerivOn μ Ω (fun x ↦ (ι.comp j).gelfandDual (ι (U x))) U' v)
    (hUj : ∀ᵐ y ∂μ, j (π (P (U y))) = P (U y)) {W : Opens E}
    (hWc : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    HasWeakLineDerivOn μ W (fun x ↦ ‖Lp.posPartAbove hk (ι (U x))‖ ^ 2)
      (fun x ↦ 2 * U' x (π (P (U x)))) v := by
  have hUloc := hU.locallyIntegrable one_le_two
  have hU'loc := hU'.locallyIntegrable one_le_two
  have hPU : MemLp (fun x ↦ P (U x)) 2 μ :=
    hU.mono (hP.comp_aestronglyMeasurable hU.aestronglyMeasurable) (.of_forall fun x ↦ hPb (U x))
  -- The limits are integrable.
  have hlim : Integrable (fun x ↦ ‖Lp.posPartAbove hk (ι (U x))‖ ^ 2) μ := by
    simpa only [← norm_posPartAbove_sq_eq_gelfandDual hk hιP, memLp_one_iff_integrable] using
      (ι.gelfandDual.comp ι).memLp_of_bilin 1 hPU hPU
  have hlim' : Integrable (fun x ↦ 2 * U' x (π (P (U x)))) μ :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (StrongDual ℝ V₀)).memLp_of_bilin 1
      hU' (π.comp_memLp' hPU))).const_mul 2
  have hWμ : μ (W : Set E) < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  obtain ⟨φ, hφ, hsupp⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hWc (Ω.isOpen.mem_nhdsSet.2 hWΩ)
  set g : ℕ → E → V := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U
  set g' : ℕ → E → StrongDual ℝ V₀ := fun n ↦
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U'
  -- Each mollified family satisfies the chain rule classically on `W`.
  have hweak (n : ℕ) : HasWeakLineDerivOn μ W (fun y ↦ ‖Lp.posPartAbove hk (ι (g n y))‖ ^ 2)
      (fun y ↦ 2 * g' n y (π (P (g n y)))) v :=
    hasWeakLineDerivOn_norm_posPartAbove_sq_convolution hk hP hιP hind hUloc hU'loc
      (fun x hx ↦ hsupp n x (subset_closure hx))
      fun x _ ↦ retraction_posPartAbove_convolution_eq hk hP hPb hιP hPj hUloc hUj (φ n) x
  -- The mollifications converge in `L²`, and by Vitali so do their truncations.
  have hg'Lp (n : ℕ) : normedBumpLp ENNReal.ofNat_ne_top (φ n) μ (hU'.toLp U') =ᵐ[μ] g' n :=
    normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hU'
  have hg't := tendsto_normedBumpLp (mu := μ) ENNReal.ofNat_ne_top hφ (hU'.toLp U')
  have hgmem (n : ℕ) : MemLp (g n) 2 μ :=
    (Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hU)
  have hPgmem (n : ℕ) : MemLp (fun x ↦ P (g n x)) 2 μ :=
    (hgmem n).mono (hP.comp_aestronglyMeasurable (hgmem n).aestronglyMeasurable)
      (.of_forall fun x ↦ hPb (g n x))
  have hPgt : Tendsto (fun n ↦ (hPgmem n).toLp fun x ↦ P (g n x)) atTop
      (𝓝 (hPU.toLp fun x ↦ P (U x))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hPgmem _ hPU).2
      (tendsto_eLpNorm_comp_sub_comp_of_tendsto one_le_two ENNReal.ofNat_ne_top hP hPb hgmem hU
        (tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hφ hU))
  have hPext := ae_restrict_of_ae (s := (W : Set E)) hPU.coeFn_toLp
  -- Both sides of the mollified chain rule are bilinear in `P g` and `g'`, so they converge.
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    hlim.integrableOn.locallyIntegrableOn hlim'.integrableOn.locallyIntegrableOn hweak ?_ ?_
  · simpa only [norm_posPartAbove_sq_eq_gelfandDual hk hιP] using
      tendsto_setLIntegral_enorm_bilin_sub (r := 1) (ι.gelfandDual.comp ι) hWμ hPgt hPgt
        (fun n ↦ (hPgmem n).coeFn_toLp) hPext (fun n ↦ (hPgmem n).coeFn_toLp) hPext
  · -- `(compL ℝ V V₀ ℝ).flip π` pairs `ℓ ∈ V₀*` with `w ∈ V` as `ℓ (π w)`.
    refine (tendsto_setLIntegral_enorm_bilin_sub (r := 1)
      ((2 : ℝ) • (ContinuousLinearMap.compL ℝ V V₀ ℝ).flip π) hWμ hg't hPgt hg'Lp
      (ae_restrict_of_ae hU'.coeFn_toLp) (fun n ↦ (hPgmem n).coeFn_toLp) hPext).congr fun n ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- *The weak chain rule for truncation, with derivatives tested on a subspace.* Let $`\iota`, a
continuous $`\mathbb{R}`-linear map from $`V` to $`L^2(\nu)`,, let $`k \ge 0`, and let
$`P : V \to V` be continuous with $`\|P w\| \le \|w\|` and $`\iota (P w) = (\iota w - k)^+`. Let
{lean}`j : V₀ →L[ℝ] V` and {lean}`π : V →L[ℝ] V₀` be such that $`P(w)` lies in the image of
{lean}`j`, in the form $`j(\pi(P(w))) = P(w)`, whenever $`\iota(P(w)) \le \iota(j(w_0))` for some
$`w_0`. Let $`u \in L^2(\Omega'; V)`, and suppose that its image in $`V_0^*` under
$`V \to L^2(\nu) \to V_0^*` has weak derivative $`u' \in L^2(\Omega'; V_0^*)` in the direction
{lean}`v` on $`\Omega'`, and that $`P(u(x))` lies in the image of {lean}`j` for almost every
$`x \in \Omega'`. Then $`x \mapsto \|(\iota(u(x)) - k)^+\|^2` has weak derivative
{lean}`fun x ↦ 2 * u' x (π (P (u x)))` in the direction {lean}`v` on $`\Omega'`. -/
theorem HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual_comp (hk : 0 ≤ k)
    (hP : Continuous P) (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w))
    (hPj : ∀ w w₀, ι (P w) ≤ ι (j w₀) → j (π (P w)) = P w) {u : E → V}
    {u' : E → StrongDual ℝ V₀}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ (ι.comp j).gelfandDual (ι (u x))) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω))
    (huj : ∀ᵐ x ∂μ.restrict Ω, j (π (P (u x))) = P (u x)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ ‖Lp.posPartAbove hk (ι (u x))‖ ^ 2)
      (fun x ↦ 2 * u' x (π (P (u x)))) v := by
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  have hP0 : P 0 = 0 := norm_le_zero_iff.1 ((hPb 0).trans_eq norm_zero)
  -- Extend `u` and `u'` by zero; the extensions are `L²` on the whole space.
  set U : E → V := (Ω : Set E).indicator u
  set U' : E → StrongDual ℝ V₀ := (Ω : Set E).indicator u'
  have hU : MemLp U 2 μ := (memLp_indicator_iff_restrict (f := u) hΩm).2 hu
  have hU' : MemLp U' 2 μ := (memLp_indicator_iff_restrict (f := u') hΩm).2 hu'
  have hind : HasWeakLineDerivOn μ Ω (fun x ↦ (ι.comp j).gelfandDual (ι (U x))) U' v := by
    have hLU : (fun x ↦ (ι.comp j).gelfandDual (ι (U x))) =
        (Ω : Set E).indicator fun x ↦ (ι.comp j).gelfandDual (ι (u x)) := by
      ext1 x
      by_cases hx : x ∈ (Ω : Set E) <;> simp [U, hx]
    rw [hLU]
    exact h.indicator
  -- Off `Ω` the extension vanishes, so `P ∘ U` lies in the image of `j` almost everywhere.
  have hUj : ∀ᵐ y ∂μ, j (π (P (U y))) = P (U y) := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 huj] with y hy
    by_cases hyΩ : y ∈ (Ω : Set E)
    · simpa [U, hyΩ] using hy hyΩ
    · simp [U, hyΩ, hP0]
  -- On `W ⊆ Ω` the extensions agree with `u` and `u'`.
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  refine ((hasWeakLineDerivOn_norm_posPartAbove_sq_of_isCompact_closure hk hP hPb hιP hPj hU hU'
    hind hUj hWc hWΩ).congr_ae ?_).congr_ae_deriv ?_ <;>
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    simp [U, U', subset_closure.trans hWΩ hx]

/-- *The weak chain rule for truncation in a Gelfand triple over $`L^2`.* Let $`\iota`, a continuous
$`\mathbb{R}`-linear map from $`V` to $`L^2(\nu)`,, let $`k \ge 0`, and let $`P : V \to V` be
continuous with $`\|P w\| \le \|w\|` and $`\iota (P w) = (\iota w - k)^+`. Let
$`u \in L^2(\Omega'; V)`, and suppose that its image in $`V^*` under $`V \to L^2(\nu) \to V^*` has
weak derivative $`u' \in L^2(\Omega'; V^*)` in the direction {lean}`v` on $`\Omega'`. Then
$`x \mapsto \|(\iota(u(x)) - k)^+\|^2` has weak derivative {lean}`fun x ↦ 2 * u' x (P (u x))` in the
direction {lean}`v` on $`\Omega'`. -/
theorem HasWeakLineDerivOn.norm_posPartAbove_sq_of_gelfandDual (hk : 0 ≤ k) (hP : Continuous P)
    (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPartAbove hk (ι w)) {u : E → V}
    {u' : E → StrongDual ℝ V} (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι (u x))) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ ‖Lp.posPartAbove hk (ι (u x))‖ ^ 2)
      (fun x ↦ 2 * u' x (P (u x))) v := by
  simpa using h.gelfandDual_comp_id.norm_posPartAbove_sq_of_gelfandDual_comp
    (π := ContinuousLinearMap.id ℝ V) hk hP hPb hιP (fun _ _ _ ↦ rfl) hu hu'
    (Eventually.of_forall fun _ ↦ rfl)

/-- *The weak chain rule for the positive part in a Gelfand triple over $`L^2`.* Let $`\iota`, a
continuous $`\mathbb{R}`-linear map from $`V` to $`L^2(\nu)`,, and let $`P : V \to V` be continuous
with $`\|P w\| \le \|w\|` and $`\iota (P w) = (\iota w)^+`. Let $`u \in L^2(\Omega'; V)`, and
suppose that its image in $`V^*` under $`V \to L^2(\nu) \to V^*` has weak derivative
$`u' \in L^2(\Omega'; V^*)` in the direction {lean}`v` on $`\Omega'`. Then
$`x \mapsto \|(\iota(u(x)))^+\|^2` has weak derivative {lean}`fun x ↦ 2 * u' x (P (u x))` in the
direction {lean}`v` on $`\Omega'`. -/
theorem HasWeakLineDerivOn.norm_posPart_sq_of_gelfandDual (hP : Continuous P)
    (hPb : ∀ w, ‖P w‖ ≤ ‖w‖) (hιP : ∀ w, ι (P w) = Lp.posPart (ι w)) {u : E → V}
    {u' : E → StrongDual ℝ V} (h : HasWeakLineDerivOn μ Ω (fun x ↦ ι.gelfandDual (ι (u x))) u' v)
    (hu : MemLp u 2 (μ.restrict Ω)) (hu' : MemLp u' 2 (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x ↦ ‖Lp.posPart (ι (u x))‖ ^ 2) (fun x ↦ 2 * u' x (P (u x))) v := by
  simpa only [Lp.posPartAbove_zero] using h.norm_posPartAbove_sq_of_gelfandDual le_rfl hP hPb
    (by simpa only [Lp.posPartAbove_zero]) hu hu'

end TauCeti
