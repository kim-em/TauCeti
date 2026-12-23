/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Radial
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Radial
import scripts.DocRoles

set_option doc.verso true

/-!
# Radial mollifications of subharmonic functions

A *radial mollifier* is a nonnegative kernel $`\rho` of integral $`1`, supported in
$`\operatorname{ball}(0, R)`, whose value $`\rho y` depends only on $`\|y\|`. A lower bound for the
means of $`f` over the spheres about $`x` of radius less than $`R` bounds the mollification
$`(\rho \star f)(x)` ({name}`Function.IsRadial.le_convolution_lsmul_of_mul_le_integral_toSphere`).

On an inner product space, for an upper semicontinuous subharmonic function
$`u : E \to \operatorname{EReal}` ({name}`TauCeti.ESubharmonicOn`, with values in
$`[-\infty, \infty)` and the sub-mean-value inequality on spheres), the mollifications of its real
part $`v = y \mapsto \operatorname{toReal}(u(y))` by radial mollifiers lie above it,

$`u(x) \le (\rho \star v)(x)` whenever $`\operatorname{ball}(x, R) \subseteq U`

({forward}`TauCeti.ESubharmonicOn.le_convolution_lsmul_toReal`). The real part replaces $`-\infty`
by $`0`, which only increases it. When moreover $`u \ne -\infty` almost everywhere on $`U`, upper
semicontinuity bounds the mollifications from above near $`x`, and as the supports of the mollifiers
shrink to $`0`, the mollifications converge to $`u(x)` from above in {name}`EReal`, also at points
where $`u x = -\infty` ({forward}`TauCeti.ESubharmonicOn.tendsto_convolution_lsmul_toReal`). With
the smooth radial kernels of {name}`MeasureTheory.Measure.exists_contDiff_radial_mollifier` this
gives the regularisation of $`u`: mollifications $`\rho(n) \star v` by smooth kernels, lying above
$`u` and converging to it at every point of $`U`
({forward}`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`).

The hypotheses on $`u` beyond subharmonicity, local integrability of $`v` (which makes the
convolutions exist) and $`u \ne -\infty` almost everywhere, hold for every subharmonic function on a
connected open set that is not identically $`-\infty` (Demailly, Theorem 4.17). The second cannot be
dropped from the convergence: the constant $`-\infty` is subharmonic, its real part is $`0`, and so
are all its mollifications.

These facts let identities proved for the mollifications $`\rho(n) \star v`, which are smooth where
they only see $`v` inside $`U`, pass to the limit; for instance Green's representation formula on a
ball, whose limit is the Riesz representation of $`u`.

## Main declarations

* {forward}`TauCeti.ESubharmonicOn.le_convolution_lsmul_toReal`: radial mollifications of the real
  part of a subharmonic function lie above it.
* {forward}`TauCeti.ESubharmonicOn.tendsto_convolution_lsmul_toReal`: they converge to it pointwise
  as the supports of the mollifiers shrink to $`0`.
* {forward}`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`: the
  regularisation by a sequence of smooth radial mollifiers.

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4, Theorems 4.17
  and 4.18.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff

section Subharmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E} {ρ : E → ℝ} {x : E} {R : ℝ}

/-- *Radial mollifications lie above a subharmonic function.* Let {lean}`u` be subharmonic on
{lean}`U` in the sense of functions with values in $`[-\infty, \infty)`, and let {lean}`ρ` be a
nonnegative radial kernel of integral $`1` supported in {lean}`ball 0 R`, with {lean}`ball x R ⊆ U`.
If the mollification at {lean}`x` of the real part $`v = y \mapsto \operatorname{toReal}(u(y))` of
{lean}`u` exists, then $`u(x) \le (\rho \star v)(x)`. -/
theorem ESubharmonicOn.le_convolution_lsmul_toReal (hu : ESubharmonicOn u U)
    (hρr : ρ.IsRadial) (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hxR : ball x R ⊆ U)
    (hρu : ConvolutionExistsAt ρ (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ)) :
    u x ≤ ((ρ ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal) := by
  -- The kernel is not zero, so `R > 0` and `x ∈ U`.
  have hR : 0 < R := by
    obtain ⟨y, hy⟩ : (Function.support ρ).Nonempty :=
      Function.support_nonempty_iff.2 fun h ↦ by simp [h] at hρ1
    exact pos_of_mem_ball (hρs hy)
  have hxU : x ∈ U := hxR (mem_ball_self hR)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space `(ρ ⋆ v) x = v x`.
    have hconv : (ρ ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x = (u x).toReal := by
      rw [convolution_def]
      simp only [lsmul_apply, smul_eq_mul, Subsingleton.elim (x - _) x]
      rw [integral_mul_const, hρ1, one_mul]
    rw [hconv]
    exact EReal.le_coe_toReal (hu.ne_top x hxU)
  by_cases hbot : u x = ⊥
  · simp [hbot]
  rw [← EReal.coe_toReal (hu.ne_top x hxU) hbot, EReal.coe_le_coe_iff]
  refine hρr.le_convolution_lsmul_of_mul_le_integral_toSphere hρs hρ0 hρ1 hρu
    fun r hr hint ↦ ?_
  have hrU : closedBall x r ⊆ U := (closedBall_subset_ball hr.2).trans hxR
  have hmem (θ : sphere (0 : E) 1) : x + r • (θ : E) ∈ U :=
    hrU (by simp [norm_smul, abs_of_pos hr.1])
  -- The sub-mean-value inequality for `u`, and `u ≤ v` on the sphere.
  have h := (hu.mul_le_erealIntegral_toSphere x r hr.1 hrU).trans
    (erealIntegral_mono fun θ ↦ EReal.le_coe_toReal (hu.ne_top _ (hmem θ)))
  rw [erealIntegral_coe hint] at h
  rw [← EReal.coe_le_coe_iff, EReal.coe_mul, EReal.coe_toReal (hu.ne_top x hxU) hbot]
  exact h

variable {ι : Type*} {l : Filter ι} {ρ : ι → E → ℝ}

/-- *Radial mollifications converge to a subharmonic function.* Let {lean}`u` be subharmonic on an
open set {lean}`U` in the sense of functions with values in $`[-\infty, \infty)`, with
$`u \ne -\infty` almost everywhere on {lean}`U`, and let $`x \in U`. Let $`\rho i` be nonnegative
radial kernels of integral $`1` whose supports shrink to $`0`, such that the mollifications
$`(\rho(i) \star v)(x)` of the real part $`v = y \mapsto \operatorname{toReal}(u(y))` exist. Then
$`(\rho(i) \star v)(x)` tends to {lean}`u x` in {name}`EReal`, from above. -/
theorem ESubharmonicOn.tendsto_convolution_lsmul_toReal (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hx : x ∈ U) (hbot : ∀ᵐ y, y ∈ U → u y ≠ ⊥)
    (hρr : ∀ᶠ i in l, (ρ i).IsRadial) (hρ0 : ∀ᶠ i in l, ∀ y, 0 ≤ ρ i y)
    (hρ1 : ∀ᶠ i in l, ∫ y, ρ i y = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets)
    (hρu : ∀ᶠ i in l, ConvolutionExistsAt (ρ i) (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ)) :
    Tendsto (fun i ↦ ((ρ i ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) l (𝓝[≥] (u x)) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hle : ∀ᶠ i in l, u x ≤ ((ρ i ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal) := by
    filter_upwards [hρr, hρ0, hρ1, hρu, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)]
      with i hr h0 h1 hi hs
    exact hu.le_convolution_lsmul_toReal hr hs h0 h1 hδU hi
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun c hc ↦ hle.mono fun i hi ↦ hc.trans_le hi,
    fun c hc ↦ ?_⟩, hle⟩
  -- Upper semicontinuity bounds `v` almost everywhere near `x` by a real number below `c`.
  obtain ⟨c', hxc', hc'c⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have husc : ∀ᶠ y in 𝓝 x, u y < c' := by
    simpa only [hU.nhdsWithin_eq hx] using hu.upperSemicontinuousOn x hx c' hxc'
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem husc (hU.mem_nhds hx))
  have hae : ∀ᵐ y, y ∈ ball x r → (u y).toReal ≤ c' := by
    filter_upwards [hbot] with y hy hyr
    obtain ⟨hlt, hyU⟩ := hrs hyr
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hu.ne_top y hyU) (hy hyU)]
    exact hlt.le
  filter_upwards [hρ0, hρ1, hρu, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hr)]
    with i h0 h1 hi hs
  exact (EReal.coe_le_coe_iff.2 (convolution_lsmul_le_of_ae_le hs h0 h1 hi hae)).trans_lt hc'c

/-- *Regularisation of a subharmonic function by smooth radial mollifiers.* Let {lean}`u` be
subharmonic on an open set {lean}`U` in the sense of functions with values in $`[-\infty, \infty)`,
with $`u \ne -\infty` almost everywhere on {lean}`U` and real part
$`v = y \mapsto \operatorname{toReal}(u(y))` locally integrable on {lean}`U`. There are smooth
nonnegative radial kernels $`\rho n` of integral $`1` supported in
{forward_lean}`ball 0 (1 / (n + 1))` such that $`u(x) \le (\rho(n) \star v)(x)` whenever
$`\operatorname{closedBall}(x, 1 / (n + 1)) \subseteq U`, and $`(\rho(n) \star v)(x)` tends to
$`u(x)` from above in {name}`EReal` at every $`x \in U`. -/
theorem ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal
    (hu : ESubharmonicOn u U) (hU : IsOpen U) (hbot : ∀ᵐ y, y ∈ U → u y ≠ ⊥)
    (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) U) :
    ∃ ρ : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n) ∧ (ρ n).IsRadial ∧
        (∀ y, 0 ≤ ρ n y) ∧ ∫ y, ρ n y = 1 ∧ Function.support (ρ n) = ball 0 (1 / (n + 1))) ∧
      (∀ (n : ℕ) x, closedBall x (1 / (n + 1)) ⊆ U →
        u x ≤ ((ρ n ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) ∧
      ∀ x ∈ U, Tendsto (fun n ↦ ((ρ n ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) atTop
        (𝓝[≥] (u x)) := by
  choose ρ hρc hρr hρ0 hρ1 hρs hρk using fun n : ℕ ↦
    (volume : Measure E).exists_contDiff_radial_mollifier (R := 1 / (n + 1)) Nat.one_div_pos_of_nat
  -- The kernel `ρ n` is continuous with compact support, and `v` is integrable on every closed
  -- ball in `U`, so the mollification exists at the centre of such a ball of radius `1 / (n + 1)`.
  have hex (n : ℕ) (x : E) (hx : closedBall x (1 / (n + 1)) ⊆ U) :
      ConvolutionExistsAt (ρ n) (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ) := by
    rw [← convolutionExistsAt_flip]
    refine BddAbove.convolutionExistsAt _ (s := closedBall x (1 / (n + 1))) ?_
      measurableSet_closedBall ?_
      (hloc.integrableOn_compact_subset hx (isCompact_closedBall _ _))
      (hρc n).continuous.aestronglyMeasurable
    · exact ((hρc n).continuous.norm.bddAbove_range_of_hasCompactSupport (hρk n).norm).mono
        (image_subset_range _ _)
    · intro t ht
      have ht' : ρ n (x - t) ≠ 0 := fun h ↦ ht (by simp [h])
      have := hρs n ▸ Function.mem_support.2 ht'
      rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at this
      exact ball_subset_closedBall this
  refine ⟨ρ, fun n ↦ ⟨hρc n, hρr n, hρ0 n, hρ1 n, hρs n⟩, fun n x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact hu.le_convolution_lsmul_toReal (hρr n) (hρs n).subset (hρ0 n) (hρ1 n)
      (ball_subset_closedBall.trans hx) (hex n x hx)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  refine hu.tendsto_convolution_lsmul_toReal hU hx hbot (.of_forall hρr) (.of_forall hρ0)
    (.of_forall hρ1) ?_ ?_
  · refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    rw [hρs n]
    exact (ball_subset_ball hn.le).trans hεt
  · filter_upwards [hsmall] with n hn
    exact hex n x ((closedBall_subset_ball hn).trans hδU)

end Subharmonic

end TauCeti
