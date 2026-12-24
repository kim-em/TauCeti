/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements of every Sobolev space of a compact manifold are smooth

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, and let $`\psi_i` be finitely many cutoffs in
charts $`e_i` whose readings $`\psi_i \circ e_i` on $`M`, extended by $`0`, add up to $`1`. The
Sobolev space $`H^s(M)` of this chart partition is the closure of the chart readings
$`(\psi_i \cdot (u \circ e_i^{-1}))_i` of the smooth functions $`u` in the Hilbert sum
$`\bigoplus_i H^s(\mathbb{R}^n)` ({name}`TauCeti.chartSobolevSpace`), and for $`s \le t` the space
$`H^t(M)` is included in $`H^s(M)` ({name}`TauCeti.chartSobolevInclusion`). Such chart partitions
exist on every compact manifold ({name}`IsCompact.exists_sum_cutoffPullback_eq_one`).

This file proves that $`C^\infty(M) = \bigcap_t H^t(M)`: an element of $`H^s(M)` is the chart
reading of a smooth function exactly when it lies in $`H^t(M)` for every $`t \ge s`
({forward}`TauCeti.mem_range_toChartSobolevSpace_iff`). This is the form in which elliptic
regularity shows that Sobolev solutions of elliptic equations with smooth data are smooth: a
parametrix places such a solution in every $`H^t(M)`.

## The argument

Let $`x \in H^s(M)` lie in $`H^t(M)` for every $`t \ge s`. By the Sobolev embedding
({name}`BesselPotentialSpace.toZeroAtInfty`), the $`i`-th component of $`x`, an element of
$`H^t(\mathbb{R}^n)` for every large $`t`, has a continuous representative $`g_i`, which is $`C^k`
for every $`k` ({name}`BesselPotentialSpace.contDiff_toZeroAtInfty`), hence smooth. Point
evaluations of continuous representatives are continuous on $`H^t(\mathbb{R}^n)` for $`t > n / 2`,
so pointwise identities satisfied by the chart readings of all smooth functions pass to their
closure $`H^t(M)`. Two such identities are used:

* $`g_i` vanishes outside the support of $`\psi_i`, as every reading
  $`\psi_i \cdot (v \circ e_i^{-1})` does;
* $`g_j = \psi_j \cdot (u \circ e_j^{-1})` for the function $`u = \sum_i g_i \circ e_i` on $`M`
  (each term extended by $`0` outside the chart source), since a smooth $`v` satisfies
  $`v = \sum_i (\psi_i \circ e_i) v`.

The first makes $`u` smooth, and the second says that $`x` is the chart reading of $`u`.

## Main results

* {forward}`TauCeti.mem_range_toChartSobolevSpace_iff`: an element of $`H^s(M)` is the chart reading
  of a smooth function if and only if it lies in $`H^t(M)` for every $`t \ge s`.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and the Sobolev embedding theorem).
-/

public section

noncomputable section

open Set Module TauCeti OpenPartialHomeomorph BesselPotentialSpace
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

variable {t : ℝ} (ht : finrank ℝ (CoordinateSpace n) < 2 * t)
include ht

omit [T2Space M] in
/-- For $`t > n / 2`, the continuous representative of the {lean}`i`-th component of an element of
$`H^t(M)` vanishes outside the support of $`\psi_i`, as every reading
$`\psi_i \cdot (v \circ e_i^{-1})` does. -/
private theorem toZeroAtInfty_apply_eq_zero_of_notMem_tsupport (z : chartSobolevSpace he ψ t)
    (i : ι) {w : CoordinateSpace n} (hw : w ∉ tsupport (ψ i)) :
    toZeroAtInfty ht ((z : PiLp 2 fun _ : ι ↦ H^{t}(CoordinateSpace n)) i) w = 0 :=
  (chartReading he ψ t).mem_of_mem_rangeClosure_of_forall
    (S := {z | toZeroAtInfty ht (z i) w = 0})
    (isClosed_eq (continuous_toZeroAtInfty_piLp_apply ht i w) continuous_const)
    (fun v ↦ by simp [image_eq_zero_of_notMem_tsupport hw]) z.property

/-- For $`t > n / 2`, the continuous representatives $`g_i` of the components of an element of
$`H^t(M)` satisfy $`g_j = \psi_j \cdot (u \circ e_j^{-1})` for $`u = \sum_i g_i \circ e_i`, each
term extended by $`0` outside the chart source, as the readings of every smooth function do. -/
private theorem toZeroAtInfty_apply_eq_smul_sum_indicator
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (z : chartSobolevSpace he ψ t)
    (j : ι) (w : CoordinateSpace n) :
    toZeroAtInfty ht ((z : PiLp 2 fun _ : ι ↦ H^{t}(CoordinateSpace n)) j) w = ψ j w •
      ∑ i, (e i).source.indicator (fun q ↦ toZeroAtInfty ht
        ((z : PiLp 2 fun _ : ι ↦ H^{t}(CoordinateSpace n)) i) (e i q)) ((e j).symm w) := by
  refine (chartReading he ψ t).mem_of_mem_rangeClosure_of_forall
    (S := {z | toZeroAtInfty ht (z j) w = ψ j w •
    ∑ i, (e i).source.indicator (fun q ↦ toZeroAtInfty ht (z i) (e i q)) ((e j).symm w)})
    (isClosed_eq (continuous_toZeroAtInfty_piLp_apply ht j w)
      ((continuous_finsetSum _ fun i _ ↦ ?_).fun_const_smul _)) (fun v ↦ ?_) z.property
  · by_cases hp : (e j).symm w ∈ (e i).source
    · simp only [indicator_of_mem hp]
      exact continuous_toZeroAtInfty_piLp_apply ht i _
    · simp only [indicator_of_notMem hp]
      exact continuous_const
  · simp only [mem_ofPred_eq, chartReading_apply, toZeroAtInfty_toBesselPotentialSpaceCLM,
      SchwartzMap.toZeroAtInfty_apply]
    rw [sum_indicator_cutoffPushforwardSchwartz_apply he ψ hψ, cutoffPushforwardSchwartz_apply]

/-- For $`t > n / 2`, an element of $`H^t(M)` whose components have smooth continuous
representatives $`g_i` is the element of the smooth function $`\sum_i g_i \circ e_i`, each term
extended by $`0` outside the chart source. -/
private theorem exists_toChartSobolevSpace_eq_of_contDiff
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (z : chartSobolevSpace he ψ t)
    (hz : ∀ i, ContDiff ℝ ∞
      (toZeroAtInfty ht ((z : PiLp 2 fun _ : ι ↦ H^{t}(CoordinateSpace n)) i))) :
    ∃ u, toChartSobolevSpace he ψ t u = z := by
  let g (i : ι) := toZeroAtInfty ht ((z : PiLp 2 fun _ : ι ↦ H^{t}(CoordinateSpace n)) i)
  have hgs (i : ι) : tsupport (g i) ⊆ tsupport (ψ i) :=
    closure_minimal (fun w hw ↦ by_contra fun h ↦
      hw (toZeroAtInfty_apply_eq_zero_of_notMem_tsupport ht z i h)) (isClosed_tsupport _)
  -- Each `gᵢ ∘ eᵢ`, extended by `0`, is smooth on `M`, since `gᵢ` is supported in `supp ψᵢ`.
  let U (p : M) : ℂ := ∑ i, (e i).source.indicator (fun q ↦ g i (e i q)) p
  have hU : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ U := ContMDiff.sum fun i _ ↦
    (e i).contMDiff_indicator_comp_extend (he i) (hz i)
      ((ψ i).hasCompactSupport.mono' ((subset_tsupport _).trans (hgs i)))
      (by rw [extend_target', modelWithCornersSelf_coe, image_id]
          exact (hgs i).trans (ψ i).tsupport_subset)
  let u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨U, hU⟩
  refine ⟨u, ?_⟩
  ext1
  ext1 j
  rw [LinearMap.coe_toRangeClosure, chartReading_apply]
  -- Both components have the continuous representative `gⱼ = ψⱼ · (u ∘ eⱼ⁻¹)`.
  refine (toZeroAtInfty_injective (hs := ht) ?_).symm
  ext w
  rw [toZeroAtInfty_toBesselPotentialSpaceCLM, SchwartzMap.toZeroAtInfty_apply,
    cutoffPushforwardSchwartz_apply]
  exact toZeroAtInfty_apply_eq_smul_sum_indicator ht hψ z j w

omit ht

variable (he ψ) in
/-- *$`C^\infty(M) = \bigcap_t H^t(M)`.* For a chart partition $`\psi_i` of {lean}`M`, whose
readings on {lean}`M` add up to $`1`, an element of the Sobolev space $`H^s(M)` is the chart reading
of a smooth function on {lean}`M` if and only if it lies in $`H^t(M)` for every $`t \ge s`. -/
theorem mem_range_toChartSobolevSpace_iff
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) {s : ℝ}
    (x : chartSobolevSpace he ψ s) :
    x ∈ range (toChartSobolevSpace he ψ s) ↔
      ∀ t (h : s ≤ t), x ∈ range (chartSobolevInclusion he ψ h) := by
  refine ⟨fun ⟨u, hu⟩ t h ↦ ⟨toChartSobolevSpace he ψ t u, by
    rw [LinearMap.rangeClosureMap_toRangeClosure, hu]⟩, fun hx ↦ ?_⟩
  choose y hy using hx
  -- All the lifts of `x` have the components of `x`, as tempered distributions.
  have hyx (t : ℝ) (h : s ≤ t) (i : ι) :
      ((y t h : PiLp 2 fun _ : ι ↦ H^{t}(CoordinateSpace n)) i).toDistr =
        ((x : PiLp 2 fun _ : ι ↦ H^{s}(CoordinateSpace n)) i).toDistr := by
    rw [← hy t h, LinearMap.coe_rangeClosureMap_apply, PiLp.piMap_apply, toDistr_inclusion]
  obtain ⟨t, hst, ht, hrep⟩ := exists_contDiff_toZeroAtInfty_of_forall_toDistr_eq
    (fun i : ι ↦ (x : PiLp 2 fun _ : ι ↦ H^{s}(CoordinateSpace n)) i)
    (fun t h i ↦ (y t h : PiLp 2 fun _ : ι ↦ H^{t}(CoordinateSpace n)) i) hyx
  obtain ⟨u, hu⟩ := exists_toChartSobolevSpace_eq_of_contDiff ht hψ (y t hst) hrep
  exact ⟨u, by rw [← hy t hst, ← hu, LinearMap.rangeClosureMap_toRangeClosure]⟩

end TauCeti
