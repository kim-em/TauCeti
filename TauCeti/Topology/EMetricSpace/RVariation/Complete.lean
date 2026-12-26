/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Cauchy
import scripts.DocRoles

set_option doc.verso true

/-!
# Completeness of the paths of finite $`p`-variation

Let $`E` be a complete normed group, $`s` a subset of a linear order containing a base point $`a`,
and $`r \ne 0`. The paths $`X : \alpha \to E` are measured by $`\|X(a)\| + V_r(X; s)`, where $`V_r`
= {name}`TauCeti.rEVariationOn` $`r`. On continuous paths of finite $`p`-variation on $`[a, b]`, for
$`1 \le p < \infty`, this is the norm of Lyons–Caruana–Lévy, _Differential Equations Driven by Rough
Paths_, Lecture Notes in Mathematics 1908, Springer 2007, Proposition 1.7, p. 5, which states that
these paths form a Banach space. This file proves the completeness in the form of Cauchy sequences,
for every exponent $`r \ne 0`; the Banach space itself is
{name (scope := "TauCeti.Topology.EMetricSpace.RVariation.Space")}`TauCeti.PVariationSpace`,
constructed in {module -checked}`TauCeti.Topology.EMetricSpace.RVariation.Space` from the results
below.

## Main results

* {forward}`TauCeti.exists_tendstoUniformlyOn_and_tendsto_rEVariationOn_sub`: a sequence $`X_n` that
  is Cauchy for this distance, $`\|X_m(a) - X_n(a)\| + V_r(X_m - X_n; s) \to 0`, converges uniformly
  on $`s` to a path $`Y`, and $`\|X_n(a) - Y(a)\| + V_r(X_n - Y; s) \to 0`. The limit is continuous
  on $`s` when the $`X_n` are, as a uniform limit ({name}`TendstoUniformlyOn.continuousOn`).
* {forward}`TauCeti.rEVariationOn_ne_top_of_tendsto`: for $`1 \le p < \infty`, the limit has finite
  $`p`-variation when the $`X_n` have.

The inclusions for increasing $`p` are continuous by {name}`TauCeti.rEVariationOn_anti`.

## Implementation notes

The uniform bound is {name}`TauCeti.rEVariationOn.edist_le_edist_add`; the convergence in
$`r`-variation is the lower semicontinuity {name}`TauCeti.rEVariationOn_le_of_tendsto` applied to
$`X_n - X_m \to X_n - Y`.
-/

public section

open Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E] {p : ℝ≥0} {s : Set α} {a : α}

/-- *Completeness in {lean}`r`-variation.* Let $`r \ne 0`, $`a \in s`, and let $`X_n` be Cauchy for
the distance $`\|X_m(a) - X_n(a)\| + V_r(X_m - X_n; s)` with values in a complete normed group. Then
$`X_n` converges uniformly on {lean}`s` to a path $`Y` with
$`\|X_n(a) - Y(a)\| + V_r(X_n - Y; s) \to 0`. -/
theorem exists_tendstoUniformlyOn_and_tendsto_rEVariationOn_sub [CompleteSpace E] {r : ℝ≥0∞}
    (hr : r ≠ 0) (ha : a ∈ s) {X : ℕ → α → E}
    (hX : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      edist (X m a) (X n a) + rEVariationOn r (X m - X n) s < ε) :
    ∃ Y : α → E, TendstoUniformlyOn X Y atTop s ∧
      Tendsto (fun n ↦ edist (X n a) (Y a) + rEVariationOn r (X n - Y) s) atTop
        (𝓝 0) := by
  have hcauchy : UniformCauchySeqOn X atTop s := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hX (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨N, fun m hm n hn x hx ↦ edist_lt_ofReal.1
      ((rEVariationOn.edist_le_edist_add hr (X m) (X n) ha hx).trans_lt (hN m hm n hn))⟩
  have hlim (x : α) (hx : x ∈ s) :
      Tendsto (fun n ↦ X n x) atTop (𝓝 (limUnder atTop fun n ↦ X n x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hx))
  refine ⟨fun x ↦ limUnder atTop fun n ↦ X n x, hcauchy.tendstoUniformlyOn_of_tendsto hlim, ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← ENNReal.add_halves ε]
  refine add_le_add ?_ ?_
  · refine le_of_tendsto ((continuous_const.edist continuous_id).tendsto _ |>.comp (hlim a ha))
      (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
    exact (le_self_add.trans_lt (hN n hn m hm)).le
  · exact rEVariationOn_le_of_tendsto hr
      (fun x hx ↦ by simpa only [Pi.sub_apply] using tendsto_const_nhds.sub (hlim x hx))
      (eventually_atTop.2 ⟨N, fun m hm ↦ (le_add_self.trans_lt (hN n hn m hm)).le⟩)

/-- A limit in {lean}`p`-variation of paths of finite {lean}`p`-variation has finite
{lean}`p`-variation: if $`V_p(X_n - Y; s) \to 0` and every $`X_n` has finite {lean}`p`-variation on
{lean}`s`, so has {lean}`Y`. -/
theorem rEVariationOn_ne_top_of_tendsto (hp : 1 ≤ p) {X : ℕ → α → E} {Y : α → E}
    (hX : ∀ n, rEVariationOn p (X n) s ≠ ⊤)
    (hY : Tendsto (fun n ↦ rEVariationOn p (X n - Y) s) atTop (𝓝 0)) :
    rEVariationOn p Y s ≠ ⊤ := by
  obtain ⟨n, hn⟩ := (hY.eventually (gt_mem_nhds zero_lt_one)).exists
  have h := rEVariationOn.sub_le hp (X n) (X n - Y) s
  simp only [sub_sub_cancel] at h
  exact (h.trans_lt (ENNReal.add_lt_top.2 ⟨(hX n).lt_top, hn.trans ENNReal.one_lt_top⟩)).ne

end TauCeti
