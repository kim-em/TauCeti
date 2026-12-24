/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.Topology.Connected.Oscillation
import scripts.DocRoles

set_option doc.verso true

/-!
# Oscillation of Sobolev functions with bounded gradient along segment chains

Let $`\Omega` be an open subset of a finite-dimensional real inner product space, and suppose that
nearby points of $`\Omega` are joined in $`\Omega` by short paths: any two points $`x, y \in \Omega`
with $`\|x - y\| < \delta` are joined by three segments in $`\Omega` of total length at most
$`C \|x - y\|`. If moreover $`\Omega` is preconnected and covered by $`N` balls of radius
$`\delta / 2`, then for every $`u \in W^{1,p}(\Omega)` whose weak gradient is essentially bounded by
$`M` on $`\Omega`, the precise representative {forward_lean}`ū` of $`u` satisfies

$`|\bar{u}(x) - \bar{u}(y)| \le N C \delta M` for all $`x, y \in \Omega`

({forward}`TauCeti.W1p.dist_preciseRepresentative_le_of_segment_chain`). Along each such path the
representative varies by at most $`M` times its length
({name}`TauCeti.W1p.dist_preciseRepresentative_le_of_segment_subset`), so {forward_lean}`ū` varies
by at most $`C \delta M` between points at distance less than $`\delta`, and the balls of the cover
chain any point of the preconnected set $`\Omega` to any other
({name}`IsPreconnected.dist_le_card_mul_of_dist_lt`).

For $`u \in W^{1,\infty}(\Omega)` this is the *Poincaré–Wirtinger inequality at $`p = \infty`* with
an explicit constant: for every $`S \subseteq \Omega` of positive measure,

$`\|u - ⨍_S u\|_{L^\infty(\Omega)} \le N C \delta \|\nabla u\|_{L^\infty(\Omega)}`

({forward}`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_segment_chain`). The constant depends on
$`\Omega` only through the chain data $`C`, $`\delta` and the number $`N` of balls. Bounded
Lipschitz domains have such chain data
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.SegmentChain")}`Set.IsLipschitzDomain.exists_segment_chain`);
the resulting oscillation bound on them is in
{module -checked}`TauCeti.Analysis.Sobolev.LipschitzDomain.Oscillation`.

Both inequalities pass from a pointwise oscillation bound to the $`L^{\infty}` deviation from a mean
by the same averaging step: if {forward_lean}`ū` varies by at most $`K` on $`\Omega`, then the mean
over $`S` lies within $`K` of every value of {forward_lean}`ū` on $`\Omega`
({forward}`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_dist_preciseRepresentative_le`, the
Sobolev case of {name}`TauCeti.eLpNorm_top_sub_setAverage_le_of_ae_dist_le`). On a bounded convex
domain {forward_lean}`ū` is $`\|\nabla u\|_{\infty}`-Lipschitz, so the same step gives the constant
$`\operatorname{diam} \Omega`
({forward}`TauCeti.W1p.eLpNorm_top_value_sub_setAverage_le_of_convex`), which cannot be improved:
for $`u(x) = x` on $`(0, 1)` and $`S` a short interval at $`0`, the deviation from the mean over
$`S` tends to $`\operatorname{diam} \Omega \|\nabla u\|_{\infty} = 1`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.1 and §5.8.2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Metric TauCeti.MeasureTheory
open scoped ENNReal NNReal Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *From oscillation to the $`L^{\infty}` deviation from a mean.* If the precise representative of
$`u \in W^{1,p}(\Omega)` varies by at most {lean}`K` on {lean}`Ω`, then {lean}`u` deviates from its
mean over any set $`S \subseteq \Omega` of positive finite measure by at most {lean}`K`, almost
everywhere on {lean}`Ω`. -/
theorem W1p.eLpNorm_value_sub_setAverage_le_of_dist_preciseRepresentative_le (u : W1p μ Ω p)
    {K : ℝ} (hK : ∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (preciseRepresentative μ (W1p.value u) x) (preciseRepresentative μ (W1p.value u) y) ≤ K)
    {S : Set E} (hS : S ⊆ Ω) (hS0 : μ S ≠ 0) (hSfin : μ S ≠ ∞) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ) ∞ (μ.restrict Ω) ≤
      ENNReal.ofReal K := by
  refine eLpNorm_top_sub_setAverage_le_of_ae_dist_le ?_ (Lp.aestronglyMeasurable _) hS hS0 hSfin
  filter_upwards [W1p.ae_eq_preciseRepresentative u, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx hxΩ
  filter_upwards [W1p.ae_eq_preciseRepresentative u, ae_restrict_mem Ω.isOpen.measurableSet]
    with y hy hyΩ
  rw [hx, hy]
  exact hK x hxΩ y hyΩ

/-- *Oscillation along chart chains.* Suppose that any two points of the preconnected open set
{lean}`Ω` at distance less than {lean}`δ` are joined in {lean}`Ω` by three segments of total length
at most {lean}`C` times their distance, and that {lean}`Ω` is covered by the balls of radius
$`\delta / 2` about the points of {lean}`t`. Then the precise representative of a Sobolev function
whose weak gradient is essentially bounded by {lean}`M` on {lean}`Ω` varies by at most
{lean}`#t * C * δ * M` on {lean}`Ω`. -/
theorem W1p.dist_preciseRepresentative_le_of_segment_chain (u : W1p μ Ω p) {M : ℝ≥0}
    (hM : ∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) (hΩ : IsPreconnected (Ω : Set E))
    {C δ : ℝ≥0} (hchain : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < δ → ∃ a b, segment ℝ x a ⊆ Ω ∧
      segment ℝ a b ⊆ Ω ∧ segment ℝ b y ⊆ Ω ∧ dist x a + dist a b + dist b y ≤ C * dist x y)
    {t : Finset E} (ht : (Ω : Set E) ⊆ ⋃ c ∈ t, ball c (δ / 2)) {x y : E} (hx : x ∈ Ω)
    (hy : y ∈ Ω) :
    dist (preciseRepresentative μ (W1p.value u) x) (preciseRepresentative μ (W1p.value u) y) ≤
      #t * C * δ * M := by
  rw [mul_assoc, mul_assoc]
  refine hΩ.dist_le_card_mul_of_dist_lt (fun z hz w hw hzw ↦ ?_) ht hx hy
  obtain ⟨a, b, hza, hab, hbw, hlen⟩ := hchain z hz w hw hzw
  calc _ ≤ M * (dist z a + dist a b + dist b w) :=
        W1p.dist_preciseRepresentative_le_of_segment_subset u hM hza hab hbw
    _ ≤ M * (C * δ) := by gcongr; exact hlen.trans (by gcongr)
    _ = C * (δ * M) := by ring

/-- *The Poincaré–Wirtinger inequality at $`p = \infty`, with the chart-chain constant.* Under the
hypotheses of {name}`TauCeti.W1p.dist_preciseRepresentative_le_of_segment_chain`, every
$`u \in W^{1,\infty}(\Omega)` deviates from its mean over a set $`S \subseteq \Omega` of positive
measure by at most {lean}`#t * C * δ` times the $`L^{\infty}` norm of its weak gradient. -/
theorem W1p.eLpNorm_value_sub_setAverage_le_of_segment_chain (u : W1p μ Ω ∞)
    (hΩ : IsPreconnected (Ω : Set E)) {C δ : ℝ≥0}
    (hchain : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < δ → ∃ a b, segment ℝ x a ⊆ Ω ∧
      segment ℝ a b ⊆ Ω ∧ segment ℝ b y ⊆ Ω ∧ dist x a + dist a b + dist b y ≤ C * dist x y)
    {t : Finset E} (ht : (Ω : Set E) ⊆ ⋃ c ∈ t, ball c (δ / 2)) {S : Set E} (hS : S ⊆ Ω)
    (hS0 : μ S ≠ 0) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ) ∞ (μ.restrict Ω) ≤
      ENNReal.ofReal (#t * C * δ) * ‖W1p.gradient u‖ₑ := by
  -- `Ω` lies in finitely many balls, so it is bounded and `S` has finite measure.
  have hSfin : μ S ≠ ∞ :=
    (((Bornology.isBounded_biUnion_finset t).2 fun _ _ ↦ isBounded_ball).subset
      (hS.trans ht)).measure_lt_top.ne
  refine (W1p.eLpNorm_value_sub_setAverage_le_of_dist_preciseRepresentative_le u
    (K := #t * C * δ * ‖W1p.gradient u‖₊)
    (fun x hx y hy ↦ W1p.dist_preciseRepresentative_le_of_segment_chain u
      (Lp.ae_norm_le_norm_top _) hΩ hchain ht hx hy) hS hS0 hSfin).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

/-- *The Poincaré–Wirtinger inequality at $`p = \infty` on a bounded convex domain.* Every
$`u \in W^{1,\infty}(\Omega)` deviates from its mean over a set $`S \subseteq \Omega` of positive
measure by at most $`\operatorname{diam} \Omega` times the $`L^{\infty}` norm of its weak gradient,
almost everywhere on {lean}`Ω`. -/
theorem W1p.eLpNorm_top_value_sub_setAverage_le_of_convex (u : W1p μ Ω ∞)
    (hconv : Convex ℝ (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS : S ⊆ Ω) (hS0 : μ S ≠ 0) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂μ) ∞ (μ.restrict Ω) ≤
      ENNReal.ofReal (diam (Ω : Set E)) * ‖W1p.gradient u‖ₑ := by
  refine (W1p.eLpNorm_value_sub_setAverage_le_of_dist_preciseRepresentative_le u
    (K := diam (Ω : Set E) * ‖W1p.gradient u‖₊) (fun x hx y hy ↦ ?_) hS hS0
    (hb.subset hS).measure_lt_top.ne).trans_eq ?_
  · calc _ ≤ ‖W1p.gradient u‖₊ * dist x y :=
          (W1p.lipschitzOnWith_preciseRepresentative_of_convex u hconv le_rfl).dist_le_mul
            x hx y hy
      _ ≤ ‖W1p.gradient u‖₊ * diam (Ω : Set E) := by gcongr; exact dist_le_diam_of_mem hb hx hy
      _ = _ := mul_comm _ _
  · rw [ENNReal.ofReal_mul diam_nonneg, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

end TauCeti
