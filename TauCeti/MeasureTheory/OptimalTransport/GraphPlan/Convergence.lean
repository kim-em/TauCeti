/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import TauCeti.MeasureTheory.Function.Lusin
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import scripts.DocRoles

set_option doc.verso true

/-!
# Convergence of transport maps and of their graph plans

Fix a probability measure $`\mu` on $`X`, and let $`T n, T_0 : X \to Y` be almost-everywhere
measurable maps into a second-countable pseudo-emetric space. Their graph plans
$`\operatorname{graphPlan}(T(n), \mu)` are probability measures on $`X \times Y`, and the question
is how the convergence of the plans is related to the convergence of the maps. The answer is that
*narrow convergence is convergence in measure*, which turns statements about deterministic transport
plans into statements about the maps inducing them and back.

The graph plans of $`T(n)` converge weakly to the graph plan of $`T_0` exactly when $`T(n)`
converges to $`T_0` in $`\mu`-measure. From convergence in measure, a subsequence converges almost
everywhere, and almost-everywhere convergence gives the convergence in distribution of the graph
maps along it; the full sequence follows because every subsequence has such a further subsequence.
Conversely, Lusin's theorem makes $`T_0` continuous on a closed set $`F` of nearly full measure, so
that $`\{(x, y) \mid x \in F,\ \varepsilon \le \operatorname{edist}(y, T_0(x))\}` is a closed subset
of $`X \times Y` carrying no mass under the limit graph plan; the portmanteau theorem bounds the
mass the plans of $`T(n)` give it, and that mass is exactly
$`\mu\{x \in F \mid \varepsilon \le \operatorname{edist}(T(n)(x), T_0(x))\}`.

The weak topology on
{name (full := MeasureTheory.ProbabilityMeasure)}`ProbabilityMeasure` $`(X \times Y)` is the one
Mathlib puts on probability measures,
and graph plans are bundled through {name}`MeasureTheory.ProbabilityMeasure.map` along
$`x \mapsto (x, T x)`, whose underlying measure is {name}`TauCeti.graphPlan` by
{name}`TauCeti.toMeasure_map_prodMk_self`.

The $`L^p` refinement, that under convergence in measure the distances
$`\operatorname{dist}(T(n) \cdot, T_0 \cdot)` converge in $`L^p(\mu)` exactly when the family
$`\operatorname{dist}(T(n) \cdot, y_0)` is uniformly integrable, is Vitali's theorem for maps into a
pseudometric space and mentions no graph plan; it is
{name (scope := "TauCeti.MeasureTheory.Function.UniformIntegrable")}`TauCeti.tendsto_eLpNorm_dist_iff_tendstoInMeasure_and_unifIntegrable`
in {module -checked}`TauCeti.MeasureTheory.Function.UniformIntegrable`.

## Main statements

* {forward}`TauCeti.tendsto_map_prodMk_self_iff_tendstoInMeasure` — the graph plans of $`T(n)`
  converge weakly to the graph plan of $`T_0` if and only if $`T(n)` converges to $`T_0` in
  $`\mu`-measure; the two implications are
  {forward}`TauCeti.tendsto_map_prodMk_self_of_tendstoInMeasure`, valid on any topological source,
  and {forward}`TauCeti.tendstoInMeasure_of_tendsto_map_prodMk_self`, which needs $`\mu` weakly
  regular for Lusin's theorem and $`X \times Y` with outer approximation of closed sets for the
  portmanteau theorem; a probability measure on a pseudo-metrizable Borel source has both.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, second edition, Birkhäuser 2008, Lemma 5.4.1, the equivalence between
  narrow convergence of graph plans and convergence in measure.
-/
public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section Narrow

variable {μ : ProbabilityMeasure X} {T : ℕ → X → Y} {T₀ : X → Y}

section OfTendstoInMeasure

variable [TopologicalSpace X] [OpensMeasurableSpace X] [PseudoEMetricSpace Y]
  [OpensMeasurableSpace Y] [SecondCountableTopologyEither X Y]

/-- If the maps $`T(n)` converge to {lean}`T₀` in {lean}`μ`-measure, then their graph plans converge
weakly to the graph plan of {lean}`T₀`. -/
theorem tendsto_map_prodMk_self_of_tendstoInMeasure (hT : ∀ n, AEMeasurable (T n) μ)
    (hT₀ : AEMeasurable T₀ μ) (h : TendstoInMeasure (μ : Measure X) T atTop T₀) :
    Tendsto (fun n ↦ μ.map fun x ↦ (x, T n x)) atTop (𝓝 (μ.map fun x ↦ (x, T₀ x))) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, -, hms⟩ := TendstoInMeasure.exists_seq_tendsto_ae fun ε hε ↦ (h ε hε).comp hns
  -- `TendstoInDistribution.tendsto` is stated with the structure literal
  -- `⟨(μ : Measure X).map _, inferInstance⟩`, which is the definition of `ProbabilityMeasure.map`
  exact ⟨ms, (tendstoInDistribution_of_ae_tendsto (fun k ↦ aemeasurable_prodMk_self (hT _))
    (aemeasurable_prodMk_self hT₀) (hms.mono fun x hx ↦ tendsto_const_nhds.prodMk_nhds hx)).tendsto⟩

end OfTendstoInMeasure

variable [TopologicalSpace X] [OpensMeasurableSpace X] [(μ : Measure X).WeaklyRegular]
  [PseudoEMetricSpace Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]
  [HasOuterApproxClosed (X × Y)]

/-- If the graph plans of $`T(n)` converge weakly to the graph plan of {lean}`T₀`, then $`T(n)`
converges to {lean}`T₀` in {lean}`μ`-measure. -/
theorem tendstoInMeasure_of_tendsto_map_prodMk_self (hT : ∀ n, AEMeasurable (T n) μ)
    (hT₀ : AEMeasurable T₀ μ)
    (h : Tendsto (fun n ↦ μ.map fun x ↦ (x, T n x)) atTop (𝓝 (μ.map fun x ↦ (x, T₀ x)))) :
    TendstoInMeasure (μ : Measure X) T atTop T₀ := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨F, -, hF, hFμ, hFcont⟩ := hT₀.exists_isClosed_measure_sdiff_lt_continuousOn
    nullMeasurableSet_univ (measure_ne_top _ _) hδ2.ne'
  rw [← compl_eq_univ_sdiff] at hFμ
  set C : Set (X × Y) := F ×ˢ univ ∩ {z | ε ≤ edist z.2 (T₀ z.1)} with hC
  have hCclosed : IsClosed C := by
    refine ContinuousOn.preimage_isClosed_of_isClosed (t := Ici ε) ?_ (hF.prod isClosed_univ)
      isClosed_Ici
    exact continuous_edist.comp_continuousOn
      (continuous_snd.continuousOn.prodMk (hFcont.comp continuous_fst.continuousOn
        fun _ hz ↦ (Set.mem_prod.1 hz).1))
  have hCmeas : MeasurableSet C := hCclosed.measurableSet
  have hlim : ((μ.map fun x ↦ (x, T₀ x) : ProbabilityMeasure (X × Y)) : Measure (X × Y)) C = 0 := by
    have hempty : {x | (x, T₀ x) ∈ C} = ∅ := by ext x; simp [hC, hε.ne']
    rw [toMeasure_map_prodMk_self, graphPlan_apply hT₀ hCmeas, hempty, measure_empty]
  have hCn : Tendsto
      (fun n ↦ ((μ.map fun x ↦ (x, T n x) : ProbabilityMeasure (X × Y)) : Measure (X × Y)) C)
      atTop (𝓝 0) := by
    refine tendsto_of_le_liminf_of_limsup_le zero_le ?_
    rw [← hlim]
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hCclosed
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hCn (δ / 2) hδ2] with n hn
  rw [toMeasure_map_prodMk_self, graphPlan_apply (hT n) hCmeas] at hn
  calc (μ : Measure X) {x | ε ≤ edist (T n x) (T₀ x)}
      ≤ (μ : Measure X) ({x | (x, T n x) ∈ C} ∪ Fᶜ) := by
        refine measure_mono fun x hx ↦ ?_
        by_cases hxF : x ∈ F
        · exact Or.inl ⟨⟨hxF, mem_univ _⟩, hx⟩
        · exact Or.inr hxF
    _ ≤ (μ : Measure X) {x | (x, T n x) ∈ C} + (μ : Measure X) Fᶜ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hFμ.le
    _ = δ := ENNReal.add_halves δ

/-- *Narrow convergence of graph plans is convergence in measure.* For a weakly regular probability
measure {lean}`μ` on a space {lean}`X` with measurable opens and almost-everywhere measurable maps
into a second-countable pseudo-emetric space {lean}`Y` such that closed subsets of $`X \times Y` are
outer approximable, the graph plans of $`T(n)` converge weakly to the graph plan of {lean}`T₀` if
and only if $`T(n)` converges to {lean}`T₀` in {lean}`μ`-measure. Both instance hypotheses hold when
{lean}`X` is a pseudo-metrizable Borel space. -/
theorem tendsto_map_prodMk_self_iff_tendstoInMeasure (hT : ∀ n, AEMeasurable (T n) μ)
    (hT₀ : AEMeasurable T₀ μ) :
    Tendsto (fun n ↦ μ.map fun x ↦ (x, T n x)) atTop (𝓝 (μ.map fun x ↦ (x, T₀ x))) ↔
      TendstoInMeasure (μ : Measure X) T atTop T₀ :=
  ⟨tendstoInMeasure_of_tendsto_map_prodMk_self hT hT₀,
    tendsto_map_prodMk_self_of_tendstoInMeasure hT hT₀⟩

end Narrow

end TauCeti
