/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.AdmissibleBoundaryPart
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Normed.Module.DiamFrontier
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Trace.Epigraph.AdmissibleBoundaryPart
import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.Localization
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Boundary parts of a Lipschitz domain: trace characterization and Poincaré–Friedrichs

Let $`\Omega \subseteq \mathbb{R} \times E` be a bounded Lipschitz domain, $`\sigma` normalized
$`\dim E`-dimensional Euclidean Hausdorff measure on $`\operatorname{frontier}(\Omega)`,
$`T : W^{1,p}(\Omega) \to L^p(\operatorname{frontier}(\Omega), \sigma)` the trace operator
({name}`TauCeti.W1p.frontierTrace`), $`1 \le p < \infty`, and $`\Gamma` a set. This file proves the
following facts about the space $`W^{1,p}_{\Gamma}(\Omega)` of Sobolev functions vanishing on
$`\Gamma` ({name}`TauCeti.w1pVanishingOnSubmodule`).

* With no boundary part, nothing is imposed: $`W^{1,p}_{\emptyset}(\Omega) = W^{1,p}(\Omega)`,
  because restrictions of test functions on the whole space are dense in $`W^{1,p}(\Omega)`. This
  holds on every bounded Lipschitz domain of a finite-dimensional inner product space, for every
  additive Haar measure.
* Every $`u \in W^{1,p}_{\Gamma}(\Omega)` has trace zero $`\sigma`-almost everywhere on $`\Gamma`.
  The generators vanish on $`\operatorname{closure}(\Gamma)` and are continuous up to the boundary,
  so their traces vanish there, and the trace is continuous. No regularity of $`\Gamma` is used. In
  a boundary-part chart ({name}`Set.IsBoundaryPartChart`), which presents $`\Gamma` inside its
  cylinder as the part of the graph over a base region $`B`, zero trace on $`\Gamma` is zero local
  chart trace on $`B`.
* Conversely, for $`\Gamma` missing $`\Omega`, a function whose trace vanishes on $`\Gamma` lies in
  $`W^{1,p}_{\Gamma}(\Omega)` as soon as it does so near each point of
  $`\operatorname{closure}(\Gamma) \cap \operatorname{closure}(\operatorname{frontier}(\Omega) \setminus \Gamma)`,
  the relative boundary of $`\Gamma` in the frontier, where the Dirichlet and Neumann parts meet.
  Membership in $`W^{1,p}_{\Gamma}(\Omega)` is local
  ({name}`TauCeti.mem_w1pVanishingOnSubmodule_of_forall_mem_closure`); away from
  $`\operatorname{closure}(\Gamma)` a cutoff product lies in $`W^{1,p}_{\Gamma}(\Omega)` by density,
  and near a point around which the frontier lies in $`\Gamma` it has zero trace, so it lies in
  $`W^{1,p}_0(\Omega)`. In particular the trace characterization
  $`W^{1,p}_{\Gamma}(\Omega) = \{u \mid T u = 0 \text{ on } \Gamma\}` holds when
  $`\operatorname{closure}(\Gamma)` and
  $`\operatorname{closure}(\operatorname{frontier}(\Omega) \setminus \Gamma)` are disjoint.
* *The trace characterization* $`W^{1,p}_{\Gamma}(\Omega) = \{u \mid T u = 0 \text{ on } \Gamma\}`
  holds for every admissible boundary part $`\Gamma` ({name}`Set.IsAdmissibleBoundaryPart`). Near a
  point of the relative boundary of $`\Gamma`, a boundary-part chart presents $`\Gamma` as the part
  of a Lipschitz graph over an admissible base region $`B`. For a cutoff $`\psi` supported in its
  cylinder, zero trace on $`\Gamma` is zero graph trace over $`B` of the chart localization of
  $`\psi u`, which then vanishes on the part of the graph over $`B`
  ({name (full := TauCeti.W1p.mem_w1pVanishingOnSubmodule_iff_normalEpigraphTrace_ae_eq_zero_of_isAdmissibleBaseRegion)}`W1p.mem_w1pVanishingOnSubmodule_iff_normalEpigraphTrace_ae_eq_zero_of_isAdmissibleBaseRegion`),
  and undoing the localization gives $`\psi u \in W^{1,p}_{\Gamma}(\Omega)`. Equivalently,
  $`u - g \in W^{1,p}_{\Gamma}(\Omega)` is the Dirichlet condition $`T u = T g` on $`\Gamma`.
* *Poincaré–Friedrichs*: if $`\Omega` is moreover connected and $`\Gamma` charges the frontier,
  $`\sigma(\Gamma) > 0`, there is a constant $`C` with
  $`\|u\|_{L^p(\Omega)} \le C \|\nabla u\|_{L^p(\Omega)}` for every
  $`u \in W^{1,p}_{\Gamma}(\Omega)`. The argument is Peetre's compact-error estimate, in the form
  {name}`TauCeti.W1p.exists_norm_value_le_mul_norm_gradient_of_isCompactOperator` shared with
  Poincaré–Wirtinger, with Rellich compactness of $`W^{1,p}(\Omega) \to L^p(\Omega)`
  ({name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith`) as the compact error. It
  needs the gradient to have no kernel on the closed subspace $`W^{1,p}_{\Gamma}(\Omega)`: a
  function there with zero gradient is a constant $`c` on the connected $`\Omega`, its trace is
  $`c`, and the trace vanishes on $`\Gamma`, a set of positive surface measure, so $`c = 0`.

The hypothesis $`\sigma(\Gamma) > 0` cannot be dropped: for $`\Gamma = \emptyset` the constant $`1`
has zero gradient and nonzero norm. Neither can connectedness: on two disjoint balls with $`\Gamma`
on the frontier of the first, the function equal to $`0` on the first ball and $`1` on the second is
a counterexample.

Beyond the empty case, stated above in that generality, the other facts also hold on a bounded
Lipschitz domain $`U` of a finite-dimensional inner product space $`F` such as
{forward_lean}`EuclideanSpace ℝ ι`, where boundary-value problems are stated: zero trace on
$`\Gamma`, the trace characterization when the relative boundary of $`\Gamma` is empty and for every
admissible boundary part, and the Poincaré–Friedrichs inequality. They use the trace
{name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain` and $`(\dim F - 1)`-dimensional surface
measure. Both traces vanish on $`\Gamma` by
{name}`TauCeti.W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule`, the intrinsic one for every
additive Haar measure. The trace characterizations and the Poincaré–Friedrichs inequality are
transported from the model space along a boundary chart of $`U`, an affine isometry onto a Lipschitz
domain of $`\mathbb{R} \times E`; in its coordinates the trace of $`U` is the model-space trace
({name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_frontierTrace_compAffineIsometryEquivL`),
and an admissible boundary part of $`U` is one of the image
({name}`Set.IsAdmissibleBoundaryPart.image`).

## Main declarations

* {forward}`TauCeti.w1pVanishingOnSubmodule_empty_of_isLipschitzDomain`:
  $`W^{1,p}_{\emptyset}(U) = W^{1,p}(U)`.
* {forward}`TauCeti.W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule`: functions in
  $`W^{1,p}_{\Gamma}(\Omega)` have zero trace on $`\Gamma`.
* {forward}`TauCeti.W1p.lipschitzChartTrace_ae_eq_zero_of_isBoundaryPartChart`: zero trace on
  $`\Gamma` gives zero local trace over the base region of a boundary-part chart.
* {forward}`TauCeti.W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter`:
  the converse reduced to neighbourhoods of the relative boundary of $`\Gamma`, and
  {forward}`TauCeti.W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_disjoint_closure`:
  the trace characterization when that relative boundary is empty.
* {forward}`TauCeti.W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_isBoundaryPartChart`: the
  converse for cutoffs supported in a boundary-part chart with admissible base region.
* {forward (full := TauCeti.W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart)}`W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart`:
  the trace characterization of $`W^{1,p}_{\Gamma}(\Omega)` for an admissible boundary part, and
  {forward (full := TauCeti.W1p.sub_mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_of_isAdmissibleBoundaryPart)}`W1p.sub_mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_of_isAdmissibleBoundaryPart`:
  its form as the Dirichlet condition on $`\Gamma`.
* {forward}`TauCeti.W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule`: the
  Poincaré–Friedrichs inequality on $`W^{1,p}_{\Gamma}(\Omega)`, and its form
  {forward (full := TauCeti.W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_affineIsometryEquiv)}`W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_affineIsometryEquiv`
  on an open set carried onto $`\Omega` by an affine isometry, such as a domain in
  {forward_lean}`EuclideanSpace ℝ ι`.
* {forward}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule`,
  {forward}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_sub_mem_w1pVanishingOnSubmodule`
  and
  {forward (full := TauCeti.W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain)}`W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain`:
  the zero trace on $`\Gamma`, the Dirichlet condition it gives, and the Poincaré–Friedrichs
  inequality on a Lipschitz domain of a Euclidean space.
* {forward (full := TauCeti.W1p.mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_disjoint_closure)}`mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_disjoint_closure`,
  in the namespace {name}`TauCeti.W1p`: the trace characterization on a Lipschitz domain of a
  Euclidean space when the relative boundary of $`\Gamma` is empty.
* {forward (full := Set.IsAdmissibleBoundaryPart.mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero)}`mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero`
  and
  {forward (full := Set.IsAdmissibleBoundaryPart.sub_mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq)}`sub_mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq`,
  in the namespace {name}`Set.IsAdmissibleBoundaryPart`: the trace characterization on a Lipschitz
  domain of a Euclidean space for an admissible boundary part, and its form as the Dirichlet
  condition on $`\Gamma`.

## References

* S. Bauer, D. Pauly, M. Schomburg, *The Maxwell compactness property in bounded weak Lipschitz
  domains with mixed boundary conditions*, SIAM J. Math. Anal. 48 (2016), Lemma 3.1 and
  Appendix A (the trace characterization for $`p = 2` in dimension three, by localization in
  boundary charts) and Theorem 4.8 (the Poincaré–Friedrichs inequality for $`p = 2` in dimension
  three).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.1, Theorem 1 (the compactness
  argument for Poincaré inequalities).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient ContDiff Topology

universe u

namespace TauCeti

/-- *No boundary part, no condition.* On a bounded Lipschitz domain {lean}`U` of a nontrivial
finite-dimensional real inner product space, for every additive Haar measure and $`p < \infty`,
$`W^{1,p}_{\emptyset}(U)` is all of $`W^{1,p}(U)`: every restriction of a test function on the whole
space is a generator, and these are dense. -/
theorem w1pVanishingOnSubmodule_empty_of_isLipschitzDomain {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (U : Set F)) :
    w1pVanishingOnSubmodule mu U p ∅ = ⊤ :=
  w1pVanishingOnSubmodule_empty_eq_top_iff.2
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain hp hU hb)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Γ : Set (WithLp 2 (ℝ × E))}

/-- *Functions vanishing on {lean}`Γ` have zero trace on {lean}`Γ`.* On a bounded Lipschitz domain
and for $`p < \infty`, the trace of every $`u \in W^{1,p}_{\Gamma}(\Omega)` vanishes almost
everywhere on {lean}`Γ` for surface measure on the frontier. No regularity of {lean}`Γ` is assumed.
-/
theorem W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω p}
    (hu : u ∈ w1pVanishingOnSubmodule volume Ω p Γ) :
    W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0 :=
  W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule (fun φ =>
    W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)) hu

/-- *Zero trace on a boundary part gives zero chart trace over its base region.* On a bounded
Lipschitz domain and for $`p < \infty`, let a Lipschitz chart present {lean}`Γ`, inside its
cylinder, as the part of the graph lying over the base region {lean}`B`
({name}`Set.IsBoundaryPartChart`). If the trace of {lean}`u` vanishes almost everywhere on {lean}`Γ`
for surface measure, then the local trace of {lean}`u` through the chart vanishes at almost every
point of {lean}`B`. -/
theorem W1p.lipschitzChartTrace_ae_eq_zero_of_isBoundaryPartChart (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ} {B : Set E}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsBoundaryPartChart Γ e φ L' a b B) (hφ : φ 0 = 0)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0) :
    ∀ᵐ y ∂(volume : Measure E), y ∈ B → W1p.lipschitzChartTrace hp
      (hc.isLipschitzChart.isLipschitzChartWith hφ) ψ hψ hM hψM hgM hs u y = 0 := by
  have h := hc.isLipschitzChart.isLipschitzChartWith hφ
  filter_upwards [W1p.lipschitzChartTrace_ae_eq_zero_of_frontierTrace_ae_eq_zero hp hΩ hb h hψ hM
      hψM hgM hs hu, W1p.lipschitzChartTrace_ae_eq_zero_of_notMem hp hΩ hb h hψ hM hψM hgM hs u]
    with y hyΓ hyC hyB
  -- Inside the cylinder the graph point over `y ∈ B` is the image of a point of `Γ`; outside it the
  -- local trace vanishes anyway.
  by_cases hC : normalGraphEmbedding φ y ∈ normalCylinder a b
  · exact hyΓ (hc.setOf_inter_normalCylinder_subset ⟨by simpa using hyB, hC⟩)
  · exact hyC hC

/-- On a connected domain, a function of $`W^{1,p}_{\Gamma}(\Omega)` with zero gradient vanishes
when {lean}`Γ` charges the frontier: it is a constant, which is its trace, and the trace vanishes on
{lean}`Γ`. -/
private theorem W1p.eq_zero_of_gradient_eq_zero_of_mem_w1pVanishingOnSubmodule
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
      (Γ ∩ frontier (Ω : Set (WithLp 2 (ℝ × E)))) ≠ 0)
    {u : W1p volume Ω p} (hu : u ∈ w1pVanishingOnSubmodule volume Ω p Γ)
    (hgrad : W1p.gradient u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  -- The surface measure on `Γ` is nonzero, so a property holding almost everywhere there holds
  -- somewhere.
  have hne : ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ ≠ 0 := by
    rwa [← Measure.measure_univ_ne_zero, Measure.restrict_apply_univ,
      Measure.restrict_apply' isClosed_frontier.measurableSet]
  have : (ae (((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ)).NeBot := ae_neBot.2 hne
  -- The trace of `u` is `c` on the frontier and `0` on `Γ`.
  obtain ⟨x, hxc, hx0⟩ := ((ae_restrict_of_ae (W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb
    (f := fun _ => c) continuousOn_const hc)).and
      (W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hΩ hb hu)).exists
  obtain rfl : c = 0 := by simpa using hxc.symm.trans hx0
  exact W1p.ext_value (by rw [map_zero]; exact Lp.eq_zero_iff_ae_eq_zero.2 hc)

/-- *The Poincaré–Friedrichs inequality.* Let {lean}`Ω` be a bounded connected Lipschitz domain, let
$`1 \le p < \infty`, and let {lean}`Γ` be a set meeting the frontier in a set of positive surface
measure. Then there is a constant $`C` with $`\|u\|_{L^p(\Omega)} \le C \|\nabla u\|_{L^p(\Omega)}`
for every $`u \in W^{1,p}_{\Gamma}(\Omega)`. The constant depends on {lean}`Ω`, {lean}`Γ` and
{lean}`p`, and is not explicit. -/
theorem W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
      (Γ ∩ frontier (Ω : Set (WithLp 2 (ℝ × E)))) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ w1pVanishingOnSubmodule volume Ω p Γ,
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
  -- The gradient has trivial kernel on the closed subspace `W^{1,p}_Γ(Ω)`.
  have hdisj : Disjoint (W1p.gradient (mu := volume) (Omega := Ω) (p := p)).ker
      (w1pVanishingOnSubmodule volume Ω p Γ).toSubmodule := by
    rw [Submodule.disjoint_def]
    intro u hgrad hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hgrad
    exact W1p.eq_zero_of_gradient_eq_zero_of_mem_w1pVanishingOnSubmodule hp hΩ hb hconn hΓ hu
      hgrad
  -- Rellich compactness of the value map makes the gradient bounded below there.
  exact W1p.exists_norm_value_le_mul_norm_gradient_of_isCompactOperator
    (W1p.isCompactOperator_value_of_isLipschitzDomainWith hΩ hb)
    (w1pVanishingOnSubmodule volume Ω p Γ).isClosed hdisj

/-- *The Poincaré–Friedrichs inequality on an isometric copy of a Lipschitz domain.* Let an affine
isometry {lean}`e` carry the open set {lean}`U` of a finite-dimensional inner product space onto a
bounded Lipschitz domain $`\Omega \subseteq \mathbb{R} \times E`, let {lean}`U` be connected, let
$`1 \le p < \infty`, and let {lean}`Γ'` meet the frontier of {lean}`U` in a set of positive surface
measure. Then there is a constant $`C` with $`\|u\|_{L^p(U)} \le C \|\nabla u\|_{L^p(U)}` for every
$`u \in W^{1,p}_{\Gamma'}(U)`. -/
theorem
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_affineIsometryEquiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {U : Opens F} {Γ' : Set F}
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hΩU : (Ω : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' U)
    (hconn : IsPreconnected (U : Set F))
    (hΓ : (μHE[finrank ℝ E] : Measure F) (Γ' ∩ frontier (U : Set F)) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ w1pVanishingOnSubmodule volume U p Γ',
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
  -- Transport the connectedness of `U` and the surface measure of `Γ'` to `Ω` along `e`.
  have hconnΩ : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))) := by
    rw [hΩU]
    exact e.symm.toHomeomorph.isPreconnected_preimage.2 hconn
  have hΓΩ : (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
      (e.symm ⁻¹' Γ' ∩ frontier (Ω : Set (WithLp 2 (ℝ × E)))) ≠ 0 := by
    have hfr : ⇑e.symm ⁻¹' frontier (U : Set F) = frontier (e.symm ⁻¹' U) :=
      e.symm.toHomeomorph.preimage_frontier _
    rwa [hΩU, ← hfr, ← preimage_inter, e.symm.isometry.euclideanHausdorffMeasure_preimage,
      e.symm.surjective.range_eq, inter_univ]
  obtain ⟨C, hC, hPF⟩ := W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule
    hp hΩ hb hconnΩ hΓΩ
  refine ⟨C, hC, fun u hu => ?_⟩
  have h := hPF _ (W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule e.symm hΩU hu)
  rwa [W1p.norm_value_compAffineIsometryEquivL, W1p.norm_gradient_compAffineIsometryEquivL] at h

/-! ### The trace characterization away from the relative boundary of $`\Gamma`

The trace characterization $`W^{1,p}_{\Gamma}(\Omega) = \{u \mid T u = 0 \text{ on } \Gamma\}` is
local. Away from $`\operatorname{closure}(\Gamma)`, a cutoff product $`\psi u` vanishes near
$`\Gamma` and lies in $`W^{1,p}_{\Gamma}(\Omega)` outright. Near a point of $`\Gamma` around which
the frontier lies in $`\Gamma`, the trace of $`\psi u` is $`\psi T u`, which vanishes on the whole
frontier, so $`\psi u \in W^{1,p}_0(\Omega)`. The only points where more is needed are those of
$`\operatorname{closure}(\Gamma) \cap \operatorname{closure}(\operatorname{frontier}(\Omega) \setminus \Gamma)`,
the relative boundary of $`\Gamma` in the frontier, where the Dirichlet and Neumann parts meet. -/

/-- *Cutoffs supported away from {lean}`closure Γ`.* On a bounded Lipschitz domain and for
$`p < \infty`, if the support of {lean}`ψ` misses {lean}`closure Γ`, then
$`\psi u \in W^{1,p}_{\Gamma}(\Omega)` for every $`u \in W^{1,p}(\Omega)`. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_disjoint (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hψΓ : Disjoint (tsupport ψ) (closure Γ)) (u : W1p volume Ω p) :
    W1p.contDiffSMul ψ hψ hM hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  have hu : u ∈ w1pVanishingOnSubmodule volume Ω p ∅ := by
    rw [w1pVanishingOnSubmodule_empty_of_isLipschitzDomain hp hΩ.isLipschitzDomain hb]
    exact ClosedSubmodule.mem_top
  simpa only [empty_union] using
    W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_union hψ hM hψM hgM hψΓ hu

/-- *Cutoffs supported where the frontier lies in {lean}`Γ`.* On a bounded Lipschitz domain and for
$`p < \infty`, let {lean}`Γ` miss {lean}`Ω` and let the trace of {lean}`u` vanish almost everywhere
on {lean}`Γ`. If every frontier point in the support of {lean}`ψ` lies in {lean}`Γ`, then
$`\psi u \in W^{1,p}_0(\Omega) \subseteq W^{1,p}_{\Gamma}(\Omega)`. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hψΓ : frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport ψ ⊆ Γ) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0) :
    W1p.contDiffSMul ψ hψ hM hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  refine w1p0Submodule_le_w1pVanishingOnSubmodule hΓΩ ?_
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp hΩ hb, Lp.eq_zero_iff_ae_eq_zero]
  -- The trace of `u` vanishes at almost every frontier point of the support of `ψ`.
  have hS : MeasurableSet (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport ψ) :=
    isClosed_frontier.measurableSet.inter (isClosed_tsupport ψ).measurableSet
  have hu' : ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))),
      x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport ψ →
        W1p.frontierTrace hp hΩ hb u x = 0 := by
    rw [Measure.restrict_restrict' isClosed_frontier.measurableSet] at hu
    exact (ae_restrict_iff' hS).1
      (ae_restrict_of_ae_restrict_of_subset (subset_inter hψΓ inter_subset_left) hu)
  -- So the trace `ψ T u` of `ψ u` vanishes almost everywhere on the frontier.
  filter_upwards [W1p.frontierTrace_contDiffSMul_ae hp hΩ hb hψ hM hψM hgM u,
    ae_restrict_of_ae hu', ae_restrict_mem isClosed_frontier.measurableSet] with x hx hux hxF
  rw [hx, Pi.zero_apply]
  by_cases hxψ : x ∈ tsupport ψ
  · rw [hux ⟨hxF, hxψ⟩, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hxψ, zero_mul]

/-- *Reduction of the trace characterization to the relative boundary of {lean}`Γ`.* On a bounded
Lipschitz domain and for $`p < \infty`, let {lean}`Γ` miss {lean}`Ω` and let the trace of
$`u \in W^{1,p}(\Omega)` vanish almost everywhere on {lean}`Γ`. Suppose that every point of
{lean}`closure Γ ∩ closure (frontier Ω \ Γ)` has a neighbourhood $`U` such that
$`\psi u \in W^{1,p}_{\Gamma}(\Omega)` for every smooth $`\psi` bounded together with its gradient
on {lean}`Ω` and supported in $`U`. Then $`u \in W^{1,p}_{\Gamma}(\Omega)`. -/
theorem W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0)
    (hloc : ∀ x ∈ closure Γ ∩ closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ), ∃ U ∈ 𝓝 x,
      ∀ (ψ : WithLp 2 (ℝ × E) → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
        (hψM : ∀ y ∈ Ω, |ψ y| ≤ M) (hgM : ∀ y ∈ Ω, ‖∇ ψ y‖ ≤ M), tsupport ψ ⊆ U →
          W1p.contDiffSMul ψ hψ hM hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ) :
    u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  refine mem_w1pVanishingOnSubmodule_of_forall_mem_closure hb fun x _ => ?_
  by_cases hxΓ : x ∈ closure Γ
  · by_cases hxF : x ∈ closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ)
    · exact hloc x ⟨hxΓ, hxF⟩
    -- Near `x` every frontier point lies in `Γ`.
    refine ⟨(closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ))ᶜ,
      isClosed_closure.isOpen_compl.mem_nhds hxF, fun ψ hψ M hM hψM hgM hψU => ?_⟩
    refine W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero hp hΩ hb hΓΩ
      hψ hM hψM hgM (fun y hy => ?_) hu
    by_contra hyΓ
    exact hψU hy.2 (subset_closure ⟨hy.1, hyΓ⟩)
  -- Near `x` there is no point of `closure Γ`.
  exact ⟨(closure Γ)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxΓ,
    fun ψ hψ M hM hψM hgM hψU => W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_disjoint hp hΩ
      hb hψ hM hψM hgM (subset_compl_iff_disjoint_right.1 hψU) u⟩

/-- *The trace characterization for a boundary part that is closed and open in the frontier.* On a
bounded Lipschitz domain and for $`p < \infty`, let {lean}`Γ` miss {lean}`Ω`, and let
{lean}`closure Γ` be disjoint from {lean}`closure (frontier Ω \ Γ)`, as happens when {lean}`Γ` is
closed and open in the frontier, such as one of the two boundary spheres of an annulus. Then
$`u \in W^{1,p}(\Omega)` lies in $`W^{1,p}_{\Gamma}(\Omega)` exactly when its trace vanishes almost
everywhere on {lean}`Γ`. -/
theorem W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_disjoint_closure
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : Disjoint (closure Γ) (closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ)))
    (u : W1p volume Ω p) :
    u ∈ w1pVanishingOnSubmodule volume Ω p Γ ↔
      W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0 :=
  ⟨W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hΩ hb, fun hu =>
    W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter hp hΩ
      hb hΓΩ hu fun x hx => absurd hx (disjoint_iff_inter_eq_empty.1 hΓ ▸ notMem_empty x)⟩

/-- *Zero trace on {lean}`Γ` gives vanishing on {lean}`Γ` inside a boundary-part chart.* On a
bounded Lipschitz domain and for $`p < \infty`, let a Lipschitz chart centred on the graph present
{lean}`Γ`, inside its cylinder, as the part of the graph lying over an admissible base region
{lean}`B`. If the trace of {lean}`u` vanishes almost everywhere on {lean}`Γ`, then
$`\psi u \in W^{1,p}_{\Gamma}(\Omega)` for every smooth cutoff {lean}`ψ` supported in the cylinder.
-/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_isBoundaryPartChart
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ} {B : Set E}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsBoundaryPartChart Γ e φ L' a b B) (hφ : φ 0 = 0)
    (hB : B.IsAdmissibleBaseRegion E')
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0) :
    W1p.contDiffSMul ψ hψ hM hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  have h := hc.isLipschitzChart.isLipschitzChartWith hφ
  -- The localization of `u` has zero graph trace over `B`, so it vanishes on the part of the
  -- graph over `B`, and undoing the localization gives `ψ u ∈ W^{1,p}_Γ(Ω)`.
  refine W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_lipschitzChartLocalizeL_mem h hψ hM hψM
    hgM hs hc.inter_preimage_normalCylinder_subset
    ((W1p.mem_w1pVanishingOnSubmodule_iff_normalEpigraphTrace_ae_eq_zero_of_isAdmissibleBaseRegion
      hp h.lipschitzWith hB _).2 ?_)
  simpa only [W1p.lipschitzChartTrace_apply] using
    W1p.lipschitzChartTrace_ae_eq_zero_of_isBoundaryPartChart hp hΩ hb hc hφ hψ hM hψM hgM hs hu

/-- *The trace characterization of $`W^{1,p}_{\Gamma}(\Omega)`.* Let {lean}`Ω` be a bounded
Lipschitz domain, let {lean}`Γ` be an admissible boundary part of {lean}`Ω`
({name}`Set.IsAdmissibleBoundaryPart`), and let $`1 \le p < \infty`. Then $`u \in W^{1,p}(\Omega)`
lies in $`W^{1,p}_{\Gamma}(\Omega)` exactly when its trace vanishes almost everywhere on {lean}`Γ`
for surface measure on the frontier. -/
theorem W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : (Ω : Set (WithLp 2 (ℝ × E))).IsAdmissibleBoundaryPart Γ E E') (u : W1p volume Ω p) :
    u ∈ w1pVanishingOnSubmodule volume Ω p Γ ↔
      W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0 := by
  refine ⟨W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hΩ hb, fun hu => ?_⟩
  have hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E))) :=
    (disjoint_frontier_iff_isOpen.2 Ω.isOpen).mono_left hΓ.subset_frontier
  refine W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter hp
    hΩ hb hΓΩ hu fun x hx => ?_
  -- The point `x` lies on the frontier, so it is the centre of a boundary-part chart, inside whose
  -- cylinder every cutoff product lies in `W^{1,p}_Γ(Ω)`.
  have hxF : x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) :=
    isClosed_frontier.closure_subset_iff.2 hΓ.subset_frontier hx.1
  obtain ⟨e, φ, K, a, b, B, hc, hB, hex⟩ := hΓ.exists_isBoundaryPartChart x hxF
  have hxC : e x ∈ normalCylinder a b := hex ▸ zero_mem_normalCylinder
    hc.isLipschitzChart.height_pos hc.isLipschitzChart.radius_pos
  have hφ : φ 0 = 0 := hc.isLipschitzChart.apply_zero_of_mem_frontier hxF hex
  exact ⟨e ⁻¹' normalCylinder a b,
    ((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds hxC,
    fun ψ hψ M hM hψM hgM hs => W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_isBoundaryPartChart
      hp hΩ hb hc hφ hB hψ hM hψM hgM hs hu⟩

/-- *The Dirichlet condition on an admissible boundary part.* On a bounded Lipschitz domain, for an
admissible boundary part {lean}`Γ` and $`1 \le p < \infty`, $`u - g \in W^{1,p}_{\Gamma}(\Omega)`
holds exactly when the traces of {lean}`u` and {lean}`g` agree almost everywhere on {lean}`Γ` for
surface measure on the frontier. -/
theorem W1p.sub_mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_of_isAdmissibleBoundaryPart
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : (Ω : Set (WithLp 2 (ℝ × E))).IsAdmissibleBoundaryPart Γ E E') (u g : W1p volume Ω p) :
    u - g ∈ w1pVanishingOnSubmodule volume Ω p Γ ↔
      W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] W1p.frontierTrace hp hΩ hb g := by
  rw [W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart hp
    hΩ hb hΓ, map_sub]
  exact Lp.coeFn_sub_ae_eq_zero_iff _ _

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {U : Opens F} {Γ' : Set F}
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- *Functions vanishing on $`\Gamma` have zero trace on $`\Gamma`, on a Lipschitz domain of a
Euclidean space.* Let {lean}`U` be a bounded open subset of a nontrivial finite-dimensional real
inner product space satisfying the Lipschitz-domain condition, let $`\mu` be an additive Haar
measure and $`1 \le p < \infty`. The trace ({name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) of
every $`u \in W^{1,p}_{\Gamma'}(U)` vanishes almost everywhere on {lean}`Γ'` for surface measure on
the frontier. No regularity of {lean}`Γ'` is assumed. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule
    [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    {u : W1p mu U p} (hu : u ∈ w1pVanishingOnSubmodule mu U p Γ') :
    W1p.frontierTraceOfIsLipschitzDomain (mu := mu) hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0 :=
  W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule (fun φ =>
    W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hU hb φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) le_top φ)) hu

/-- *Functions agreeing modulo $`W^{1,p}_{\Gamma}` have the same trace on $`\Gamma`.* On a bounded
Lipschitz domain {lean}`U` of a Euclidean space and for $`p < \infty`, if
$`u - g \in W^{1,p}_{\Gamma'}(U)` then $`T u = T g` almost everywhere on {lean}`Γ'` for surface
measure on the frontier. This is the Dirichlet condition $`u = g` on {lean}`Γ'` that membership of
$`u - g` in $`W^{1,p}_{\Gamma'}(U)` imposes. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_sub_mem_w1pVanishingOnSubmodule
    [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    {u g : W1p mu U p} (hug : u - g ∈ w1pVanishingOnSubmodule mu U p Γ') :
    W1p.frontierTraceOfIsLipschitzDomain (mu := mu) hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ']
        W1p.frontierTraceOfIsLipschitzDomain (mu := mu) hp hU hb g := by
  have h0 := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU
    hb hug
  rw [map_sub] at h0
  exact (Lp.coeFn_sub_ae_eq_zero_iff _ _).1 h0

/-- Zero trace on {lean}`Γ'` in a Euclidean Lipschitz domain {lean}`U` gives zero model-space trace
of $`u \circ g^{-1}` on $`g \Gamma'`, in the coordinates of an affine isometry {lean}`g` onto a
Lipschitz domain of the model space. -/
private theorem frontierTrace_compAffineIsometryEquivL_ae_eq_zero [Nontrivial F]
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀)) {W : Opens (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    (hW : (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L)
    (hbW : Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E₀))))
    (hWU : (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' U) {u : W1p volume U p}
    (hu : W1p.frontierTraceOfIsLipschitzDomain hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0) :
    W1p.frontierTrace hp hW hbW (W1p.compAffineIsometryEquivL g.symm hWU u) =ᵐ[
      ((μHE[finrank ℝ E₀] : Measure (WithLp 2 (ℝ × E₀))).restrict
        (frontier (W : Set _))).restrict (g.symm ⁻¹' Γ')] 0 := by
  have hUW : (U : Set F) = g ⁻¹' W := by
    rw [hWU]; ext; simp
  -- `g` carries surface measure on `Γ'` to surface measure on `g Γ'`.
  have hge : MeasurableEmbedding g := g.toHomeomorph.measurableEmbedding
  have hmpΓ := (g.measurePreserving_euclideanHausdorffMeasure_finrank_sub_one_restrict_frontier
    hUW).restrict_preimage_emb hge (g.symm ⁻¹' Γ')
  rw [show ⇑g ⁻¹' (⇑g.symm ⁻¹' Γ') = Γ' by ext; simp] at hmpΓ
  rw [Filter.EventuallyEq, ← hmpΓ.map_eq, hge.ae_map_iff]
  filter_upwards [ae_restrict_of_ae
      (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_frontierTrace_compAffineIsometryEquivL hp hU hb
        g hW hbW hWU u), hu] with x h1 h2
  rw [Pi.zero_apply] at h2 ⊢
  rw [← h1, h2]

omit [MeasurableSpace F] [BorelSpace F] in
/-- *A boundary chart of a Lipschitz domain of a Euclidean space.* A bounded Lipschitz domain
{lean}`U` with nonempty frontier is carried by an affine isometry $`g` onto a bounded Lipschitz
domain $`W` of the model space $`\mathbb{R} \times E'`, once {lean}`E'` has the inner product,
finite dimension and Borel structure of its image in {lean}`F`. These structures are built in the
proof, so this is stated as an eliminator, which carries a property {lean}`Q E'` of the fibre over
to them. -/
private theorem boundaryChart_elim (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F)) (hne : (frontier (U : Set F)).Nonempty)
    {Q : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀], Prop} (hQ : Q E') {P : Prop}
    (k : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [MeasurableSpace E₀] [BorelSpace E₀], Q E₀ → ∀ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀))
      (W : Opens (WithLp 2 (ℝ × E₀))) (L : ℝ≥0),
      (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L →
      Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E₀))) →
      (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' U → P) : P := by
  obtain ⟨g, L, hL⟩ := hU.exists_isLipschitzDomainWith_image hb hne
  -- Give `E'` the inner product, finite dimension and Borel structure of its image in `F`.
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E') := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E' := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E' := e.finiteDimensional_snd
  let _ : MeasurableSpace E' := borel E'
  have _ : BorelSpace E' := ⟨rfl⟩
  exact k E' hQ g ⟨g '' (U : Set F), ((isLipschitzDomainWith_iff _ _).1 hL).1⟩ L hL
    (g.lipschitzWith.isBounded_image hb) (g.toHomeomorph.image_eq_preimage_symm _)

/-- *Transport of a trace characterization from the model space.* On a bounded Lipschitz domain
{lean}`U` of a Euclidean space and for $`p < \infty`, $`u \in W^{1,p}_{\Gamma'}(U)` whenever its
trace vanishes almost everywhere on {lean}`Γ'`, provided that in the coordinates of every boundary
chart $`g` of {lean}`U` (as in {name}`boundaryChart_elim`), zero model-space trace on $`g \Gamma'`
gives vanishing on $`g \Gamma'`. -/
private theorem mem_w1pVanishingOnSubmodule_of_frontierTraceOfIsLipschitzDomain_ae_eq_zero
    [Nontrivial F] (hp : p ≠ (∞ : ℝ≥0∞)) (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F))
    {Q : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀], Prop} (hQ : Q E')
    (H : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [MeasurableSpace E₀] [BorelSpace E₀], Q E₀ → ∀ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀))
      (W : Opens (WithLp 2 (ℝ × E₀))) (L : ℝ≥0)
      (hW : (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L)
      (hbW : Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E₀)))),
      (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' U → ∀ v : W1p volume W p,
      W1p.frontierTrace hp hW hbW v =ᵐ[((μHE[finrank ℝ E₀] : Measure (WithLp 2 (ℝ × E₀))).restrict
        (frontier (W : Set (WithLp 2 (ℝ × E₀))))).restrict (g.symm ⁻¹' Γ')] 0 →
      v ∈ w1pVanishingOnSubmodule volume W p (g.symm ⁻¹' Γ'))
    {u : W1p volume U p}
    (hu : W1p.frontierTraceOfIsLipschitzDomain hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0) :
    u ∈ w1pVanishingOnSubmodule volume U p Γ' := by
  rcases (frontier (U : Set F)).eq_empty_or_nonempty with hfr | hne
  · -- With empty frontier `U` is empty, and `u = 0`.
    have hUe := hb.eq_empty_of_frontier_eq_empty hfr
    rw [show u = 0 from W1p.ext_value (Lp.ext (by simp [hUe, Filter.EventuallyEq]))]
    exact zero_mem _
  refine boundaryChart_elim hU hb hne hQ fun E₀ _ _ _ _ _ hQ₀ g W L hL hbW hWU => ?_
  -- In the coordinates of `g`, the model-space hypothesis applies to `u ∘ g⁻¹` and `g Γ'`.
  rw [← W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff g.symm hWU]
  exact H E₀ hQ₀ g W L hL hbW hWU _
    (frontierTrace_compAffineIsometryEquivL_ae_eq_zero hp hU hb g hL hbW hWU hu)

namespace W1p

/-- *The trace characterization on a Lipschitz domain of a Euclidean space, for a boundary part that
is closed and open in the frontier.* Let {lean}`U` be a bounded open subset of a nontrivial
finite-dimensional real inner product space satisfying the Lipschitz-domain condition, let
$`1 \le p < \infty`, let {lean}`Γ'` miss {lean}`U`, and let {lean}`closure Γ'` be disjoint from
{lean}`closure (frontier U \ Γ')`, as happens for one of the two boundary spheres of an annulus.
Then $`u \in W^{1,p}(U)` lies in $`W^{1,p}_{\Gamma'}(U)` exactly when its trace vanishes almost
everywhere on {lean}`Γ'` for surface measure on the frontier. -/
theorem
    mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_disjoint_closure
    [Nontrivial F] (hp : p ≠ (∞ : ℝ≥0∞)) (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F)) (hΓU : Disjoint Γ' (U : Set F))
    (hΓ : Disjoint (closure Γ') (closure (frontier (U : Set F) \ Γ'))) (u : W1p volume U p) :
    u ∈ w1pVanishingOnSubmodule volume U p Γ' ↔
      W1p.frontierTraceOfIsLipschitzDomain hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
        Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0 := by
  refine ⟨W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU hb,
    mem_w1pVanishingOnSubmodule_of_frontierTraceOfIsLipschitzDomain_ae_eq_zero hp hU hb
      (Q := fun _ _ _ => True) trivial fun E₀ _ _ _ _ _ _ g W L hL hbW hWU => ?_⟩
  have hcl (s : Set F) : closure (g.symm ⁻¹' s) = g.symm ⁻¹' closure s :=
    (g.symm.toHomeomorph.preimage_closure s).symm
  have hfrW : frontier (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' frontier (U : Set F) := by
    rw [hWU]
    exact (g.symm.toHomeomorph.preimage_frontier _).symm
  refine fun v => (W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_disjoint_closure
    hp hL hbW ?_ ?_ v).2
  · rw [hWU]
    exact hΓU.preimage _
  · rw [hfrW, ← preimage_sdiff, hcl, hcl]
    exact hΓ.preimage _

end W1p

/-- *The Poincaré–Friedrichs inequality on a Lipschitz domain of a Euclidean space.* Let {lean}`U`
be a bounded connected open subset of a finite-dimensional real inner product space {lean}`F`
satisfying the Lipschitz-domain condition, let $`1 \le p < \infty`, and let {lean}`Γ'` meet the
frontier of {lean}`U` in a set of positive $`(\dim F - 1)`-dimensional surface measure. Then there
is a constant $`C` with $`\|u\|_{L^p(U)} \le C \|\nabla u\|_{L^p(U)}` for every
$`u \in W^{1,p}_{\Gamma'}(U)`. -/
theorem
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain
    (hp : p ≠ (∞ : ℝ≥0∞)) (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F)) (hconn : IsPreconnected (U : Set F))
    (hΓ : (μHE[finrank ℝ F - 1] : Measure F) (Γ' ∩ frontier (U : Set F)) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ w1pVanishingOnSubmodule volume U p Γ',
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
  -- `Γ'` charges the frontier, so the frontier is nonempty and `U` has a boundary chart `g`.
  have hne : (frontier (U : Set F)).Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.1 h] at hΓ
  refine boundaryChart_elim hU hb hne (Q := fun _ _ _ => True) trivial
    fun E₀ _ _ _ _ _ _ g W L hL hbW hWU => ?_
  rw [← g.linearIsometryEquiv.finrank_snd] at hΓ
  exact
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_affineIsometryEquiv
      hp hL hbW g hWU hconn hΓ

end Intrinsic

end TauCeti

/-! ### Admissible boundary parts of Lipschitz domains of a Euclidean space -/

namespace Set.IsAdmissibleBoundaryPart

open TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {U : Opens F} {Γ' : Set F}
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {E'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [MeasurableSpace E'']
  [BorelSpace E''] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The trace characterization on a Lipschitz domain of a Euclidean space, for an admissible
boundary part.* Let {lean}`U` be a bounded open subset of a nontrivial finite-dimensional real inner
product space, let {lean}`Γ'` be an admissible boundary part of {lean}`U`
({name}`Set.IsAdmissibleBoundaryPart`), so that {lean}`U` is a Lipschitz domain, and let
$`1 \le p < \infty`. Then $`u \in W^{1,p}(U)` lies in $`W^{1,p}_{\Gamma'}(U)` exactly when its trace
vanishes almost everywhere on {lean}`Γ'` for surface measure on the frontier. -/
theorem mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΓ : (U : Set F).IsAdmissibleBoundaryPart Γ' E' E'')
    (hb : Bornology.IsBounded (U : Set F))
    (u : W1p volume U p) :
    u ∈ w1pVanishingOnSubmodule volume U p Γ' ↔
      W1p.frontierTraceOfIsLipschitzDomain hp hΓ.isLipschitzDomain hb u =ᵐ[((μHE[finrank ℝ F - 1] :
        Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0 := by
  have hU := hΓ.isLipschitzDomain
  refine ⟨W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU hb,
    mem_w1pVanishingOnSubmodule_of_frontierTraceOfIsLipschitzDomain_ae_eq_zero hp hU hb
      (Q := fun E₀ _ _ => (U : Set F).IsAdmissibleBoundaryPart Γ' E₀ E'') hΓ
      fun E₀ _ _ _ _ _ hΓ₀ g W L hL hbW hWU => ?_⟩
  -- `g` carries `Γ'` onto an admissible boundary part of `W`.
  have hΓW : (W : Set (WithLp 2 (ℝ × E₀))).IsAdmissibleBoundaryPart (g.symm ⁻¹' Γ') E₀ E'' := by
    have hgU : g '' (U : Set F) = g.symm ⁻¹' U := g.toHomeomorph.image_eq_preimage_symm _
    have hgΓ : g '' Γ' = g.symm ⁻¹' Γ' := g.toHomeomorph.image_eq_preimage_symm _
    rw [hWU, ← hgU, ← hgΓ]
    exact hΓ₀.image g
  exact fun v =>
    (W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart hp hL
      hbW hΓW v).2

/-- *The Dirichlet condition on an admissible boundary part of a Lipschitz domain of a Euclidean
space.* On a bounded open subset {lean}`U` of a nontrivial finite-dimensional real inner product
space, for an admissible boundary part {lean}`Γ'` of {lean}`U` and $`1 \le p < \infty`,
$`u - g \in W^{1,p}_{\Gamma'}(U)` holds exactly when the traces of {lean}`u` and {lean}`g` agree
almost everywhere on {lean}`Γ'` for surface measure on the frontier. -/
theorem sub_mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΓ : (U : Set F).IsAdmissibleBoundaryPart Γ' E' E'')
    (hb : Bornology.IsBounded (U : Set F))
    (u g : W1p volume U p) :
    u - g ∈ w1pVanishingOnSubmodule volume U p Γ' ↔
      W1p.frontierTraceOfIsLipschitzDomain hp hΓ.isLipschitzDomain hb u =ᵐ[((μHE[finrank ℝ F - 1] :
        Measure F).restrict (frontier (U : Set F))).restrict Γ']
          W1p.frontierTraceOfIsLipschitzDomain hp hΓ.isLipschitzDomain hb g := by
  rw [hΓ.mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero hp hb,
    map_sub]
  exact Lp.coeFn_sub_ae_eq_zero_iff _ _

end Set.IsAdmissibleBoundaryPart
