/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ExternalProduct
public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.Continuous
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Homogeneous symbols lifted from a factor to a product, cut off near an axis

Let $`M_1` and $`M_2` be manifolds modelled on $`\mathbb{R}^{n1}` and $`\mathbb{R}^{n2}`, and chart
$`M_1 \times M_2` on $`\mathbb{R}^{n1+n2}` by products of charts
({name}`TauCeti.prodEuclideanChartedSpace`), as the theory of pseudodifferential operators between
bundles over a manifold modelled on a Euclidean space requires. A covector $`\zeta` at $`(x, y)` has
the components $`\xi = \zeta \circ d\iota_1` on $`T_x M_1` and $`\eta = \zeta \circ d\iota_2` on
$`T_y M_2`, for the inclusions $`\iota_1 = (\cdot, y)` and $`\iota_2 = (x, \cdot)` of the factors
({forward}`TauCeti.prodCotangentFst`, {forward}`TauCeti.prodCotangentSnd`), and $`\zeta = 0` exactly
when $`\xi = 0` and $`\eta = 0`
({forward}`TauCeti.prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff`). The components are
natural under products of diffeomorphisms ({name}`Diffeomorph.prodCongrProdEuclidean`): pulling
$`\zeta` back along $`(h_1, h_2)` pulls back $`\xi` along $`h_1` and $`\eta` along $`h_2`
({forward}`TauCeti.prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean`,
{forward}`TauCeti.prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean`).

A smooth positively homogeneous function $`s(x, \xi)` of degree $`m` on the cotangent bundle of
$`M_1` ({name}`TauCeti.homogeneousCotangentSymbols`), such as the principal symbol of an operator on
$`M_1`, lifts to $`((x, y), \zeta) \mapsto s(x, \xi)` on the cotangent bundle of $`M_1 \times M_2`.
The lift need not be smooth along the covectors with $`\xi = 0` and $`\eta \ne 0`, where $`s` is
evaluated at its zero covector. The remedy, as for the external product of two homogeneous symbols
on Euclidean spaces ({name}`TauCeti.HomogeneousSymbol.externalProduct`), is a conic cutoff. Fix
smooth positively homogeneous functions $`q_1` on $`T\cdot M_1` and $`q_2` on $`T\cdot M_2` of a
common degree $`k > 0`, positive at nonzero covectors, such as the squared norms $`|\xi|^2` and
$`|\eta|^2` of Riemannian metrics, and a conic cutoff $`\chi` ({name}`TauCeti.ConicCutoff`),
vanishing on $`t \le 1/4` and equal to $`1` on $`t \ge 1/2`. The *cut-off lift*

$`((x, y), \zeta) \mapsto \chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta))) s(x, \xi)`

({forward}`TauCeti.conicCutoffFstCotangentSymbol`) is a smooth positively homogeneous function of
degree $`m` on the cotangent bundle of $`M_1 \times M_2`
({forward}`TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`): the cutoff is
$`0` near the nonzero covectors with $`\xi = 0`, and smooth at the other nonzero covectors. It
agrees with the lift of $`s` on the cone $`q_2(y, \eta) \le q_1(x, \xi)` minus the zero covector
({forward}`TauCeti.conicCutoffFstCotangentSymbol_of_le`). The same holds for a function on
$`T\cdot M_2` lifted with the cutoff $`\chi(q_2 / (q_1 + q_2))`
({forward}`TauCeti.conicCutoffSndCotangentSymbol`,
{forward}`TauCeti.conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols`,
{forward}`TauCeti.conicCutoffSndCotangentSymbol_of_le`). Since
$`q_1 / (q_1 + q_2) + q_2 / (q_1 + q_2) = 1`, at every nonzero covector one of the two cutoffs is
$`1`. These are the manifold counterparts of the cutoffs
{name}`TauCeti.HomogeneousSymbol.conicCutoffFst` and
{name}`TauCeti.HomogeneousSymbol.conicCutoffSnd` of homogeneous symbols on Euclidean spaces, which
use $`q_1 = \|\xi\|^2` and $`q_2 = \|\eta\|^2`.

## Smoothness in a covering family of charts

Membership in {name}`TauCeti.homogeneousCotangentSymbols` asks for smoothness of the reading
$`(z, \eta) \mapsto s(e^{-1}(z), \langle \eta, \cdot \rangle \circ de)` in every chart $`e` of the
maximal atlas ({name}`TauCeti.chartCotangentSymbol`). In two charts $`e`, $`e'` the readings differ
by the change of variables $`(z, \eta) \mapsto (\tau(z), (d\tau_z^{-1})^\dagger \eta)` for the
transition $`\tau = e' \circ e^{-1}`
({name}`TauCeti.chartCotangentSymbol_eq_chartCotangentSymbol_trans`), which is smooth. So it
suffices to check smoothness in one chart around each point
({name}`TauCeti.mem_homogeneousCotangentSymbols_of_forall_exists`); for the cut-off lifts these are
the product charts, in which $`\xi` and $`\eta` are read as the two blocks of the frequency
({forward}`TauCeti.prodCotangentFst_innerSL_comp_mvfderiv`,
{forward}`TauCeti.prodCotangentSnd_innerSL_comp_mvfderiv`). A homogeneous function of positive
degree is moreover continuous up to the zero covector in every chart
({name}`TauCeti.continuousOn_chartCotangentSymbol_of_pos`), which makes the cutoff vanish near the
nonzero covectors with $`\xi = 0`.

## Continuity of the uncut lifts

For $`s` of positive degree the lift $`((x, y), \zeta) \mapsto s(x, \xi)` itself
({forward}`TauCeti.liftFstCotangentSymbol`), extended by the value $`s(x, 0) = 0` along the
covectors with $`\xi = 0`, is continuous on the whole cotangent bundle of $`M_1 \times M_2`
({forward}`TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`), though it need not be
smooth along the covectors with $`\xi = 0`: in a product chart it reads as $`s` on the first blocks
of the point and the frequency, which is continuous up to the zero covector, and continuity in one
chart around each point gives continuity in every chart
({name}`TauCeti.continuousOn_chartCotangentSymbol_of_forall_exists`). The cut-off lift is the lift
multiplied by its cutoff ({forward}`TauCeti.conicCutoffFstCotangentSymbol_eq_mul`). Straight lines
from the uncut lifts to the cut-off lifts are therefore continuous homotopies of homogeneous
functions, which is the regularity under which the index of an elliptic operator is invariant along
a homotopy of principal symbols
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index.ContinuousHomotopy")}`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`).
The same holds for the second factor ({forward}`TauCeti.liftSndCotangentSymbol`,
{forward}`TauCeti.continuousOn_chartCotangentSymbol_liftSndCotangentSymbol`).

## Main definitions

* {forward}`TauCeti.prodCotangentFst`, {forward}`TauCeti.prodCotangentSnd`: the components of a
  covector of $`M_1 \times M_2` on the two factors.
* {forward}`TauCeti.liftFstCotangentSymbol` applied to $`s`,
  {forward}`TauCeti.liftSndCotangentSymbol` applied to $`s`: the lifts of a function on the
  cotangent bundle of a factor.
* {forward}`TauCeti.conicCutoffFstCotangentSymbol` applied to $`\chi`, $`q_1`, $`q_2` and $`s`,
  {forward}`TauCeti.conicCutoffSndCotangentSymbol` applied to $`\chi`, $`q_1`, $`q_2` and $`s`:
  the cut-off lifts of a function on the cotangent bundle of a factor.

## Main results

* {forward}`TauCeti.prodCotangentFst_innerSL_comp_mvfderiv_prodEuclidean`,
  {forward}`TauCeti.prodCotangentSnd_innerSL_comp_mvfderiv_prodEuclidean`: the components of a
  covector read in a product chart are the blocks of its frequency, with the special cases
  {forward}`TauCeti.prodCotangentFst_innerSL_comp_mvfderiv` and
  {forward}`TauCeti.prodCotangentSnd_innerSL_comp_mvfderiv` for the charts of $`M_1 \times M_2` at a
  point.
* {forward}`TauCeti.finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean`: the frequency
  of a covector in a product chart has the frequencies of its components as blocks.
* {forward}`TauCeti.prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean`,
  {forward}`TauCeti.prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean`: the components of a
  covector pulled back along a product of diffeomorphisms are the pullbacks of its components.
* {forward}`TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`,
  {forward}`TauCeti.conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols`: the cut-off
  lifts are smooth positively homogeneous functions on the cotangent bundle of $`M_1 \times M_2`.
* {forward}`TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`,
  {forward}`TauCeti.continuousOn_chartCotangentSymbol_liftSndCotangentSymbol`: the lifts of smooth
  homogeneous functions of positive degree are continuous on the cotangent bundle of
  $`M_1 \times M_2`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2 (the external product of symbols) and §9 (the external product of elliptic operators).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Readings of the factors' functions in charts -/

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-- The reading in a chart of a real-valued smooth positively homogeneous function {lean}`q` of
positive degree, positive at the nonzero covectors: it is continuous on the chart target times all
frequencies, smooth at the nonzero frequencies, nonnegative, and positive exactly at the nonzero
frequencies. -/
private theorem chartCotangentSymbol_re_facts {k : ℝ} (hk : 0 < k)
    {q : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    (hq : (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M k)
    (hqpos : ∀ x ξ, ξ ≠ 0 → 0 < q x ξ) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r : CoordinateSpace n × CoordinateSpace n}
    (hr : r.1 ∈ e.target) :
    ContinuousAt (fun r ↦ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re) r ∧
      (r.2 ≠ 0 → ContDiffAt ℝ ∞ (fun r ↦ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re) r) ∧
      0 ≤ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re ∧
      (0 < (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re ↔ r.2 ≠ 0) := by
  have h0 := (mem_homogeneousCotangentSymbols_iff.1 hq).1
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hval : (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re =
      q (e.symm r.1) ((innerSL ℝ r.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm r.1))) := by
    simp [chartCotangentSymbol_apply]
  have hiff := innerSL_comp_mvfderiv_eq_zero_iff he₁ (e.map_target hr) (η := r.2)
  refine ⟨Complex.continuous_re.continuousAt.comp ((continuousOn_chartCotangentSymbol_of_pos hk hq
    he).continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩)),
    fun hr2 ↦ Complex.reCLM.contDiff.contDiffAt.comp r (((mem_homogeneousCotangentSymbols_iff.1
      hq).2.2 e he).contDiffAt ((e.open_target.prod isOpen_ne).mem_nhds ⟨hr, hr2⟩)), ?_, ?_⟩
  · rw [hval]
    rcases eq_or_ne r.2 0 with h | h
    · simpa [h] using (Complex.ofReal_eq_zero.1 (h0 (e.symm r.1))).ge
    · exact (hqpos _ _ (hiff.not.2 h)).le
  · rw [hval]
    refine ⟨fun h hr2 ↦ ?_, fun hr2 ↦ hqpos _ _ (hiff.not.2 hr2)⟩
    rw [hr2, map_zero, ContinuousLinearMap.zero_comp,
      Complex.ofReal_eq_zero.1 (h0 (e.symm r.1))] at h
    exact lt_irrefl _ h

/-- *The cutoff $`\chi(Q / (Q + Q')) S` read in charts is smooth.* Let $`Q`, $`Q'` and $`S` be the
readings in charts {lean}`c`, {lean}`c'` of the maximal atlases of {lean}`M`, {lean}`M'` of
real-valued homogeneous functions {lean}`q`, {lean}`q'` of degree $`k > 0`, positive at nonzero
covectors, and of a smooth homogeneous function {lean}`s` on the cotangent bundle of {lean}`M`. For
smooth maps {lean}`π`, {lean}`π'` into the chart coordinates of {lean}`M` and {lean}`M'`, the
function $`v \mapsto \chi(Q(\pi v) / (Q(\pi v) + Q'(\pi' v))) S(\pi v)` is smooth at every {lean}`w`
over the chart targets where one of the frequencies {lean}`(π w).2`, {lean}`(π' w).2` is nonzero. -/
private theorem contDiffAt_conicCutoff_mul_chartCotangentSymbol (χ : ConicCutoff) {k m : ℝ}
    (hk : 0 < k) {n' : ℕ} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (CoordinateSpace n') M']
    {q : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q' : (y : M') → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hq : (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M k)
    (hq' : (fun y η ↦ (q' y η : ℂ)) ∈ homogeneousCotangentSymbols n' M' k)
    (hqpos : ∀ x ξ, ξ ≠ 0 → 0 < q x ξ) (hq'pos : ∀ y η, η ≠ 0 → 0 < q' y η)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n M m) {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {c' : OpenPartialHomeomorph M' (CoordinateSpace n')}
    (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ M')
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {π : X → CoordinateSpace n × CoordinateSpace n}
    {π' : X → CoordinateSpace n' × CoordinateSpace n'} (hπ : ContDiff ℝ ∞ π)
    (hπ' : ContDiff ℝ ∞ π') {w : X} (hw : (π w).1 ∈ c.target) (hw' : (π' w).1 ∈ c'.target)
    (hne : (π w).2 ≠ 0 ∨ (π' w).2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun v ↦
      (χ ((chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) c (π v)).re /
        ((chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) c (π v)).re +
          (chartCotangentSymbol (fun y η ↦ (q' y η : ℂ)) c' (π' v)).re)) : ℂ) *
        chartCotangentSymbol s c (π v)) w := by
  obtain ⟨hA, hAsm, hA0, hApos⟩ := chartCotangentSymbol_re_facts hk hq hqpos hc hw
  obtain ⟨hB, hBsm, hB0, hBpos⟩ := chartCotangentSymbol_re_facts hk hq' hq'pos hc' hw'
  simp_rw [← Complex.real_smul]
  refine χ.contDiffAt_smul_div_add (c := chartCotangentSymbol s c ∘ π)
    (hA.comp hπ.continuous.continuousAt) (hB.comp hπ'.continuous.continuousAt) hA0 hB0 ?_
    (fun h ↦ ?_) (fun ha hb ↦
      ⟨(hAsm (hApos.1 ha)).comp w hπ.contDiffAt, (hBsm (hBpos.1 hb)).comp w hπ'.contDiffAt⟩)
  · rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (hApos.2 h) hB0
    · exact add_pos_of_nonneg_of_pos hA0 (hBpos.2 h)
  · exact (((mem_homogeneousCotangentSymbols_iff.1 hs).2.2 c hc).contDiffAt
      ((c.open_target.prod isOpen_ne).mem_nhds ⟨hw, hApos.1 h⟩)).comp w hπ.contDiffAt

end Chart

/-! ### Covectors of a product -/

section Prod

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]

attribute [local instance] prodEuclideanChartedSpace

/-- The *component on the first factor* of a covector {lean}`ζ` of $`M_1 \times M_2` at {lean}`p`:
its restriction $`\zeta \circ d\iota_1` to the tangent vectors of {lean}`M₁`, along the inclusion
$`\iota_1 =` {lean}`((·, p.2) : M₁ → M₁ × M₂)`.
-/
def prodCotangentFst (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, CoordinateSpace n₁) p.1 →L[ℝ] ℝ :=
  ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
    (fun y : M₁ ↦ (y, p.2)) p.1)

/-- The *component on the second factor* of a covector {lean}`ζ` of $`M_1 \times M_2` at {lean}`p`:
its restriction $`\zeta \circ d\iota_2` to the tangent vectors of {lean}`M₂`, along the inclusion
$`\iota_2 =` {lean}`((p.1, ·) : M₂ → M₁ × M₂)`.
-/
def prodCotangentSnd (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, CoordinateSpace n₂) p.2 →L[ℝ] ℝ :=
  ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
    (fun y : M₂ ↦ (p.1, y)) p.2)

theorem prodCotangentFst_apply (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentFst p ζ = ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (fun y : M₁ ↦ (y, p.2)) p.1) :=
  (rfl)

theorem prodCotangentSnd_apply (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentSnd p ζ = ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (fun y : M₂ ↦ (p.1, y)) p.2) :=
  (rfl)

@[simp]
theorem prodCotangentFst_zero (p : M₁ × M₂) : prodCotangentFst (n₁ := n₁) (n₂ := n₂) p 0 = 0 :=
  ContinuousLinearMap.zero_comp _

@[simp]
theorem prodCotangentSnd_zero (p : M₁ × M₂) : prodCotangentSnd (n₁ := n₁) (n₂ := n₂) p 0 = 0 :=
  ContinuousLinearMap.zero_comp _

@[simp]
theorem prodCotangentFst_smul (p : M₁ × M₂) (t : ℝ)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentFst p (t • ζ) = t • prodCotangentFst p ζ :=
  ContinuousLinearMap.smul_comp _ _ _

@[simp]
theorem prodCotangentSnd_smul (p : M₁ × M₂) (t : ℝ)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentSnd p (t • ζ) = t • prodCotangentSnd p ζ :=
  ContinuousLinearMap.smul_comp _ _ _

section Diffeomorph

variable {M₁' M₂' : Type*} [TopologicalSpace M₁'] [ChartedSpace (CoordinateSpace n₁) M₁']
  [TopologicalSpace M₂'] [ChartedSpace (CoordinateSpace n₂) M₂']
  (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁')
  (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂')

/-- *The first component of a pulled-back covector.* Pull a covector {lean}`ζ` at $`(h_1 x, h_2 y)`
back along the product $`(h_1, h_2)` of diffeomorphisms. Its component on the first factor is the
pullback $`\xi \circ dh_1` of the component $`\xi` of {lean}`ζ` on the first factor. -/
theorem prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂ p) →L[ℝ] ℝ) :
    prodCotangentFst p (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
        𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂) p)) =
      (prodCotangentFst (h₁.prodCongrProdEuclidean h₂ p) ζ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ p.1) := by
  simp only [prodCotangentFst_apply, ContinuousLinearMap.comp_assoc]
  exact congrArg ζ.comp
    (Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_left h₁ h₂ (by simp) p)

/-- *The second component of a pulled-back covector.* Pull a covector {lean}`ζ` at $`(h_1 x, h_2 y)`
back along the product $`(h_1, h_2)` of diffeomorphisms. Its component on the second factor is the
pullback $`\eta \circ dh_2` of the component $`\eta` of {lean}`ζ` on the second factor. -/
theorem prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂ p) →L[ℝ] ℝ) :
    prodCotangentSnd p (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
        𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂) p)) =
      (prodCotangentSnd (h₁.prodCongrProdEuclidean h₂ p) ζ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ p.2) := by
  simp only [prodCotangentSnd_apply, ContinuousLinearMap.comp_assoc]
  exact congrArg ζ.comp
    (Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_right h₁ h₂ (by simp) p)

end Diffeomorph

/-- For positively homogeneous {lean}`q`, {lean}`q'` of a common degree {lean}`k` on the cotangent
bundles of two manifolds, the ratio $`q / (q + q')` is homogeneous of degree $`0`: scaling both
covectors by $`c > 0` does not change $`q(x, \xi) / (q(x, \xi) + q'(y, \eta))`. -/
theorem div_add_apply_smul_of_mem_homogeneousCotangentSymbols {n n' : ℕ} {N N' : Type*}
    [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [TopologicalSpace N']
    [ChartedSpace (CoordinateSpace n') N'] {k : ℝ}
    {q : (x : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q' : (y : N') → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hq : (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n N k)
    (hq' : (fun y η ↦ (q' y η : ℂ)) ∈ homogeneousCotangentSymbols n' N' k)
    {c : ℝ} (hc : 0 < c) (x : N) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (y : N')
    (η : TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) :
    q x (c • ξ) / (q x (c • ξ) + q' y (c • η)) = q x ξ / (q x ξ + q' y η) := by
  rw [apply_smul_of_mem_homogeneousCotangentSymbols hq _ _ hc,
    apply_smul_of_mem_homogeneousCotangentSymbols hq' _ _ hc, ← mul_add,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc k).ne']

/-! ### The lifts -/

/-- The *lift* of a function {lean}`s` on the cotangent bundle of the first factor {lean}`M₁` to the
cotangent bundle of $`M_1 \times M_2`: at a covector {lean}`ζ` with component $`\xi` on {lean}`M₁`,
it is $`s(x, \xi)`. For a smooth homogeneous {lean}`s` of positive degree it is continuous
({forward}`TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`), but it need not be
smooth along the nonzero covectors with $`\xi = 0`. -/
def liftFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  s p.1 (prodCotangentFst p ζ)

/-- The *lift* of a function {lean}`s` on the cotangent bundle of the second factor {lean}`M₂` to
the cotangent bundle of $`M_1 \times M_2`: at a covector {lean}`ζ` with component $`\eta` on
{lean}`M₂`, it is $`s(y, \eta)`. For a smooth homogeneous {lean}`s` of positive degree it is
continuous ({forward}`TauCeti.continuousOn_chartCotangentSymbol_liftSndCotangentSymbol`), but it
need not be smooth along the nonzero covectors with $`\eta = 0`. -/
def liftSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  s p.2 (prodCotangentSnd p ζ)

@[simp]
theorem liftFstCotangentSymbol_apply
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    liftFstCotangentSymbol s p ζ = s p.1 (prodCotangentFst p ζ) :=
  (rfl)

@[simp]
theorem liftSndCotangentSymbol_apply
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    liftSndCotangentSymbol s p ζ = s p.2 (prodCotangentSnd p ζ) :=
  (rfl)

/-! ### The cut-off lifts -/

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

/-- The *cut-off lift* of a function {lean}`s` on the cotangent bundle of the first factor
{lean}`M₁` to the cotangent bundle of $`M_1 \times M_2`: at a covector {lean}`ζ` with components
$`\xi` on {lean}`M₁` and $`\eta` on {lean}`M₂`, it is
$`\chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta))) s(x, \xi)`. For homogeneous {lean}`q₁`,
{lean}`q₂` of a common positive degree, positive at nonzero covectors, the cutoff vanishes near the
nonzero covectors with $`\xi = 0`, where the lift $`s(x, \xi)` of {lean}`s` need not be smooth, and
it is $`1` where $`q_1(x, \xi) > 0` and $`q_2(y, \eta) \le q_1(x, \xi)`. At the zero covector the
ratio is $`0 / 0 = 0`, so the cutoff is $`0`. -/
def conicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  (χ (q₁ p.1 (prodCotangentFst p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
    s p.1 (prodCotangentFst p ζ)

/-- The *cut-off lift* of a function {lean}`s` on the cotangent bundle of the second factor
{lean}`M₂` to the cotangent bundle of $`M_1 \times M_2`: at a covector {lean}`ζ` with components
$`\xi` on {lean}`M₁` and $`\eta` on {lean}`M₂`, it is
$`\chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta))) s(y, \eta)`. For homogeneous {lean}`q₁`,
{lean}`q₂` of a common positive degree, positive at nonzero covectors, the cutoff vanishes near the
nonzero covectors with $`\eta = 0`, and it is $`1` where $`q_2(y, \eta) > 0` and
$`q_1(x, \xi) \le q_2(y, \eta)`. At the zero covector the ratio is $`0 / 0 = 0`, so the cutoff is
$`0`. -/
def conicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  (χ (q₂ p.2 (prodCotangentSnd p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
    s p.2 (prodCotangentSnd p ζ)

theorem conicCutoffFstCotangentSymbol_apply
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        s p.1 (prodCotangentFst p ζ) :=
  (rfl)

theorem conicCutoffSndCotangentSymbol_apply
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        s p.2 (prodCotangentSnd p ζ) :=
  (rfl)

/-- The cut-off lift from the first factor is the lift multiplied by the cutoff
$`\chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta)))`. -/
theorem conicCutoffFstCotangentSymbol_eq_mul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        liftFstCotangentSymbol s p ζ :=
  (rfl)

/-- The cut-off lift from the second factor is the lift multiplied by the cutoff
$`\chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta)))`. -/
theorem conicCutoffSndCotangentSymbol_eq_mul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        liftSndCotangentSymbol s p ζ :=
  (rfl)

/-- On the cone $`0 \le q_2(y, \eta) \le q_1(x, \xi)` with $`q_1(x, \xi) > 0`, the cut-off lift of
{lean}`s` from the first factor is $`s(x, \xi)`. -/
theorem conicCutoffFstCotangentSymbol_of_le
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ = s p.1 (prodCotangentFst p ζ) := by
  rw [conicCutoffFstCotangentSymbol_apply, χ.apply_eq_one_of_one_div_two_le, Complex.ofReal_one,
    one_mul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- On the cone $`0 \le q_1(x, \xi) \le q_2(y, \eta)` with $`q_2(y, \eta) > 0`, the cut-off lift of
{lean}`s` from the second factor is $`s(y, \eta)`. -/
theorem conicCutoffSndCotangentSymbol_of_le
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ = s p.2 (prodCotangentSnd p ζ) := by
  rw [conicCutoffSndCotangentSymbol_apply, χ.apply_eq_one_of_one_div_two_le, Complex.ofReal_one,
    one_mul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- *The first component of a covector read in a product chart.* For charts {lean}`e₁` of {lean}`M₁`
and {lean}`e₂` of {lean}`M₂` of the $`C^1` maximal atlases, the covector
$`\langle \zeta, \cdot \rangle \circ dc` at a point {lean}`x` of the source of the product chart
$`c =` {lean}`e₁.prodEuclidean e₂` has the first component
$`\langle \zeta_1, \cdot \rangle \circ de_1`, where $`\zeta_1` is the first block of {lean}`ζ`. -/
theorem prodCotangentFst_innerSL_comp_mvfderiv_prodEuclidean
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    {e₁ : OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
    {e₂ : OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂) {x : M₁ × M₂}
    (hx : x ∈ (e₁.prodEuclidean e₂).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentFst x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (e₁.prodEuclidean e₂) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).1).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₁) e₁ x.1) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  obtain ⟨x₁, x₂⟩ := x
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hx' : x₁ ∈ e₁.source ∧ x₂ ∈ e₂.source := by simpa using hx
  -- Along the first factor the product chart is `y ↦ F⁻¹ (e₁ y, e₂ x₂)`, so its derivative there
  -- is `w ↦ F⁻¹ (w, 0)` after `de₁`.
  have hG : HasFDerivAt (fun z ↦ F.symm (z, e₂ x₂))
      ((F.symm : CoordinateSpace n₁ × CoordinateSpace n₂ →L[ℝ] CoordinateSpace (n₁ + n₂)).comp
        ((ContinuousLinearMap.id ℝ _).prod 0)) (e₁ x₁) :=
    F.symm.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  ext v
  simp only [prodCotangentFst, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [mvfderiv_mfderiv_apply_of_eqOn (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂)
    he₁ hx'.1 hx ((contMDiff_prodMk_left_prodEuclideanChartedSpace (r := 1) x₂).mdifferentiable
      one_ne_zero x₁) hG fun y _ ↦ by simp [F]]
  exact EuclideanSpace.inner_finAddEquivProd_symm_mk_zero ζ _

/-- *The second component of a covector read in a product chart.* For charts {lean}`e₁` of
{lean}`M₁` and {lean}`e₂` of {lean}`M₂` of the $`C^1` maximal atlases, the covector
$`\langle \zeta, \cdot \rangle \circ dc` at a point {lean}`x` of the source of the product chart
$`c =` {lean}`e₁.prodEuclidean e₂` has the second component
$`\langle \zeta_2, \cdot \rangle \circ de_2`, where $`\zeta_2` is the second block of {lean}`ζ`. -/
theorem prodCotangentSnd_innerSL_comp_mvfderiv_prodEuclidean
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    {e₁ : OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
    {e₂ : OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂) {x : M₁ × M₂}
    (hx : x ∈ (e₁.prodEuclidean e₂).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentSnd x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (e₁.prodEuclidean e₂) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).2).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₂) e₂ x.2) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  obtain ⟨x₁, x₂⟩ := x
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hx' : x₁ ∈ e₁.source ∧ x₂ ∈ e₂.source := by simpa using hx
  -- Along the second factor the product chart is `y ↦ F⁻¹ (e₁ x₁, e₂ y)`, so its derivative there
  -- is `w ↦ F⁻¹ (0, w)` after `de₂`.
  have hG : HasFDerivAt (fun z ↦ F.symm (e₁ x₁, z))
      ((F.symm : CoordinateSpace n₁ × CoordinateSpace n₂ →L[ℝ] CoordinateSpace (n₁ + n₂)).comp
        ((0 : _ →L[ℝ] CoordinateSpace n₁).prod (ContinuousLinearMap.id ℝ _))) (e₂ x₂) :=
    F.symm.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  ext v
  simp only [prodCotangentSnd, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [mvfderiv_mfderiv_apply_of_eqOn (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂)
    he₂ hx'.2 hx ((contMDiff_prodMk_right_prodEuclideanChartedSpace (r := 1) x₁).mdifferentiable
      one_ne_zero x₂) hG fun y _ ↦ by simp [F]]
  exact EuclideanSpace.inner_finAddEquivProd_symm_zero_mk ζ _

/-- *The first component of a covector read in a product chart at {lean}`p`.* The covector
$`\langle \zeta, \cdot \rangle \circ de` at a point {lean}`x` of the source of the chart $`e` of
$`M_1 \times M_2` at {lean}`p` has the first component $`\langle \zeta_1, \cdot \rangle \circ dc_1`,
where $`\zeta_1` is the first block of {lean}`ζ` and $`c_1` the chart of {lean}`M₁` at {lean}`p.1`.
-/
theorem prodCotangentFst_innerSL_comp_mvfderiv [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {p x : M₁ × M₂}
    (hx : x ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentFst x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (chartAt (CoordinateSpace (n₁ + n₂)) p) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).1).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₁) (chartAt (CoordinateSpace n₁) p.1) x.1) := by
  rw [prodEuclideanChartedSpace_chartAt] at hx ⊢
  exact prodCotangentFst_innerSL_comp_mvfderiv_prodEuclidean
    (IsManifold.chart_mem_maximalAtlas p.1) (IsManifold.chart_mem_maximalAtlas p.2) hx ζ

/-- *The second component of a covector read in a product chart at {lean}`p`.* The covector
$`\langle \zeta, \cdot \rangle \circ de` at a point {lean}`x` of the source of the chart $`e` of
$`M_1 \times M_2` at {lean}`p` has the second component
$`\langle \zeta_2, \cdot \rangle \circ dc_2`, where $`\zeta_2` is the second block of {lean}`ζ` and
$`c_2` the chart of {lean}`M₂` at {lean}`p.2`. -/
theorem prodCotangentSnd_innerSL_comp_mvfderiv [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {p x : M₁ × M₂}
    (hx : x ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentSnd x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (chartAt (CoordinateSpace (n₁ + n₂)) p) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).2).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₂) (chartAt (CoordinateSpace n₂) p.2) x.2) := by
  rw [prodEuclideanChartedSpace_chartAt] at hx ⊢
  exact prodCotangentSnd_innerSL_comp_mvfderiv_prodEuclidean
    (IsManifold.chart_mem_maximalAtlas p.1) (IsManifold.chart_mem_maximalAtlas p.2) hx ζ

/-- *The frequency of a covector in a product chart.* For charts {lean}`e₁` of {lean}`M₁` and
{lean}`e₂` of {lean}`M₂` of the $`C^1` maximal atlases and a point {lean}`x` of the source of the
product chart $`c =` {lean}`e₁.prodEuclidean e₂`, the frequency dual to $`\zeta \circ (dc_x)^{-1}`
of a covector {lean}`ζ` of $`M_1 \times M_2` has as its two blocks the frequencies dual to
$`\xi \circ (de_1)^{-1}` and $`\eta \circ (de_2)^{-1}` of the components $`\xi` and $`\eta` of
{lean}`ζ` on the factors. -/
theorem finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    {e₁ : OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
    {e₂ : OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂) {x : M₁ × M₂}
    (hx : x ∈ (e₁.prodEuclidean e₂).source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) x →L[ℝ] ℝ) :
    EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ((InnerProductSpace.toDual ℝ _).symm
        (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (e₁.prodEuclidean e₂) x).inverse)) =
      ((InnerProductSpace.toDual ℝ (CoordinateSpace n₁)).symm
          ((prodCotangentFst x ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n₁) e₁ x.1).inverse),
        (InnerProductSpace.toDual ℝ (CoordinateSpace n₂)).symm
          ((prodCotangentSnd x ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n₂) e₂ x.2).inverse)) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  have hx' : x.1 ∈ e₁.source ∧ x.2 ∈ e₂.source := by simpa using hx
  -- Write `ζ = ⟪η, ·⟫ ∘ dc`; its components are `⟪ηᵢ, ·⟫ ∘ deᵢ` for the blocks `ηᵢ` of `η`.
  have hζ := innerSL_toDual_symm_comp_inverse_mvfderiv
    (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂) hx ζ
  conv_rhs => rw [← hζ]
  rw [prodCotangentFst_innerSL_comp_mvfderiv_prodEuclidean he₁ he₂ hx,
    prodCotangentSnd_innerSL_comp_mvfderiv_prodEuclidean he₁ he₂ hx,
    toDual_symm_innerSL_comp_mvfderiv_comp_inverse he₁ hx'.1,
    toDual_symm_innerSL_comp_mvfderiv_comp_inverse he₂ hx'.2]

/-- A covector of $`M_1 \times M_2` vanishes exactly when both of its components on the factors
vanish. -/
theorem prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} :
    prodCotangentFst p ζ = 0 ∧ prodCotangentSnd p ζ = 0 ↔ ζ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 1 (M₁ × M₂) :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source _ p
  -- Write `ζ = ⟪η, ·⟫ ∘ de`; its components are `⟪ηᵢ, ·⟫ ∘ dcᵢ` for the blocks `ηᵢ` of `η`.
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace (n₁ + n₂))).symm
    (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e p).inverse)
  have hζ : (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e p) = ζ :=
    innerSL_toDual_symm_comp_inverse_mvfderiv he hp ζ
  rw [← hζ, prodCotangentFst_innerSL_comp_mvfderiv hp, prodCotangentSnd_innerSL_comp_mvfderiv hp,
    innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p.1)
      (mem_chart_source _ p.1),
    innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p.2)
      (mem_chart_source _ p.2)] at h
  rw [← hζ, (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).map_eq_zero_iff.1 (Prod.ext h.1 h.2),
    map_zero, ContinuousLinearMap.zero_comp]

/-! ### The cut-off lifts are homogeneous symbols -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]

/-- The cut-off lift of {lean}`s` from the first factor, read in the product chart at {lean}`p`: at
$`(z, \zeta)` it is $`\chi(Q_1 / (Q_1 + Q_2)) S`, where $`Q_1`, $`S` are the readings of {lean}`q₁`,
{lean}`s` in the chart of {lean}`M₁` at {lean}`p.1` at the first blocks of $`z` and $`\zeta`, and
$`Q_2` that of {lean}`q₂` in the chart of {lean}`M₂` at {lean}`p.2` at the second blocks. -/
private theorem chartCotangentSymbol_conicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (conicCutoffFstCotangentSymbol χ q₁ q₂ s)
        (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      (χ ((chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re /
        ((chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re +
          (chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
            ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
              (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re)) : ℂ) *
        chartCotangentSymbol s (chartAt (CoordinateSpace n₁) p.1)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, conicCutoffFstCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv hx, prodCotangentSnd_innerSL_comp_mvfderiv hx,
    Complex.ofReal_re]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply]

/-- *The cut-off lift from the first factor is a homogeneous symbol.* Let {lean}`q₁` and {lean}`q₂`
be smooth positively homogeneous functions of a common degree $`k > 0` on the cotangent bundles of
{lean}`M₁` and {lean}`M₂`, positive at nonzero covectors, such as the squared norms of covectors for
Riemannian metrics. If {lean}`s` is a smooth positively homogeneous function of degree {lean}`m` on
the cotangent bundle of {lean}`M₁`, then its cut-off lift
$`((x, y), \zeta) \mapsto \chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta))) s(x, \xi)` is a smooth
positively homogeneous function of degree {lean}`m` on the cotangent bundle of $`M_1 \times M_2`. -/
theorem conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₁ M₁ m) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s ∈
      homogeneousCotangentSymbols (n₁ + n₂) (M₁ × M₂) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨h0, hhom, -⟩ := mem_homogeneousCotangentSymbols_iff.1 hs
  refine mem_homogeneousCotangentSymbols_of_forall_exists (fun p ↦ by
    simp [conicCutoffFstCotangentSymbol_apply, h0]) (fun p ζ t ht ↦ ?_) (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, fun w hw ↦ ?_⟩)
  · -- The ratio `q₁ / (q₁ + q₂)` is homogeneous of degree `0`.
    rw [conicCutoffFstCotangentSymbol_apply, conicCutoffFstCotangentSymbol_apply,
      prodCotangentFst_smul, prodCotangentSnd_smul,
      div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₁ hq₂ ht, hhom _ _ _ ht]
    ring
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  -- In the product chart at `p`, the lift reads as `χ(Q₁ / (Q₁ + Q₂)) S` on the blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hwt := hw.1
  simp only [e, prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  refine ((contDiffAt_conicCutoff_mul_chartCotangentSymbol χ hk hq₁ hq₂ hq₁pos hq₂pos hs
    (IsManifold.chart_mem_maximalAtlas p.1) (IsManifold.chart_mem_maximalAtlas p.2)
    (π := fun w ↦ ((F w.1).1, (F w.2).1)) (π' := fun w ↦ ((F w.1).2, (F w.2).2))
    (by fun_prop) (by fun_prop) hwt.1 hwt.2 ?_).congr_of_eventuallyEq ?_).contDiffWithinAt
  · -- The covector is nonzero, so one of its blocks is.
    by_contra! h
    exact hw.2 (F.map_eq_zero_iff.1 (Prod.ext h.1 h.2))
  · filter_upwards [(e.open_target.prod isOpen_univ).mem_nhds ⟨hw.1, mem_univ w.2⟩] with v hv
    exact chartCotangentSymbol_conicCutoffFstCotangentSymbol χ q₁ q₂ s p hv.1

/-- The cut-off lift of {lean}`s` from the second factor, read in the product chart at {lean}`p`: at
$`(z, \zeta)` it is $`\chi(Q_2 / (Q_1 + Q_2)) S`, where $`Q_2`, $`S` are the readings of {lean}`q₂`,
{lean}`s` in the chart of {lean}`M₂` at {lean}`p.2` at the second blocks of $`z` and $`\zeta`, and
$`Q_1` that of {lean}`q₁` in the chart of {lean}`M₁` at {lean}`p.1` at the first blocks. -/
private theorem chartCotangentSymbol_conicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (conicCutoffSndCotangentSymbol χ q₁ q₂ s)
        (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      (χ ((chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re /
        ((chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re +
          (chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
            ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
              (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re)) : ℂ) *
        chartCotangentSymbol s (chartAt (CoordinateSpace n₂) p.2)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, conicCutoffSndCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv hx, prodCotangentSnd_innerSL_comp_mvfderiv hx,
    Complex.ofReal_re]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply,
    add_comm (q₁ _ _)]

/-- *The cut-off lift from the second factor is a homogeneous symbol.* Let {lean}`q₁` and {lean}`q₂`
be smooth positively homogeneous functions of a common degree $`k > 0` on the cotangent bundles of
{lean}`M₁` and {lean}`M₂`, positive at nonzero covectors. If {lean}`s` is a smooth positively
homogeneous function of degree {lean}`m` on the cotangent bundle of {lean}`M₂`, then its cut-off
lift $`((x, y), \zeta) \mapsto \chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta))) s(y, \eta)` is a
smooth positively homogeneous function of degree {lean}`m` on the cotangent bundle of
$`M_1 \times M_2`. -/
theorem conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₂ M₂ m) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s ∈
      homogeneousCotangentSymbols (n₁ + n₂) (M₁ × M₂) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨h0, hhom, -⟩ := mem_homogeneousCotangentSymbols_iff.1 hs
  refine mem_homogeneousCotangentSymbols_of_forall_exists (fun p ↦ by
    simp [conicCutoffSndCotangentSymbol_apply, h0]) (fun p ζ t ht ↦ ?_) (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, fun w hw ↦ ?_⟩)
  · -- The ratio `q₂ / (q₁ + q₂)` is homogeneous of degree `0`.
    simp only [conicCutoffSndCotangentSymbol_apply, prodCotangentFst_smul, prodCotangentSnd_smul,
      add_comm (q₁ _ _), div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₂ hq₁ ht,
      hhom _ _ _ ht]
    ring
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  -- In the product chart at `p`, the lift reads as `χ(Q₂ / (Q₂ + Q₁)) S` on the blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hwt := hw.1
  simp only [e, prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  refine ((contDiffAt_conicCutoff_mul_chartCotangentSymbol χ hk hq₂ hq₁ hq₂pos hq₁pos hs
    (IsManifold.chart_mem_maximalAtlas p.2) (IsManifold.chart_mem_maximalAtlas p.1)
    (π := fun w ↦ ((F w.1).2, (F w.2).2)) (π' := fun w ↦ ((F w.1).1, (F w.2).1))
    (by fun_prop) (by fun_prop) hwt.2 hwt.1 ?_).congr_of_eventuallyEq ?_).contDiffWithinAt
  · -- The covector is nonzero, so one of its blocks is.
    by_contra! h
    exact hw.2 (F.map_eq_zero_iff.1 (Prod.ext h.2 h.1))
  · filter_upwards [(e.open_target.prod isOpen_univ).mem_nhds ⟨hw.1, mem_univ w.2⟩] with v hv
    exact chartCotangentSymbol_conicCutoffSndCotangentSymbol χ q₁ q₂ s p hv.1

/-! ### The lifts are continuous -/

/-- The lift of {lean}`s` from the first factor, read in the product chart at {lean}`p`: at
$`(z, \zeta)` it is the reading of {lean}`s` in the chart of {lean}`M₁` at {lean}`p.1` at the first
blocks of $`z` and $`\zeta`. -/
private theorem chartCotangentSymbol_liftFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (liftFstCotangentSymbol s) (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      chartCotangentSymbol s (chartAt (CoordinateSpace n₁) p.1)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, liftFstCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv hx]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply]

/-- The lift of {lean}`s` from the second factor, read in the product chart at {lean}`p`: at
$`(z, \zeta)` it is the reading of {lean}`s` in the chart of {lean}`M₂` at {lean}`p.2` at the second
blocks of $`z` and $`\zeta`. -/
private theorem chartCotangentSymbol_liftSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (liftSndCotangentSymbol s) (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      chartCotangentSymbol s (chartAt (CoordinateSpace n₂) p.2)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, liftSndCotangentSymbol_apply,
    prodCotangentSnd_innerSL_comp_mvfderiv hx]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply]

/-- *The lift from the first factor is continuous.* If {lean}`s` is a smooth positively homogeneous
function of positive degree {lean}`k` on the cotangent bundle of {lean}`M₁`, its lift
$`((x, y), \zeta) \mapsto s(x, \xi)` to the cotangent bundle of $`M_1 \times M_2` is continuous: its
reading in every chart of the maximal atlas is continuous on the chart target times all frequencies,
including the covectors with $`\xi = 0`, where {lean}`s` is continuous up to its zero covector
({name}`TauCeti.continuousOn_chartCotangentSymbol_of_pos`). -/
theorem continuousOn_chartCotangentSymbol_liftFstCotangentSymbol {k : ℝ} (hk : 0 < k)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₁ M₁ k)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (liftFstCotangentSymbol s) e) (e.target ×ˢ univ) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  refine continuousOn_chartCotangentSymbol_of_forall_exists (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, ?_⟩) he
  -- In the product chart at `p`, the lift reads as the reading of `s` on the first blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  refine ((continuousOn_chartCotangentSymbol_of_pos hk hs
    (IsManifold.chart_mem_maximalAtlas p.1)).comp (by fun_prop : Continuous fun w :
      CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦ ((F w.1).1, (F w.2).1)).continuousOn
    fun w hw ↦ ⟨?_, mem_univ _⟩).congr fun w hw ↦
      chartCotangentSymbol_liftFstCotangentSymbol s p hw.1
  have hwt := hw.1
  simp only [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  exact hwt.1

/-- *The lift from the second factor is continuous.* If {lean}`s` is a smooth positively homogeneous
function of positive degree {lean}`k` on the cotangent bundle of {lean}`M₂`, its lift
$`((x, y), \zeta) \mapsto s(y, \eta)` to the cotangent bundle of $`M_1 \times M_2` is continuous:
its reading in every chart of the maximal atlas is continuous on the chart target times all
frequencies, including the covectors with $`\eta = 0`. -/
theorem continuousOn_chartCotangentSymbol_liftSndCotangentSymbol {k : ℝ} (hk : 0 < k)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₂ M₂ k)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (liftSndCotangentSymbol s) e) (e.target ×ˢ univ) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  refine continuousOn_chartCotangentSymbol_of_forall_exists (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, ?_⟩) he
  -- In the product chart at `p`, the lift reads as the reading of `s` on the second blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  refine ((continuousOn_chartCotangentSymbol_of_pos hk hs
    (IsManifold.chart_mem_maximalAtlas p.2)).comp (by fun_prop : Continuous fun w :
      CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦ ((F w.1).2, (F w.2).2)).continuousOn
    fun w hw ↦ ⟨?_, mem_univ _⟩).congr fun w hw ↦
      chartCotangentSymbol_liftSndCotangentSymbol s p hw.1
  have hwt := hw.1
  simp only [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  exact hwt.2

end Prod

end TauCeti
