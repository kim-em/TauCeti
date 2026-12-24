/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
import TauCeti.Analysis.Sobolev.Wkp.Algebra.Interior
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Interior
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication of Sobolev sections for $`k p > n`

Let $`M` be a compact smooth manifold without boundary of dimension $`n`, given by a finite bundle
atlas $`A` of a Hausdorff manifold modelled on a real inner product space $`E`, let $`V_1` and
$`V_2` be real vector bundles over $`M` with finite-dimensional model fibres, $`V_2` smooth, and
suppose that the closures of the chart domains of $`A` lie in the base sets of the preferred
trivializations of $`V_2`. For $`1 \le p < \infty` and $`k p > n`, a section $`\alpha` of the bundle
whose fibre at $`x` is the space of continuous $`\mathbb{R}`-linear maps from $`V_1(x)` to $`V_2(x)`
in $`W^{k,p}` acts on sections $`\xi` of $`V_1` in $`W^{k,p}` by $`x \mapsto \alpha(x)(\xi(x))`,
giving a section of $`V_2` in $`W^{k,p}`, and this is a bounded bilinear map
({forward}`TauCeti.SobolevSection.homMulOfFinrankLtL`). This is the algebra property of $`W^{k,p}`
on compact manifolds, in the form in which coefficients act on sections; for trivial line bundles,
identifying {lean}`ℝ →L[ℝ] ℝ` with $`\mathbb{R}`, it is multiplication of functions. The hypothesis
$`k p > n` forces $`p < \infty`; the endpoint $`p = \infty`, which holds at every order including
$`k = 0`, is
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Infinity")}`TauCeti.SobolevSection.homMulTopL`.
When $`p \le n` the intermediate derivatives of the factors need not be bounded.

The same holds for multilinear coefficients. For a finite index type $`\iota`, a $`W^{k,p}` section
$`\alpha` of the bundle whose fibre at $`x` is the space of continuous $`\mathbb{R}`-multilinear
maps from $`\iota` copies of $`V_1(x)` to $`V_2(x)`, represented by $`\varphi`, and $`W^{k,p}`
sections $`\xi l` of $`V_1`, represented by $`s(l)`, the section
$`x \mapsto \varphi(x)((s(l)(x))_{l})` represents a $`W^{k,p}` section of $`V_2`
({forward}`TauCeti.SobolevSection.exists_represents_multilinear_apply_of_finrank_lt_mul`); $`C^k`
coefficients are such sections when $`V_1` is $`C^k`
({forward}`TauCeti.SobolevSection.exists_represents_contMDiffSection_apply_of_finrank_lt_mul`). When
$`V_1` is smooth, the condition on the charts of $`A` can be dropped and the product read in any
finite bundle atlas of $`V_2`
({forward (full := TauCeti.SobolevSection.exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle)}`exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle`,
in the namespace {name}`TauCeti.SobolevSection`): the product is built in an atlas of $`V_1`
satisfying the condition ({name}`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`), and
Sobolev sections of smooth bundles transfer between atlases
({name}`TauCeti.SobolevSection.transfersTo_of_contMDiffVectorBundle`). For a smooth fibrewise
bilinear map $`Q` and a $`W^{k,p}` section $`f` this places $`x \mapsto Q(x)(f(x), f(x))` in
$`W^{k,p}`, the step by which quadratic elliptic equations are bootstrapped through the orders of
$`W^{k,p}` once $`k p > n`. Below that threshold the factors must be bounded, as in the Moser
estimate
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Bounded")}`TauCeti.SobolevSection.exists_represents_multilinear_apply_and_norm_le_of_ae_bound`.

## The argument

The analytic input is Euclidean and interior: for $`u, v \in W^{k,p}(\Omega)` and $`Q` with compact
closure in $`\Omega`, the product $`u v` restricted to $`Q` lies in $`W^{k,p}(Q)`
({name}`TauCeti.Wkp.exists_value_ae_eq_mul_of_isCompact_closure`). In a chart the reading of
$`x \mapsto \alpha(x)(\xi(x))` is the pointwise application of the readings of $`\alpha` and $`\xi`
({name}`TauCeti.FiniteBundleAtlas.coord_hom_apply`), whose coordinates are finite sums of products
of the coordinates of the two readings with constant coefficients. So the reading of the product
lies in $`W^{k,p}(Q)` for every such $`Q` inside a chart image, which is enough to define an element
of $`W^{k,p}(V_2)` ({name}`TauCeti.SobolevSection.exists_ae_eq_coord_of_forall_isCompact_closure`).
Boundedness needs no further estimate: it follows from the closed graph theorem
({name}`TauCeti.SectionChartData.bilinOfAeEq`).

The surface case with $`p > 2`, with an exponent $`q \le p` for the section, is
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Higher")}`TauCeti.SobolevSection.homMulSuccL`.

For multilinear coefficients the coordinates of the reading of
$`x \mapsto \varphi(x)((s(l)(x))_{l})` are finite sums of products of one coordinate of the reading
of $`\varphi` with one coordinate of the reading of each $`s(l)`
({name}`TauCeti.SobolevSection.exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le`).
Finite products of elements of $`W^{k,p}(\Omega)` lie in $`W^{k,p}(Q)`
({name}`TauCeti.Wkp.exists_value_ae_eq_prod_of_isCompact_closure`).

## Main definitions

* {forward}`TauCeti.SobolevSection.homMulOfFinrankLtL`: the action of $`W^{k,p}` hom sections on
  $`W^{k,p}` sections for $`k p > n`, as a continuous bilinear map.

## Main results

* {forward}`TauCeti.SobolevSection.hasAeProducts_hom_of_finrank_lt_mul`: the products lie in
  $`W^{k,p}(V_2)`.
* {forward}`TauCeti.SobolevSection.chartValueL_homMulOfFinrankLtL_ae`,
  {forward}`TauCeti.SobolevSection.chartValueL_homMulOfFinrankLtL_ae_coord`: in every chart the
  product is the pointwise application of the chart data, and of section representatives.
* {forward}`TauCeti.SobolevSection.exists_represents_multilinear_apply_of_finrank_lt_mul`:
  $`W^{k,p}` multilinear coefficients applied to $`W^{k,p}` sections give $`W^{k,p}` sections.
* {forward}`TauCeti.SobolevSection.exists_represents_contMDiffSection_apply_of_finrank_lt_mul`: the
  same for $`C^k` multilinear coefficients.
* {forward (full := TauCeti.SobolevSection.exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle)}`exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle`,
  in the namespace {name}`TauCeti.SobolevSection`: the same for a smooth bundle $`V_1`, in any
  atlases of $`V_1` and $`V_2`.

## References

* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Academic Press (2003),
  Theorem 4.39.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SobolevSection

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- In chart {lean}`j`, on an open set {lean}`Q` with compact closure in the chart image, the
coordinates of the reading of {lean}`fun x ↦ φ x (s x)` are the values of elements of $`W^{k,p}(Q)`,
when the readings of {lean}`φ` and {lean}`s` are the chart data of Sobolev sections of order
{lean}`k` and exponent {lean}`p` with $`k p > n`. -/
private theorem exists_value_ae_eq_repr_coord_hom_apply (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    {α : SobolevSection (A.hom (𝕜 := ℝ) h) volume p k} {ξ : SobolevSection A volume p k}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x}
    (hφ : ∀ i, (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume p k i α
      =ᵐ[volume.restrict ((A.hom (𝕜 := ℝ) h).image i)] (A.hom (𝕜 := ℝ) h).coord i φ)
    (hs : ∀ i, A.sectionChartData.chartValueL volume p k i ξ
      =ᵐ[volume.restrict (A.image i)] A.coord i s)
    (j : Fin A.n) (Q : Opens E) (hQc : IsCompact (closure (Q : Set E)))
    (hQ : closure (Q : Set E) ⊆ (A.ofBaseSet h).image j) (m : Fin (finrank ℝ F₂)) :
    ∃ w : Wkp (volume : Measure E) Q p k,
      (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (Q : Set E)]
        fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) y) m := by
  have hQj : closure (Q : Set E) ⊆ A.image j := hQ.trans (image_ofBaseSet_subset A h j)
  have hQj' : (Q : Set E) ⊆ A.image j := subset_closure.trans hQj
  have hle : A.image j ≤ (A.hom (𝕜 := ℝ) h).image j := (image_hom (𝕜 := ℝ) (h := h) j).ge
  -- The coordinates of the readings of `φ` and `s`, as elements of `W^{k,p}` of the chart image.
  let a (l : Fin (finrank ℝ (F₁ →L[ℝ] F₂))) : Wkp (volume : Measure E) (A.image j) p k :=
    Wkp.restrictL hle k ((α : (A.hom (𝕜 := ℝ) h).sectionChartData.SobolevData volume p k) j l)
  let b (l : Fin (finrank ℝ F₁)) : Wkp (volume : Measure E) (A.image j) p k :=
    (ξ : A.sectionChartData.SobolevData volume p k) j l
  have ha (l : Fin (finrank ℝ (F₁ →L[ℝ] F₂))) : (Wkp.value k (a l) : E → ℝ)
      =ᵐ[volume.restrict (A.image j)]
        fun y ↦ (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord j φ y) l :=
    (Wkp.value_restrictL_ae hle k _).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hle) ((SectionChartData.value_ae_eq_repr_coord
        (((A.hom (𝕜 := ℝ) h).ae_eq_sectionChartData_coord_iff volume).2 (hφ j)) l).trans
          (((A.hom (𝕜 := ℝ) h).sectionChartData_coord_ae_eq volume j φ).fun_comp
            fun v ↦ (finBasis ℝ (F₁ →L[ℝ] F₂)).repr v l)))
  have hb (l : Fin (finrank ℝ F₁)) : (Wkp.value k (b l) : E → ℝ)
      =ᵐ[volume.restrict (A.image j)] fun y ↦ (finBasis ℝ F₁).repr (A.coord j s y) l :=
    (SectionChartData.value_ae_eq_repr_coord
      ((A.ae_eq_sectionChartData_coord_iff volume).2 (hs j)) l).trans
        ((A.sectionChartData_coord_ae_eq volume j s).fun_comp fun v ↦ (finBasis ℝ F₁).repr v l)
  -- Each product of a coordinate of `φ` with a coordinate of `s` lies in `W^{k,p}(Q)`.
  refine exists_value_ae_eq_repr_coord_hom_apply_of_forall_mul A h hQj' (fun al ↦ ?_) m
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_mul_of_isCompact_closure hk hQc hQj (a al.1) (b al.2)
  refine ⟨w, hw.trans ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hQj' (ha al.1),
    ae_restrict_of_ae_restrict_of_subset hQj' (hb al.2)] with y h₁ h₂
  rw [h₁, h₂]

/-- *Products lie in $`W^{k,p}`.* For $`1 \le p` and $`k p > n`, a $`W^{k,p}` section $`\alpha` of
the hom bundle and a $`W^{k,p}` section $`\xi` of {lean}`V₁`, some $`W^{k,p}` section of {lean}`V₂`
has, in every chart, chart data equal almost everywhere to the pointwise application of the chart
data of $`\alpha` to those of $`\xi`. -/
theorem hasAeProducts_hom_of_finrank_lt_mul [T2Space M] (hk : (finrank ℝ E : ℝ) < k * p.toReal) :
    (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      volume p p p k k k :=
  -- The product section is a Sobolev section: its readings are in `W^{k,p}` away from the
  -- boundaries of the chart images.
  hasAeProducts_hom_of_represents A h fun _ _ _ _ hφ hs ↦
    exists_ae_eq_coord_of_forall_isCompact_closure (A := A.ofBaseSet h)
      (exists_value_ae_eq_repr_coord_hom_apply A h hk hφ hs)

/-- *Multiplication of Sobolev sections for $`k p > n`.* On a compact manifold of dimension
{name}`n` without boundary, given by a finite bundle atlas of a Hausdorff manifold, for $`1 \le p`
and $`k p > n`, applying $`W^{k,p}` sections of the bundle {lean}`fun x ↦ V₁ x →L[ℝ] V₂ x` to
$`W^{k,p}` sections of {lean}`V₁` pointwise is a continuous bilinear map into the $`W^{k,p}`
sections of {lean}`V₂`. -/
def homMulOfFinrankLtL [T2Space M] (hk : (finrank ℝ E : ℝ) < k * p.toReal) :
    SobolevSection (A.hom (𝕜 := ℝ) h) volume p k →L[ℝ]
      SobolevSection A volume p k →L[ℝ] SobolevSection (A.ofBaseSet h) volume p k :=
  SectionChartData.bilinOfAeEq (image_ofBaseSet_subset_image_hom A h) (image_ofBaseSet_subset A h)
    (hasAeProducts_hom_of_finrank_lt_mul A h hk)

/-- The chart data of {lean}`homMulOfFinrankLtL A h hk α ξ` are the pointwise application of the
chart data of {lean}`α` to those of {lean}`ξ`. -/
theorem chartValueL_homMulOfFinrankLtL_ae [T2Space M] (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    (α : SobolevSection (A.hom (𝕜 := ℝ) h) volume p k) (ξ : SobolevSection A volume p k)
    (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL volume p k j (homMulOfFinrankLtL A h hk α ξ)
      =ᵐ[volume.restrict (A.image j)] fun z ↦
        (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume p k j α z
          (A.sectionChartData.chartValueL volume p k j ξ z) :=
  chartValueL_bilinOfAeEq_hom_ae (hasAeProducts_hom_of_finrank_lt_mul A h hk) α ξ j

/-- *Sections.* If the chart data of {lean}`α` and {lean}`ξ` are the readings of sections {lean}`φ`
and {lean}`s`, those of {lean}`homMulOfFinrankLtL A h hk α ξ` are the readings of
{lean}`fun x ↦ φ x (s x)`. -/
theorem chartValueL_homMulOfFinrankLtL_ae_coord [T2Space M]
    (hk : (finrank ℝ E : ℝ) < k * p.toReal) {α : SobolevSection (A.hom (𝕜 := ℝ) h) volume p k}
    {ξ : SobolevSection A volume p k} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {j : Fin A.n}
    (hφ : (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume p k j α
      =ᵐ[volume.restrict (A.image j)] (A.hom (𝕜 := ℝ) h).coord j φ)
    (hs : A.sectionChartData.chartValueL volume p k j ξ
      =ᵐ[volume.restrict (A.image j)] A.coord j s) :
    (A.ofBaseSet h).sectionChartData.chartValueL volume p k j (homMulOfFinrankLtL A h hk α ξ)
      =ᵐ[volume.restrict (A.image j)] (A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) :=
  chartValueL_bilinOfAeEq_hom_ae_coord (hasAeProducts_hom_of_finrank_lt_mul A h hk) hφ hs

section Multilinear

variable {ι : Type*} [Fintype ι]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- In chart {lean}`j`, on an open set {lean}`Q` with compact closure in the chart image, the
coordinates of the reading of {lean}`fun x ↦ φ x (fun l ↦ s l x)` are the values of elements of
$`W^{k,p}(Q)`, when {lean}`φ` and the $`s(l)` represent $`W^{k,p}` sections with $`k p > n`. -/
private theorem exists_value_ae_eq_repr_coord_multilinear_apply
    (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) volume p k}
    {ξ : ι → SobolevSection A volume p k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l))
    (j : Fin A.n) (Q : Opens E) (hQc : IsCompact (closure (Q : Set E)))
    (hQ : closure (Q : Set E) ⊆ (A.ofBaseSet h).image j) (m : Fin (finrank ℝ F₂)) :
    ∃ w : Wkp (volume : Measure E) Q p k,
      (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (Q : Set E)] fun y ↦
        (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x fun l ↦ s l x) y) m := by
  classical
  have hQj : closure (Q : Set E) ⊆ A.image j := hQ.trans (image_ofBaseSet_subset A h j)
  have hQj' : (Q : Set E) ⊆ A.image j := subset_closure.trans hQj
  have hle : A.image j ≤ (A.continuousMultilinearMap ℝ ι h).image j :=
    (image_continuousMultilinearMap j).ge
  -- The coordinates of the readings of `φ` and the `s l`, as elements of `W^{k,p}` of the chart
  -- image.
  let a (o : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂))) :
      Wkp (volume : Measure E) (A.image j) p k :=
    Wkp.restrictL hle k
      ((α : (A.continuousMultilinearMap ℝ ι h).sectionChartData.SobolevData volume p k) j o)
  let b (l : ι) (o : Fin (finrank ℝ F₁)) : Wkp (volume : Measure E) (A.image j) p k :=
    (ξ l : A.sectionChartData.SobolevData volume p k) j o
  have ha (o : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂))) :
      (Wkp.value k (a o) : E → ℝ) =ᵐ[volume.restrict (A.image j)] fun y ↦
        (finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).repr
          ((A.continuousMultilinearMap ℝ ι h).coord j φ y) o :=
    (Wkp.value_restrictL_ae hle k _).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hle) (SectionChartData.value_ae_eq_repr_coord (hφ j) o))
  have hb (l : ι) (o : Fin (finrank ℝ F₁)) : (Wkp.value k (b l o) : E → ℝ)
      =ᵐ[volume.restrict (A.image j)] fun y ↦ (finBasis ℝ F₁).repr (A.coord j (s l) y) o :=
    SectionChartData.value_ae_eq_repr_coord (hs l j) o
  -- Each product of a coordinate of `φ` with one coordinate of each `s l` lies in `W^{k,p}(Q)`.
  obtain ⟨K, -, hK⟩ :=
    exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le A h volume (ι := ι) p k
  have hprod (al : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
      (ι → Fin (finrank ℝ F₁))) : ∃ w : Wkp (volume : Measure E) Q p k,
      (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (Q : Set E)] fun y ↦
        (finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).repr
            ((A.continuousMultilinearMap ℝ ι h).coord j φ y) al.1 *
          ∏ l, (finBasis ℝ F₁).repr (A.coord j (s l) y) (al.2 l) := by
    obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_prod_of_isCompact_closure hk hQc hQj
      (Finset.univ_nonempty (α := Option ι)) fun o ↦ o.elim (a al.1) fun l ↦ b l (al.2 l)
    refine ⟨w, hw.trans ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQj' (ha al.1),
      ae_restrict_of_ae_restrict_of_subset hQj' (ae_all_iff.2 fun l ↦ hb l (al.2 l))]
      with y h₁ h₂
    simp [Fintype.prod_option, h₁, h₂]
  choose w hw using hprod
  exact (hK hQj' w hw m).imp fun _ ↦ And.left

/-- *Multilinear coefficients for $`k p > n`.* On a compact manifold of dimension {name}`n` without
boundary, given by a finite bundle atlas of a Hausdorff manifold, let $`1 \le p`, $`k p > n` and let
{lean}`ι` be a finite index type. If {lean}`φ` represents a $`W^{k,p}` section of the bundle
{lean}`fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and each $`s(l)` represents a
$`W^{k,p}` section of {lean}`V₁`, then {lean}`fun x ↦ φ x (fun l ↦ s l x)` represents a $`W^{k,p}`
section of {lean}`V₂`. In particular a fibrewise multilinear map with $`W^{k,p}` coefficients, such
as a smooth fibrewise bilinear map $`Q`, keeps a $`W^{k,p}` section $`f` in $`W^{k,p}`:
$`x \mapsto Q(x)(f(x), f(x))` is a $`W^{k,p}` section. No $`L^{\infty}` bounds are assumed, unlike
in the Moser estimate
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Bounded")}`TauCeti.SobolevSection.exists_represents_multilinear_apply_and_norm_le_of_ae_bound`.
-/
theorem exists_represents_multilinear_apply_of_finrank_lt_mul [T2Space M]
    (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) volume p k}
    {ξ : ι → SobolevSection A volume p k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    ∃ w : SobolevSection (A.ofBaseSet h) volume p k,
      w.Represents fun x ↦ φ x fun l ↦ s l x :=
  exists_ae_eq_coord_of_forall_isCompact_closure (A := A.ofBaseSet h)
    (exists_value_ae_eq_repr_coord_multilinear_apply A h hk hφ hs)

/-- *$`C^k` multilinear coefficients for $`k p > n`.* On a compact manifold of dimension {name}`n`
without boundary, given by a finite bundle atlas of a Hausdorff manifold, with {lean}`V₁` a $`C^k`
vector bundle, let $`1 \le p` and $`k p > n`. For a $`C^k` section {lean}`Q` of the bundle
{lean}`fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)`, such as a smooth fibrewise
bilinear map when {forward_lean}`ι = Fin 2`, and sections $`s(l)` representing $`W^{k,p}` sections
of {lean}`V₁`, the section {lean}`fun x ↦ Q x (fun l ↦ s l x)` represents a $`W^{k,p}` section of
{lean}`V₂`. -/
theorem exists_represents_contMDiffSection_apply_of_finrank_lt_mul [T2Space M]
    [ContMDiffVectorBundle k F₁ V₁ 𝓘(ℝ, E)] (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    (Q : Cₛ^k⟮𝓘(ℝ, E); ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)⟯)
    {ξ : ι → SobolevSection A volume p k} {s : ι → ∀ x, V₁ x} (hs : ∀ l, (ξ l).Represents (s l)) :
    ∃ w : SobolevSection (A.ofBaseSet h) volume p k,
      w.Represents fun x ↦ Q x fun l ↦ s l x :=
  exists_represents_multilinear_apply_of_finrank_lt_mul A h hk
    (chartValueL_ofContMDiffSection_ae (A.continuousMultilinearMap ℝ ι h) volume p k Q) hs

/-- *$`C^k` multilinear coefficients for $`k p > n`, in any atlases.* On a compact manifold of
dimension {name}`n` without boundary, given by a finite bundle atlas {lean}`A` of a smooth vector
bundle {lean}`V₁` over a Hausdorff manifold, let $`1 \le p` and $`k p > n`. For a $`C^k` section
{lean}`Q` of the bundle {lean}`fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and
sections $`s(l)` representing $`W^{k,p}` sections of {lean}`V₁` for the atlas {lean}`A`, the section
{lean}`fun x ↦ Q x (fun l ↦ s l x)` represents a $`W^{k,p}` section of {lean}`V₂` for every finite
bundle atlas {lean}`B` of {lean}`V₂`. Unlike
{name}`TauCeti.SobolevSection.exists_represents_contMDiffSection_apply_of_finrank_lt_mul`, no
condition relates the charts of {lean}`A` to the trivializations of {lean}`V₂`. -/
theorem exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle
    [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)] (B : FiniteBundleAtlas E M F₂ V₂)
    (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    (Q : Cₛ^k⟮𝓘(ℝ, E); ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)⟯)
    {ξ : ι → SobolevSection A volume p k} {s : ι → ∀ x, V₁ x} (hs : ∀ l, (ξ l).Represents (s l)) :
    ∃ w : SobolevSection B volume p k, w.Represents fun x ↦ Q x fun l ↦ s l x := by
  have := A.compactSpace
  -- The product is built in an atlas of `V₁` whose chart domains have closures inside the base
  -- sets of the preferred trivializations of `V₂`, and then read in the charts of `B`.
  obtain ⟨A', hA'⟩ := exists_closure_dom_subset_baseSet (E := E) (M := M) (F := F₁) (V := V₁)
    (F' := F₂) (V' := V₂)
  choose ξ' hξ' using fun l ↦ transfersTo_iff.1
    (transfersTo_of_contMDiffVectorBundle (A := A) (B := A')) (ξ l) (s l) (hs l)
  obtain ⟨w, hw⟩ := exists_represents_contMDiffSection_apply_of_finrank_lt_mul A' hA' hk Q hξ'
  exact transfersTo_iff.1 (transfersTo_of_contMDiffVectorBundle (A := A'.ofBaseSet hA') (B := B))
    w _ hw

end Multilinear

end SobolevSection

end TauCeti
