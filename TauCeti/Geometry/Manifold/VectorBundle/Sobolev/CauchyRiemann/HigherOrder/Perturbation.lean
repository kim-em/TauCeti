/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Higher
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich
import scripts.DocRoles

set_option doc.verso true

/-!
# Real Cauchy–Riemann operators with higher-order Sobolev zeroth-order terms

Let $`M` be a closed complex curve and $`V \to M` a complex vector bundle with a finite bundle atlas
$`A`. A real Cauchy–Riemann operator of class $`W^{\mathcal{l}-1,p}` is $`D = D_0 + \alpha`, where
$`D_0` is a smooth real Cauchy–Riemann operator and $`\alpha` is a zeroth-order term of class
$`W^{\mathcal{l}-1,p}`, $`p > 2`, with values in $`(0,1)`-forms (McDuff–Salamon, Definition C.1.5).
This file realizes such operators for $`\mathcal{l} \ge 2` at the top Sobolev order
$`m = \mathcal{l}` of McDuff–Salamon Theorem C.1.10, as bounded operators

$`W^{\mathcal{l},q}(\Sigma, V) \to W^{\mathcal{l}-1,q}(\Sigma, \Lambda^{0,1} \otimes V)`

for every $`1 < q \le p`, and shows that $`D - D_0` is compact (McDuff–Salamon Lemma C.2.2). At the
top order $`m = \mathcal{l}`, the admissibility condition $`m - 2/q \le \mathcal{l} - 2/p` of
Theorem C.1.10 is $`q \le p`. In the declarations $`\mathcal{l} = k + 2`: the coefficient is in
$`W^{k+1,p}` and the realization goes from $`W^{k+2,q}` to $`W^{k+1,q}`. The case $`\mathcal{l} = 1`
is
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Perturbation.Basic")}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevL`.

The Sobolev spaces are those of the Lebesgue measure
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` on the charts, in which the local Sobolev
classes behind multiplication by $`W^{k+1,p}` coefficients are stated.

## The argument

Since $`k + 1 \ge 1` and $`p > 2`, a $`W^{k+1,p}` coefficient multiplies $`W^{k+1,q}` into itself
({name}`TauCeti.SobolevSection.homMulSuccL`). The perturbation $`\xi \mapsto (\alpha \xi)^{0,1}` is
this multiplication after the inclusion $`W^{k+2,q} \to W^{k+1,q}`, which is compact by Rellich's
theorem ({name}`TauCeti.SobolevSection.isCompactOperator_lowerOrderL`). So the perturbation is
compact, with no need to approximate the coefficient.

## Main definitions

* {forward}`TauCeti.IsRealCauchyRiemannOperator.perturbationSuccL`: for a fixed $`W^{k+1,p}`
  coefficient $`\alpha`, the compact operator $`\xi \mapsto (\alpha \xi)^{0,1}` from $`W^{k+2,q}`
  sections to $`W^{k+1,q}` $`(0,1)`-forms.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevSuccL`: the realization of
  $`D_0 + \alpha` as a bounded operator
  $`W^{k+2,q}(\Sigma, V) \to W^{k+1,q}(\Sigma, \Lambda^{0,1} \otimes V)`.

## Main results

* {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_perturbationSuccL`: the
  perturbation is compact.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_perturbedSobolevSuccL_sub`: the
  realizations of $`D_0 + \alpha` and of $`D_0` differ by a compact operator.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevSuccL_ae`,
  {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevSuccL_ae_of_zeroOne`: in
  chart $`i`, the realization is
  $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`, and
  $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)` for a coefficient with values in
  $`(0,1)`-forms.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.zeroOneLowerOrdersL_perturbedSobolevSuccL`: the
  realizations at consecutive orders commute with forgetting the highest weak derivative.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Definition C.1.5, Theorem C.1.10 and Lemma C.2.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL complexAntilinearPartL_eq_self_iff)
open scoped Manifold ENNReal NNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannPerturbationSucc : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] (k : ℕ)

namespace IsRealCauchyRiemannOperator

/-- Multiplication by a $`W^{k+1,p}` section of the real hom bundle from {lean}`V` to the
{lean}`V`-valued one-forms, on $`W^{k+1,q}` sections of {lean}`V`. -/
private def homMulTangentSuccL (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1)) :
    SobolevSection A volume q (k + 1) →L[ℝ] SobolevSection A.tangentHom volume q (k + 1) :=
  SobolevSection.homMulSuccL A A.tangentHom.closure_dom_subset_baseSet ENat.LEInfty.out hp hq hqp
    α

/-- *The zeroth-order term of class $`W^{k+1,p}`.* For $`p > 2`, $`1 < q \le p` and a $`W^{k+1,p}`
section {lean}`α` of the real hom bundle $`x \mapsto` (continuous $`\mathbb{R}`-linear maps from
$`V(x)` to continuous $`\mathbb{R}`-linear maps from $`T_x M` to $`V(x)`), the bounded operator
sending a $`W^{k+2,q}` section $`\xi` of {lean}`V` to the $`(0,1)`-part of the one-form
$`\alpha \xi`, a $`W^{k+1,q}` $`(0,1)`-form
({forward}`TauCeti.IsRealCauchyRiemannOperator.perturbationSuccL_apply`). In chart $`i` it is the
complex antilinear part of $`\alpha_i u_i`
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbationSuccL_ae`). -/
def perturbationSuccL (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1)) :
    SobolevSection A volume q (k + 1 + 1) →L[ℝ] zeroOneSobolevSections A volume q (k + 1) :=
  (zeroOnePartSobolevL A volume q (k + 1)).comp
    ((homMulTangentSuccL A k hp hq hqp α).comp (A.sectionChartData.lowerOrderL volume q (k + 1)))

omit [T2Space M] in
@[simp]
theorem perturbationSuccL_apply (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) :
    perturbationSuccL A k hp hq hqp α ξ = zeroOnePartSobolevL A volume q (k + 1)
      (SobolevSection.homMulSuccL A A.tangentHom.closure_dom_subset_baseSet ENat.LEInfty.out hp hq
        hqp α (A.sectionChartData.lowerOrderL volume q (k + 1) ξ)) :=
  (rfl)

/-- *Compact perturbation* (McDuff–Salamon, Lemma C.2.2, at the top order
$`\mathcal{l} = k + 2 \ge 2`). For a fixed $`W^{k+1,p}` coefficient with $`p > 2`, the zeroth-order
term is compact from $`W^{k+2,q}` to $`W^{k+1,q}`, for every $`1 < q \le p`: it factors through the
compact inclusion $`W^{k+2,q} \to W^{k+1,q}`. -/
theorem isCompactOperator_perturbationSuccL (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1)) :
    IsCompactOperator (perturbationSuccL A k hp hq hqp α) :=
  (SobolevSection.isCompactOperator_lowerOrderL A volume q (k + 1)).clm_comp
    ((zeroOnePartSobolevL A volume q (k + 1)).comp (homMulTangentSuccL A k hp hq hqp α))

omit [T2Space M] in
/-- In chart {lean}`i`, the zeroth-order term is the complex antilinear part of the pointwise
application of the chart data $`\alpha_i` of the coefficient to the chart data $`u_i` of the
section. -/
theorem chartValueL_perturbationSuccL_ae (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
        ((perturbationSuccL A k hp hq hqp α ξ : SobolevSection A.tangentHom volume q (k + 1)) :
          A.tangentHom.sectionChartData.SobolevData volume q (k + 1))
      =ᵐ[volume.restrict (A.image i)] fun y ↦ complexAntilinearPartL
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          volume p (k + 1) i α y
            (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y)) := by
  have h₁ := chartValueL_zeroOnePartSobolevL_ae
    (homMulTangentSuccL A k hp hq hqp α (A.sectionChartData.lowerOrderL volume q (k + 1) ξ)) i
  have h₂ := SobolevSection.chartValueL_homMulSuccL_ae A A.tangentHom.closure_dom_subset_baseSet
    ENat.LEInfty.out hp hq hqp α (A.sectionChartData.lowerOrderL volume q (k + 1) ξ) i
  filter_upwards [(FiniteBundleAtlas.ae_image_tangentHom_iff A volume i).1 h₁, h₂] with y hy₁ hy₂
  rw [perturbationSuccL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hy₁]
  refine congrArg complexAntilinearPartL (hy₂.trans ?_)
  rw [A.sectionChartData.chartValueL_coe_lowerOrderL volume q (k + 1) ξ i]

omit [T2Space M] in
/-- *Compatibility with the order.* Forgetting the highest weak derivative of the zeroth-order
term of a $`W^{k+2,p}` coefficient on a $`W^{k+3,q}` section gives the zeroth-order term at order
$`k + 2`, of the coefficient and the section regarded as one order rougher. -/
theorem zeroOneLowerOrdersL_perturbationSuccL (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1 + 1)) :
    zeroOneLowerOrdersL A volume q (k + 1) 1 (perturbationSuccL A (k + 1) hp hq hqp α ξ) =
      perturbationSuccL A k hp hq hqp
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
          volume p (k + 1) α)
        (A.sectionChartData.lowerOrderL volume q (k + 1 + 1) ξ) := by
  rw [perturbationSuccL_apply, perturbationSuccL_apply]
  -- `rw` does not find these patterns through the hom atlas of the one-form bundle, so the steps
  -- are chained as terms.
  exact (zeroOneLowerOrdersL_zeroOnePartSobolevL 1 _).trans
    (congrArg (zeroOnePartSobolevL A volume q (k + 1))
      ((DFunLike.congr_fun
        (A.tangentHom.sectionChartData.lowerOrdersL_one volume q (k + 1)) _).trans
        (SobolevSection.lowerOrderL_homMulSuccL A A.tangentHom.closure_dom_subset_baseSet
          ENat.LEInfty.out hp hq hqp α _)))

include hD in
/-- *The realization of $`D_0 + \alpha` at order $`k + 2`.* For a smooth real Cauchy–Riemann
operator $`D_0`, $`p > 2`, $`1 < q \le p` and a $`W^{k+1,p}` zeroth-order term {lean}`α`, the
bounded operator $`W^{k+2,q}(\Sigma, V) \to W^{k+1,q}(\Sigma, \Lambda^{0,1} \otimes V)` sending
$`\xi` to $`D_0 \xi + (\alpha \xi)^{0,1}`
({forward}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevSuccL_apply`). For a coefficient with
values in $`(0,1)`-forms it is $`D_0 + \alpha` in every chart
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevSuccL_ae_of_zeroOne`). -/
def perturbedSobolevSuccL (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1)) :
    SobolevSection A volume q (k + 1 + 1) →L[ℝ] zeroOneSobolevSections A volume q (k + 1) :=
  -- Instance search for this `ContinuousAdd` instance exceeds the default heartbeat limit.
  haveI : ContinuousAdd (zeroOneSobolevSections A volume q (k + 1)) :=
    AddSubmonoid.continuousAdd (zeroOneSobolevSections A volume q (k + 1)).toAddSubmonoid
  hD.sobolevSuccL A hDs volume q (k + 1) + perturbationSuccL A k hp hq hqp α

@[simp]
theorem perturbedSobolevSuccL_apply (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) :
    hD.perturbedSobolevSuccL A hDs k hp hq hqp α ξ =
      hD.sobolevSuccL A hDs volume q (k + 1) ξ + perturbationSuccL A k hp hq hqp α ξ :=
  (rfl)

/-- The realizations of $`D_0 + \alpha` and of $`D_0` at order $`k + 2` differ by a compact
operator, the zeroth-order term. -/
theorem isCompactOperator_perturbedSobolevSuccL_sub (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1)) :
    IsCompactOperator fun ξ ↦
      hD.perturbedSobolevSuccL A hDs k hp hq hqp α ξ -
        hD.sobolevSuccL A hDs volume q (k + 1) ξ := by
  convert isCompactOperator_perturbationSuccL A k hp hq hqp α using 1
  funext ξ
  rw [perturbedSobolevSuccL_apply]
  -- The `AddCommGroup` structure of the `(0,1)`-forms is only found once the type is given.
  exact add_sub_cancel_left (G := zeroOneSobolevSections A volume q (k + 1)) _ _

/-- *Compatibility with the order.* Forgetting the highest weak derivative of the realization of
$`D_0 + \alpha` at order $`k + 3`, for a $`W^{k+2,p}` coefficient {lean}`α`, gives the realization
at order $`k + 2` of $`D_0 + \alpha`, with {lean}`α` and the section regarded as one order rougher.
-/
theorem zeroOneLowerOrdersL_perturbedSobolevSuccL (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1 + 1)) :
    zeroOneLowerOrdersL A volume q (k + 1) 1
        (hD.perturbedSobolevSuccL A hDs (k + 1) hp hq hqp α ξ) =
      hD.perturbedSobolevSuccL A hDs k hp hq hqp
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
          volume p (k + 1) α)
        (A.sectionChartData.lowerOrderL volume q (k + 1 + 1) ξ) := by
  rw [perturbedSobolevSuccL_apply, perturbedSobolevSuccL_apply, map_add,
    zeroOneLowerOrdersL_sobolevSuccL, zeroOneLowerOrdersL_perturbationSuccL]

/-- *The chart formula.* In chart {lean}`i`, the realization of $`D_0 + \alpha` at order $`k + 2`
sends a section with chart data $`u_i` to
$`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`, where
$`\partial\operatorname{bar}(u_i)` is the complex antilinear part of any weak derivative {lean}`Du`
of $`u_i` and $`Z_i` is the zeroth-order term of $`D_0` in chart {lean}`i`. -/
theorem chartValueL_perturbedSobolevSuccL_ae (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.image i)
      (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ) Du) :
    A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
        ((hD.perturbedSobolevSuccL A hDs k hp hq hqp α ξ :
          SobolevSection A.tangentHom volume q (k + 1)) :
            A.tangentHom.sectionChartData.SobolevData volume q (k + 1))
      =ᵐ[volume.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y) +
        complexAntilinearPartL
          ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            volume p (k + 1) i α y
              (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y)) := by
  have h₃ := (FiniteBundleAtlas.ae_image_tangentHom_iff A volume i).1 (Lp.coeFn_add
    (A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
      ((hD.sobolevSuccL A hDs volume q (k + 1) ξ : SobolevSection A.tangentHom volume q (k + 1)) :
        A.tangentHom.sectionChartData.SobolevData volume q (k + 1)))
    (A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
      ((perturbationSuccL A k hp hq hqp α ξ : SobolevSection A.tangentHom volume q (k + 1)) :
        A.tangentHom.sectionChartData.SobolevData volume q (k + 1))))
  filter_upwards [chartValueL_sobolevSuccL_ae A hD hDs volume q (k + 1) ξ hDu,
    chartValueL_perturbationSuccL_ae A k hp hq hqp α ξ i, h₃] with y h₁ h₂ h₃
  rw [perturbedSobolevSuccL_apply, Submodule.coe_add, Submodule.coe_add, map_add, h₃,
    Pi.add_apply, h₁, h₂]

/-- *The chart formula for a $`(0,1)`-valued coefficient.* If the chart data of {lean}`α` take
values in complex antilinear maps almost everywhere, that is {lean}`α` is a zeroth-order term in
$`\Lambda^{0,1} \otimes \operatorname{End}_{\mathbb{R}} V`, then in chart {lean}`i` the realization
of $`D_0 + \alpha` at order $`k + 2` is
$`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)`. -/
theorem chartValueL_perturbedSobolevSuccL_ae_of_zeroOne (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.image i)
      (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ) Du)
    (hα : ∀ᵐ y ∂volume.restrict (A.image i), ∀ (u : F) (v : ℂ),
      (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          volume p (k + 1) i α y u (Complex.I • v) =
        -(Complex.I •
          (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            volume p (k + 1) i α y u v)) :
    A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
        ((hD.perturbedSobolevSuccL A hDs k hp hq hqp α ξ :
          SobolevSection A.tangentHom volume q (k + 1)) :
            A.tangentHom.sectionChartData.SobolevData volume q (k + 1))
      =ᵐ[volume.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y) +
        (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          volume p (k + 1) i α y (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y) := by
  filter_upwards [hD.chartValueL_perturbedSobolevSuccL_ae A hDs k hp hq hqp α ξ hDu, hα]
    with y h hy
  rw [h, complexAntilinearPartL_eq_self_iff.2 (hy _)]

end IsRealCauchyRiemannOperator

end TauCeti
