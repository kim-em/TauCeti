/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Estimate
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Perturbation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Perturbation.SobolevCoeff
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.SemiFredholm
import scripts.DocRoles

set_option doc.verso true

/-!
# Real Cauchy–Riemann operators below the top Sobolev order

Let $`M` be a closed complex curve and $`V \to M` a complex vector bundle with a finite bundle atlas
$`A`. A real Cauchy–Riemann operator of class $`W^{\mathcal{l}-1,p}` is $`D = D_0 + \alpha`, where
$`D_0` is a smooth real Cauchy–Riemann operator and $`\alpha` is a zeroth-order term of class
$`W^{\mathcal{l}-1,p}`, $`p > 2`, with values in $`(0,1)`-forms (McDuff–Salamon, Definition C.1.5).
This file realizes such operators at the Sobolev orders $`2 \le m < \mathcal{l}` of McDuff–Salamon
Theorem C.1.10, as bounded operators

$`W^{m,q}(\Sigma, V) \to W^{m-1,q}(\Sigma, \Lambda^{0,1} \otimes V)`

for every $`q > 1`, shows that $`D - D_0` is compact (McDuff–Salamon Lemma C.2.2), proves the
elliptic estimate $`\|\xi\|_{W^{m,q}} \le C (\|D \xi\|_{W^{m-1,q}} + \|\xi\|_{L^q})` and deduces
that the realization has finite-dimensional kernel and closed range.

Below the top order the admissibility condition $`m - 2/q \le \mathcal{l} - 2/p` of Theorem C.1.10
holds for every $`q`, since $`m - 2/q < m \le \mathcal{l} - 1 < \mathcal{l} - 2/p`. So, unlike the
top order $`m = \mathcal{l}` of {name}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevSuccL`,
which needs $`q \le p`, the realization exists at every exponent $`q > 1`, including $`q > p`. The
declarations take a coefficient of order $`m` itself, that is $`\mathcal{l} = m + 1`, with
$`m = k + 2`: the coefficient is in $`W^{k+2,p}` and the realization goes from $`W^{k+2,q}` to
$`W^{k+1,q}`. A coefficient of a higher order $`\mathcal{l} - 1 > m` enters through the inclusion
{name (full := TauCeti.SectionChartData.lowerOrdersL)}`SectionChartData.lowerOrdersL` into
$`W^{m,p}`. The order $`m = 1` is
{name}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevL`. The construction works
for $`p \ge 2`, so the results are stated for $`p \ge 2`, including the endpoint $`p = 2` outside
Definition C.1.5.

## The argument

Since $`p \ge 2` is at least the dimension of the base, the coefficient embedding
{name}`TauCeti.IsRealCauchyRiemannOperator.coefficientL` maps $`W^{k+2,p}` into $`W^{k+1,r}` keeping
the chart data, for every finite $`r`. With $`r = p + q`, the coefficient is a $`W^{k+1,r}`
coefficient with $`2 < r` and $`q \le r`, and the realization is the top-order realization
{name}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevSuccL` at the exponent $`r`, whose
zeroth-order term is compact. The elliptic estimate, finite-dimensional kernel and closed range are
those of the top-order realization at the exponent $`r`
({module}`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.SemiFredholm`).

## Main definitions

* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbationSuccL`: for a fixed
  $`W^{k+2,p}` coefficient $`\alpha`, the compact operator $`\xi \mapsto (\alpha \xi)^{0,1}` from
  $`W^{k+2,q}` sections to $`W^{k+1,q}` $`(0,1)`-forms.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevSuccL`: the realization
  of $`D_0 + \alpha` as a bounded operator
  $`W^{k+2,q}(\Sigma, V) \to W^{k+1,q}(\Sigma, \Lambda^{0,1} \otimes V)`.

## Main results

* {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevCoeffPerturbationSuccL`,
  {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevCoeffPerturbedSobolevSuccL_sub`:
  the perturbation is compact, so the realizations of $`D_0 + \alpha` and of $`D_0` differ by a
  compact operator.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbedSobolevSuccL_ae`,
  {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbedSobolevSuccL_ae_of_zeroOne`:
  in chart $`i`, the realization is
  $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`, and
  $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)` for a coefficient with values in
  $`(0,1)`-forms.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevSuccL_eq_perturbedSobolevSuccL`:
  for $`p > 2` and $`q \le p` the realization is the top-order realization of $`\alpha` as a
  $`W^{k+1,p}` coefficient.
* {forward (full := TauCeti.IsRealCauchyRiemannOperator.exists_norm_le_norm_sobolevCoeffPerturbedSobolevSuccL_add_norm)}`IsRealCauchyRiemannOperator.exists_norm_le_norm_sobolevCoeffPerturbedSobolevSuccL_add_norm`:
  the elliptic estimate.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.finiteDimensional_ker_sobolevCoeffPerturbedSobolevSuccL`,
  {forward}`TauCeti.IsRealCauchyRiemannOperator.isClosed_range_sobolevCoeffPerturbedSobolevSuccL`:
  the realization has finite-dimensional kernel and closed range.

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

local instance instVectorBundleRealCauchyRiemannSobolevCoeffSucc : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] (k : ℕ)

namespace IsRealCauchyRiemannOperator

/-- The exponent $`p + q` at which a $`W^{k+2,p}` coefficient acts on $`W^{k+2,q}` is at least $`1`.
-/
local instance instFactOneLeAddSucc : Fact (1 ≤ ((p + q : ℝ≥0) : ℝ≥0∞)) :=
  ⟨(Fact.out : (1 : ℝ≥0∞) ≤ q).trans (ENNReal.coe_le_coe.2 le_add_self)⟩

/-- *The zeroth-order term of class $`W^{k+2,p}`.* For $`p \ge 2`, every finite $`q > 1` and a
$`W^{k+2,p}` section {lean}`α` of the real hom bundle
$`x \mapsto V_x \to_{L[\mathbb{R}]} (T_x M \to_{L[\mathbb{R}]} V_x)` of continuous real-linear
maps, the bounded operator sending a $`W^{k+2,q}` section $`\xi` of {lean}`V` to the $`(0,1)`-part
of the one-form $`\alpha \xi`, a $`W^{k+1,q}` $`(0,1)`-form. In chart $`i` it is the complex
antilinear part of $`\alpha_i u_i`
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbationSuccL_ae`). It is
{name}`TauCeti.IsRealCauchyRiemannOperator.perturbationSuccL` for {lean}`α` as a $`W^{k+1,r}`
coefficient, $`r = p + q`. -/
def sobolevCoeffPerturbationSuccL (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    SobolevSection A volume q (k + 1 + 1) →L[ℝ] zeroOneSobolevSections A volume q (k + 1) :=
  perturbationSuccL A k (lt_add_of_le_of_pos hp (zero_lt_one.trans hq)) hq le_add_self
    (coefficientL A volume hp (p + q) (k + 1) α)

/-- *Compact perturbation* (McDuff–Salamon, Lemma C.2.2, below the top order). For a fixed
$`W^{k+2,p}` coefficient with $`p \ge 2`, the zeroth-order term is compact from $`W^{k+2,q}` to
$`W^{k+1,q}`, for every finite $`q > 1`. -/
theorem isCompactOperator_sobolevCoeffPerturbationSuccL (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    IsCompactOperator (sobolevCoeffPerturbationSuccL A k hp hq α) :=
  -- `sobolevCoeffPerturbationSuccL` is `perturbationSuccL` of `coefficientL α` by definition.
  isCompactOperator_perturbationSuccL A k _ _ _ _

/-- In chart {lean}`i`, the zeroth-order term is the complex antilinear part of the pointwise
application of the chart data $`\alpha_i` of the coefficient to the chart data $`u_i` of the
section. -/
theorem chartValueL_sobolevCoeffPerturbationSuccL_ae (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
        ((sobolevCoeffPerturbationSuccL A k hp hq α ξ :
          SobolevSection A.tangentHom volume q (k + 1)) :
            A.tangentHom.sectionChartData.SobolevData volume q (k + 1))
      =ᵐ[volume.restrict (A.image i)] fun y ↦ complexAntilinearPartL
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          volume p (k + 1 + 1) i α y
            (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y)) := by
  filter_upwards [chartValueL_perturbationSuccL_ae A k
      (lt_add_of_le_of_pos hp (zero_lt_one.trans hq)) hq le_add_self
      (coefficientL A volume hp (p + q) (k + 1) α) ξ i,
    chartValueL_coefficientL_ae A volume hp (p + q) (k + 1) α i] with y h₁ h₂
  -- `sobolevCoeffPerturbationSuccL` is `perturbationSuccL` of `coefficientL α` by definition.
  rw [← h₂]
  exact h₁

include hD in
/-- *The realization of $`D_0 + \alpha` below the top order.* For a smooth real Cauchy–Riemann
operator $`D_0`, $`p \ge 2`, every finite $`q > 1` and a $`W^{k+2,p}` zeroth-order term {lean}`α`,
the bounded operator $`W^{k+2,q}(\Sigma, V) \to W^{k+1,q}(\Sigma, \Lambda^{0,1} \otimes V)` sending
$`\xi` to $`D_0 \xi + (\alpha \xi)^{0,1}`
({forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevSuccL_apply`). For a
coefficient with values in $`(0,1)`-forms it is $`D_0 + \alpha` in every chart
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbedSobolevSuccL_ae_of_zeroOne`).
It is {name}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevSuccL` for {lean}`α` as a
$`W^{k+1,r}` coefficient, $`r = p + q`. -/
def sobolevCoeffPerturbedSobolevSuccL (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    SobolevSection A volume q (k + 1 + 1) →L[ℝ] zeroOneSobolevSections A volume q (k + 1) :=
  hD.perturbedSobolevSuccL A hDs k (lt_add_of_le_of_pos hp (zero_lt_one.trans hq)) hq le_add_self
    (coefficientL A volume hp (p + q) (k + 1) α)

/-- The realization of $`D_0 + \alpha` is the realization of $`D_0` plus the zeroth-order term. -/
@[simp]
theorem sobolevCoeffPerturbedSobolevSuccL_apply (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) :
    hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp hq α ξ =
      hD.sobolevSuccL A hDs volume q (k + 1) ξ + sobolevCoeffPerturbationSuccL A k hp hq α ξ := by
  rw [sobolevCoeffPerturbedSobolevSuccL, perturbedSobolevSuccL_apply,
    sobolevCoeffPerturbationSuccL]

/-- The realizations of $`D_0 + \alpha` and of $`D_0` below the top order differ by a compact
operator, the zeroth-order term of class $`W^{k+2,p}`. -/
theorem isCompactOperator_sobolevCoeffPerturbedSobolevSuccL_sub (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    IsCompactOperator fun ξ ↦
      hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp hq α ξ -
        hD.sobolevSuccL A hDs volume q (k + 1) ξ :=
  -- `sobolevCoeffPerturbedSobolevSuccL` is `perturbedSobolevSuccL` of `coefficientL α` by
  -- definition.
  isCompactOperator_perturbedSobolevSuccL_sub A hD hDs k _ _ _ _

/-- *The chart formula.* In chart {lean}`i`, the realization of $`D_0 + \alpha` below the top order
sends a section with chart data $`u_i` to
$`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`, where
$`\partial\operatorname{bar}(u_i)` is the complex antilinear part of any weak derivative {lean}`Du`
of $`u_i` and $`Z_i` is the zeroth-order term of $`D_0` in chart {lean}`i`. -/
theorem chartValueL_sobolevCoeffPerturbedSobolevSuccL_ae (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.image i)
      (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ) Du) :
    A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
        ((hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp hq α ξ :
          SobolevSection A.tangentHom volume q (k + 1)) :
            A.tangentHom.sectionChartData.SobolevData volume q (k + 1))
      =ᵐ[volume.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y) +
        complexAntilinearPartL
          ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            volume p (k + 1 + 1) i α y
              (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y)) := by
  filter_upwards [hD.chartValueL_perturbedSobolevSuccL_ae A hDs k
      (lt_add_of_le_of_pos hp (zero_lt_one.trans hq)) hq le_add_self
      (coefficientL A volume hp (p + q) (k + 1) α) ξ hDu,
    chartValueL_coefficientL_ae A volume hp (p + q) (k + 1) α i] with y h₁ h₂
  -- `sobolevCoeffPerturbedSobolevSuccL` is `perturbedSobolevSuccL` of `coefficientL α` by
  -- definition.
  rw [← h₂]
  exact h₁

/-- *The chart formula for a $`(0,1)`-valued coefficient.* If the chart data of {lean}`α` take
values in complex antilinear maps almost everywhere, that is {lean}`α` is a zeroth-order term in
$`\Lambda^{0,1} \otimes \operatorname{End}_{\mathbb{R}} V`, then in chart {lean}`i` the realization
of $`D_0 + \alpha` below the top order is
$`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)`. -/
theorem chartValueL_sobolevCoeffPerturbedSobolevSuccL_ae_of_zeroOne (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1))
    (ξ : SobolevSection A volume q (k + 1 + 1)) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.image i)
      (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ) Du)
    (hα : ∀ᵐ y ∂volume.restrict (A.image i), ∀ (u : F) (v : ℂ),
      (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          volume p (k + 1 + 1) i α y u (Complex.I • v) =
        -(Complex.I •
          (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            volume p (k + 1 + 1) i α y u v)) :
    A.tangentHom.sectionChartData.chartValueL volume q (k + 1) i
        ((hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp hq α ξ :
          SobolevSection A.tangentHom volume q (k + 1)) :
            A.tangentHom.sectionChartData.SobolevData volume q (k + 1))
      =ᵐ[volume.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y) +
        (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          volume p (k + 1 + 1) i α y
            (A.sectionChartData.chartValueL volume q (k + 1 + 1) i ξ y) := by
  filter_upwards [hD.chartValueL_sobolevCoeffPerturbedSobolevSuccL_ae A hDs k hp hq α ξ hDu, hα]
    with y h hy
  rw [h, complexAntilinearPartL_eq_self_iff.2 (hy _)]

/-- *Agreement with the top-order realization.* For $`p > 2` and $`q \le p`, the zeroth-order term
of a $`W^{k+2,p}` coefficient {lean}`α` is that of {lean}`α` as a $`W^{k+1,p}` coefficient. -/
theorem sobolevCoeffPerturbationSuccL_eq_perturbationSuccL (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    sobolevCoeffPerturbationSuccL A k hp.le hq α = perturbationSuccL A k hp hq hqp
      ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
        volume p (k + 1) α) := by
  refine ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <|
    SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
      (FiniteBundleAtlas.ae_image_tangentHom_iff A volume i).2 ?_
  filter_upwards [chartValueL_sobolevCoeffPerturbationSuccL_ae A k hp.le hq α ξ i,
    chartValueL_perturbationSuccL_ae A k hp hq hqp
      ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
        volume p (k + 1) α) ξ i] with y h₁ h₂
  rw [h₁, h₂, SectionChartData.chartValueL_coe_lowerOrderL
    (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData volume p (k + 1) α i]

/-- *Agreement with the top-order realization.* For $`p > 2` and $`q \le p`, the realization of
$`D_0 + \alpha` for a $`W^{k+2,p}` coefficient {lean}`α` is the realization for {lean}`α` as a
$`W^{k+1,p}` coefficient. -/
theorem sobolevCoeffPerturbedSobolevSuccL_eq_perturbedSobolevSuccL (hp : 2 < p) (hq : 1 < q)
    (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp.le hq α =
      hD.perturbedSobolevSuccL A hDs k hp hq hqp
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
          volume p (k + 1) α) :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rw [sobolevCoeffPerturbedSobolevSuccL_apply, perturbedSobolevSuccL_apply,
      sobolevCoeffPerturbationSuccL_eq_perturbationSuccL A k hp hq hqp]

include hD hDs in
/-- *The elliptic estimate below the top order.* Let $`D = D_0 + \alpha` be a real Cauchy–Riemann
operator with a $`W^{k+2,p}` zeroth-order term, $`p \ge 2`, on a complex vector bundle {lean}`V`
over a compact boundaryless complex curve, with a finite bundle atlas {lean}`A`, and let
$`1 < q < \infty`. There is a constant $`C` such that every $`\xi \in W^{k+2,q}(\Sigma, V)`
satisfies $`\|\xi\|_{W^{k+2,q}} \le C (\|D \xi\|_{W^{k+1,q}} + \|\xi\|_{L^q})`, where $`D \xi` is
the realization {name}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevSuccL` and
$`\|\xi\|_{L^q}` is the norm of $`\xi` in $`W^{0,q}(\Sigma, V)`
({name}`TauCeti.SectionChartData.lowerToZeroL`). -/
theorem exists_norm_le_norm_sobolevCoeffPerturbedSobolevSuccL_add_norm (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    ∃ C : ℝ, ∀ ξ : SobolevSection A volume q (k + 1 + 1),
      ‖ξ‖ ≤ C * (‖hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp hq α ξ‖ +
        ‖A.sectionChartData.lowerToZeroL volume q (k + 1 + 1) ξ‖) :=
  -- `sobolevCoeffPerturbedSobolevSuccL` is `perturbedSobolevSuccL` of `coefficientL α` by
  -- definition.
  exists_norm_le_norm_perturbedSobolevSuccL_add_norm A hD hDs k
    (lt_add_of_le_of_pos hp (zero_lt_one.trans hq)) hq le_add_self
    (coefficientL A volume hp (p + q) (k + 1) α)

include hD hDs in
/-- *Finite-dimensional kernel below the top order.* The realization
$`D_0 + \alpha : W^{k+2,q}(\Sigma, V) \to W^{k+1,q}(\Sigma, \Lambda^{0,1} \otimes V)` of a real
Cauchy–Riemann operator with a $`W^{k+2,p}` zeroth-order term, $`p \ge 2` and $`1 < q < \infty`, on
a closed surface has finite-dimensional kernel. -/
theorem finiteDimensional_ker_sobolevCoeffPerturbedSobolevSuccL (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    FiniteDimensional ℝ (hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp hq α).ker :=
  -- `sobolevCoeffPerturbedSobolevSuccL` is `perturbedSobolevSuccL` of `coefficientL α` by
  -- definition.
  finiteDimensional_ker_perturbedSobolevSuccL A hD hDs k
    (lt_add_of_le_of_pos hp (zero_lt_one.trans hq)) hq le_add_self
    (coefficientL A volume hp (p + q) (k + 1) α)

include hD hDs in
/-- *Closed range below the top order.* The realization
$`D_0 + \alpha : W^{k+2,q}(\Sigma, V) \to W^{k+1,q}(\Sigma, \Lambda^{0,1} \otimes V)` of a real
Cauchy–Riemann operator with a $`W^{k+2,p}` zeroth-order term, $`p \ge 2` and $`1 < q < \infty`, on
a closed surface has closed range. -/
theorem isClosed_range_sobolevCoeffPerturbedSobolevSuccL (hp : 2 ≤ p) (hq : 1 < q)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p
      (k + 1 + 1)) :
    IsClosed ((hD.sobolevCoeffPerturbedSobolevSuccL A hDs k hp hq α).range :
      Set (zeroOneSobolevSections A volume q (k + 1))) :=
  -- `sobolevCoeffPerturbedSobolevSuccL` is `perturbedSobolevSuccL` of `coefficientL α` by
  -- definition.
  isClosed_range_perturbedSobolevSuccL A hD hDs k
    (lt_add_of_le_of_pos hp (zero_lt_one.trans hq)) hq le_add_self
    (coefficientL A volume hp (p + q) (k + 1) α)

/-- *Check.* The zeroth-order term of a `W^{2,3}` coefficient (`ℓ = 3`) is compact from `W^{2,4}`
to `W^{1,4}`, an exponent above `3` excluded at the top order, and from `W^{2,3/2}` to `W^{1,3/2}`,
below `2`; that of a `W^{3,3}` coefficient (`ℓ = 4`) is compact from `W^{2,4}` to `W^{1,4}` after
forgetting the highest derivative of the coefficient. -/
example [Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞))] [Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞))]
    [Fact (1 ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞))]
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume
      ((3 : ℝ≥0) : ℝ≥0∞) 2)
    (β : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume
      ((3 : ℝ≥0) : ℝ≥0∞) 3) :
    IsCompactOperator (sobolevCoeffPerturbationSuccL (q := 4) A 0 (by norm_num) (by norm_num) α) ∧
      IsCompactOperator
        (sobolevCoeffPerturbationSuccL (q := 3 / 2) A 0 (by norm_num) (by norm_num) α) ∧
      IsCompactOperator (sobolevCoeffPerturbationSuccL (q := 4) A 0 (by norm_num) (by norm_num)
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
          volume _ 2 β)) :=
  ⟨isCompactOperator_sobolevCoeffPerturbationSuccL A 0 _ _ α,
    isCompactOperator_sobolevCoeffPerturbationSuccL A 0 _ _ α,
    isCompactOperator_sobolevCoeffPerturbationSuccL A 0 _ _ _⟩

end IsRealCauchyRiemannOperator

end TauCeti
