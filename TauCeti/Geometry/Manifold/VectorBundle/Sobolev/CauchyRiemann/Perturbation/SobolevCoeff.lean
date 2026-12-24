/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Perturbation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real Cauchy–Riemann operators with zeroth-order terms of class $`W^{1,p}`

Let $`M` be a closed complex curve and $`V \to M` a complex vector bundle with a finite bundle atlas
$`A`. A real Cauchy–Riemann operator of class $`W^{1,p}` is $`D = D_0 + \alpha`, where $`D_0` is a
smooth real Cauchy–Riemann operator and $`\alpha` is a zeroth-order term of class $`W^{1,p}`,
$`p > 2`, with values in $`(0,1)`-forms (McDuff–Salamon, Definition C.1.5, with $`\mathcal{l} = 2`).
This file realizes such operators as bounded operators
$`W^{1,q}(\Sigma, V) \to L^q(\Sigma, \Lambda^{0,1} \otimes V)` for every finite $`q \ge 1`, the
exponents $`\mathcal{l} = 2`, $`k = 1` of McDuff–Salamon Theorem C.1.10, and shows that $`D - D_0`
is compact (McDuff–Salamon Lemma C.2.2 at $`\mathcal{l} = 2`, $`k = 1`).

The admissible exponents of Theorem C.1.10 are $`k - 2/q \le \mathcal{l} - 2/p`. For
$`\mathcal{l} = 2` and $`k = 1` this is $`2/p - 1 \le 2/q`, which holds for every $`q` since
$`p > 2`. So, unlike the $`L^p` coefficients of
{name}`TauCeti.IsRealCauchyRiemannOperator.perturbationL`, which need $`q \le p`, a $`W^{1,p}`
coefficient gives a realization at every exponent $`q`, including $`q > p`. The construction works
for $`p \ge 2`, so the results are stated for $`p \ge 2`, including the endpoint $`p = 2` outside
Definition C.1.5.

## The argument

A $`W^{1,p}` section of the real hom bundle
$`x \mapsto \operatorname{Hom}_{\mathbb{R}}(V(x), \operatorname{Hom}_{\mathbb{R}}(T_x M, V(x)))` of
continuous $`\mathbb{R}`-linear maps lies in $`L^r` for every finite $`r`: since
$`1/p \le 1/2 < 1/r + 1/2`, the Rellich–Kondrachov theorem
{name}`TauCeti.SobolevSection.exists_isCompactOperator_of_finrank_le` gives a bounded operator
$`W^{1,p} \to W^{0,r}` keeping the chart data. With $`r = p + q`, the coefficient is then an $`L^r`
coefficient with $`2 < r` and $`q \le r`, and the realization is
{name}`TauCeti.IsRealCauchyRiemannOperator.perturbationL` at the exponent $`r`, which is compact.

## Main definitions

* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbationL`: for a fixed $`W^{1,p}`
  coefficient $`\alpha`, the compact operator $`\xi \mapsto (\alpha \xi)^{0,1}` from $`W^{1,q}`
  sections to $`L^q` $`(0,1)`-forms.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevL`: the realization of
  $`D_0 + \alpha` as a bounded operator
  $`W^{1,q}(\Sigma, V) \to L^q(\Sigma, \Lambda^{0,1} \otimes V)`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.coefficientL`: a $`W^{n+1,p}` coefficient,
  $`p \ge 2`, as a $`W^{n,r}` coefficient for every finite $`r`, by the Rellich–Kondrachov theorem.

## Main results

* {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevCoeffPerturbationL`: the
  perturbation is compact.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevCoeffPerturbedSobolevL_sub`:
  the realizations of $`D_0 + \alpha` and of $`D_0` differ by a compact operator.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbedSobolevL_ae`,
  {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbedSobolevL_ae_of_zeroOne`:
  in chart $`i`, the realization is
  $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`, and
  $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)` for a coefficient with values in
  $`(0,1)`-forms.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevL_eq_perturbedSobolevL`:
  for $`p > 2` and $`q \le p` the realization is that of $`\alpha` as an $`L^p` coefficient.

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

local instance instVectorBundleRealCauchyRiemannPerturbationSobolevCoeff : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  [Fact (1 ≤ (q : ℝ≥0∞))]

namespace IsRealCauchyRiemannOperator

/-- The exponent $`p + q` at which a Sobolev coefficient acts on Sobolev sections of exponent
{lean}`q` is at least $`1`. -/
local instance instFactOneLeAdd : Fact (1 ≤ ((p + q : ℝ≥0) : ℝ≥0∞)) :=
  ⟨(Fact.out : (1 : ℝ≥0∞) ≤ q).trans (ENNReal.coe_le_coe.2 le_add_self)⟩

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
/-- For $`p \ge 2` and $`q \ge 1`, the exponent $`p + q` lies above $`2`, as multiplication by
Sobolev coefficients of exponent $`p + q` on a surface requires. -/
private theorem two_lt_add_of_two_le (hp : 2 ≤ p) : 2 < p + q :=
  hp.trans_lt (lt_add_of_pos_right p
    (ENNReal.coe_pos.1 (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q))))

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
/-- For $`p \ge 2`, the exponent {lean}`p` is at least the real dimension of the base. -/
private theorem finrank_le (hp : 2 ≤ p) : (finrank ℝ ℂ : ℝ≥0∞) ≤ p := by
  rw [Complex.finrank_real_complex]
  exact_mod_cast hp

/-- A $`W^{n+1,p}` coefficient, $`p \ge 2`, as a $`W^{n,r}` coefficient for any finite {lean}`r`:
the Rellich–Kondrachov embedding
{name}`TauCeti.SobolevSection.exists_isCompactOperator_of_finrank_le` of the hom bundle
$`x \mapsto \operatorname{Hom}_{\mathbb{R}}(V(x), \operatorname{Hom}_{\mathbb{R}}(T_x M, V(x)))` of
continuous $`\mathbb{R}`-linear maps, which keeps the chart data
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_coefficientL_ae`). -/
def coefficientL (hp : 2 ≤ p) (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))] (n : ℕ) :
    SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p (n + 1) →L[ℝ]
      SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ r n :=
  (SobolevSection.exists_isCompactOperator_of_finrank_le (q := r)
    (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ n
    (by simp [Complex.finrank_real_complex]) (finrank_le hp) ENNReal.coe_ne_top).choose

omit [Fact (1 ≤ (q : ℝ≥0∞))] in
/-- The coefficient embedding keeps the chart data. -/
theorem chartValueL_coefficientL_ae (hp : 2 ≤ p) (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))] (n : ℕ)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p (n + 1))
    (i : Fin A.n) :
    (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
        μ r n i (coefficientL A μ hp r n α) =ᵐ[μ.restrict (A.image i)]
      (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
        μ p (n + 1) i α := by
  rw [← FiniteBundleAtlas.image_hom (A := A) (h := A.tangentHom.closure_dom_subset_baseSet)
    (𝕜 := ℝ) i]
  -- `coefficientL` is the operator chosen from the Rellich–Kondrachov embedding.
  exact (SobolevSection.exists_isCompactOperator_of_finrank_le (q := r)
    (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ n
    (by simp [Complex.finrank_real_complex]) (finrank_le hp) ENNReal.coe_ne_top).choose_spec.2 α i

/-- *The zeroth-order term of class $`W^{1,p}`.* For $`p \ge 2`, every finite $`q \ge 1` and a
$`W^{1,p}` section {lean}`α` of the real hom bundle
$`x \mapsto \operatorname{Hom}_{\mathbb{R}}(V(x), \operatorname{Hom}_{\mathbb{R}}(T_x M, V(x)))` of
continuous $`\mathbb{R}`-linear maps, the bounded operator sending a $`W^{1,q}` section $`\xi` of
{lean}`V` to the $`(0,1)`-part of the one-form $`\alpha \xi`, an $`L^q` $`(0,1)`-form. In chart $`i`
it is the complex antilinear part of $`\alpha_i u_i`
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbationL_ae`). It is
{name}`TauCeti.IsRealCauchyRiemannOperator.perturbationL` for {lean}`α` as an $`L^r` coefficient,
$`r = p + q`.
-/
def sobolevCoeffPerturbationL (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1) :
    SobolevSection A μ q 1 →L[ℝ] zeroOneSobolevSections A μ q 0 :=
  perturbationL A μ (two_lt_add_of_two_le hp) le_add_self
    (coefficientL A μ hp (p + q) 0 α)

/-- *Compact perturbation* (McDuff–Salamon, Lemma C.2.2, at $`\mathcal{l} = 2`, $`k = 1`). For a
fixed $`W^{1,p}` coefficient with $`p \ge 2`, the zeroth-order term is compact from $`W^{1,q}` to
$`L^q`, for every finite $`q \ge 1`. -/
theorem isCompactOperator_sobolevCoeffPerturbationL (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1) :
    IsCompactOperator (sobolevCoeffPerturbationL (q := q) A μ hp α) :=
  -- `sobolevCoeffPerturbationL` is `perturbationL` of `coefficientL α` by definition.
  isCompactOperator_perturbationL A μ _ _ _

/-- In chart {lean}`i`, the zeroth-order term is the complex antilinear part of the pointwise
application of the chart data $`\alpha_i` of the coefficient to the chart data $`u_i` of the
section. -/
theorem chartValueL_sobolevCoeffPerturbationL_ae (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1)
    (ξ : SobolevSection A μ q 1) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ q 0 i
        ((sobolevCoeffPerturbationL A μ hp α ξ : SobolevSection A.tangentHom μ q 0) :
          A.tangentHom.sectionChartData.SobolevData μ q 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          μ p 1 i α y (A.sectionChartData.chartValueL μ q 1 i ξ y)) := by
  filter_upwards [chartValueL_perturbationL_ae A μ (two_lt_add_of_two_le hp)
      le_add_self (coefficientL A μ hp (p + q) 0 α) ξ i,
    chartValueL_coefficientL_ae A μ hp (p + q) 0 α i] with y h₁ h₂
  -- `sobolevCoeffPerturbationL` is `perturbationL` of `coefficientL α` by definition.
  rw [← h₂]
  exact h₁

include hD in
/-- *The realization of $`D_0 + \alpha`.* For a smooth real Cauchy–Riemann operator $`D_0`,
$`p \ge 2`, every finite $`q \ge 1` and a $`W^{1,p}` zeroth-order term {lean}`α`, the bounded
operator $`W^{1,q}(\Sigma, V) \to L^q(\Sigma, \Lambda^{0,1} \otimes V)` sending $`\xi` to
$`D_0 \xi + (\alpha \xi)^{0,1}`
({forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevCoeffPerturbedSobolevL_apply`). For a
coefficient with values in $`(0,1)`-forms it is $`D_0 + \alpha` in every chart
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevCoeffPerturbedSobolevL_ae_of_zeroOne`).
It is {name}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevL` for {lean}`α` as an $`L^r`
coefficient, $`r = p + q`. -/
def sobolevCoeffPerturbedSobolevL (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1) :
    SobolevSection A μ q 1 →L[ℝ] zeroOneSobolevSections A μ q 0 :=
  hD.perturbedSobolevL A hDs μ (two_lt_add_of_two_le hp) le_add_self
    (coefficientL A μ hp (p + q) 0 α)

/-- The realization of $`D_0 + \alpha` is the realization of $`D_0` plus the zeroth-order term. -/
@[simp]
theorem sobolevCoeffPerturbedSobolevL_apply (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1)
    (ξ : SobolevSection A μ q 1) :
    hD.sobolevCoeffPerturbedSobolevL A hDs μ hp α ξ =
      hD.sobolevL A hDs μ q ξ + sobolevCoeffPerturbationL A μ hp α ξ := by
  rw [sobolevCoeffPerturbedSobolevL, perturbedSobolevL_apply, sobolevCoeffPerturbationL]

/-- The realizations of $`D_0 + \alpha` and of $`D_0` differ by a compact operator, the zeroth-order
term of class $`W^{1,p}`. -/
theorem isCompactOperator_sobolevCoeffPerturbedSobolevL_sub (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1) :
    IsCompactOperator fun ξ : SobolevSection A μ q 1 ↦
      hD.sobolevCoeffPerturbedSobolevL A hDs μ hp α ξ - hD.sobolevL A hDs μ q ξ :=
  -- `sobolevCoeffPerturbedSobolevL` is `perturbedSobolevL` of `coefficientL α` by definition.
  isCompactOperator_perturbedSobolevL_sub A hD hDs μ _ _ _

/-- *The chart formula.* In chart {lean}`i`, the realization of $`D_0 + \alpha` sends a section with
chart data $`u_i` to $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`, where
$`\partial\operatorname{bar}(u_i)` is the complex antilinear part of any weak derivative {lean}`Du`
of $`u_i` and $`Z_i` is the zeroth-order term of $`D_0` in chart {lean}`i`. -/
theorem chartValueL_sobolevCoeffPerturbedSobolevL_ae (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1)
    (ξ : SobolevSection A μ q 1) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ q 1 i ξ) Du) :
    A.tangentHom.sectionChartData.chartValueL μ q 0 i
        ((hD.sobolevCoeffPerturbedSobolevL A hDs μ hp α ξ : SobolevSection A.tangentHom μ q 0) :
          A.tangentHom.sectionChartData.SobolevData μ q 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ q 1 i ξ y) +
        complexAntilinearPartL
          ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            μ p 1 i α y (A.sectionChartData.chartValueL μ q 1 i ξ y)) := by
  filter_upwards [hD.chartValueL_perturbedSobolevL_ae A hDs μ (two_lt_add_of_two_le hp)
      le_add_self (coefficientL A μ hp (p + q) 0 α) ξ hDu,
    chartValueL_coefficientL_ae A μ hp (p + q) 0 α i] with y h₁ h₂
  -- `sobolevCoeffPerturbedSobolevL` is `perturbedSobolevL` of `coefficientL α` by definition.
  rw [← h₂]
  exact h₁

/-- *The chart formula for a $`(0,1)`-valued coefficient.* If the chart data of {lean}`α` take
values in complex antilinear maps almost everywhere, that is {lean}`α` is a zeroth-order term in
$`\Lambda^{0,1} \otimes \operatorname{End}_{\mathbb{R}} V`, then in chart {lean}`i` the realization
of $`D_0 + \alpha` is $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)`. -/
theorem chartValueL_sobolevCoeffPerturbedSobolevL_ae_of_zeroOne (hp : 2 ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1)
    (ξ : SobolevSection A μ q 1) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ q 1 i ξ) Du)
    (hα : ∀ᵐ y ∂μ.restrict (A.image i), ∀ (u : F) (v : ℂ),
      (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          μ p 1 i α y u (Complex.I • v) =
        -(Complex.I •
          (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            μ p 1 i α y u v)) :
    A.tangentHom.sectionChartData.chartValueL μ q 0 i
        ((hD.sobolevCoeffPerturbedSobolevL A hDs μ hp α ξ : SobolevSection A.tangentHom μ q 0) :
          A.tangentHom.sectionChartData.SobolevData μ q 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ q 1 i ξ y) +
        (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          μ p 1 i α y (A.sectionChartData.chartValueL μ q 1 i ξ y) := by
  filter_upwards [hD.chartValueL_sobolevCoeffPerturbedSobolevL_ae A hDs μ hp α ξ hDu, hα]
    with y h hy
  rw [h, complexAntilinearPartL_eq_self_iff.2 (hy _)]

/-- *Agreement with the $`L^p` realization.* For $`p > 2` and $`q \le p`, the zeroth-order term of a
$`W^{1,p}` coefficient {lean}`α` is that of {lean}`α` as an $`L^p` coefficient. -/
theorem sobolevCoeffPerturbationL_eq_perturbationL (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1) :
    sobolevCoeffPerturbationL A μ hp.le α = perturbationL A μ hp hqp
      ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
        μ p 0 α) := by
  refine ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <|
    SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
      (FiniteBundleAtlas.ae_image_tangentHom_iff A μ i).2 ?_
  filter_upwards [chartValueL_sobolevCoeffPerturbationL_ae A μ hp.le α ξ i,
    chartValueL_perturbationL_ae A μ hp hqp _ ξ i] with y h₁ h₂
  rw [h₁, h₂, SectionChartData.chartValueL_coe_lowerOrderL
    (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData μ p 0 α i]

/-- *Agreement with the $`L^p` realization.* For $`p > 2` and $`q \le p`, the realization of
$`D_0 + \alpha` for a $`W^{1,p}` coefficient {lean}`α` is the realization for {lean}`α` as an $`L^p`
coefficient. -/
theorem sobolevCoeffPerturbedSobolevL_eq_perturbedSobolevL (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1) :
    hD.sobolevCoeffPerturbedSobolevL A hDs μ hp.le α = hD.perturbedSobolevL A hDs μ hp hqp
      ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.lowerOrderL
        μ p 0 α) :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rw [sobolevCoeffPerturbedSobolevL_apply, perturbedSobolevL_apply,
      sobolevCoeffPerturbationL_eq_perturbationL A μ hp hqp]

/-- *Check.* A zeroth-order term of class `W^{1,3}` is realized from `W^{1,4}` to `L^4`, an
exponent above `3` excluded for `L^3` coefficients, and from `W^{1,3/2}` to `L^{3/2}`, below `2`; in
both cases it is compact. -/
example [Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞))] [Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞))]
    [Fact (1 ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞))]
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ
      ((3 : ℝ≥0) : ℝ≥0∞) 1) :
    IsCompactOperator (sobolevCoeffPerturbationL (q := 4) A μ (by norm_num) α) ∧
      IsCompactOperator (sobolevCoeffPerturbationL (q := 3 / 2) A μ (by norm_num) α) :=
  ⟨isCompactOperator_sobolevCoeffPerturbationL A μ _ α,
    isCompactOperator_sobolevCoeffPerturbationL A μ _ α⟩

/-- *Check.* The endpoint `p = 2`, below the range `p > 2` of McDuff–Salamon Definition C.1.5 and
of `TauCeti.IsRealCauchyRiemannOperator.perturbationL`: a `W^{1,2}` coefficient lies in every `L^r`,
`r < ∞`, so it still gives a compact zeroth-order term from `W^{1,q}` to `L^q`. -/
example [Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞))]
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ
      ((2 : ℝ≥0) : ℝ≥0∞) 1) :
    IsCompactOperator (sobolevCoeffPerturbationL (q := q) A μ le_rfl α) :=
  isCompactOperator_sobolevCoeffPerturbationL A μ _ α

end IsRealCauchyRiemannOperator

end TauCeti
