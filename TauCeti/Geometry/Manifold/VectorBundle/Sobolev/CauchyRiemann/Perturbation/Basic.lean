/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication
import scripts.DocRoles

set_option doc.verso true

/-!
# Real Cauchy–Riemann operators with rough zeroth-order terms

Let $`M` be a closed complex curve and $`V \to M` a complex vector bundle with a finite bundle atlas
$`A`. A real Cauchy–Riemann operator of class $`W^{0,p}` is $`D = D_0 + \alpha`, where $`D_0` is a
smooth real Cauchy–Riemann operator and $`\alpha` is a zeroth-order term of class $`L^p`, $`p > 2`,
with values in $`(0,1)`-forms (McDuff–Salamon, Definition C.1.5). This file realizes such operators
as bounded operators $`W^{1,q}(\Sigma, V) \to L^q(\Sigma, \Lambda^{0,1} \otimes V)` for every finite
$`1 \le q \le p`, the exponents $`\mathcal{l} = k = 1` used in McDuff–Salamon Theorem C.1.10, and
shows that $`D - D_0` is compact (McDuff–Salamon Lemma C.2.2 at $`\mathcal{l} = k = 1`).

The coefficient $`\alpha` is an order-zero Sobolev section of the real hom bundle $`x \mapsto` the
continuous $`\mathbb{R}`-linear maps from $`V(x)` to the continuous $`\mathbb{R}`-linear maps from
$`T_x M` to $`V(x)`, that is a $`V`-valued one-form with coefficients in
$`\operatorname{End}_{\mathbb{R}} V`, on the charts of $`A`, whose atlas is the real hom atlas of
$`A` built over its tangent hom atlas (with $`\mathbb{k} = \mathbb{R}`). Multiplication by $`\alpha`
is {name}`TauCeti.SobolevSection.homMulL`, which lands in the $`L^q` one-forms, the order-zero
$`L^q` Sobolev sections over the tangent hom atlas of $`A`; its $`(0,1)`-part is taken with
{name}`TauCeti.zeroOnePartSobolevL`, which does not change $`\alpha \xi` when $`\alpha` takes values
in $`(0,1)`-forms
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevL_ae_of_zeroOne`).

## Main definitions

* {forward}`TauCeti.IsRealCauchyRiemannOperator.perturbationL`: for a fixed $`L^p` coefficient
  $`\alpha`, the bounded operator $`\xi \mapsto (\alpha \xi)^{0,1}` from $`W^{1,q}` sections to
  $`L^q` $`(0,1)`-forms.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevL`: the realization of
  $`D_0 + \alpha` as a bounded operator
  $`W^{1,q}(\Sigma, V) \to L^q(\Sigma, \Lambda^{0,1} \otimes V)`.

## Main results

* {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_perturbationL`: for a fixed
  coefficient, the perturbation is compact.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.exists_forall_norm_perturbationL_le`: the
  perturbation is bounded by a constant multiple of the $`L^p` norm of its coefficient.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_perturbedSobolevL_sub`: the
  realizations of $`D_0 + \alpha` and of $`D_0` differ by a compact operator.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevL_ae`: in chart $`i`,
  the realization is $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevL_ae_of_zeroOne`: in
  chart $`i`, the realization is $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)` for a
  coefficient with values in $`(0,1)`-forms.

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

local instance instVectorBundleRealCauchyRiemannPerturbation : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  [Fact (1 ≤ (q : ℝ≥0∞))]

namespace IsRealCauchyRiemannOperator

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private theorem finrank_lt (hp : 2 < p) : (finrank ℝ ℂ : ℝ≥0) < p := by
  rwa [Complex.finrank_real_complex, Nat.cast_ofNat]

/-- Multiplication by an $`L^p` section of the real hom bundle from {lean}`V` to the
{lean}`V`-valued one-forms, from $`W^{1,q}` sections of {lean}`V` to $`L^q` one-forms. -/
private def homMulTangentL (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0) :
    SobolevSection A μ q 1 →L[ℝ] SobolevSection A.tangentHom μ q 0 :=
  SobolevSection.homMulL A A.tangentHom.closure_dom_subset_baseSet μ (finrank_lt hp) hqp α

/-- *The rough zeroth-order term.* For $`p > 2`, $`1 \le q \le p` and an $`L^p` section {lean}`α` of
the real hom bundle
$`x \mapsto \mathcal{L}_{\mathbb{R}}(V_x, \mathcal{L}_{\mathbb{R}}(T_x M, V_x))`, the bounded
operator sending a $`W^{1,q}` section $`\xi` of {lean}`V` to the $`(0,1)`-part of the one-form
$`\alpha \xi`, an $`L^q` $`(0,1)`-form
({forward}`TauCeti.IsRealCauchyRiemannOperator.perturbationL_apply`). In chart $`i` it
is the complex antilinear part of $`\alpha_i u_i`
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbationL_ae`). -/
def perturbationL (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0) :
    SobolevSection A μ q 1 →L[ℝ] zeroOneSobolevSections A μ q 0 :=
  (zeroOnePartSobolevL A μ q 0).comp (homMulTangentL A μ hp hqp α)

@[simp]
theorem perturbationL_apply (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0)
    (ξ : SobolevSection A μ q 1) :
    perturbationL A μ hp hqp α ξ = zeroOnePartSobolevL A μ q 0
      (SobolevSection.homMulL A A.tangentHom.closure_dom_subset_baseSet μ (by simpa using hp) hqp
        α ξ) :=
  (rfl)

/-- *The rough zeroth-order term depends boundedly on its coefficient.* There is one constant $`C`
such that $`\|\xi \mapsto (\alpha \xi)^{0,1}\| \le C \|\alpha\|` for every $`L^p` coefficient
$`\alpha`, as an operator from $`W^{1,q}` sections to $`L^q` $`(0,1)`-forms. -/
theorem exists_forall_norm_perturbationL_le (hp : 2 < p) (hqp : q ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0,
        ‖perturbationL A μ hp hqp α‖ ≤ C * ‖α‖ := by
  obtain ⟨C, hC, h⟩ := SobolevSection.exists_norm_homMulL_apply_le A
    A.tangentHom.closure_dom_subset_baseSet μ (finrank_lt hp) hqp
  refine ⟨‖zeroOnePartSobolevL A μ q 0‖ * C, by positivity, fun α ↦ ?_⟩
  have hm : ‖homMulTangentL A μ hp hqp α‖ ≤ C * ‖α‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (h α)
  calc ‖perturbationL A μ hp hqp α‖
      ≤ ‖zeroOnePartSobolevL A μ q 0‖ * ‖homMulTangentL A μ hp hqp α‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖zeroOnePartSobolevL A μ q 0‖ * (C * ‖α‖) := by gcongr
    _ = ‖zeroOnePartSobolevL A μ q 0‖ * C * ‖α‖ := by ring

/-- *Compact perturbation* (McDuff–Salamon, Lemma C.2.2, at $`\mathcal{l} = k = 1`). For a fixed
$`L^p` coefficient with $`p > 2`, the rough zeroth-order term is compact from $`W^{1,q}` to $`L^q`,
for every finite $`1 \le q \le p`. -/
theorem isCompactOperator_perturbationL (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0) :
    IsCompactOperator (perturbationL A μ hp hqp α) :=
  (SobolevSection.isCompactOperator_homMulL A A.tangentHom.closure_dom_subset_baseSet μ
    (finrank_lt hp) hqp α).continuous_comp (zeroOnePartSobolevL A μ q 0).continuous

/-- In chart {lean}`i`, the rough zeroth-order term is the complex antilinear part of the pointwise
application of the chart data $`\alpha_i` of the coefficient to the chart data $`u_i` of the
section. -/
theorem chartValueL_perturbationL_ae (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0)
    (ξ : SobolevSection A μ q 1) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ q 0 i
        ((perturbationL A μ hp hqp α ξ : SobolevSection A.tangentHom μ q 0) :
          A.tangentHom.sectionChartData.SobolevData μ q 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL
        ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          μ p 0 i α y (A.sectionChartData.chartValueL μ q 1 i ξ y)) := by
  have h₁ := chartValueL_zeroOnePartSobolevL_ae (homMulTangentL A μ hp hqp α ξ) i
  have h₂ := SobolevSection.chartValueL_homMulL_ae A A.tangentHom.closure_dom_subset_baseSet μ
    (finrank_lt hp) hqp α ξ i
  rw [FiniteBundleAtlas.image_ofBaseSet (A := A)
    (h := A.tangentHom.closure_dom_subset_baseSet)] at h₂
  filter_upwards [(FiniteBundleAtlas.ae_image_tangentHom_iff A μ i).1 h₁, h₂] with y hy₁ hy₂
  rw [perturbationL, ContinuousLinearMap.comp_apply, hy₁]
  exact congrArg complexAntilinearPartL hy₂

include hD in
/-- *The realization of $`D_0 + \alpha`.* For a smooth real Cauchy–Riemann operator $`D_0`,
$`p > 2`, $`1 \le q \le p` and an $`L^p` zeroth-order term {lean}`α`, the bounded operator
$`W^{1,q}(\Sigma, V) \to L^q(\Sigma, \Lambda^{0,1} \otimes V)` sending $`\xi` to
$`D_0 \xi + (\alpha \xi)^{0,1}`
({forward}`TauCeti.IsRealCauchyRiemannOperator.perturbedSobolevL_apply`). For a coefficient with
values in $`(0,1)`-forms it is $`D_0 + \alpha` in every chart
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_perturbedSobolevL_ae_of_zeroOne`). -/
def perturbedSobolevL (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0) :
    SobolevSection A μ q 1 →L[ℝ] zeroOneSobolevSections A μ q 0 :=
  -- Instance search for this `ContinuousAdd` instance exceeds the default heartbeat limit.
  haveI : ContinuousAdd (zeroOneSobolevSections A μ q 0) :=
    AddSubmonoid.continuousAdd (zeroOneSobolevSections A μ q 0).toAddSubmonoid
  hD.sobolevL A hDs μ q + perturbationL A μ hp hqp α

@[simp]
theorem perturbedSobolevL_apply (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0)
    (ξ : SobolevSection A μ q 1) :
    hD.perturbedSobolevL A hDs μ hp hqp α ξ =
      hD.sobolevL A hDs μ q ξ + perturbationL A μ hp hqp α ξ :=
  (rfl)

/-- The realizations of $`D_0 + \alpha` and of $`D_0` differ by a compact operator, the rough
zeroth-order term. -/
theorem isCompactOperator_perturbedSobolevL_sub (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0) :
    IsCompactOperator fun ξ ↦
      hD.perturbedSobolevL A hDs μ hp hqp α ξ - hD.sobolevL A hDs μ q ξ := by
  convert isCompactOperator_perturbationL A μ hp hqp α using 1
  funext ξ
  rw [perturbedSobolevL_apply]
  -- The `AddCommGroup` structure of the `(0,1)`-forms is only found once the type is given.
  exact add_sub_cancel_left (G := zeroOneSobolevSections A μ q 0) _ _

/-- *The chart formula.* In chart {lean}`i`, the realization of $`D_0 + \alpha` sends a section with
chart data $`u_i` to $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + (\alpha_i(u_i))^{0,1}`, where
$`\partial\operatorname{bar}(u_i)` is the complex antilinear part of any weak derivative {lean}`Du`
of $`u_i` and $`Z_i` is the zeroth-order term of $`D_0` in chart {lean}`i`. -/
theorem chartValueL_perturbedSobolevL_ae (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0)
    (ξ : SobolevSection A μ q 1) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ q 1 i ξ) Du) :
    A.tangentHom.sectionChartData.chartValueL μ q 0 i
        ((hD.perturbedSobolevL A hDs μ hp hqp α ξ : SobolevSection A.tangentHom μ q 0) :
          A.tangentHom.sectionChartData.SobolevData μ q 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ q 1 i ξ y) +
        complexAntilinearPartL
          ((A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            μ p 0 i α y (A.sectionChartData.chartValueL μ q 1 i ξ y)) := by
  have h₃ := (FiniteBundleAtlas.ae_image_tangentHom_iff A μ i).1 (Lp.coeFn_add
    (A.tangentHom.sectionChartData.chartValueL μ q 0 i
      ((hD.sobolevL A hDs μ q ξ : SobolevSection A.tangentHom μ q 0) :
        A.tangentHom.sectionChartData.SobolevData μ q 0))
    (A.tangentHom.sectionChartData.chartValueL μ q 0 i
      ((perturbationL A μ hp hqp α ξ : SobolevSection A.tangentHom μ q 0) :
        A.tangentHom.sectionChartData.SobolevData μ q 0)))
  filter_upwards [chartValueL_sobolevL_ae A hD hDs μ q ξ hDu,
    chartValueL_perturbationL_ae A μ hp hqp α ξ i, h₃] with y h₁ h₂ h₃
  rw [perturbedSobolevL_apply, Submodule.coe_add, Submodule.coe_add, map_add, h₃, Pi.add_apply,
    h₁, h₂]

/-- *The chart formula for a $`(0,1)`-valued coefficient.* If the chart data of {lean}`α` take
values in complex antilinear maps almost everywhere, that is {lean}`α` is a zeroth-order term in
$`\Lambda^{0,1} \otimes \operatorname{End}_{\mathbb{R}} V`, then in chart {lean}`i` the realization
of $`D_0 + \alpha` is $`\partial\operatorname{bar}(u_i) + Z_i(u_i) + \alpha_i(u_i)`. -/
theorem chartValueL_perturbedSobolevL_ae_of_zeroOne (hp : 2 < p) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 0)
    (ξ : SobolevSection A μ q 1) {i : Fin A.n} {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ q 1 i ξ) Du)
    (hα : ∀ᵐ y ∂μ.restrict (A.image i), ∀ (u : F) (v : ℂ),
      (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          μ p 0 i α y u (Complex.I • v) =
        -(Complex.I •
          (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
            μ p 0 i α y u v)) :
    A.tangentHom.sectionChartData.chartValueL μ q 0 i
        ((hD.perturbedSobolevL A hDs μ hp hqp α ξ : SobolevSection A.tangentHom μ q 0) :
          A.tangentHom.sectionChartData.SobolevData μ q 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ q 1 i ξ y) +
        (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet).sectionChartData.chartValueL
          μ p 0 i α y (A.sectionChartData.chartValueL μ q 1 i ξ y) := by
  filter_upwards [hD.chartValueL_perturbedSobolevL_ae A hDs μ hp hqp α ξ hDu, hα] with y h hy
  rw [h, complexAntilinearPartL_eq_self_iff.2 (hy _)]

end IsRealCauchyRiemannOperator

end TauCeti
