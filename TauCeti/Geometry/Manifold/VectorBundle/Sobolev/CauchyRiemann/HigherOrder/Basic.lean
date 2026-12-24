/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder.HigherOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth real Cauchy–Riemann operators on higher-order Sobolev sections

Let $`M` be a complex curve without boundary and $`V \to M` a complex vector bundle with
finite-dimensional model fibre $`F`, smooth as a real vector bundle, with a finite bundle atlas
$`A`. A smooth real Cauchy–Riemann operator $`D` on $`V` extends to a bounded operator

$`W^{k+1,p}(\Sigma, V) \to W^{k,p}(\Sigma, \Lambda^{0,1} \otimes V)`

for every natural number $`k` and every $`1 \le p \le \infty`
({forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`). This is McDuff–Salamon's realization
$`W^{l,q} \to W^{l-1,q}` of a real Cauchy–Riemann operator for a smooth operator on a closed
surface, at every order $`l = k + 1 \ge 1`. The case $`k = 0`, from $`W^{1,p}`, is
{name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL`
({forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL_zero`).

In chart $`i` a Sobolev section with chart data $`u_i` is sent to
$`\partial\operatorname{bar}(u_i) + Z_i(u_i)`, where $`Z_i` is the zeroth-order term of $`D` in
chart $`i`, as at order one: the realization is the general one of first-order operators with smooth
zeroth-order term at order $`k + 1`, {name}`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL`, with
leading part $`\partial\operatorname{bar}`. Its values are $`(0,1)`-forms because both
$`\partial\operatorname{bar}` and the zeroth-order term are complex antilinear.

## Main definitions

* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`: the bounded realization of a smooth
  real Cauchy–Riemann operator from $`W^{k+1,p}` sections to $`W^{k,p}` $`(0,1)`-forms.

## Main results

* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_ae`: in chart $`i` the
  realization is $`\partial\operatorname{bar}(u_i) + Z_i(u_i)`, for the weak derivative of the chart
  data $`u_i`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL_zero`: at $`k = 0` it is the
  realization {name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValuesL_sobolevSuccL_eq_of_chartValuesL_eq`: on
  sections with the same chart data, the realizations at orders $`k + 1` and one agree.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.zeroOneLowerOrdersL_sobolevSuccL_add`: the
  realizations at orders $`k + d` and $`k` commute with forgetting $`d` weak derivatives, and
  {forward}`TauCeti.IsRealCauchyRiemannOperator.zeroOneLowerOrdersL_sobolevSuccL` for $`d = 1`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_sub_ae`: the realizations
  of two operators differ by a zeroth-order term.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_ofContMDiffSection_ae`: on
  $`C^{k+1}` sections the realization is $`D`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1 and C.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL complexAntilinearPartL_apply_I_smul)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

section HigherOrder

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevCauchyRiemannHigherOrder : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

namespace IsRealCauchyRiemannOperator

include hD in
/-- *The realization of a smooth real Cauchy–Riemann operator at order $`k + 1`* {lean}`D` as a
bounded operator $`W^{k+1,p}(\Sigma, V) \to W^{k,p}(\Sigma, \Lambda^{0,1} \otimes V)`, for
$`1 \le p \le \infty`: the realization {name}`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with
leading part $`\partial\operatorname{bar}`, whose values are $`(0,1)`-forms. In chart $`i` it sends
a Sobolev section with chart data $`u_i` to $`\partial\operatorname{bar}(u_i) + Z_i(u_i)`, for the
weak derivative of $`u_i` and the zeroth-order term $`Z_i` of {lean}`D` in chart $`i`
({forward}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_ae`). -/
def sobolevSuccL : SobolevSection A μ p (k + 1) →L[ℝ] zeroOneSobolevSections A μ p k :=
  haveI : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  ContinuousLinearMap.codRestrict
    (A.firstOrderSobolevSuccL μ p complexAntilinearPartL
      (A.contDiffOn_chartZeroOrder_of_univ hD hDs)
      (fun _ _ _ hy ↦ A.complexAntilinearPartL_coordChangeL_comp hy)
      (fun _ _ _ hy ↦ A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hy) k)
      (zeroOneSobolevSections A μ p k) fun w ↦ by
        -- both `∂bar uᵢ` and the zeroth-order term are complex antilinear
        refine mem_zeroOneSobolevSections_iff.2 fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
        filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p complexAntilinearPartL _ _ _ k
            w (A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w),
          ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hy v
        rw [h]
        simp only [add_apply, complexAntilinearPartL_apply_I_smul,
          A.chartZeroOrder_apply_I_smul hD hy, smul_add, neg_add]

/-- The realization of {lean}`D` at order $`k + 1`, regarded as a Sobolev one-form, is the
realization {name}`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with leading part
$`\partial\operatorname{bar}`. -/
theorem coe_sobolevSuccL (w : SobolevSection A μ p (k + 1)) :
    (hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) =
      haveI : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
      A.firstOrderSobolevSuccL μ p complexAntilinearPartL
        (A.contDiffOn_chartZeroOrder_of_univ hD hDs)
        (fun _ _ _ hy ↦ A.complexAntilinearPartL_coordChangeL_comp hy)
        (fun _ _ _ hy ↦ A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hy) k
        w :=
  (rfl)

/-- *The chart formula of the realization.* In chart {lean}`i`, the realization of a Sobolev section
of order $`k + 1` with chart data $`u_i` is $`\partial\operatorname{bar}(u_i) + Z_i(u_i)` almost
everywhere on the image of the chart, where $`\partial\operatorname{bar}(u_i)` is the complex
antilinear part of any weak derivative {lean}`Du` of $`u_i` and $`Z_i` is the zeroth-order term of
{lean}`D` in chart {lean}`i`. -/
theorem chartValueL_sobolevSuccL_ae (w : SobolevSection A μ p (k + 1)) {i : Fin A.n}
    {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        ((hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  rw [coe_sobolevSuccL]
  exact A.chartValueL_firstOrderSobolevSuccL_ae μ p _ _ _ _ k w hDu

/-- *Agreement at order one.* The realization from $`W^{1,p}` (the case $`k = 0`) is
{name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL`. -/
@[simp]
theorem sobolevSuccL_zero : hD.sobolevSuccL A hDs μ p 0 = hD.sobolevL A hDs μ p :=
  ContinuousLinearMap.ext fun w ↦ Subtype.ext <| by
    rw [coe_sobolevSuccL, coe_sobolevL]
    exact congrArg (· w) (A.firstOrderSobolevSuccL_zero μ p _ _ _ _)

/-- *Agreement with the order-one realization.* If a Sobolev section {lean}`w` of order $`k + 1` and
a $`W^{1,p}` section {lean}`ξ` have the same chart data, then the realizations of {lean}`D` at order
$`k + 1` and at order one send them to $`(0,1)`-forms with the same chart data. -/
theorem chartValuesL_sobolevSuccL_eq_of_chartValuesL_eq {w : SobolevSection A μ p (k + 1)}
    {ξ : SobolevSection A μ p 1}
    (h : A.sectionChartData.chartValuesL μ p (k + 1) w = A.sectionChartData.chartValuesL μ p 1 ξ) :
    A.tangentHom.sectionChartData.chartValuesL μ p k
        (hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) =
      A.tangentHom.sectionChartData.chartValuesL μ p 0
        (hD.sobolevL A hDs μ p ξ : SobolevSection A.tangentHom μ p 0) := by
  refine SectionChartData.chartValuesL_eq_iff.2 fun (i : Fin A.n) ↦
    Lp.ext ((ae_image_tangentHom_iff A μ i).2 ?_)
  have hi := SectionChartData.chartValuesL_eq_iff.1 h i
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i ξ
  filter_upwards [chartValueL_sobolevSuccL_ae A hD hDs μ p k w (hi ▸ hDu),
    chartValueL_sobolevL_ae A hD hDs μ p ξ hDu] with y h₁ h₂
  rw [h₁, h₂, hi]

/-- *Compatibility with the order.* Forgetting the {lean}`d` highest weak derivatives of the
realization of a Sobolev section of order $`k + d + 1` gives the realization of the section regarded
as one of order $`k + 1`. -/
theorem zeroOneLowerOrdersL_sobolevSuccL_add (d : ℕ) (w : SobolevSection A μ p (k + d + 1)) :
    zeroOneLowerOrdersL A μ p k d (hD.sobolevSuccL A hDs μ p (k + d) w) =
      hD.sobolevSuccL A hDs μ p k
        (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) :=
  Subtype.ext <| by
    rw [coe_zeroOneLowerOrdersL, coe_sobolevSuccL, coe_sobolevSuccL]
    exact A.lowerOrdersL_firstOrderSobolevSuccL_add μ p complexAntilinearPartL _ _ _ k d w

/-- *Compatibility with the order.* Forgetting the highest weak derivative of the realization of
a Sobolev section of order $`k + 2` gives the realization of the section regarded as one of order
$`k + 1`. -/
@[simp]
theorem zeroOneLowerOrdersL_sobolevSuccL (w : SobolevSection A μ p (k + 1 + 1)) :
    zeroOneLowerOrdersL A μ p k 1 (hD.sobolevSuccL A hDs μ p (k + 1) w) =
      hD.sobolevSuccL A hDs μ p k (A.sectionChartData.lowerOrderL μ p (k + 1) w) := by
  have h := zeroOneLowerOrdersL_sobolevSuccL_add A hD hDs μ p k 1 w
  rw [SectionChartData.lowerOrdersL_one] at h
  exact h

/-- *Agreement on smooth sections.* The realization of {lean}`D` sends the Sobolev section of a
$`C^{k+1}` section {lean}`s` to the $`(0,1)`-form whose chart data are the readings of {lean}`D s`.
-/
theorem chartValueL_sobolevSuccL_ofContMDiffSection_ae
    (s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        ((hD.sobolevSuccL A hDs μ p k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
          SobolevSection A.tangentHom μ p k) : A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (D s) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  rw [coe_sobolevSuccL]
  exact chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae k (fun s _ _ hz ↦
    A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) s i

/-- *Zeroth-order perturbations.* The realizations at order $`k + 1` of two smooth real
Cauchy–Riemann operators {lean}`D` and {lean}`D'` differ by a zeroth-order term: in chart {lean}`i`,
the difference sends a Sobolev section with chart data $`u_i` to $`(Z_i' - Z_i) u_i`, where $`Z_i`
and $`Z_i'` are the zeroth-order terms of {lean}`D` and {lean}`D'`. No derivative of $`u_i` enters.
-/
theorem chartValueL_sobolevSuccL_sub_ae
    {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ) (w : SobolevSection A μ p (k + 1))
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (((hD'.sobolevSuccL A hD's μ p k w - hD.sobolevSuccL A hDs μ p k w :
          zeroOneSobolevSections A μ p k) : SobolevSection A.tangentHom μ p k) :
            A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        (A.chartZeroOrder D' i y - A.chartZeroOrder D i y)
          (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w
  have h₃ := (ae_image_tangentHom_iff A μ i).1 (Lp.coeFn_sub
    (A.tangentHom.sectionChartData.chartValueL μ p k i
      ((hD'.sobolevSuccL A hD's μ p k w : SobolevSection A.tangentHom μ p k) :
        A.tangentHom.sectionChartData.SobolevData μ p k))
    (A.tangentHom.sectionChartData.chartValueL μ p k i
      ((hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) :
        A.tangentHom.sectionChartData.SobolevData μ p k)))
  filter_upwards [chartValueL_sobolevSuccL_ae A hD' hD's μ p k w hDu,
    chartValueL_sobolevSuccL_ae A hD hDs μ p k w hDu, h₃] with y h₁ h₂ h₃
  rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, h₃, Pi.sub_apply, h₁, h₂,
    sub_apply, add_sub_add_left_eq_sub]

end IsRealCauchyRiemannOperator

end HigherOrder

end TauCeti
