/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
import TauCeti.Analysis.Complex.Wirtinger.Regularity.ZerothOrder
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Order-raising regularity for smooth real Cauchy–Riemann operators

Let $`M` be a complex curve without boundary and $`V \to M` a complex vector bundle with
finite-dimensional model fibre $`F`, smooth as a real vector bundle, with a finite bundle atlas $`A`
(so $`M` is compact). Let $`D` be a smooth real Cauchy–Riemann operator on $`V` and
$`1 < p < \infty`. This file proves elliptic regularity across Sobolev orders: if
$`\xi \in W^{1,p}(\Sigma, V)` and $`D \xi \in W^{k,p}(\Sigma, \Lambda^{0,1} \otimes V)`, then
$`\xi \in W^{k+1,p}(\Sigma, V)`
({forward}`TauCeti.IsRealCauchyRiemannOperator.exists_chartValuesL_eq_of_chartValuesL_sobolevL_eq`).
Here $`D \xi` is the realization {name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL` from
$`W^{1,p}`, and membership in a Sobolev space of higher order means having the same chart data as an
element of that space. The element of $`W^{k+1,p}(\Sigma, V)` is then sent by the realization
{name}`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL` at order $`k + 1` to the given
$`(0,1)`-form.

## The argument

In chart $`i` the chart data $`u` of $`\xi` satisfy $`\partial\operatorname{bar}(u) + Z_i(u) = g`
almost everywhere, where $`Z_i` is the smooth zeroth-order term of $`D` and $`g` are the chart data
of $`D \xi`, in $`W^{k,p}_{\mathrm{loc}}` on the chart image. The interior regularity of
$`\partial\operatorname{bar}` plus a zeroth-order term
({name}`TauCeti.memWkpLoc_succ_of_complexAntilinearPartL_add_ae_eq`) puts $`u` in
$`W^{k+1,p}_{\mathrm{loc}}` on the chart image. The chart images cover $`M`, so these local classes
define an element of $`W^{k+1,p}(\Sigma, V)`
({name}`TauCeti.SobolevSection.exists_ae_eq_coord_of_forall_memWkpLoc_coord`).

## Main results

* {forward}`TauCeti.IsRealCauchyRiemannOperator.memWkpLoc_coord_of_chartValuesL_sobolevL_eq`: the
  chart expressions of $`\xi` are in $`W^{k+1,p}_{\mathrm{loc}}` on the chart images.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.exists_chartValuesL_eq_of_chartValuesL_sobolevL_eq`:
  the order-raising regularity on closed surfaces.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem C.1.10 (iii) and Theorem C.2.3, and Appendix B.4.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevCauchyRiemannHigherOrderRegularity :
    VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

namespace IsRealCauchyRiemannOperator

include hD hDs in
/-- *Order-raising regularity in a chart.* Let $`1 < p < \infty`, let $`\xi \in W^{1,p}(\Sigma, V)`
have the chart data of the section {lean}`s`, and let the realization $`D \xi` have the chart data
of a $`(0,1)`-form {lean}`η` of order {lean}`k`. Then in every chart {lean}`i` the chart expression
{lean}`A.coord i s` lies in $`W^{k+1,p}_{\mathrm{loc}}` on the chart image. -/
theorem memWkpLoc_coord_of_chartValuesL_sobolevL_eq (hp : 1 < p) (hp_top : p ≠ ⊤)
    {ξ : SobolevSection A volume p 1} {η : zeroOneSobolevSections A volume p k}
    (h : A.tangentHom.sectionChartData.chartValuesL volume p 0
        (hD.sobolevL A hDs volume p ξ : SobolevSection A.tangentHom volume p 0) =
      A.tangentHom.sectionChartData.chartValuesL volume p k
        (η : SobolevSection A.tangentHom volume p k))
    {s : Π x, V x}
    (hs : ∀ i, A.sectionChartData.chartValueL volume p 1 i ξ
      =ᵐ[volume.restrict (A.image i)] A.coord i s)
    (i : Fin A.n) : MemWkpLoc p (A.image i) (k + 1) (A.coord i s) := by
  obtain ⟨t, ht⟩ := SobolevSection.exists_ae_eq_coord (η : SobolevSection A.tangentHom volume p k)
  have hg := SobolevSection.memWkpLoc_coord (A := A.tangentHom) _ ht i
  rw [A.image_tangentHom] at hg
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL volume p i ξ
  have hi := SectionChartData.chartValuesL_eq_iff.1 h i
  refine memWkpLoc_succ_of_complexAntilinearPartL_add_ae_eq hp hp_top
    (Ω := A.image i) (Z := A.chartZeroOrder D i)
    ((A.contDiffOn_chartZeroOrder_image hD hDs i).of_le (by exact_mod_cast le_top))
    (SobolevSection.memWkpLoc_coord ξ hs i).memLpLoc (hDu.congr_ae (hs i)) hg ?_
  have ht' := (ae_image_tangentHom_iff A volume i).1 (ht i)
  filter_upwards [chartValueL_sobolevL_ae A hD hDs volume p ξ hDu, ht', hs i] with y h₁ h₂ h₃
  rw [← h₃, ← h₂, ← hi]
  exact h₁.symm

include hD hDs in
/-- *Order-raising regularity on closed surfaces* (McDuff–Salamon, Theorem C.1.10 (iii), for smooth
operators). Let $`1 < p < \infty` and $`\xi \in W^{1,p}(\Sigma, V)`. If the realization $`D \xi` has
the chart data of a $`(0,1)`-form {lean}`η` of order {lean}`k`, then {lean}`ξ` has the chart data of
an element $`\zeta` of $`W^{k+1,p}(\Sigma, V)`, and the realization of {lean}`D` at order $`k + 1`
sends $`\zeta` to {lean}`η`. -/
theorem exists_chartValuesL_eq_of_chartValuesL_sobolevL_eq (hp : 1 < p) (hp_top : p ≠ ⊤)
    {ξ : SobolevSection A volume p 1} {η : zeroOneSobolevSections A volume p k}
    (h : A.tangentHom.sectionChartData.chartValuesL volume p 0
        (hD.sobolevL A hDs volume p ξ : SobolevSection A.tangentHom volume p 0) =
      A.tangentHom.sectionChartData.chartValuesL volume p k
        (η : SobolevSection A.tangentHom volume p k)) :
    ∃ ζ : SobolevSection A volume p (k + 1),
      A.sectionChartData.chartValuesL volume p (k + 1) ζ =
          A.sectionChartData.chartValuesL volume p 1 ξ ∧
        hD.sobolevSuccL A hDs volume p k ζ = η := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  obtain ⟨s, hs⟩ := SobolevSection.exists_ae_eq_coord ξ
  obtain ⟨ζ, hζ⟩ := SobolevSection.exists_ae_eq_coord_of_forall_memWkpLoc_coord (A := A) (n := ∞)
    (by simp) (WithTop.coe_le_coe.2 le_top)
    (memWkpLoc_coord_of_chartValuesL_sobolevL_eq A hD hDs hp hp_top h hs)
  have hζξ (i : Fin A.n) : A.sectionChartData.chartValueL volume p (k + 1) i ζ =
      A.sectionChartData.chartValueL volume p 1 i ξ :=
    Lp.ext ((hζ i).trans (hs i).symm)
  refine ⟨ζ, SectionChartData.chartValuesL_eq_iff.2 hζξ,
    Subtype.ext <| SectionChartData.eq_of_chartValueL_ae_eq fun (i : Fin A.n) ↦
      (ae_image_tangentHom_iff A volume i).2 ?_⟩
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL volume p i ξ
  have hDu' : HasWeakFDerivOn volume (A.image i)
      (A.sectionChartData.chartValueL volume p (k + 1) i ζ)
      (A.sectionChartData.chartDerivL volume p i ξ) := by
    rw [hζξ i]
    exact hDu
  filter_upwards [chartValueL_sobolevSuccL_ae A hD hDs volume p k ζ hDu',
    chartValueL_sobolevL_ae A hD hDs volume p ξ hDu] with y h₁ h₂
  rw [h₁, ← SectionChartData.chartValuesL_eq_iff.1 h i, h₂, hζξ i]

end IsRealCauchyRiemannOperator

end TauCeti
