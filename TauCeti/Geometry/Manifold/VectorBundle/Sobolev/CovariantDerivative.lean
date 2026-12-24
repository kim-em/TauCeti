/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Covariant derivatives on Sobolev sections

Let $`M` be a smooth manifold without boundary modelled on a finite-dimensional real inner product
space $`E`, and $`V \to M` a smooth real vector bundle with finite-dimensional model fibre $`F` and
a finite bundle atlas $`A` (so $`M` is compact). A smooth covariant derivative $`\nabla` on $`V`
extends to a bounded operator

$`\nabla : W^{1,p}(V) \to L^p(T\cdot M \otimes V)`

from the Sobolev space $`W^{1,p}(V)` of sections to the space $`L^p(T^*M \otimes V)` of $`L^p`
one-forms with values in $`V`, for every $`1 \le p \le \infty`
({forward}`IsCovariantDerivativeOn.sobolevL`). In chart $`i` a smooth section with reading $`s_i` is
sent to $`d s_i + Z_i s_i`, where $`Z_i` is the connection form of $`\nabla` in the frame of chart
$`i` ({name}`IsCovariantDerivativeOn.coord_tangentHom_eq_fderiv_add_chartZeroOrder`). The
realization applies the same formula to the chart data $`u_i` of a Sobolev section, with the weak
derivative of $`u_i` in place of the derivative
({forward}`IsCovariantDerivativeOn.chartValueL_sobolevL_ae`); these chart data are the components of
a one-form because the term $`dg` produced by the coordinate change $`g` of $`V` on an overlap is
exactly the difference of the connection forms of the two charts
({name}`IsCovariantDerivativeOn.fderiv_coordChangeL_add_chartZeroOrder`). On smooth sections the
realization is $`\nabla` ({forward}`IsCovariantDerivativeOn.coe_sobolevL_ofContMDiffSection`). The
realization is the general one of first-order operators with smooth zeroth-order term,
{name}`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`, with the identity as leading part. That
construction is shared with the realization of real Cauchy–Riemann operators on closed surfaces
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic")}`TauCeti.IsRealCauchyRiemannOperator.sobolevL`),
whose leading part is the complex antilinear part $`\bar\partial` of the derivative rather than the
whole derivative.

The realization of $`\nabla` from $`W^{k+1,p}` for every $`k`, and the equivalence of the
finite-chart norm of $`W^{k+1,p}(V)` with the connection norm
$`\|u\|_{W^{k,p}} + \|\nabla u\|_{W^{k,p}}`, are in
{module -checked}`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.HigherOrder`.

## Main definitions

* {forward}`IsCovariantDerivativeOn.sobolevL`: the bounded realization of a smooth covariant
  derivative from $`W^{1,p}` sections to $`L^p` one-forms.

## Main results

* {forward}`IsCovariantDerivativeOn.chartValueL_sobolevL_ae`: in chart $`i` the realization is
  $`Du_i + Z_i u_i`, for any weak derivative $`Du_i` of the chart data $`u_i`.
* {forward}`IsCovariantDerivativeOn.chartValueL_sobolevL_ofContMDiffSection_ae`,
  {forward}`IsCovariantDerivativeOn.coe_sobolevL_ofContMDiffSection`: on $`C^1` sections the
  realization is $`\nabla`.

## References

* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Academic Press, 2003, Chapter 3
  (Sobolev spaces as spaces of weak derivatives).
* E. Hebey, _Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities_, Courant Lecture
  Notes *5*, AMS, 1999, Chapter 2 (Sobolev spaces of a compact manifold defined by covariant
  derivatives, and their description in charts).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace IsCovariantDerivativeOn

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F ∞ cov univ)
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### The realization -/

include hcov hs in
/-- *The realization of a smooth covariant derivative* $`\nabla` as a bounded operator
$`W^{1,p}(V) \to L^p(T\cdot M \otimes V)`, for $`1 \le p \le \infty`: the realization
{name}`TauCeti.FiniteBundleAtlas.firstOrderSobolevL` with leading part the identity. In chart $`i`
it sends a Sobolev section with chart data $`u_i` to $`Du_i + Z_i u_i`, for the weak derivative
$`Du_i` of $`u_i` and the connection form $`Z_i` of $`\nabla` in chart $`i`
({forward}`IsCovariantDerivativeOn.chartValueL_sobolevL_ae`); on smooth sections it is $`\nabla`
({forward}`IsCovariantDerivativeOn.chartValueL_sobolevL_ofContMDiffSection_ae`). -/
def sobolevL : SobolevSection A μ p 1 →L[ℝ] SobolevSection A.tangentHom μ p 0 :=
  A.firstOrderSobolevL μ p (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (fun _ ↦ (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) (fun _ _ _ _ _ ↦ rfl)
    fun _ _ _ hy v ↦ (hcov.mono (subset_univ _)).fderiv_coordChangeL_add_chartZeroOrder hy v

/-- The realization of $`\nabla` is the realization
{name}`TauCeti.FiniteBundleAtlas.firstOrderSobolevL` with the identity as leading part. -/
theorem sobolevL_eq_firstOrderSobolevL :
    hcov.sobolevL hs A μ p =
      A.firstOrderSobolevL μ p (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
        (fun _ ↦ (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) (fun _ _ _ _ _ ↦ rfl)
        fun _ _ _ hy v ↦ (hcov.mono (subset_univ _)).fderiv_coordChangeL_add_chartZeroOrder hy v :=
  (rfl)

/-- *The chart formula of the realization.* In chart {lean}`i`, the realization of a Sobolev section
with chart data $`u_i` is $`Du_i + Z_i u_i` almost everywhere on the image of the chart, where
$`Du_i` is any weak derivative of $`u_i` and $`Z_i` is the connection form of $`\nabla` in chart
{lean}`i`. -/
theorem chartValueL_sobolevL_ae (w : SobolevSection A μ p 1) {i : Fin A.n} {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p 1 i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Du y + A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p 1 i w y) :=
  A.chartValueL_firstOrderSobolevL_ae μ p _ _ _ _ w hDu

/-- *Agreement on smooth sections.* The realization of $`\nabla` sends the Sobolev section of a
$`C^1` section {lean}`s` to the one-form whose chart data are the readings of $`\nabla s`. -/
theorem chartValueL_sobolevL_ofContMDiffSection_ae (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (hcov.sobolevL hs A μ p (SobolevSection.ofContMDiffSection A μ p 1 s) :
          A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (cov s) :=
  chartValueL_firstOrderSobolevL_ofContMDiffSection_ae (fun s _ _ hz ↦
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) s i

/-- *The realization on smooth sections.* If $`\nabla s` is a continuous one-form {lean}`η` for a
$`C^1` section {lean}`s`, then the realization of $`\nabla` sends the Sobolev section of {lean}`s`
to the Sobolev section of {lean}`η`. -/
theorem coe_sobolevL_ofContMDiffSection {s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); E →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯}
    (h : ∀ x, cov s x = η x) :
    hcov.sobolevL hs A μ p (SobolevSection.ofContMDiffSection A μ p 1 s) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p 0 η :=
  firstOrderSobolevL_ofContMDiffSection (fun s _ _ hz ↦
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) h

end IsCovariantDerivativeOn
