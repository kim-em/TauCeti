/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.CovariantDerivative
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Real Cauchy–Riemann operators read in the charts of a finite bundle atlas

Let $`M` be a complex manifold modelled on $`E`, let $`V \to M` be a complex vector bundle with
finite-dimensional model fibre $`F`, smooth as a real vector bundle, and let $`A` be a finite bundle
atlas of $`V`. A real Cauchy–Riemann operator $`D` on $`V` is read in chart $`i` through the
preferred trivializations of the tangent bundle and of $`V` at the centre of the chart
({name}`TauCeti.FiniteBundleAtlas.coord_tangentHom`). This file computes that reading:

$`(D s)_i = \partial\operatorname{bar}(s_i) + Z_i s_i`,

where $`s_i = \operatorname{coord}_A(i, s)` is the reading of the section,
$`\partial\operatorname{bar}(s_i)` is the complex antilinear part of its derivative, and
$`Z_i = \operatorname{chartZeroOrder}_A(D, i)` is the zeroth-order term of chart $`i`, the reading
of $`D` on the frame of chart $`i`. It follows from the local frame formula
{name}`TauCeti.IsRealCauchyRiemannOperator.eq_frameCauchyRiemannOperator_add_sum`, because the flat
covariant derivative of the frame of chart $`i` reads as the derivative of the reading
({name}`TauCeti.FiniteBundleAtlas.inCoordinates_frameCovariantDerivative`). On the overlap of two
charts, the zeroth-order terms are related through the coordinate change $`g` of $`V` and the
derivative of the chart transition, up to $`\partial\operatorname{bar}(g)`
({forward}`TauCeti.FiniteBundleAtlas.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder`).
For a real Cauchy–Riemann operator on a real manifold with any smooth almost complex structure,
sending smooth sections to smooth one-forms, the zeroth-order term of a chart is smooth, and bounded
on the closure of the image of the chart.

This is the chart calculus behind the realization of a smooth real Cauchy–Riemann operator as a
bounded operator between Sobolev spaces of sections, whose chart data are
$`\partial\operatorname{bar}(u_i) + Z_i(u_i)` for the chart data $`u_i` of a Sobolev section.

## Main results

* {forward}`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`:
  the chart formula.
* {forward}`TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_eq_coord_tangentHom`: on the image of
  chart $`i`, $`Z_i v` is the reading of $`D` on the section reading as the constant $`v` in the
  trivialization of chart $`i`, so it does not depend on the basis used to define it.
* {forward}`TauCeti.FiniteBundleAtlas.chartZeroOrder_I_smul`: the zeroth-order term of a
  complex-linear real Cauchy–Riemann operator is complex linear on the chart image.
* {forward}`TauCeti.FiniteBundleAtlas.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder`:
  the zeroth-order terms of two charts on their overlap.
* {forward}`TauCeti.FiniteBundleAtlas.exists_norm_complexAntilinearPartL_fderiv_coord_le`: a $`C^1`
  section in the kernel of $`D` satisfies a Cauchy–Riemann inequality
  $`\|\bar\partial s_i\| \le C \|s_i\|` in each chart.
* {forward}`TauCeti.FiniteBundleAtlas.contDiffOn_chartZeroOrder`,
  {forward}`TauCeti.FiniteBundleAtlas.exists_norm_chartZeroOrder_apply_le`: smoothness and
  boundedness of the zeroth-order term of a smooth operator.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1 and C.2.
-/

public section

noncomputable section

open Bundle Module Set
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

universe u

namespace TauCeti

namespace FiniteBundleAtlas

section Smooth

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  {n : ℕ∞ω} [ENat.LEInfty n]

/-- *Smoothness of the zeroth-order term.* If a real Cauchy–Riemann operator is $`C^n` on an open
set {lean}`u`, its zeroth-order term in chart {lean}`i` is $`C^n` on the points of the chart target
lying over {lean}`u` and the base set of the trivialization of chart {lean}`i`. -/
theorem contDiffOn_chartZeroOrder (hD : IsRealCauchyRiemannOperator F j D) {u : Set M}
    (hDs : ContMDiffCovariantDerivativeOn F n D u) (hu : IsOpen u) (i : Fin A.n) :
    ContDiffOn ℝ n (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' ((A.triv i).baseSet ∩ u)) := by
  have ha : IsOpen ((A.chart i).source ∩ ((A.triv i).baseSet ∩ u)) :=
    (A.chart i).open_source.inter ((A.triv i).open_baseSet.inter hu)
  exact A.contDiffOn_chartZeroOrder_of_contMDiffCovariantDerivativeOn hu i
    (hD.contMDiffCovariantDerivativeOn_mono_of_isOpen hDs ha fun x hx ↦ hx.2.2)

/-- *Smoothness of the zeroth-order term near the chart image.* If a real Cauchy–Riemann operator is
$`C^n` on {lean}`M`, its zeroth-order term in chart {lean}`i` is $`C^n` on the open set of points of
the chart target lying over the base set of the trivialization of chart {lean}`i`, which contains
the chart image. -/
theorem contDiffOn_chartZeroOrder_of_univ (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) :
    ContDiffOn ℝ n (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) := by
  simpa only [inter_univ] using A.contDiffOn_chartZeroOrder hD hDs isOpen_univ i

/-- The zeroth-order term in chart {lean}`i` of a real Cauchy–Riemann operator which is $`C^n` on
{lean}`M` is $`C^n` on the chart image. -/
theorem contDiffOn_chartZeroOrder_image (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) :
    ContDiffOn ℝ n (A.chartZeroOrder D i) (A.image i) :=
  (A.contDiffOn_chartZeroOrder_of_univ hD hDs i).mono
    (A.image_subset_target_inter_preimage_baseSet i)

/-- *Boundedness of the zeroth-order term.* The zeroth-order term in chart {lean}`i` of a real
Cauchy–Riemann operator which is $`C^n` on {lean}`M` is bounded on the closure of the image of chart
{lean}`i`, a compact subset of the open set where it is continuous. -/
theorem exists_norm_chartZeroOrder_apply_le (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) :
    ∃ C, ∀ z ∈ closure (A.image i : Set E), ∀ v, ‖A.chartZeroOrder D i z v‖ ≤ C * ‖v‖ :=
  A.exists_norm_chartZeroOrder_apply_le_of_continuousOn
    (A.contDiffOn_chartZeroOrder_of_univ hD hDs i).continuousOn

end Smooth

section Complex

open SmoothAlmostComplexStructure

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}

/-- *The chart formula.* In chart {lean}`i`, a real Cauchy–Riemann operator on a complex manifold
reads as $`\partial\operatorname{bar}` of the reading of the section plus the zeroth-order term
{name}`chartZeroOrder`. -/
theorem coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i : Fin A.n} {z : E}
    (hz : z ∈ A.image i) {s : Π x, V x}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i).symm z)) :
    A.tangentHom.coord i (D s) z = complexAntilinearPartL (fderiv ℝ (A.coord i s) z) +
      A.chartZeroOrder D i z (A.coord i s z) := by
  have hxd : (A.chart i).symm z ∈ A.dom i := A.symm_mem_dom hz
  have hx : (A.chart i).symm z ∈ (A.triv i).baseSet := A.dom_subset_baseSet i hxd
  rw [coord_tangentHom, hD.eq_frameCauchyRiemannOperator_add_sum (finBasis ℝ F) hx hs,
    ← A.inCoordinates_frameCovariantDerivative (finBasis ℝ F) i hz hs,
    ← inCoordinates_zeroOnePart _
      (inTangentCoordinates_ofComplexManifold (A.dom_subset_chart_source i hxd)),
    ← Manifold.frameCauchyRiemannOperator_apply]
  ext v
  simp only [ContinuousLinearMap.inCoordinates, chartZeroOrder_apply, coord_tangentHom,
    ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    map_add, map_sum, map_smul, add_right_inj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(A.triv i).localFrameCoeff_eq_coeff hx, Basis.coord_apply, coord_def]

/-- On the image of chart {lean}`i`, the zeroth-order term of chart {lean}`i` applied to {lean}`v`
is the reading of the operator on the section reading as the constant {lean}`v` in the
trivialization of chart {lean}`i`. In particular it does not depend on the basis of {lean}`F` used
to define it. -/
theorem chartZeroOrder_apply_eq_coord_tangentHom
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i : Fin A.n} {z : E}
    (hz : z ∈ A.image i) (v : F) :
    A.chartZeroOrder D i z v = A.tangentHom.coord i (D fun x ↦ (A.triv i).symm x v) z :=
  A.chartZeroOrder_apply_eq_coord_tangentHom_of_coord_tangentHom_eq complexAntilinearPartL hz
    (fun _ hs ↦ A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz hs) v

/-- *The zeroth-order term of a complex-linear operator is complex linear.* On the image of
chart {lean}`i`, the zeroth-order term $`Z_i` of a real Cauchy–Riemann operator commuting with
multiplication by {lean}`i` satisfies $`Z_i (i \cdot v) = i \cdot Z_i v`. -/
theorem chartZeroOrder_I_smul (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D)
    (hDc : IsComplexLinearOperator F D) {i : Fin A.n} {z : E} (hz : z ∈ A.image i) (v : F) :
    A.chartZeroOrder D i z (Complex.I • v) = Complex.I • A.chartZeroOrder D i z v := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  -- Near the base point the section reading as `i • v` is `i` times the one reading as `v`.
  have hs : ∀ᶠ x in 𝓝 ((A.chart i).symm z),
      (Complex.I • fun x ↦ (A.triv i).symm x v) x = (A.triv i).symm x (Complex.I • v) := by
    filter_upwards [(A.triv i).open_baseSet.mem_nhds hb] with x hx
    rw [Pi.smul_apply, ← (A.triv i).symmₗ_apply (R := ℂ) hx,
      ← (A.triv i).symmₗ_apply (R := ℂ) hx, map_smul]
  have hD' := hDc.complex_I_smul (σ := fun x ↦ (A.triv i).symm x v) (x := (A.chart i).symm z)
    (Manifold.mdifferentiableAt_symm_of_mem_baseSet v hb)
  rw [hD.apply_eq_of_eventuallyEq (Manifold.mdifferentiableAt_symm_of_mem_baseSet _ hb) hs] at hD'
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hz,
    A.chartZeroOrder_apply_eq_coord_tangentHom hD hz, coord_tangentHom, coord_tangentHom, hD',
    ContinuousLinearMap.inCoordinates_smul]

/-- *Change of chart.* On the overlap of charts {lean}`i` and {lean}`i'`, let $`g` be the coordinate
change of {lean}`V` from the trivialization of chart {lean}`i` to that of chart {lean}`i'`, read in
chart {lean}`i'`, and let $`\tau` be the chart transition. The zeroth-order terms of the two charts
are related by $`\partial\operatorname{bar}(g(v)) + Z'(g(v)) = g \circ Z(v) \circ d\tau`. -/
theorem complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i i' : Fin A.n} {z : E}
    (hz : z ∈ A.overlap i i') (v : F) :
    complexAntilinearPartL (fderiv ℝ
        (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) v) z) +
      A.chartZeroOrder D i' z ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) =
    ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) : F →L[ℝ] F).comp
      ((A.chartZeroOrder D i (A.transition i i' z) v).comp (fderiv ℝ (A.transition i i') z)) :=
  A.map_fderiv_coordChangeL_add_chartZeroOrder complexAntilinearPartL
    (fun _ hz _ ↦ A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz)
    (fun _ hz _ ↦ A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz) hz v

/-- *A section in the kernel solves a Cauchy–Riemann inequality in each chart.* Let {lean}`D` be a
real Cauchy–Riemann operator of class $`C^n` on a complex vector bundle {lean}`V` over a complex
manifold. In chart {lean}`i` of a finite bundle atlas, the reading $`s_i` of a $`C^1` section
{lean}`s` with {lean}`D s = 0` satisfies $`\|\bar\partial s_i\| \le C \|s_i\|` on the chart image,
where $`\bar\partial s_i` is the complex antilinear part of the derivative and $`C \ge 0` bounds the
zeroth-order term of {lean}`D` in that chart: there $`\bar\partial s_i = -Z_i s_i` by the chart
formula. -/
theorem exists_norm_complexAntilinearPartL_fderiv_coord_le [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {n : ℕ∞ω} [ENat.LEInfty n]
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) {s : Π x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1 fun x ↦ TotalSpace.mk' F x (s x))
    (hs0 : D s = 0) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ A.image i,
      ‖complexAntilinearPartL (fderiv ℝ (A.coord i s) y)‖ ≤ C * ‖A.coord i s y‖ := by
  obtain ⟨C, hC⟩ := A.exists_norm_chartZeroOrder_apply_le hD hDs i
  refine ⟨max C 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have h := A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hy
    ((hs _).mdifferentiableAt one_ne_zero)
  -- The reading of the one-form `D s = 0` is zero.
  rw [hs0, A.tangentHom.coord_zero i (by rwa [image_tangentHom])] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, norm_neg]
  exact (hC y (subset_closure hy) _).trans (by gcongr; exact le_max_left _ _)

end Complex

end FiniteBundleAtlas

end TauCeti
