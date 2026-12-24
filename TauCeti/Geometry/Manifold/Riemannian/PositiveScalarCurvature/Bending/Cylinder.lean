/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Concordance
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.CylinderJet
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.CompTime
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar curvature of a cylinder over a path of metrics

A smooth path $`s \mapsto g s` of metrics on $`M` is recorded by a metric $`G` on
$`M \times \mathbb{R}` which is the cylinder metric $`g(\tau) + d\tau^2` at every point
$`(y, \tau)`. The curvature formulas below hold at any interior point $`x` of $`M`, even when $`M`
has boundary. In a basis of the model space let $`A` be the Gram matrix of $`g(t)` at $`x`, and
$`A'`, $`A''` the first and second derivatives at $`t` of the Gram matrix of $`g(s)` at $`x`. The
scalar curvature of $`G` at $`(x, t)` is
$`\operatorname{Scal}(g(t))(x) - \operatorname{tr}(A^{-1} A'') + \frac{3}{4} \operatorname{tr}((A^{-1} A')^2) - \frac{1}{4} (\operatorname{tr}(A^{-1} A'))^2`
({forward}`Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_of_forall_inner_eq_cylinder`). In a
product chart $`G` has the block Gram matrix $`\operatorname{fromBlocks}(A, 0, 0, 1)`, and the
formula is the jet computation {name}`TauCeti.Manifold.scalarCurvatureOfJet_fromBlocks_one`.

Reparametrising the path by a smooth $`\varphi : \mathbb{R} \to \mathbb{R}` gives the metric
$`\operatorname{compTime}(G, h\varphi)`, the cylinder metric $`g(\varphi(\tau)) + d\tau^2`. Its time
derivatives pick up the factors $`\varphi'` and $`\varphi''`, and its scalar curvature at $`(x, t)`
is
$`\varphi'^2 \operatorname{Scal}(G)(x, \varphi(t)) + (1 - \varphi'^2) \operatorname{Scal}(g(\varphi(t)))(x) - \varphi'' \operatorname{tr}(A^{-1} A')`,
with $`A` and $`A'` taken at $`\varphi t`
({forward}`Bundle.ContMDiffRiemannianMetric.scalarCurvature_compTime_of_forall_inner_eq_cylinder`).
Here $`tr(A^{-1}(A')) / 2` is the mean curvature, the trace of the shape operator, of the slice
$`M \times \{\varphi(t)\}`.

This is the scalar curvature of the bent metric in the Gromov–Lawson surgery construction. Near a
sphere along which surgery is done, write the metric as $`dr^2 + g r` in the distance $`r` to the
sphere and the coordinates of the distance tubes. A unit speed curve
$`\sigma \mapsto (r \sigma, h \sigma)` in the $`(r, h)` half-plane, whose tangent makes the angle
$`\theta` with the $`-r` direction as in
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Bending.Basic")}`TauCeti.IsGromovLawsonBendingCurve`,
and with curvature $`k`, sweeps out a hypersurface of $`M \times \mathbb{R}` whose induced metric is
$`d\sigma^2 + g(r(\sigma))`: the reparametrised cylinder along $`\varphi = r`. Since
$`r' = -\cos \theta` and $`r'' = k \sin \theta`, its scalar curvature is
$`\cos^2 \theta \operatorname{Scal}(M) + \sin^2 \theta \operatorname{Scal}(g(r)) - k \sin \theta \operatorname{tr}(A^{-1} A')`.
For the distance tubes around a point of an $`n`-manifold,
$`\operatorname{Scal}(g(r)) = (n - 1) (n - 2) / r^2 + O(1)` and
$`tr(A^{-1}(A')) = 2 (n - 1) / r + O(r)`, which turns this into the bending term
$`(n - 1) (n - 2) \sin^2 \theta / r^2 - 2 (n - 1) k \sin \theta / r` up to bounded errors. Those
tube estimates are not part of this file.

## Main results

* {forward}`Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_of_forall_inner_eq_cylinder`: the
  scalar curvature of the cylinder metric $`g t + dt^2` over an interior point of $`M`.
* {forward}`Bundle.ContMDiffRiemannianMetric.scalarCurvature_compTime_of_forall_inner_eq_cylinder`:
  the scalar curvature of the reparametrised cylinder $`g(\varphi(t)) + dt^2` over an interior point
  of $`M`.
* {forward}`Bundle.ContMDiffRiemannianMetric.chartMetric_apply_of_forall_inner_eq_cylinder`: the
  cylinder metric in a product chart.
* {forward}`Bundle.ContMDiffRiemannianMetric.contDiff_inner_of_forall_inner_eq_cylinder`: the path
  of metrics recorded by a cylinder metric is smooth in time at every point of $`M`.

## References

* P. Petersen, _Riemannian Geometry_, 3rd ed., Springer GTM 171 (2016), Chapter 3, §3.2 (metrics
  $`dr^2 + g r` and their radial and tangential curvature equations).
* M. Gromov, H. B. Lawson, *The classification of simply connected manifolds of positive scalar
  curvature*, Ann. of Math. 111 (1980), 423–434, proof of Theorem A.
* J. Rosenberg, S. Stolz, _Metrics of positive scalar curvature and connections with surgery_,
  Surveys on surgery theory, Vol. 2, Ann. of Math. Stud. 149 (2001), 353–386, Section 3.
-/

public section

open Bundle Filter Matrix Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
    (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) p)}
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- In the product chart at $`(x, t)`, a metric which is the cylinder metric $`g(\tau) + d\tau^2` at
every point $`(y, \tau)` pairs two vectors as the chart metric of {lean}`g τ` at {lean}`x` pairs
their {lean}`E`-components, plus the product of their $`\mathbb{R}`-components. -/
theorem chartMetric_apply_of_forall_inner_eq_cylinder
    (hG : ∀ p : M × ℝ, G.inner p = (g p.2).cylinder.inner p) (x : M) (t : ℝ) {z : E}
    (hz : z ∈ (extChartAt I x).target) (τ : ℝ) (v w : E × ℝ) :
    G.toNondegenerateMetric.chartMetric (x, t) (z, τ) v w =
      (g τ).toNondegenerateMetric.chartMetric x z v.1 w.1 + v.2 * w.2 := by
  have hz₁ : (z, τ) ∈ (extChartAt (I.prod 𝓘(ℝ)) (x, t)).target := by
    rw [TauCeti.extChartAt_prod_target]
    exact ⟨hz, by simp⟩
  have hy : (extChartAt (I.prod 𝓘(ℝ)) (x, t)).symm (z, τ) = ((extChartAt I x).symm z, τ) := by
    simp only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  have hy₁ : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  have hq : ((extChartAt I x).symm z, τ) ∈ (chartAt (ModelProd H ℝ) (x, t)).source := by
    simpa using hy₁
  have hbase : ((extChartAt I x).symm z, τ) ∈
      (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ))) (x, t)).baseSet := by
    simpa using hy₁
  have hbase₁ : (extChartAt I x).symm z ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa using hy₁
  rw [ContMDiffNondegenerateMetric.chartMetric_apply _ hz₁,
    ContMDiffNondegenerateMetric.chartMetric_apply _ hz, hy]
  simp only [toNondegenerateMetric_apply, hG, cylinder_inner]
  simp only [← Trivialization.symmL_apply (R := ℝ) _ hbase,
    ← Trivialization.symmL_apply (R := ℝ) _ hbase₁, tangentSpaceProdEquiv_symmL_trivializationAt hq,
    TangentBundle.symmL_model_space, NormedSpace.fromTangentSpace_apply]
  -- `TangentBundle.symmL_model_space` leaves each `ℝ`-component as `1 : ℝ →L[ℝ] ℝ` applied to a
  -- tangent vector of `ℝ`. Simp cannot rewrite across the `TangentSpace` type synonym, so `rfl`
  -- identifies `1 v.2 * 1 w.2` with `v.2 * w.2`.
  rfl

/-- In the product chart at $`(x, t)`, a metric which is the cylinder metric $`g(\tau) + d\tau^2` at
every point $`(y, \tau)` reads at {lean}`(extChartAt I x x, s)` as {lean}`g s` at {lean}`x` on
{lean}`E`-vectors. -/
private theorem chartMetric_extChartAt_self_apply_of_forall_inner_eq_cylinder
    (hG : ∀ p : M × ℝ, G.inner p = (g p.2).cylinder.inner p) (x : M) (t s : ℝ) (v w : E) :
    G.toNondegenerateMetric.chartMetric (x, t) (extChartAt I x x, s) (v, 0) (w, 0) =
      (g s).inner x v w := by
  rw [chartMetric_apply_of_forall_inner_eq_cylinder hG x t (mem_extChartAt_target x),
    ContMDiffNondegenerateMetric.chartMetric_extChartAt_self_apply, mul_zero, add_zero]
  exact (g s).toNondegenerateMetric_apply x v w

/-- The spatial coefficients of a smooth metric on $`M \times \mathbb{R}` are smooth on the chart
target. -/
private theorem contDiffOn_chartMetric_apply_prod (x : M) (t : ℝ) (v w : E) :
    ContDiffOn ℝ ∞ (fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q (v, 0) (w, 0))
      ((extChartAt I x).target ×ˢ univ) := by
  have hC := G.toNondegenerateMetric.contDiffOn_chartMetric (x, t)
  rw [TauCeti.extChartAt_prod_target, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target] at hC
  exact (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const

variable (hG : ∀ p : M × ℝ, G.inner p = (g p.2).cylinder.inner p)
include hG

/-- A metric on $`M \times \mathbb{R}` which is the cylinder metric $`g(\tau) + d\tau^2` at every
point $`(y, \tau)` records a smooth path of metrics. For any {lean}`x`, the inner product of two
fixed tangent vectors at {lean}`x` under $`g(s)` is a smooth function of $`s`. -/
theorem contDiff_inner_of_forall_inner_eq_cylinder (x : M) (v w : E) :
    ContDiff ℝ ∞ fun s ↦ (g s).inner x v w := by
  have hC := contDiffOn_chartMetric_apply_prod (G := G) x 0 v w
  have hline : ContDiff ℝ ∞ fun s : ℝ ↦ (extChartAt I x x, s) := by fun_prop
  rw [show (fun s ↦ (g s).inner x v w) = fun s ↦
      G.toNondegenerateMetric.chartMetric (x, 0) (extChartAt I x x, s) (v, 0) (w, 0) from
    funext fun s ↦
      (chartMetric_extChartAt_self_apply_of_forall_inner_eq_cylinder hG x 0 s v w).symm]
  exact contDiffOn_univ.1 (hC.comp hline.contDiffOn fun _ _ ↦ ⟨mem_extChartAt_target x, trivial⟩)

/-! ### The coordinate jet of a cylinder over a path of metrics -/

section Jet

variable (x : M) (t : ℝ)

/-- On the chart target, a coefficient of the chart metric of a cylinder metric involving the
$`\mathbb{R}`-direction $`(0, 1)` is constant. -/
private theorem eqOn_chartMetric_apply_of_forall_inner_eq_cylinder (u w : E × ℝ)
    (hu : u.1 = 0 ∨ w.1 = 0) :
    EqOn (fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q u w) (fun _ ↦ u.2 * w.2)
      ((extChartAt I x).target ×ˢ univ) := by
  rintro ⟨z, τ⟩ ⟨hz, -⟩
  dsimp only
  rw [chartMetric_apply_of_forall_inner_eq_cylinder hG x t hz]
  rcases hu with hu | hu <;> simp [hu]

/-- The first and second derivatives in the {lean}`E`-directions of a coefficient of the chart
metric of a cylinder metric at $`(z, t)` are those of the chart metric of {lean}`g t` at {lean}`z`
whenever {lean}`z` is in the interior of the chart target. -/
private theorem fderiv_chartMetric_apply_of_forall_inner_eq_cylinder {z : E}
    (hz : z ∈ interior (extChartAt I x).target) (u u' v w : E) :
    fderiv ℝ (fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q (v, 0) (w, 0)) (z, t) (u, 0) =
      fderiv ℝ (fun z ↦ (g t).toNondegenerateMetric.chartMetric x z v w) z u ∧
    fderiv ℝ (fun q ↦ fderiv ℝ (fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q (v, 0)
        (w, 0)) q (u, 0)) (z, t) (u', 0) =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun z ↦ (g t).toNondegenerateMetric.chartMetric x z v w) z u)
        z u' := by
  set F := fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q (v, 0) (w, 0)
  have hF {z : E} (hz : z ∈ interior (extChartAt I x).target) :
      ContDiffAt ℝ ∞ F (z, t) :=
    (contDiffOn_chartMetric_apply_prod (G := G) x t v w).contDiffAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hz) univ_mem)
  -- On the slice through `t`, the coefficient is that of the chart metric of `g t`.
  have h₁ {z : E} (hz : z ∈ interior (extChartAt I x).target) :
      fderiv ℝ F (z, t) (u, 0) = fderiv ℝ (fun z ↦ (g t).toNondegenerateMetric.chartMetric x z v w)
        z u := by
    have hd := (hF hz).differentiableAt (by simp)
    rw [show fderiv ℝ F (z, t) (u, 0) = fderiv ℝ (fun z ↦ F (z, t)) z u by
      simp [TauCeti.fderiv_slice_left hd]]
    refine congrArg (fun L : E →L[ℝ] ℝ ↦ L u) (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with z' hz'
    simp [F, chartMetric_apply_of_forall_inner_eq_cylinder hG x t hz']
  refine ⟨h₁ hz, ?_⟩
  have hD : DifferentiableAt ℝ (fun q ↦ fderiv ℝ F q (u, 0)) (z, t) :=
    (((hF hz).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt_one
  rw [show fderiv ℝ (fun q ↦ fderiv ℝ F q (u, 0)) (z, t) (u', 0) =
      fderiv ℝ (fun z ↦ fderiv ℝ F (z, t) (u, 0)) z u' by simp [TauCeti.fderiv_slice_left hD]]
  refine congrArg (fun L : E →L[ℝ] ℝ ↦ L u') (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [isOpen_interior.mem_nhds hz] with z' hz'
  exact h₁ hz'

/-- The first and second derivatives in the $`\mathbb{R}`-direction of a coefficient of the chart
metric of a cylinder metric over an interior point {lean}`x` are those of the path $`s \mapsto g s`
at {lean}`x`. -/
private theorem deriv_chartMetric_apply_of_forall_inner_eq_cylinder (hx : I.IsInteriorPoint x)
    (v w : E) (s : ℝ) :
    fderiv ℝ (fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q (v, 0) (w, 0))
        (extChartAt I x x, s) (0, 1) = deriv (fun s ↦ (g s).inner x v w) s ∧
    fderiv ℝ (fun q ↦ fderiv ℝ (fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q (v, 0)
        (w, 0)) q (0, 1)) (extChartAt I x x, s) (0, 1) =
      deriv (deriv fun s ↦ (g s).inner x v w) s := by
  set F := fun q ↦ G.toNondegenerateMetric.chartMetric (x, t) q (v, 0) (w, 0)
  have hF (s : ℝ) : ContDiffAt ℝ ∞ F (extChartAt I x x, s) :=
    (contDiffOn_chartMetric_apply_prod (G := G) x t v w).contDiffAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hx)) univ_mem)
  -- Along the line through the centre of the chart, the coefficient is the path `s ↦ g s`.
  have h₁ (s : ℝ) :
      fderiv ℝ F (extChartAt I x x, s) (0, 1) = deriv (fun s ↦ (g s).inner x v w) s := by
    have hd := (hF s).differentiableAt (by simp)
    rw [← (TauCeti.hasDerivAt_slice_right hd).deriv]
    exact congrArg (deriv · s) (funext fun s' ↦
      chartMetric_extChartAt_self_apply_of_forall_inner_eq_cylinder hG x t s' v w)
  refine ⟨h₁ s, ?_⟩
  have hD : DifferentiableAt ℝ (fun q ↦ fderiv ℝ F q (0, 1)) (extChartAt I x x, s) :=
    (((hF s).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt_one
  rw [← (TauCeti.hasDerivAt_slice_right hD).deriv]
  exact congrArg (deriv · s) (funext h₁)

/-- In the product chart at $`(x, t)`, the Gram matrix of a cylinder metric at
{lean}`(extChartAt I x x, t)` in the basis {lean}`b.prod (Module.Basis.singleton Unit ℝ)` is block
diagonal, with the Gram matrix of the chart metric of {lean}`g t` and the $`1 \times 1` identity on
the diagonal. -/
private theorem toMatrix₂_chartMetric_of_forall_inner_eq_cylinder {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) :
    LinearMap.toMatrix₂ (b.prod (Module.Basis.singleton Unit ℝ))
        (b.prod (Module.Basis.singleton Unit ℝ))
        (G.toNondegenerateMetric.chartMetric (x, t) (extChartAt I x x, t)).toBilinForm =
      fromBlocks (LinearMap.toMatrix₂ b b
        ((g t).toNondegenerateMetric.chartMetric x (extChartAt I x x)).toBilinForm) 0 0 1 := by
  ext (i | u) (j | u') <;>
    simp only [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      chartMetric_apply_of_forall_inner_eq_cylinder hG x t (mem_extChartAt_target x)] <;>
    simp

end Jet

/-! ### Scalar curvature at an interior point -/

variable [FiniteDimensional ℝ E] [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The scalar curvature of a cylinder over a path of metrics.* Let {lean}`G` be a metric on
$`M \times \mathbb{R}` equal to the cylinder metric $`g(\tau) + d\tau^2` at every point
$`(y, \tau)`. At an interior point {lean}`x` of {lean}`M`, let $`A` be the Gram matrix of
{lean}`g t` in a basis {lean}`b` of the model space and $`A'`, $`A''` the first and second time
derivatives of this matrix. The scalar curvature of {lean}`G` at $`(x, t)` is
$`\operatorname{Scal}(g(t))(x) - \operatorname{tr}(A^{-1} A'') + \frac{3}{4} \operatorname{tr}((A^{-1} A')^2) - \frac{1}{4} (\operatorname{tr}(A^{-1} A'))^2`.
-/
theorem scalarCurvature_eq_of_forall_inner_eq_cylinder (b : Module.Basis ι ℝ E)
    {x : M} (hx : I.IsInteriorPoint x) (t : ℝ) :
    G.scalarCurvature (x, t) = (g t).scalarCurvature x -
        ((of fun i j ↦ (g t).inner x (b i) (b j))⁻¹ *
          of fun i j ↦ iteratedDeriv 2 (fun s ↦ (g s).inner x (b i) (b j)) t).trace +
      3 / 4 * (((of fun i j ↦ (g t).inner x (b i) (b j))⁻¹ *
          of fun i j ↦ deriv (fun s ↦ (g s).inner x (b i) (b j)) t) *
        ((of fun i j ↦ (g t).inner x (b i) (b j))⁻¹ *
          of fun i j ↦ deriv (fun s ↦ (g s).inner x (b i) (b j)) t)).trace -
      1 / 4 * ((of fun i j ↦ (g t).inner x (b i) (b j))⁻¹ *
          of fun i j ↦ deriv (fun s ↦ (g s).inner x (b i) (b j)) t).trace ^ 2 := by
  set bb := b.prod (Module.Basis.singleton Unit ℝ)
  have hbl (i : ι) : bb (.inl i) = (b i, 0) := by simp [bb]
  have hbr (u : Unit) : bb (.inr u) = (0, 1) := by simp [bb]
  -- The open part of the chart target suffices for all ordinary derivatives at (x, t).
  have hz₀ := I.isInteriorPoint_iff.mp hx
  have hU : IsOpen (interior (extChartAt I x).target ×ˢ (univ : Set ℝ)) :=
    isOpen_interior.prod isOpen_univ
  have hw₀ : extChartAt (I.prod 𝓘(ℝ)) (x, t) (x, t) = (extChartAt I x x, t) := by simp
  have hxt : (x, t) ∈ (I.prod 𝓘(ℝ)).interior (M × ℝ) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨hx, BoundarylessManifold.isInteriorPoint⟩
  rw [G.scalarCurvature_eq_scalarCurvatureOfJet bb (mem_extChartAt_source (x, t)) hxt,
    (g t).scalarCurvature_eq_scalarCurvatureOfJet b (mem_extChartAt_source x) hx, hw₀]
  have hAeq : _ = of fun i j ↦ (g t).inner x (b i) (b j) :=
    ((g t).toNondegenerateMetric.toMatrix₂_chartMetric_extChartAt_self b x).trans <|
      congrArg of <| funext₂ fun i j ↦ (g t).toNondegenerateMetric_apply x (b i) (b j)
  have hgram := toMatrix₂_chartMetric_of_forall_inner_eq_cylinder hG x t b
  generalize LinearMap.toMatrix₂ b b
    ((g t).toNondegenerateMetric.chartMetric x (extChartAt I x x)).toBilinForm = A at hAeq hgram ⊢
  have hAs : A.IsSymm := by
    rw [hAeq]
    exact IsSymm.ext fun i j ↦ by simp [(g t).symm x (b i) (b j)]
  -- The coefficients involving the `ℝ`-direction are constant near the centre of the chart.
  have hw₁ : (extChartAt I x x, t) ∈ interior (extChartAt I x).target ×ˢ (univ : Set ℝ) :=
    ⟨hz₀, trivial⟩
  have hz (a a' : ι ⊕ Unit) (h : (bb a).1 = 0 ∨ (bb a').1 = 0) (u v : E × ℝ) :=
    have hc := (eqOn_chartMetric_apply_of_forall_inner_eq_cylinder hG x t (bb a) (bb a') h).mono
      (Set.prod_mono interior_subset (Set.Subset.refl _))
    And.intro (DFunLike.congr_fun (TauCeti.fderiv_eq_zero_of_eqOn_const ℝ hU hc hw₁) u)
      (DFunLike.congr_fun (TauCeti.fderiv_fderiv_apply_eq_zero_of_eqOn_const ℝ hU hc hw₁ u) v)
  have e₁ (u v w : E) := (fderiv_chartMetric_apply_of_forall_inner_eq_cylinder hG x t hz₀ u 0 v w).1
  have e₂ (u u' v w : E) :=
    (fderiv_chartMetric_apply_of_forall_inner_eq_cylinder hG x t hz₀ u u' v w).2
  have e₃ (v w : E) := (deriv_chartMetric_apply_of_forall_inner_eq_cylinder hG x t hx v w t).1
  have e₄ (v w : E) := (deriv_chartMetric_apply_of_forall_inner_eq_cylinder hG x t hx v w t).2
  have hsymm (v w : E) : (fun s ↦ (g s).inner x v w) = fun s ↦ (g s).inner x w v :=
    funext fun s ↦ (g s).symm x v w
  rw [hgram, scalarCurvatureOfJet_fromBlocks_one (hAs := hAs)]
  · have h₂ (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [hbl, hbr, e₁, e₂, e₃, e₄, hAeq, h₂]
  case hds => exact fun i j ↦ by simp only [hbl, hbr, e₃, hsymm]
  all_goals
    intros
    first
    | exact (hz _ _ (by simp [hbr]) _ 0).1
    | exact (hz _ _ (by simp [hbr]) _ _).2

/-- *The scalar curvature of a reparametrised cylinder.* Let {lean}`G` be a metric on
$`M \times \mathbb{R}` which is the cylinder metric $`g(\tau) + d\tau^2` at every point
$`(y, \tau)`, and $`\varphi : \mathbb{R} \to \mathbb{R}` smooth, so that {lean}`G.compTime hφ` is
the cylinder metric $`g(\varphi(\tau)) + d\tau^2` of the reparametrised path. At an interior point
{lean}`x` of {lean}`M`, let $`A` be the Gram matrix of {lean}`g (φ t)` in a basis {lean}`b` and
$`A'` the derivative at {lean}`φ t` of the Gram matrix of $`g(s)`. The scalar curvature of
{lean}`G.compTime hφ` at $`(x, t)` is
$`\varphi'(t)^2 \operatorname{Scal}(G)(x, \varphi(t)) + (1 - \varphi'(t)^2) \operatorname{Scal}(g(\varphi(t)))(x) - \varphi''(t) \operatorname{tr}(A^{-1} A')`.

Here $`tr(A^{-1}(A')) / 2` is the mean curvature, the trace of the shape operator, of the slice
$`M \times \{\varphi(t)\}` in {lean}`G`. If $`t \mapsto (\varphi t, h t)` is a unit speed curve in
the plane whose tangent makes the angle $`\theta` with the $`-\tau` direction, with curvature $`k`,
then $`\varphi' = -\cos \theta` and $`\varphi'' = k \sin \theta`, and this is the scalar curvature
of the hypersurface $`\{(y, \varphi(t), h(t))\}` of $`M \times \mathbb{R} \times \mathbb{R}` with
the metric $`G + dh^2`. In the Gromov–Lawson construction it yields the bending term. -/
theorem scalarCurvature_compTime_of_forall_inner_eq_cylinder
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (b : Module.Basis ι ℝ E)
    {x : M} (hx : I.IsInteriorPoint x) (t : ℝ) :
    (G.compTime hφ).scalarCurvature (x, t) =
      deriv φ t ^ 2 * G.scalarCurvature (x, φ t) +
        (1 - deriv φ t ^ 2) * (g (φ t)).scalarCurvature x -
        iteratedDeriv 2 φ t * ((of fun i j ↦ (g (φ t)).inner x (b i) (b j))⁻¹ *
          of fun i j ↦ deriv (fun s ↦ (g s).inner x (b i) (b j)) (φ t)).trace := by
  have hG' (p : M × ℝ) : (G.compTime hφ).inner p = (g (φ p.2)).cylinder.inner p := by
    rw [compTime_inner, hG]
    exact cylinder_inner_mk _ _ _ _
  rw [scalarCurvature_eq_of_forall_inner_eq_cylinder (g := fun s ↦ g (φ s)) hG' b hx t,
    scalarCurvature_eq_of_forall_inner_eq_cylinder hG b hx (φ t)]
  -- The chain rule for the reparametrised Gram matrix.
  have hψ (i j : ι) := contDiff_inner_of_forall_inner_eq_cylinder hG x (b i) (b j)
  have h₁ (i j : ι) : deriv (fun s ↦ (g (φ s)).inner x (b i) (b j)) t =
      deriv φ t * deriv (fun s ↦ (g s).inner x (b i) (b j)) (φ t) := by
    rw [mul_comm]
    exact deriv_comp (h₂ := fun s ↦ (g s).inner x (b i) (b j)) t
      ((hψ i j).differentiable (by simp) _) (hφ.differentiable (by simp) _)
  have h₂ (i j : ι) : iteratedDeriv 2 (fun s ↦ (g (φ s)).inner x (b i) (b j)) t =
      deriv φ t ^ 2 * iteratedDeriv 2 (fun s ↦ (g s).inner x (b i) (b j)) (φ t) +
        iteratedDeriv 2 φ t * deriv (fun s ↦ (g s).inner x (b i) (b j)) (φ t) := by
    exact iteratedDeriv_scomp_two (g := fun s ↦ (g s).inner x (b i) (b j))
      ((hψ i j).contDiffAt.of_le (by simp)) (hφ.contDiffAt.of_le (by simp))
  set A := of fun i j ↦ (g (φ t)).inner x (b i) (b j)
  set D₁ := of fun i j ↦ deriv (fun s ↦ (g s).inner x (b i) (b j)) (φ t)
  set D₂ := of fun i j ↦ iteratedDeriv 2 (fun s ↦ (g s).inner x (b i) (b j)) (φ t)
  have hd₁ : (of fun i j ↦ deriv (fun s ↦ (g (φ s)).inner x (b i) (b j)) t) = deriv φ t • D₁ := by
    ext i j
    simp [D₁, h₁]
  have hd₂ : (of fun i j ↦ iteratedDeriv 2 (fun s ↦ (g (φ s)).inner x (b i) (b j)) t) =
      deriv φ t ^ 2 • D₂ + iteratedDeriv 2 φ t • D₁ := by
    ext i j
    simp [D₁, D₂, h₂]
  rw [hd₁, hd₂]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  ring

end Bundle.ContMDiffRiemannianMetric
