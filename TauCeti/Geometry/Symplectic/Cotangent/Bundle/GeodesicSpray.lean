/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Metric
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LagrangianVectorField
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import scripts.DocRoles

set_option doc.verso true

/-!
# The geodesic spray is the Lagrangian vector field of the kinetic energy

Let $`g` be a smooth symmetric nondegenerate metric on a finite-dimensional manifold $`M`, of any
signature ({name}`TauCeti.Manifold.ContMDiffNondegenerateMetric`), and let
$`L(v) = \tfrac{1}{2} g(v, v)` be its kinetic Lagrangian ({name}`TauCeti.mechanicalLagrangian`
applied to $`g` and $`0`). Its Legendre map $`FL(v) = g(v, \cdot)` pulls the canonical symplectic
form of $`T\cdot M` back to the Cartan two-form $`\omega_L` on $`TM`, and the _Lagrangian vector
field_ is the Hamiltonian vector field $`X_E` of the energy $`E_L(v) = \tfrac{1}{2} g(v, v)` for
$`\omega_L`, with $`\iota_{X_E} \omega_L = dE_L`.

This file proves that $`X_E` is the spray of the Levi-Civita connection of $`g`: read in the chart
of $`TM` at a tangent vector $`v` at $`x`, it is

$`X_E(v) = (v, -\Gamma_x(v, v))`,

where $`\Gamma` is the Christoffel map of any Levi-Civita connection of $`g` in the trivialization
at $`x`
({forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero)}`IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero`,
in the namespace {name}`TauCeti.Manifold.ContMDiffNondegenerateMetric` like the other results on
$`g`). The computation takes place in the chart at $`v`, where $`FL(q, u) = (q, G(q) u)` and
$`E_L(q, u) = \tfrac{1}{2} G(q)(u, u)` for the chart metric $`G`. The canonical form gives
$`\omega_L((a, b), (a', b')) = (G b' + DG(a') u)(a) - (G b + DG(a) u)(a')` at $`(q, u)`, and metric
compatibility in coordinates, $`DG(a)(v, w) = G(\Gamma(v, a), w) + G(v, \Gamma(w, a))`, together
with the symmetry of $`G` and of $`\Gamma` (torsion freeness) turns
$`\omega_L((u, -\Gamma(u, u)), \cdot)` into $`dE_L`
({forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.eval₂_cartanTwoForm_mechanicalLagrangian_zero)}`IsLeviCivitaConnection.eval₂_cartanTwoForm_mechanicalLagrangian_zero`).
This pointwise identity holds at boundary and corner points as well; identifying $`X_E` itself uses
the nondegeneracy of $`\omega_L`, which is known on boundaryless tangent bundles.

For a Riemannian metric, given by the ambient Riemannian bundle instance, the Levi-Civita connection
is Mathlib's {name}`CovariantDerivative.leviCivitaConnection`, so the Lagrangian vector field of
$`\tfrac{1}{2} \|v\|^2` is the geodesic spray {name}`TauCeti.Manifold.geodesicSpray`
({forward}`TauCeti.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray`). The Hamiltonian of
this hyperregular Lagrangian is the kinetic energy $`\|p\|^2 / 2` of covectors
({name}`TauCeti.IsHyperregularLagrangian.hamiltonian_eq_kineticEnergy`, in
{module}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Metric` with the hyperregularity and
the Riesz identities of the Legendre map), so the Legendre map carries the geodesic spray to the
cogeodesic field, the Hamiltonian vector field of the kinetic energy for the canonical symplectic
form ({forward}`TauCeti.mfderiv_legendreMap_geodesicSpray`). Hence the metric geodesic flow is the
kinetic Hamiltonian flow: a $`C^2` curve $`\gamma` is a geodesic exactly when the Legendre transform
$`t \mapsto g(\gamma'(t), \cdot)` of its velocity is an integral curve of the cogeodesic field. The
equivalence also holds within any parameter set with unique derivatives
({forward}`TauCeti.isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff`). These results
specialize the conjugacy of Lagrangian and Hamiltonian flows of a hyperregular Lagrangian
({name}`TauCeti.IsHyperregularLagrangian.isMIntegralCurveOn_legendreMap_comp_iff`,
{name}`TauCeti.IsHyperregularLagrangian.legendreMap_flowOf_hamiltonianVectorField`). The Legendre
map inverts the Riesz isomorphism and is isometric on fibres, so the flow results are also stated
for an arbitrary initial covector $`p`, whose geodesic starts with the Riesz dual of $`p`. On a
boundaryless manifold every kinetic Hamiltonian trajectory on a parameter set with unique
derivatives projects to a geodesic there, and the Legendre map conjugates the maximal flows and
their domains; no geodesic completeness is assumed.

## Main results

In the namespace {name}`TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero)}`IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero`:
  the Lagrangian vector field of the kinetic Lagrangian is the spray $`(v, -\Gamma(v, v))`.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero)}`hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero`:
  on a boundaryless manifold, the same formula with $`\Gamma` the Christoffel symbols of the chart
  metric, with no connection given.

In the namespace TauCeti:

* {forward}`TauCeti.hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray`: for a Riemannian
  metric it is the geodesic spray.
* {forward}`TauCeti.isMIntegralCurve_curveVelocityLift_hamiltonianVectorField_iff`: a $`C^2` curve
  is a geodesic exactly when its velocity lift is an integral curve of the Lagrangian vector field.
* {forward}`TauCeti.mfderiv_legendreMap_geodesicSpray`: the Legendre map carries the geodesic spray
  to the cogeodesic field.
* {forward}`TauCeti.isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff`: a $`C^2` curve is a
  geodesic exactly when the Legendre transform of its velocity lift is an integral curve of the
  cogeodesic field.
* {forward}`TauCeti.isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff`: the
  equivalence on parameter sets, including finite-lifetime geodesics.
* {forward}`TauCeti.isGeodesicCurveOn_proj_of_isMIntegralCurveOn_kineticEnergy`: kinetic Hamiltonian
  trajectories on parameter sets with unique derivatives project to geodesics there.
* {forward}`TauCeti.legendreMap_flowOf_geodesicSpray` and
  {forward}`TauCeti.mem_flowDomain_kineticEnergy_legendreMap_iff`: conjugacy of the maximal flows
  and identification of their time domains with the maximal geodesic interval.
* {forward}`TauCeti.flowOf_kineticEnergy`, {forward}`TauCeti.proj_flowOf_kineticEnergy` and
  {forward}`TauCeti.mem_flowDomain_kineticEnergy_iff`: the kinetic Hamiltonian flow through an
  arbitrary covector $`p`, read through the maximal geodesic with initial velocity the Riesz dual of
  $`p`.

## References

* R. Abraham, J. E. Marsden, _Foundations of Mechanics_, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.7 (the geodesic spray as the Lagrangian vector field of the kinetic energy).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 7.5.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Chart formulas -/

section Chart

variable (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))

/-- *The Legendre map of a mechanical Lagrangian in a chart.* Read in the preferred charts at
{lean}`z` and at its Legendre transform, it is $`(q, u) \mapsto (q, G(q) u)`, for the chart metric
$`G` of {lean}`g` at {lean}`z.proj`. -/
private theorem writtenInExtChartAt_legendreMap_mechanicalLagrangian (V : M → ℝ)
    (z : TangentBundle I M) {w : E × E} (hw : w ∈ (extChartAt I.tangent z).target) :
    writtenInExtChartAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z
        (legendreMap (mechanicalLagrangian g V)) w =
      (w.1, g.chartMetric z.proj w.1 w.2) := by
  have hw1 := fst_mem_extChartAt_target z hw
  have hb := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hw1
  rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
    extChartAt_symm_apply_of_mem_baseSet z hb w.2, CotangentBundle.extChartAt_apply,
    legendreMap_mechanicalLagrangian_snd g.apply_comm V, proj_legendreMap,
    proj_legendreMap]
  refine Prod.ext ((extChartAt I z.proj).right_inv hw1) (ContinuousLinearMap.ext fun u ↦ ?_)
  rw [g.chartMetric_apply hw1, ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hb]

/-- *The energy of the kinetic Lagrangian in a chart* is $`(q, u) \mapsto \tfrac{1}{2} G(q)(u, u)`.
-/
private theorem writtenInExtChartAt_lagrangianEnergy_mechanicalLagrangian_zero
    (z : TangentBundle I M)
    {w : E × E} (hw : w ∈ (extChartAt I.tangent z).target) :
    writtenInExtChartAt I.tangent 𝓘(ℝ) z (lagrangianEnergy (mechanicalLagrangian g 0)) w =
      2⁻¹ * g.chartMetric z.proj w.1 w.2 w.2 := by
  rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, extChartAt_symm_apply_of_mem_baseSet z
      (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
        (fst_mem_extChartAt_target z hw)) w.2,
    lagrangianEnergy_mechanicalLagrangian,
    g.chartMetric_apply (fst_mem_extChartAt_target z hw), Pi.zero_apply, add_zero]

/-- The derivative of the Legendre map of a mechanical Lagrangian at $`(x, u)`, read in charts:
$`(a, b) \mapsto (a, G b + DG(a) u)` with $`G` the chart metric at the chart image of {lean}`x`,
$`DG` its derivative and {lean}`u` the tangent coordinate. -/
private def legendreChartDeriv (x : M) (u : E) : E × E →L[ℝ] E × (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ E E).prod
    ((g.chartMetric x (extChartAt I x x)).comp (ContinuousLinearMap.snd ℝ E E) +
      ((fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
        (extChartAt I x x)).comp (ContinuousLinearMap.fst ℝ E E)).flip u)

/-- The derivative of the energy of the kinetic Lagrangian at $`(x, u)`, read in charts:
$`(a, b) \mapsto \tfrac{1}{2} (G(u, b) + G(b, u) + DG(a)(u, u))`. -/
private def energyChartDeriv (x : M) (u : E) : E × E →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ((g.chartMetric x (extChartAt I x x) u).comp
      (ContinuousLinearMap.snd ℝ E E) +
    ((g.chartMetric x (extChartAt I x x)).comp (ContinuousLinearMap.snd ℝ E E) +
      ((fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
        (extChartAt I x x)).comp (ContinuousLinearMap.fst ℝ E E)).flip
          u).flip u)

@[simp]
private theorem legendreChartDeriv_apply (x : M) (u : E) (w : E × E) :
    legendreChartDeriv g x u w =
      (w.1, g.chartMetric x (extChartAt I x x) w.2 +
        fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
          (extChartAt I x x) w.1 u) := by
  simp only [legendreChartDeriv, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

@[simp]
private theorem energyChartDeriv_apply (x : M) (u : E) (w : E × E) :
    energyChartDeriv g x u w =
      2⁻¹ * (g.chartMetric x (extChartAt I x x) u w.2 +
        (g.chartMetric x (extChartAt I x x) w.2 u +
          fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target
            (extChartAt I x x) w.1 u u)) := by
  simp only [energyChartDeriv, smul_apply, smul_eq_mul, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-- The Legendre map of the kinetic Lagrangian has derivative {name}`legendreChartDeriv` in charts.
-/
private theorem hasMFDerivAt_legendreMap_mechanicalLagrangian_zero (z : TangentBundle I M) :
    HasMFDerivAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (mechanicalLagrangian g 0)) z
      (legendreChartDeriv g z.proj z.snd) := by
  -- On the chart target the chart expression is `(q, u) ↦ (q, G(q) u)`.
  have hΦ := HasFDerivWithinAt.fst_prodMk_clm_apply_snd (E := E) (F := E)
    (p := ((extChartAt I z.proj z.proj : E), (z.snd : E)))
    ((g.contDiffOn_chartMetric z.proj _ (mem_extChartAt_target z.proj)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt (fun _ ↦ fst_mem_extChartAt_target z)
  exact Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target
    (TangentBundle.extChartAt_self z)
    (contMDiff_legendreMap (m := 0) g.contMDiff_mechanicalLagrangian_zero (by simp) z).continuousAt
    hΦ fun _ hw ↦ writtenInExtChartAt_legendreMap_mechanicalLagrangian g 0 z hw

/-- The energy of the kinetic Lagrangian has derivative {name}`energyChartDeriv` in charts. -/
private theorem hasMFDerivAt_lagrangianEnergy_mechanicalLagrangian_zero (z : TangentBundle I M) :
    HasMFDerivAt I.tangent 𝓘(ℝ) (lagrangianEnergy (mechanicalLagrangian g 0)) z
      (energyChartDeriv g z.proj z.snd) := by
  -- On the chart target the chart expression is `(q, u) ↦ ½ G(q)(u, u)`.
  have hΦ := (HasFDerivWithinAt.comp_fst_clm_apply_snd_self (E := E) (F := E)
    (p := ((extChartAt I z.proj z.proj : E), (z.snd : E)))
    ((g.contDiffOn_chartMetric z.proj _ (mem_extChartAt_target z.proj)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt (fun _ ↦ fst_mem_extChartAt_target z)).const_smul
    (2⁻¹ : ℝ)
  refine Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target
    (TangentBundle.extChartAt_self z)
    (contMDiff_lagrangianEnergy (m := 0)
      g.contMDiff_mechanicalLagrangian_zero (by norm_num) z).continuousAt hΦ fun w hw ↦ ?_
  rw [writtenInExtChartAt_lagrangianEnergy_mechanicalLagrangian_zero g z hw, Pi.smul_apply,
    smul_eq_mul]

end Chart

/-! ### The Lagrangian vector field of a kinetic Lagrangian -/

namespace Manifold.ContMDiffNondegenerateMetric

variable [FiniteDimensional ℝ E] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

open Module in
/-- *The spray of the Levi-Civita connection solves the Lagrangian equation of the kinetic energy.*
For the kinetic Lagrangian $`L(v) = \tfrac{1}{2} g(v, v)` of a nondegenerate metric {lean}`g` and a
Levi-Civita connection of {lean}`g`, the vector $`(v, -\Gamma_x(v, v))` at a tangent vector $`v` at
$`x`, read in the chart of $`TM` at $`v` with $`\Gamma` the Christoffel map in the trivialization at
$`x`, satisfies $`\omega_L((v, -\Gamma_x(v, v)), Y) = dE_L(Y)` for the Cartan two-form $`\omega_L`
and the energy $`E_L`. -/
theorem IsLeviCivitaConnection.eval₂_cartanTwoForm_mechanicalLagrangian_zero
    (hcov : g.IsLeviCivitaConnection cov)
    {ι : Type*} [Fintype ι] (basis : Basis ι ℝ E) (z : TangentBundle I M)
    (Y : TangentSpace I.tangent z) :
    SmoothBundleForm.eval₂
      (cartanTwoForm (mechanicalLagrangian g 0) g.contMDiff_mechanicalLagrangian_zero) z
        ((z.snd, -christoffelMap basis (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd) :
          TangentSpace I.tangent z) Y =
      mvfderiv I.tangent (lagrangianEnergy (mechanicalLagrangian g 0)) z Y := by
  obtain ⟨a, b⟩ := Y
  -- Abbreviations for the chart data at the base point `x`: the chart metric `G` at the chart
  -- image of `x`, its derivative `DG`, the fibre coordinate `u` and the Christoffel map `Γ`.
  let x := z.proj
  let u : E := z.snd
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.chartMetric x (extChartAt I x x)
  let DG := fderivWithin ℝ (g.chartMetric x) (extChartAt I x).target (extChartAt I x x)
  let Γ := christoffelMap basis (cov.isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
  -- Evaluate the chart derivatives of the Legendre map and of the energy.
  have hX : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (mechanicalLagrangian g 0)) z
      ((z.snd, -Γ z.snd z.snd) : TangentSpace I.tangent z) =
      ((u, G (-Γ u u) + DG u u) : E × (E →L[ℝ] ℝ)) := by
    rw [(hasMFDerivAt_legendreMap_mechanicalLagrangian_zero g z).mfderiv]
    exact legendreChartDeriv_apply g z.proj z.snd _
  have hY : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap (mechanicalLagrangian g 0)) z
      ((a, b) : TangentSpace I.tangent z) = ((a, G b + DG a u) : E × (E →L[ℝ] ℝ)) := by
    rw [(hasMFDerivAt_legendreMap_mechanicalLagrangian_zero g z).mfderiv]
    exact legendreChartDeriv_apply g z.proj z.snd _
  have hE : mvfderiv I.tangent (lagrangianEnergy (mechanicalLagrangian g 0)) z
      ((a, b) : TangentSpace I.tangent z) = 2⁻¹ * (G u b + (G b u + DG a u u)) := by
    refine ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ z _).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans ?_
    rw [(hasMFDerivAt_lagrangianEnergy_mechanicalLagrangian_zero g z).mfderiv]
    exact energyChartDeriv_apply g z.proj z.snd (a, b)
  -- `ω_L = FL^* ω`, and `ω` is the linear cotangent form in the chart at `FL(z)`.
  have h := SmoothForm.eval₂_mpullback (legendreMap (mechanicalLagrangian g 0))
    (contMDiff_legendreMap g.contMDiff_mechanicalLagrangian_zero (by simp))
    (CotangentBundle.symplecticForm I M) z
    ((z.snd, -Γ z.snd z.snd) : TangentSpace I.tangent z) ((a, b) : TangentSpace I.tangent z)
  rw [mpullback_legendreMap_symplecticForm g.contMDiff_mechanicalLagrangian_zero,
    CotangentBundle.eval₂_symplecticForm, hX, hY] at h
  rw [h, hE, strongDualCotangentSymplecticForm_apply]
  dsimp only
  -- Metric compatibility in coordinates, and the symmetries of `G` and of `Γ`.
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hc (p q r : E) : DG p q r = G (Γ q p) r + G q (Γ r p) :=
    hcov.isMetricCompatible.fderivWithin_chartMetric_apply basis (by simp) hx p q r
  have hsymm (p q : E) : G p q = G q p :=
    (g.isSymm_chartMetric (mem_extChartAt_target x)).eq p q
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hΓ (p q : E) : Γ p q = Γ q p :=
    christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      hcov.torsion) basis x hx p q
  rw [add_apply, add_apply, hc a u u, hc u u a, map_neg G,
    neg_apply (G (Γ u u)) a, hΓ a u, hsymm u b, hsymm u (Γ u a)]
  ring

open Module in
/-- *The Lagrangian vector field of the kinetic energy is the spray of the Levi-Civita connection.*
For the kinetic Lagrangian $`L(v) = \tfrac{1}{2} g(v, v)` of a nondegenerate metric {lean}`g` on a
finite-dimensional manifold with boundaryless tangent bundle, the Hamiltonian vector field of the
energy for the Cartan two-form is, at a tangent vector $`v` at $`x` and in the chart of $`TM` at
$`v`, the vector $`(v, -\Gamma_x(v, v))`, where $`\Gamma` is the Christoffel map of a Levi-Civita
connection of {lean}`g` in the trivialization at $`x`. -/
theorem IsLeviCivitaConnection.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero
    [BoundarylessManifold I.tangent (TangentBundle I M)] (hcov : g.IsLeviCivitaConnection cov)
    {ι : Type*} [Fintype ι] (basis : Basis ι ℝ E) (z : TangentBundle I M) :
    (cartanTwoForm (mechanicalLagrangian g 0)
      g.contMDiff_mechanicalLagrangian_zero).hamiltonianVectorField
        (lagrangianEnergy (mechanicalLagrangian g 0)) z =
      ((z.snd, -christoffelMap basis (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd) :
          TangentSpace I.tangent z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hω := ((g.isHyperregularLagrangian_mechanicalLagrangian 0).isRegularLagrangian
    |>.isSymplectic_cartanTwoForm g.contMDiff_mechanicalLagrangian_zero).isNondegenerate
  exact congrFun (hω.isHamiltonianVectorField_iff_eq.1
    (SmoothTwoForm.isHamiltonianVectorField_iff.2
      (hcov.eval₂_cartanTwoForm_mechanicalLagrangian_zero basis))).symm z

variable (g) in
/-- *The Lagrangian vector field of the kinetic energy in chart Christoffel symbols.* For the
kinetic Lagrangian $`L(v) = \tfrac{1}{2} g(v, v)` of a nondegenerate metric {lean}`g` on a
finite-dimensional boundaryless manifold, of any signature, the Hamiltonian vector field of the
energy for the Cartan two-form is, at a tangent vector $`v` at $`x` and in the chart of $`TM` at
$`v`, the vector $`(v, -\Gamma(v, v))`, where $`\Gamma` is the Christoffel symbol of the second kind
of the chart metric at the chart image of $`x`. -/
theorem hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero [I.Boundaryless]
    (z : TangentBundle I M) :
    (cartanTwoForm (mechanicalLagrangian g 0)
      g.contMDiff_mechanicalLagrangian_zero).hamiltonianVectorField
        (lagrangianEnergy (mechanicalLagrangian g 0)) z =
      ((z.snd, -christoffelSecondKind (g.chartMetric z.proj) (extChartAt I z.proj z.proj)
        z.snd z.snd) : TangentSpace I.tangent z) := by
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  rw [hcov.hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero
      (Module.finBasis ℝ E) z]
  have h := hcov.christoffelMap_apply_eq_christoffelSecondKind (Module.finBasis ℝ E)
    (by simp) (mem_extChartAt_source z.proj) (by simp [I.range_eq_univ]) z.snd z.snd
  exact congrArg (fun w : E ↦ ((z.snd, -w) : TangentSpace I.tangent z)) h

end Manifold.ContMDiffNondegenerateMetric

/-! ### The geodesic spray and the cogeodesic flow -/

section Riemannian

open _root_.TauCeti.Manifold

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section BoundarylessTangentBundle

variable [BoundarylessManifold I.tangent (TangentBundle I M)]

/-- *The geodesic spray is the Lagrangian vector field of the kinetic energy.* For the Lagrangian
$`\tfrac{1}{2} \|v\|^2` of a Riemannian metric, the Hamiltonian vector field of the energy for the
Cartan two-form is the geodesic spray. -/
@[simp]
theorem hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray :
    SmoothTwoForm.hamiltonianVectorField
      (cartanTwoForm _
        (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero)
        (lagrangianEnergy
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)) =
      geodesicSpray I M := by
  funext z
  rw [(ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M).hamiltonianVectorField_lagrangianEnergy_mechanicalLagrangian_zero
      (Module.finBasis ℝ E) z,
    geodesicSpray_apply]
  -- The two sides differ only in the smoothness instances through which the Levi-Civita
  -- connection of the Riemannian metric is elaborated.
  rfl

/-- *Geodesics are the motions of a free particle.* The velocity lift of a $`C^2` curve is an
integral curve of the Lagrangian vector field of $`\tfrac{1}{2} \|v\|^2` exactly when the curve is a
geodesic. -/
theorem isMIntegralCurve_curveVelocityLift_hamiltonianVectorField_iff
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ) :
    IsMIntegralCurve (curveVelocityLift I γ)
        (SmoothTwoForm.hamiltonianVectorField
          (cartanTwoForm _ (ContMDiffNondegenerateMetric.contMDiff_mechanicalLagrangian_zero
            (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)))
          (lagrangianEnergy
            (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0))) ↔
      IsGeodesicCurve I γ := by
  rw [hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact isMIntegralCurve_curveVelocityLift_iff hγ

/-- *The Legendre map carries the geodesic spray to the cogeodesic field.* For the Lagrangian
$`\tfrac{1}{2} \|v\|^2` of a Riemannian metric, the differential of the Legendre map
$`v \mapsto \langle v, \cdot \rangle` sends the geodesic spray to the Hamiltonian vector field of
the kinetic energy $`\|p\|^2 / 2` for the canonical symplectic form of $`T\cdot M`. -/
theorem mfderiv_legendreMap_geodesicSpray
    (z : TangentBundle I M) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (legendreMap (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0))
        z (geodesicSpray I M z) =
      (CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)
        (legendreMap (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
          z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0
  rw [← h.hamiltonian_eq_kineticEnergy,
    ← hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact h.mfderiv_legendreMap_hamiltonianVectorField
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero z

/-- On any parameter set, the Legendre map identifies integral curves of the geodesic spray
with integral curves of the kinetic Hamiltonian vector field. -/
theorem isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray
    {γ : ℝ → TangentBundle I M} {s : Set ℝ} :
    IsMIntegralCurveOn
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) ∘ γ)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
          (CotangentBundle.kineticEnergy I M)) s ↔
      IsMIntegralCurveOn γ (geodesicSpray I M) s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0
  rw [← h.hamiltonian_eq_kineticEnergy,
    ← hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact h.isMIntegralCurveOn_legendreMap_comp_iff
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero

/-- A $`C^2` curve is a geodesic on a parameter set with unique derivatives exactly when the
Legendre transform of its within-velocity lift is an integral curve of the kinetic Hamiltonian
vector field there. This includes finite-lifetime geodesics on incomplete manifolds. -/
theorem isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s) :
    IsMIntegralCurveOn
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) ∘
            curveVelocityLiftWithin I γ s)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
          (CotangentBundle.kineticEnergy I M)) s ↔
      IsGeodesicCurveOn I γ s := by
  rw [isMIntegralCurveOn_legendreMap_comp_iff_geodesicSpray]
  exact isMIntegralCurveOn_curveVelocityLiftWithin_iff hs hγ

/-- *The geodesic flow is the cogeodesic flow.* A $`C^2` curve {lean}`γ` in a Riemannian manifold is
a geodesic exactly when the Legendre transform $`t \mapsto \langle \gamma'(t), \cdot \rangle` of its
velocity is an integral curve of the Hamiltonian vector field of the kinetic energy $`\|p\|^2 / 2`
on $`T\cdot M`. -/
theorem isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ) :
    IsMIntegralCurve
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) ∘
            curveVelocityLift I γ)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
          (CotangentBundle.kineticEnergy I M)) ↔
      IsGeodesicCurve I γ := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← isGeodesicCurveOn_univ,
    ← curveVelocityLiftWithin_univ]
  exact isMIntegralCurveOn_legendreMap_comp_curveVelocityLiftWithin_iff uniqueDiffOn_univ
    (contMDiffOn_univ.2 hγ)

/-- A kinetic Hamiltonian trajectory is the Legendre transform of the within-velocity lift of
its projection, at every parameter at which the parameter set has unique derivatives. -/
theorem eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn_kineticEnergy
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hδ : IsMIntegralCurveOn δ ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) s) (ht : t ∈ s) :
    δ t = legendreMap
      (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (curveVelocityLiftWithin I (fun r ↦ (δ r).proj) s t) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0
  rw [← h.hamiltonian_eq_kineticEnergy] at hδ
  exact h.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero
    hs hδ ht

variable [T2Space M]

/-- The Legendre map conjugates the maximal geodesic-spray flow and the kinetic Hamiltonian
flow, including their initial-point junk values outside the common maximal domain. -/
theorem legendreMap_flowOf_geodesicSpray (t : ℝ) (z : TangentBundle I M) :
    legendreMap
        (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (flowOf (geodesicSpray I M) t z) =
      flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) t
        (legendreMap
          (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0) z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0
  rw [← h.hamiltonian_eq_kineticEnergy,
    ← hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray]
  exact h.legendreMap_flowOf_hamiltonianVectorField
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero t z

/-- The kinetic Hamiltonian flow is the Legendre transform of the geodesic-spray flow through the
Riesz dual of the initial covector. -/
theorem flowOf_kineticEnergy (t : ℝ) (p : CotangentBundle I M) :
    flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) t p =
      legendreMap (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (flowOf (geodesicSpray I M) t
          (TotalSpace.mk' E p.proj (Riemannian.Tensor.rieszDual (I := I) p.proj p.snd))) := by
  rw [legendreMap_flowOf_geodesicSpray,
    legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual]

/-- Projecting the kinetic Hamiltonian flow with initial covector $`g(v, \cdot)` gives the maximal
geodesic with initial data $`(p, v)`. -/
theorem proj_flowOf_kineticEnergy_legendreMap
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    (flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) t
      (legendreMap
        (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
          (TotalSpace.mk' E p v))).proj = maximalGeodesic I M p v t := by
  rw [← legendreMap_flowOf_geodesicSpray, proj_legendreMap, flowOf_apply, maximalGeodesic_def]

/-- Projecting the kinetic Hamiltonian flow with initial covector {lean}`p` gives the maximal
geodesic whose initial velocity is the Riesz dual of {lean}`p`. -/
theorem proj_flowOf_kineticEnergy (p : CotangentBundle I M) (t : ℝ) :
    (flowOf ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) t p).proj =
      maximalGeodesic I M p.proj (Riemannian.Tensor.rieszDual (I := I) p.proj p.snd) t := by
  conv_lhs => rw [← legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual 0 p]
  exact proj_flowOf_kineticEnergy_legendreMap _ _ t

end BoundarylessTangentBundle

section Boundaryless

variable [I.Boundaryless]

/-- Every integral curve of the kinetic Hamiltonian vector field on a parameter set with unique
derivatives projects to a geodesic there; the integral-curve equation supplies the projection's
$`C^2` regularity. -/
theorem isGeodesicCurveOn_proj_of_isMIntegralCurveOn_kineticEnergy
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hδ : IsMIntegralCurveOn δ ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
      (CotangentBundle.kineticEnergy I M)) s) :
    IsGeodesicCurveOn I (fun t ↦ (δ t).proj) s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0
  rw [← h.hamiltonian_eq_kineticEnergy] at hδ
  -- Pull `δ` back along the Legendre diffeomorphism to an integral curve of the geodesic spray.
  have hγ := h.isMIntegralCurveOn_legendreDiffeomorph_symm_comp
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero hδ
  rw [hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray] at hγ
  simpa only [Function.comp_apply, IsHyperregularLagrangian.proj_legendreDiffeomorph_symm_apply]
    using isGeodesicCurveOn_proj_of_isMIntegralCurveOn hs hγ

/-- The kinetic Hamiltonian flow through the Legendre transform of $`(p, v)` has exactly the
maximal geodesic interval of $`(p, v)` as its time domain. -/
theorem mem_flowDomain_kineticEnergy_legendreMap_iff
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    (t, legendreMap
      (mechanicalLagrangian (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0)
        (TotalSpace.mk' E p v)) ∈
      flowDomain ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) ↔ t ∈ geodesicInterval I M p v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := ContMDiffNondegenerateMetric.isHyperregularLagrangian_mechanicalLagrangian
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) 0
  rw [← h.hamiltonian_eq_kineticEnergy, h.mem_flowDomain_legendreMap_iff
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_mechanicalLagrangian_zero,
    hamiltonianVectorField_lagrangianEnergy_eq_geodesicSpray, mem_flowDomain,
    maximalIntegralCurveInterval_geodesicSpray]

/-- The kinetic Hamiltonian flow through a covector {lean}`p` has exactly the maximal geodesic
interval of the Riesz dual of {lean}`p` as its time domain. -/
theorem mem_flowDomain_kineticEnergy_iff (p : CotangentBundle I M) (t : ℝ) :
    (t, p) ∈ flowDomain ((CotangentBundle.symplecticForm I M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy I M)) ↔
      t ∈ geodesicInterval I M p.proj (Riemannian.Tensor.rieszDual (I := I) p.proj p.snd) := by
  conv_lhs => rw [← legendreMap_mechanicalLagrangian_ofRiemannianBundle_rieszDual 0 p]
  exact mem_flowDomain_kineticEnergy_legendreMap_iff _ _ t

end Boundaryless

end Riemannian

end TauCeti
