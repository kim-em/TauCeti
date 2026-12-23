/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.RowDivergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Drift
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Topology.EMetricSpace.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# The antisymmetric part of a principal coefficient is a drift

Let $`\Omega \subseteq \mathbb{R}^n` be open and let $`K` be a matrix field on $`\Omega` with smooth
entries and antisymmetric values, $`K^T = -K`. Write $`g` for its row divergence,
$`g_i = \sum_j \partial_j K_{ij}`. Then for every $`u \in H^1(\Omega)` and every test function $`v`
on $`\Omega`,

$`\int_\Omega \langle K \nabla u, \nabla v \rangle = \int_\Omega \langle g, \nabla u \rangle v`,

that is, $`-\partial_i(K^{ij} \partial_j u) = g^i \partial_i u` weakly
({forward}`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_of_transpose_eq_neg`). So the principal part
of a divergence-form operator $`-\partial_i(a^{ij} \partial_j u)` with a smooth antisymmetric part
changes, when that part is removed, only by the first-order drift $`g`; the quadratic form
$`\xi \cdot a \xi`, which is all that ellipticity sees, does not change at all. The identity extends
to every $`v \in H^1_0(\Omega)` when $`K` and $`g` are bounded, and then it needs only entries of
$`K` that are locally Lipschitz on $`\Omega`, with $`g` defined almost everywhere by Rademacher's
theorem ({forward}`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg`). This covers $`K` Lipschitz on
$`\Omega`, whose row divergence is bounded in terms of its Lipschitz constant
({name}`TauCeti.norm_le_of_eq_sum_fderiv_of_lipschitzOnWith`), and adding such a $`K` to a bounded
principal coefficient $`a` is the same as adding $`g` to the drift
({forward}`TauCeti.PDE.energyFormH1_add_eq_of_transpose_eq_neg`). In particular a uniformly elliptic
$`a` whose antisymmetric part $`a - a_s` is Lipschitz on $`\Omega` has, on
$`H^1(\Omega) \times H^1_0(\Omega)`, the energy form of its symmetric part $`a_s = (a + a^T) / 2`
with the row divergence of $`a - a_s` added to the drift
({forward}`TauCeti.PDE.exists_energyFormH1_eq_coefficientSymmetricPart`). A constant antisymmetric
matrix has $`g = 0`, so adding it to the principal coefficient does not change the energy form on
$`H^1(\Omega) \times H^1_0(\Omega)`
({forward}`TauCeti.PDE.energyFormH1_add_const_eq_of_transpose_eq_neg`); without lower-order terms
this is
{name (scope := "TauCeti.Analysis.PDE.EnergyForm.ConstantCoefficient")}`TauCeti.PDE.energyFormH1_const_coefficientSymmetricPart`.
The test functions must vanish on the boundary: on $`H^1(\Omega) \times H^1(\Omega)` the
antisymmetric part contributes boundary terms. For two functions with constant gradients $`p` and
$`q`, a constant matrix $`A` added to the principal coefficient adds $`|\Omega| q^T A p` to the
energy form ({forward}`TauCeti.PDE.energyFormH1_add_const_eq_add_of_gradient_ae_eq`), so on a
nonempty bounded open set every nonzero constant $`A`, antisymmetric or not, changes the energy form
on $`H^1(\Omega) \times H^1(\Omega)` ({forward}`TauCeti.PDE.exists_energyFormH1_add_const_ne`).
These boundary terms are absent when $`K` vanishes near $`\partial\Omega`: for $`K` with compact
support inside $`\Omega` the identity holds for all $`u, v \in H^1(\Omega)`
({forward}`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport`), and adding $`K`
to the principal coefficient is adding $`g` to the drift on all of $`H^1(\Omega) \times H^1(\Omega)`
({forward}`TauCeti.PDE.energyFormH1_add_eq_of_transpose_eq_neg_of_hasCompactSupport`).

In the plane, with {forward_lean}`J = !![0, -1; 1, 0]`, the constant coefficient $`1 + k J` has the
energy form of the Laplacian ({forward}`TauCeti.PDE.energyFormH1_one_add_const_smul_skew`), so
$`\operatorname{div}((1 + k(J)) \nabla u) = 0` and $`\Delta u = 0` have the same weak solutions,
although the ellipticity constants of $`1 + k J` are $`1` and $`\sqrt{1 + k^2}`. The variable
coefficient $`1 + x_0 J` satisfies $`\xi \cdot (1 + x_0 J) \xi = \|\xi\|^2`, yet its operator is
$`-\Delta u + \partial_1 u` ({forward}`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew`), with a
different solution set; here the coordinates are $`x_0, x_1` and $`\partial_1` differentiates in
$`x_1`. Its energy form $`B` is not symmetric on $`H^1_0(\Omega)` for nonempty bounded $`\Omega`
({forward}`TauCeti.PDE.exists_energyFormH1_one_add_coord_smul_skew_ne`). Its antisymmetric part is
twice the drift: $`B(u, v) - B(v, u) = -2 \int_\Omega u \, \partial_1 v` for all
$`u, v \in H^1_0(\Omega)`
({forward}`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_setIntegral`).
On a test function $`\psi` and its derivative $`\partial_1 \psi` the two orders differ by
$`2 \int_\Omega (\partial_1 \psi)^2`
({forward}`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq`), and on $`\psi`
and $`x_1 \psi` by $`-\int_{\Omega} \psi^2` (in the TauCeti namespace,
{forward (full := TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral)}`PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral`).
The solution sets differ too: a function $`u \in H^1(\Omega)` represented by $`\exp x_1` solves
$`\operatorname{div}((1 + x_0(J)) \nabla u) = 0`, that is $`\Delta u - \partial_1 u = 0`, weakly
({forward}`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp`), but not
$`\Delta u = 0`
({forward}`TauCeti.PDE.exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp`), and on every
nonempty bounded open set such a $`u` exists
({forward}`TauCeti.PDE.exists_forall_energyFormH1_one_add_coord_smul_skew_eq_zero_and_exists_ne_zero`).
So the coefficient $`1 + x_0 J`, whose quadratic form is that of the Laplacian, defines a drifted
equation. Its inverse-coercive constants on the unit disc are $`(1, 2)`
({name (scope := "TauCeti.Analysis.PDE.Ellipticity.InverseCoercive")}`TauCeti.PDE.isLeast_isUniformlyEllipticAE_one_add_coord_smul_skew_ball`),
and these are the constants with which the divergence-form regularity theory under inverse-coercive
ellipticity applies to that equation.

## The argument

For a test function $`\psi`, the test vector field $`W = K^T \nabla\psi - \psi g` is divergence
free. Indeed
$`\operatorname{div}(K^T \nabla\psi) = \langle g, \nabla\psi \rangle + \sum_{ij} K_{ij} \partial_i \partial_j \psi`,
and the last sum vanishes because the Hessian of $`\psi` is symmetric and $`K` is antisymmetric
({name}`TauCeti.sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg`); and
$`\operatorname{div}(\psi g) = \langle \nabla\psi, g \rangle + \psi \sum_{ij} \partial_i \partial_j K_{ij}`,
where the double divergence of $`K` vanishes for the same reason
({name}`TauCeti.sum_fderiv_sum_fderiv_apply_eq_zero_of_transpose_eq_neg`). Pairing the weak gradient
of $`u` with $`W` ({name}`TauCeti.HasWeakFDerivOn.integral_divergenceCLM_smul_eq_neg_integral`)
gives $`\int \langle \nabla u, W \rangle = 0`, which is the identity.

For $`K` with locally Lipschitz entries the field $`W` is no longer smooth, and the argument runs
the other way, with $`u` smooth. If $`u \in H^1(\Omega)` is represented by a function $`f` smooth on
$`\Omega`, each product $`(\partial_j f) K_{ij}` is locally Lipschitz, with weak derivative
$`\partial_j f \, \partial_i K_{ij} + \partial_i \partial_j f \, K_{ij}` by the Leibniz rule
({name}`TauCeti.HasWeakLineDerivOn.contDiffOn_smul`). Integrating by parts against $`\psi` leaves
$`-\int \psi \sum_{ij} (\partial_i K_{ij} \, \partial_j f + K_{ij} \, \partial_i \partial_j f)`, in
which the Hessian term vanishes by symmetry and $`\sum_i \partial_i K_{ij} = -g_j` by antisymmetry.
When $`K` and $`g` are bounded, both sides are continuous in $`u` on $`H^1(\Omega)`, where smooth
functions are dense (Meyers–Serrin, {name}`TauCeti.Wkp.dense_contDiffOn_representatives`), and
continuous in $`v`, where test functions are dense in $`H^1_0(\Omega)`. For $`K` with compact
support inside $`\Omega`, a cutoff $`\chi` equal to $`1` near the support of $`K` gives
$`\chi v \in H^1_0(\Omega)` with the same jet as $`v` where $`K` and $`g` do not vanish, so the
identity for $`\chi v` is the identity for $`v`.

## Main declarations

All in the TauCeti.PDE namespace, except
{forward}`MeasureTheory.AEStronglyMeasurable.coefficientSymmetricPart`.

* {forward (full := TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_of_transpose_eq_neg)}`energyFormH1_ofTestFunctionₗ_eq_of_transpose_eq_neg`:
  a smooth antisymmetric principal coefficient is the drift given by its row divergence, against
  test functions.
* {forward (full := TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg)}`energyFormH1_eq_of_transpose_eq_neg`:
  the same against $`H^1_0(\Omega)`, for bounded $`K` with locally Lipschitz entries and essentially
  bounded $`g`.
* {forward (full := TauCeti.PDE.energyFormH1_add_eq_of_transpose_eq_neg)}`energyFormH1_add_eq_of_transpose_eq_neg`:
  adding such an antisymmetric matrix field to the principal coefficient adds its row divergence to
  the drift.
* {forward (full := TauCeti.PDE.exists_energyFormH1_eq_coefficientSymmetricPart)}`exists_energyFormH1_eq_coefficientSymmetricPart`:
  a uniformly elliptic coefficient with Lipschitz antisymmetric part may be replaced by its
  symmetric part and a bounded drift.
* {forward}`MeasureTheory.AEStronglyMeasurable.coefficientSymmetricPart`: the symmetric part of a
  measurable coefficient field is measurable, as
  {forward (full := TauCeti.PDE.exists_energyFormH1_eq_coefficientSymmetricPart)}`exists_energyFormH1_eq_coefficientSymmetricPart`
  requires.
* {forward (full := TauCeti.PDE.energyFormH1_add_const_eq_of_transpose_eq_neg)}`energyFormH1_add_const_eq_of_transpose_eq_neg`:
  adding a constant antisymmetric matrix to the principal coefficient does not change the energy
  form on $`H^1(\Omega) \times H^1_0(\Omega)`.
* {forward (full := TauCeti.PDE.energyFormH1_const_zero_zero_of_gradient_ae_eq)}`energyFormH1_const_zero_zero_of_gradient_ae_eq`
  and
  {forward (full := TauCeti.PDE.energyFormH1_add_const_eq_add_of_gradient_ae_eq)}`energyFormH1_add_const_eq_add_of_gradient_ae_eq`:
  a constant principal coefficient $`A` contributes $`|\Omega| q^T A p` to the energy form of two
  functions with constant gradients $`p` and $`q`.
* {forward (full := TauCeti.PDE.exists_energyFormH1_add_const_ne)}`exists_energyFormH1_add_const_ne`:
  on $`H^1(\Omega) \times H^1(\Omega)` a nonzero constant matrix added to the principal coefficient
  changes the energy form, even when it is antisymmetric.
* {forward (full := TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport)}`energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport`
  and
  {forward (full := TauCeti.PDE.energyFormH1_add_eq_of_transpose_eq_neg_of_hasCompactSupport)}`energyFormH1_add_eq_of_transpose_eq_neg_of_hasCompactSupport`:
  the same two statements on all of $`H^1(\Omega) \times H^1(\Omega)`, for $`K` with compact support
  inside $`\Omega`.
* {forward (full := TauCeti.PDE.energyFormH1_one_add_const_smul_skew)}`energyFormH1_one_add_const_smul_skew`
  and
  {forward (full := TauCeti.PDE.energyFormH1_one_add_coord_smul_skew)}`energyFormH1_one_add_coord_smul_skew`:
  the planar witnesses $`1 + k J` and $`1 + x_0 J`.
* {forward (full := TauCeti.PDE.exists_energyFormH1_one_add_coord_smul_skew_ne)}`exists_energyFormH1_one_add_coord_smul_skew_ne`:
  the energy form of $`1 + x_0 J` is not symmetric.
* {forward (full := TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_setIntegral)}`energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_setIntegral`:
  its antisymmetric part on $`H^1_0(\Omega)` is $`-2 \int_\Omega u \, \partial_1 v`, with the
  witnesses
  {forward (full := TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq)}`energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq`
  for $`(\psi, \partial_1 \psi)` and
  {forward (full := TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral)}`energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral`
  for $`(\psi, x_1 \psi)`.
* {forward (full := TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp)}`energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp`,
  {forward (full := TauCeti.PDE.exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp)}`exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp`
  and
  {forward (full := TauCeti.PDE.exists_forall_energyFormH1_one_add_coord_smul_skew_eq_zero_and_exists_ne_zero)}`exists_forall_energyFormH1_one_add_coord_smul_skew_eq_zero_and_exists_ne_zero`:
  $`\exp x_1` solves the equation of $`1 + x_0 J` but not Laplace's equation.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 8.1 (the weak formulation of divergence-form operators).
* G. Seregin, L. Silvestre, V. Šverák, A. Zlatoš, _On divergence-free drifts_, J. Differential
  Equations *252* (2012), 505–540 (a divergence-free drift as the divergence of an
  antisymmetric matrix field).
-/

public section

open MeasureTheory Set TopologicalSpace TestFunction Filter Laplacian
open scoped ContDiff Distributions InnerProductSpace Gradient LineDeriv Matrix NNReal Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
  {K : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- The test vector field $`K^T \nabla\psi - \psi g`, for the row divergence {lean}`g` of a smooth
antisymmetric matrix field {lean}`K`, is divergence free. -/
private theorem divergenceCLM_sum_sub_eq_zero (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω)
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hr : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ WithLp.toLp 2 (K x i)) Ω) (hgs : ContDiffOn ℝ ∞ g Ω)
    (ψ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ ι) :
    divergenceCLM (∑ i, smulTestField (hr i) (lineDerivCLM ℝ (EuclideanSpace.single i 1) ψ) -
      smulTestField hgs ψ) x = 0 := by
  by_cases hx : x ∈ Ω
  swap
  · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((divergenceCLM _).tsupport_subset h)
  -- The divergence of each row `Kᵢ` is the entry `gᵢ`.
  have htr : ∀ i, LinearMap.trace ℝ _ (fderiv ℝ (fun y ↦ WithLp.toLp 2 (K y i)) x :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = g x i := fun i ↦ by
    rw [trace_fderiv_eq_sum_fderiv_apply_single
      (((hr i).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)), hg x hx i]
  -- The divergence of `g` is the double divergence of `K`, which vanishes.
  have htrg : LinearMap.trace ℝ _ (fderiv ℝ g x :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = 0 := by
    rw [trace_fderiv_eq_sum_fderiv_apply_single
        ((hgs.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)),
      ← sum_fderiv_sum_fderiv_apply_eq_zero_of_transpose_eq_neg
        (fun i j ↦ (hK i j).contDiffAt (Ω.isOpen.mem_nhds hx)) (by simp)
        (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) hKt) fun j ↦ EuclideanSpace.single j 1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx)
      fun y hy ↦ hg y hy i)]
  -- The Hessian of `ψ`, contracted with the antisymmetric matrix `K x`, vanishes.
  have hhess : ∑ i, ⟪∇ (fun y ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) y
      (EuclideanSpace.single i 1)) x, WithLp.toLp 2 (K x i)⟫_ℝ = 0 := by
    rw [← sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg
      (ψ.contDiff.contDiffAt (x := x)) (by simp) (fun j ↦ EuclideanSpace.single j 1) (hKt x hx)]
    simp [-inner_gradient_left, TestFunction.lineDeriv_eq_fderiv ψ le_top, PiLp.inner_apply,
      gradient_apply_eq_fderiv_apply_single,
      (ψ.contDiff.contDiffAt.hasFDerivAt_fderiv_apply (by simp) _).fderiv]
  have hgrad : ⟪∇ (ψ : EuclideanSpace ℝ ι → ℝ) x, g x⟫_ℝ =
      ∑ i, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) * g x i := by
    simp [-inner_gradient_left, PiLp.inner_apply, gradient_apply_eq_fderiv_apply_single,
      TestFunction.lineDeriv_eq_fderiv ψ le_top, mul_comm]
  rw [map_sub, map_sum, sub_apply, sum_apply, Finset.sum_congr rfl fun i _ ↦
      divergenceCLM_smulTestField (hr i) _ hx, divergenceCLM_smulTestField hgs ψ hx,
    Finset.sum_add_distrib]
  simp only [coe_lineDerivCLM _ le_top]
  rw [hhess, htrg, hgrad]
  simp [htr]

omit [DecidableEq ι] in
/-- The rows of a matrix field with smooth entries are smooth vector fields. -/
private theorem contDiffOn_toLp_row (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (i : ι) :
    ContDiffOn ℝ ∞ (fun x ↦ WithLp.toLp 2 (K x i)) Ω :=
  contDiffOn_piLp' 2 fun j ↦ hK i j

/-- The row divergence of a matrix field with smooth entries is smooth. -/
private theorem contDiffOn_of_eq_sum_fderiv (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    ContDiffOn ℝ ∞ g Ω :=
  contDiffOn_piLp' 2 fun i ↦ (ContDiffOn.sum fun j _ ↦
    ((hK i j).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const).congr
      fun x hx ↦ hg x hx i

omit [DecidableEq ι] in
/-- A matrix field with entries locally Lipschitz on {lean}`Ω` is continuous on {lean}`Ω`. -/
private theorem continuousOn_of_locallyLipschitzOn_apply
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j)) :
    ContinuousOn K Ω :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (hK i j).continuousOn

variable {mu : Measure (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- A bounded matrix field with entries locally Lipschitz on {lean}`Ω`, as a principal coefficient
alone, has an essentially bounded field of pointwise energy forms on {lean}`Ω`. -/
private theorem memLp_energyIntegrand_of_locallyLipschitzOn_apply
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j)) {Λ : ℝ}
    (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ) :
    MemLp (fun x ↦ energyIntegrand (K x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Ω) :=
  memLp_energyIntegrand_of_continuousOn_of_norm_le (b := 0) (c := 0)
    (continuousOn_of_locallyLipschitzOn_apply hK) continuousOn_const continuousOn_const hKb
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)

/-- The essentially bounded row divergence of a matrix field, as a drift alone, has an essentially
bounded field of pointwise energy forms on {lean}`Ω`. -/
private theorem memLp_energyIntegrand_drift_of_ae_eq_sum_fderiv
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {β : ℝ} (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β) :
    MemLp (fun x ↦ energyIntegrand ((0 : EuclideanSpace ℝ ι → Matrix ι ι ℝ) x) (g x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Ω) :=
  memLp_energyIntegrand_of_memLp_top (Lam := 0) le_rfl aestronglyMeasurable_const
    (fun _ _ _ _ ↦ by simp) (memLp_top_of_bound (aestronglyMeasurable_of_ae_eq_sum_fderiv hg) β hgb)
    (memLp_top_const 0)

variable [mu.IsAddHaarMeasure]

/-- *The antisymmetric part of a principal coefficient is a drift.* Let {lean}`K` be a matrix field
with entries smooth on {lean}`Ω` and antisymmetric values, $`K^T = -K`, and let {lean}`g` be its row
divergence, $`g_i = \sum_j \partial_j K_{ij}` on {lean}`Ω`. Then
$`\int_\Omega \langle K \nabla u, \nabla \psi \rangle = \int_\Omega \langle g, \nabla u \rangle \psi`
for every $`u \in H^1(\Omega)` and every test function {lean}`ψ`: weakly,
$`-\partial_i(K^{ij} \partial_j u) = g^i \partial_i u`. No bound on {lean}`K` or {lean}`g` is
needed. -/
theorem energyFormH1_ofTestFunctionₗ_eq_of_transpose_eq_neg
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (u : W1p mu Ω 2) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) := by
  have hr := contDiffOn_toLp_row hK
  have hgs := contDiffOn_of_eq_sum_fderiv hK hg
  have hdiv := divergenceCLM_sum_sub_eq_zero hK hKt hg hr hgs ψ
  set Φ : 𝓓(Ω, EuclideanSpace ℝ ι) :=
    ∑ i, smulTestField (hr i) (lineDerivCLM ℝ (EuclideanSpace.single i 1) ψ)
  set Ψ : 𝓓(Ω, EuclideanSpace ℝ ι) := smulTestField hgs ψ
  have hloc := W1p.locallyIntegrableOn_gradient u
  -- A test vector field vanishes off `Ω`, so its pairing with `∇u` may be integrated over `E`.
  have hpair : ∀ Θ : 𝓓(Ω, EuclideanSpace ℝ ι), ∫ x in Ω, ⟪Θ x, W1p.gradient u x⟫_ℝ ∂mu =
      ∫ x, ⟪Θ x, W1p.gradient u x⟫_ℝ ∂mu := fun Θ ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Θ.tsupport_subset h), inner_zero_left]
  have hΦ : energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      ∫ x, ⟪Φ x, W1p.gradient u x⟫_ℝ ∂mu := by
    rw [energyFormH1_zero_zero_eq_setIntegral, ← hpair]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_apply]
    simp [Φ, sum_apply, sum_inner, inner_smul_left, dotProduct, Matrix.mulVec,
      gradient_apply_eq_fderiv_apply_single, TestFunction.lineDeriv_eq_fderiv ψ le_top,
      PiLp.inner_apply, mul_comm (K _ _ _)]
  have hΨ : energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      ∫ x, ⟪Ψ x, W1p.gradient u x⟫_ℝ ∂mu := by
    rw [energyFormH1_def, ← hpair]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx
    simp [Ψ, energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply, hx,
      inner_smul_left, mul_comm]
  have hzero := (W1p.hasWeakFDerivOn u).integral_divergenceCLM_smul_eq_neg_integral (Φ - Ψ)
  simp only [hdiv, zero_smul, integral_zero, zero_eq_neg] at hzero
  rw [hΦ, hΨ, ← sub_eq_zero, ← integral_sub (TestFunction.integrable_inner hloc Φ)
    (TestFunction.integrable_inner hloc Ψ), ← hzero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [innerSL_apply_apply, sub_apply, inner_sub_right]
  rw [real_inner_comm (Φ x), real_inner_comm (Ψ x)]

/-- Integration by parts of the products $`(\partial_j f) K_{ij}` against a test function {lean}`ψ`,
for {lean}`f` smooth and {lean}`K` with entries locally Lipschitz on {lean}`Ω`: by the Leibniz rule,
$`(\partial_j f) K_{ij}` has the weak derivative
$`\partial_j f \, \partial_i K_{ij} + \partial_i \partial_j f \, K_{ij}` in the direction $`e_i`. -/
private theorem integral_sum_sum_lineDeriv_smul_eq_neg
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x, ∑ i, ∑ j, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) •
        (fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j) ∂mu =
      -∫ x, ∑ i, ∑ j, (ψ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ f x (EuclideanSpace.single j 1) •
            fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) • K x i j) ∂mu := by
  have hw : ∀ i j, HasWeakLineDerivOn mu Ω
      (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j)
      (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) •
          fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) • K x i j) (EuclideanSpace.single i 1) := fun i j ↦
    ((LocallyLipschitzOn.hasWeakFDerivOn_fderiv (μ := mu) (hK i j)).hasWeakLineDerivOn
      _).contDiffOn_smul ((hf.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const)
  have hA := fun i j ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn
    (hw i j).locallyIntegrableOn ψ (EuclideanSpace.single i 1)
  have hB := fun i j ↦ ψ.integrable_smul (hw i j).locallyIntegrableOn_deriv
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hA i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hB i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hA i j, integral_finsetSum _ fun j _ ↦ hB i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (hw i j).integral_lineDeriv_smul_eq_neg_integral_smul ψ

/-- The integrand left by integrating by parts is $`-\langle g, \nabla f \rangle` at every point of
{lean}`Ω` where {lean}`g` is the row divergence of the antisymmetric field {lean}`K`: the Hessian of
{lean}`f` contracted with {lean}`K` vanishes, and $`\sum_i \partial_i K_{ij} = -g_j` by
antisymmetry. -/
private theorem sum_sum_smul_add_smul_eq_neg_inner (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Ω)
    (hgx : ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    ∑ i, ∑ j, (fderiv ℝ f x (EuclideanSpace.single j 1) •
          fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) • K x i j) = -⟪g x, ∇ f x⟫_ℝ := by
  -- The Hessian of `f`, contracted with `K x`, vanishes.
  have hhess : ∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) • K x i j = 0 := by
    have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hfx.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h := sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg hfx (by simp)
      (fun i ↦ EuclideanSpace.single i (1 : ℝ)) (A := (K x)ᵀ)
      (by rw [Matrix.transpose_transpose, hKt x hx, neg_neg])
    rw [Finset.sum_comm] at h
    simp only [fderiv_clm_apply_const_apply hdiff, Matrix.transpose_apply] at h ⊢
    simpa [smul_eq_mul, mul_comm] using h
  -- The drift term: `∑ᵢ ∂ᵢKᵢⱼ = -∑ᵢ ∂ᵢKⱼᵢ = -gⱼ`.
  have hdrift : ∑ i, ∑ j, fderiv ℝ f x (EuclideanSpace.single j 1) •
      fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) = -⟪g x, ∇ f x⟫_ℝ := by
    have h1 : ∀ i j, fderiv ℝ f x (EuclideanSpace.single j 1) •
        fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) =
          -(fderiv ℝ f x (EuclideanSpace.single j 1) •
            fderiv ℝ (fun y ↦ K y j i) x (EuclideanSpace.single i 1)) := fun i j ↦ by
      have heq : (fun y ↦ K y i j) =ᶠ[𝓝 x] fun y ↦ -K y j i :=
        Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ by
          simpa using congrFun (congrFun (hKt y hy) j) i
      rw [heq.fderiv_eq, fderiv_fun_neg]
      simp
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j]
    simp only [Finset.sum_neg_distrib, neg_inj]
    rw [Finset.sum_comm]
    simp only [smul_eq_mul, ← Finset.mul_sum]
    simp [-inner_gradient_left, -inner_gradient_right, PiLp.inner_apply,
      gradient_apply_eq_fderiv_apply_single, hgx]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib, hhess,
    add_zero, hdrift]

/-- The identity for a test function and an element of $`H^1(\Omega)` represented by a function
{lean}`f` smooth on {lean}`Ω`, for {lean}`K` with entries only locally Lipschitz: integrating by
parts ({name}`integral_sum_sum_lineDeriv_smul_eq_neg`) leaves
$`-\int \psi \sum_{ij} (\partial_i K_{ij} \, \partial_j f + K_{ij} \, \partial_i \partial_j f)`,
which is $`\int \psi \langle g, \nabla f \rangle` ({name}`sum_sum_smul_add_smul_eq_neg_inner`). -/
private theorem energyFormH1_ofTestFunctionₗ_eq_of_contDiffOn
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {u : W1p mu Ω 2} {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : W1p.value u =ᵐ[mu.restrict Ω] f) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) := by
  have hψΩ : ∀ x, x ∉ (Ω : Set (EuclideanSpace ℝ ι)) → (ψ : EuclideanSpace ℝ ι → ℝ) x = 0 ∧
      ∀ v, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x v = 0 := fun x hx ↦ by
    have h0 : (ψ : EuclideanSpace ℝ ι → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (ψ.tsupport_subset h)
    refine ⟨h0.eq_of_nhds, fun v ↦ ?_⟩
    rw [TestFunction.lineDeriv_eq_fderiv ψ le_top, h0.fderiv_eq]
    simp
  have hgradu := W1p.gradient_ae_eq_of_contDiffOn u (hf.of_le (by simp)) hu
  -- The left side is `∫ ∑ᵢⱼ ∂ᵢψ (∂ⱼf) Kᵢⱼ`; the integrand vanishes off `Ω`.
  have hL : energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      ∫ x, ∑ i, ∑ j, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) •
        (fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j) ∂mu := by
    rw [energyFormH1_zero_zero_eq_setIntegral,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (EuclideanSpace ℝ ι)))
        (f := fun x ↦ ∑ i, ∑ j, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x
          (EuclideanSpace.single i 1) • (fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j))
        fun x hx ↦ by simp [(hψΩ x hx).2]]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ, hgradu] with x hx hxu
    rw [W1p.gradient_ofTestFunctionₗ, hx, hxu, matrixBilinearForm_apply]
    simp [dotProduct, Matrix.mulVec, gradient_apply_eq_fderiv_apply_single,
      TestFunction.lineDeriv_eq_fderiv ψ le_top, Finset.mul_sum, mul_comm, mul_left_comm]
  -- The right side is `∫ ψ ⟪g, ∇f⟫`, again with an integrand vanishing off `Ω`.
  have hR : energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      -∫ x, ∑ i, ∑ j, (ψ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ f x (EuclideanSpace.single j 1) •
            fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) • K x i j) ∂mu := by
    rw [← integral_neg, energyFormH1_def,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (EuclideanSpace ℝ ι)))
        (f := fun x ↦ -∑ i, ∑ j, (ψ : EuclideanSpace ℝ ι → ℝ) x •
          (fderiv ℝ f x (EuclideanSpace.single j 1) •
              fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
              (EuclideanSpace.single i 1) • K x i j))
        fun x hx ↦ by simp [(hψΩ x hx).1]]
    refine integral_congr_ae ?_
    filter_upwards [hg, hgradu, testFunctionLp_apply_ae (mu := mu) 2 ψ,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hgx hxu hψx hxΩ
    simp only [energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply,
      W1p.value_ofTestFunctionₗ, hψx, hxu, Pi.zero_apply, matrixBilinearForm_zero, zero_apply,
      zero_mul, zero_add, add_zero]
    simp_rw [← Finset.smul_sum]
    rw [sum_sum_smul_add_smul_eq_neg_inner hKt hf hxΩ hgx, smul_eq_mul]
    ring
  rw [hL, hR, integral_sum_sum_lineDeriv_smul_eq_neg hK hf ψ]

/-- *The antisymmetric part of a principal coefficient is a drift*, on $`H^1_0(\Omega)`. Let
{lean}`K` be a bounded matrix field with entries locally Lipschitz on {lean}`Ω` and antisymmetric
values, whose row divergence $`g_i = \sum_j \partial_j K_{ij}`, defined almost everywhere by
Rademacher's theorem, is essentially bounded on {lean}`Ω`. Then
$`\int_\Omega \langle K \nabla u, \nabla v \rangle = \int_\Omega \langle g, \nabla u \rangle v` for
every $`u \in H^1(\Omega)` and every $`v \in H^1_0(\Omega)`. In particular this holds for {lean}`K`
Lipschitz on {lean}`Ω`, or for a bounded field smooth on {lean}`Ω` with bounded derivatives. -/
theorem energyFormH1_eq_of_transpose_eq_neg
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {Λ β : ℝ} (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ)
    (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 K 0 0 u v = energyFormH1 0 g 0 u v := by
  have hcK := memLp_energyIntegrand_of_locallyLipschitzOn_apply (mu := mu) hK hKb
  have hcg := memLp_energyIntegrand_drift_of_ae_eq_sum_fderiv (mu := mu) hg hgb
  -- Against a test function, the identity holds on the dense set of smooth elements of `H¹(Ω)`.
  have htest : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) := fun ψ ↦ by
    have hclosed : IsClosed {w : W1p mu Ω 2 | energyFormH1L hcK w (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
        energyFormH1L hcg w (W1p.ofTestFunctionₗ mu Ω 2 ψ)} :=
      isClosed_eq ((energyFormH1L hcK).continuous.clm_apply continuous_const)
        ((energyFormH1L hcg).continuous.clm_apply continuous_const)
    have hmem : u ∈ {w : W1p mu Ω 2 | energyFormH1L hcK w (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
        energyFormH1L hcg w (W1p.ofTestFunctionₗ mu Ω 2 ψ)} := by
      refine closure_minimal ?_ hclosed
        (Wkp.dense_contDiffOn_representatives (p := 2) ENNReal.ofNat_ne_top 1 u)
      rintro (w : Wkp mu Ω 2 1) ⟨f, hf, hw⟩
      rw [Wkp.value_one] at hw
      exact (energyFormH1L_apply hcK w _).trans
        ((energyFormH1_ofTestFunctionₗ_eq_of_contDiffOn hK hKt hg hf hw ψ).trans
          (energyFormH1L_apply hcg w _).symm)
    simpa only [Set.mem_ofPred_eq, energyFormH1L_apply] using hmem
  have hclosed : IsClosed {w : W1p mu Ω 2 | energyFormH1L hcK u w = energyFormH1L hcg u w} :=
    isClosed_eq (energyFormH1L hcK u).continuous (energyFormH1L hcg u).continuous
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ by
    simpa only [Set.mem_ofPred_eq, energyFormH1L_apply] using htest ψ) v.property
  simpa only [Set.mem_ofPred_eq, energyFormH1L_apply] using hmem

/-- Adding {lean}`K` to the principal coefficient of a bounded coefficient triple $`(a, b, c)` has
the same effect on $`a(u, v)` as adding {lean}`g` to the drift, as soon as
$`\int_\Omega \langle K \nabla u, \nabla v \rangle = \int_\Omega \langle g, \nabla u \rangle v` for
this pair $`u, v`. -/
private theorem energyFormH1_add_eq_add_drift_of_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {Λ β : ℝ} (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ)
    (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β)
    {u v : W1p mu Ω 2} (h : energyFormH1 K 0 0 u v = energyFormH1 0 g 0 u v) :
    energyFormH1 (a + K) b c u v = energyFormH1 a (b + g) c u v := by
  have hcK := memLp_energyIntegrand_of_locallyLipschitzOn_apply (mu := mu) hK hKb
  have hcg := memLp_energyIntegrand_drift_of_ae_eq_sum_fderiv (mu := mu) hg hgb
  calc energyFormH1 (a + K) b c u v = energyFormH1 (a + K) (b + 0) (c + 0) u v := by simp
    _ = energyFormH1 a b c u v + energyFormH1 K 0 0 u v := energyFormH1_add hcoeff hcK u v
    _ = energyFormH1 a b c u v + energyFormH1 0 g 0 u v := by rw [h]
    _ = energyFormH1 (a + 0) (b + g) (c + 0) u v := (energyFormH1_add hcoeff hcg u v).symm
    _ = energyFormH1 a (b + g) c u v := by simp

/-- *Moving the antisymmetric part of the principal coefficient into the drift.* Adding to the
principal coefficient of a bounded coefficient triple $`(a, b, c)` a bounded matrix field {lean}`K`
with entries locally Lipschitz on {lean}`Ω` and antisymmetric values, whose row divergence {lean}`g`
is essentially bounded, has the same effect on the energy form on
$`H^1(\Omega) \times H^1_0(\Omega)` as adding {lean}`g` to the drift. -/
theorem energyFormH1_add_eq_of_transpose_eq_neg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {Λ β : ℝ} (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ)
    (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 (a + K) b c u v = energyFormH1 a (b + g) c u v :=
  energyFormH1_add_eq_add_drift_of_eq hcoeff hK hg hKb hgb
    (energyFormH1_eq_of_transpose_eq_neg hK hKt hg hKb hgb u v)

/-- The symmetric part $`x \mapsto (a x + (a x)^T) / 2` of an almost everywhere strongly measurable
coefficient field is almost everywhere strongly measurable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.coefficientSymmetricPart {n X : Type*}
    [MeasurableSpace X] {μ : Measure X} {a : X → Matrix n n ℝ} (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun x ↦ coefficientSymmetricPart (a x)) μ := by
  simp_rw [coefficientSymmetricPart_def]
  exact ((continuous_id.add continuous_id.matrix_transpose).const_smul
    (1 / 2 : ℝ)).comp_aestronglyMeasurable ha

/-- *The antisymmetric part of the principal coefficient is a bounded drift.* Let {lean}`a` be
uniformly elliptic on {lean}`Ω`, with measurable symmetric part $`a_s = (a + a^T) / 2`, and let
{lean}`b`, {lean}`c` be bounded and measurable. If the antisymmetric part $`a - a_s` of {lean}`a` is
{lean}`L`-Lipschitz on {lean}`Ω` as a field of bilinear forms, there is a measurable field $`g`,
bounded on {lean}`Ω` by $`n^2 L`, such that on $`H^1(\Omega) \times H^1_0(\Omega)` the energy form
of $`(a, b, c)` is that of $`(a_s, b + g, c)`. The field $`g` is the row divergence
$`g_i = \sum_j \partial_j (a - a_s)_{ij}` of $`a - a_s`. -/
theorem exists_energyFormH1_eq_coefficientSymmetricPart {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {lam Lam beta gamma : ℝ}
    (hS : AEStronglyMeasurable (fun x ↦ coefficientSymmetricPart (a x)) (mu.restrict Ω))
    (hell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x ↦ matrixBilinearForm (a x - coefficientSymmetricPart (a x))) Ω)
    (hb : AEStronglyMeasurable b (mu.restrict Ω)) (hc : AEStronglyMeasurable c (mu.restrict Ω))
    (hb_bound : ∀ x ∈ Ω, ‖b x‖ ≤ beta) (hc_bound : ∀ x ∈ Ω, ‖c x‖ ≤ gamma) :
    ∃ g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, AEStronglyMeasurable g (mu.restrict Ω) ∧
      (∀ x ∈ Ω, ‖g x‖ ≤ Fintype.card ι ^ 2 * L) ∧
      (∀ x i, g x i = ∑ j, fderiv ℝ (fun y ↦ (a y - coefficientSymmetricPart (a y)) i j) x
        (EuclideanSpace.single j 1)) ∧
      ∀ (u : W1p mu Ω 2) (v : W1p0 mu Ω 2), energyFormH1 a b c u v =
        energyFormH1 (fun x ↦ coefficientSymmetricPart (a x)) (b + g) c u v := by
  set S : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x ↦ coefficientSymmetricPart (a x)
  set K : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x ↦ a x - S x
  have hKij : ∀ i j, LipschitzOnWith L (fun x ↦ K x i j) Ω :=
    lipschitzOnWith_apply_apply_of_matrixBilinearForm hL
  set g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ (EuclideanSpace.equiv ι ℝ).symm
    fun i ↦ ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)
  have hgi : ∀ x i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1) :=
    fun x i ↦ by simp [g]
  have hgb : ∀ x ∈ Ω, ‖g x‖ ≤ Fintype.card ι ^ 2 * L := fun x hx ↦
    norm_le_of_eq_sum_fderiv_of_lipschitzOnWith hKij (Ω.isOpen.mem_nhds hx) (hgi x)
  have hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Lam + Lam := fun x hx ↦ by
    rw [matrixBilinearForm_sub]
    exact (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm (S x))).trans
      (add_le_add (hell.opNorm_matrixBilinearForm_le hx)
        (hell.coefficientSymmetricPart.opNorm_matrixBilinearForm_le hx))
  have hcoeff : MemLp (fun x ↦ energyIntegrand (S x) (b x) (c x)) ⊤ (mu.restrict Ω) :=
    memLp_energyIntegrand_of_bounds hell.upper_nonneg hS hb hc
      (fun x hx ↦ hell.coefficientSymmetricPart.upper_bound hx) hb_bound hc_bound
  refine ⟨g, aestronglyMeasurable_of_ae_eq_sum_fderiv (ae_of_all _ hgi), hgb, hgi, fun u v ↦ ?_⟩
  have haSK : a = S + K := funext fun x ↦ by simp [K]
  rw [haSK]
  exact energyFormH1_add_eq_of_transpose_eq_neg hcoeff (fun i j ↦ (hKij i j).locallyLipschitzOn)
    (fun x _ ↦ transpose_sub_coefficientSymmetricPart_eq_neg (a x)) (ae_of_all _ hgi) hKb
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hgb) u v

omit [DecidableEq ι] in
/-- Adding a constant antisymmetric matrix {lean}`A` to the principal coefficient of a bounded
coefficient triple does not change the energy form on $`H^1(\Omega) \times H^1_0(\Omega)`. -/
theorem energyFormH1_add_const_eq_of_transpose_eq_neg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ a x + A) b c u v = energyFormH1 a b c u v := by
  classical
  have h := energyFormH1_add_eq_of_transpose_eq_neg (K := fun _ ↦ A) (g := 0) hcoeff
    (fun _ _ ↦ (LocallyLipschitz.const _).locallyLipschitzOn) (fun _ _ ↦ hA)
    (ae_of_all _ fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ (norm_zero (E := EuclideanSpace ℝ ι)).le) u v
  rwa [add_zero] at h

/-! ### The boundary term on $`H^1(\Omega) \times H^1(\Omega)` -/

omit [DecidableEq ι] in
/-- With a constant principal coefficient {lean}`A` and no lower-order terms, the energy form of two
functions whose weak gradients are the constants {lean}`p` and {lean}`q` on {lean}`Ω` is
$`|\Omega| q^T A p`. -/
theorem energyFormH1_const_zero_zero_of_gradient_ae_eq (A : Matrix ι ι ℝ) {u v : W1p mu Ω 2}
    {p q : EuclideanSpace ℝ ι} (hu : W1p.gradient u =ᵐ[mu.restrict Ω] fun _ ↦ p)
    (hv : W1p.gradient v =ᵐ[mu.restrict Ω] fun _ ↦ q) :
    energyFormH1 (fun _ ↦ A) 0 0 u v = mu.real Ω * matrixBilinearForm A q p := by
  rw [energyFormH1_def, ← smul_eq_mul, ← setIntegral_const]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hux hvx
  simp [jetField_apply, hux, hvx]

omit [DecidableEq ι] in
/-- Adding a constant matrix {lean}`A` to the principal coefficient of a bounded coefficient triple
adds $`|\Omega| q^T A p` to the energy form of two functions whose weak gradients are the constants
{lean}`p` and {lean}`q` on {lean}`Ω`. The added term is $`\int_{\Omega} \nabla v \cdot A \nabla u`;
for antisymmetric {lean}`A` this integral vanishes whenever $`v \in H^1_0(\Omega)`
({name}`TauCeti.PDE.energyFormH1_add_const_eq_of_transpose_eq_neg`), so it is a boundary term. -/
theorem energyFormH1_add_const_eq_add_of_gradient_ae_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (A : Matrix ι ι ℝ) {u v : W1p mu Ω 2} {p q : EuclideanSpace ℝ ι}
    (hu : W1p.gradient u =ᵐ[mu.restrict Ω] fun _ ↦ p)
    (hv : W1p.gradient v =ᵐ[mu.restrict Ω] fun _ ↦ q) :
    energyFormH1 (fun x ↦ a x + A) b c u v =
      energyFormH1 a b c u v + mu.real Ω * matrixBilinearForm A q p := by
  have h := energyFormH1_add (a' := fun _ ↦ A) (b' := 0) (c' := 0) hcoeff
    (memLp_energyIntegrand_const_zero_zero A) u v
  rw [add_zero, add_zero, energyFormH1_const_zero_zero_of_gradient_ae_eq A hu hv] at h
  exact h

omit [DecidableEq ι] in
/-- *A constant antisymmetric part is seen on $`H^1(\Omega) \times H^1(\Omega)`.* On a nonempty
bounded open set, adding a nonzero constant matrix {lean}`A` to the principal coefficient of a
bounded coefficient triple changes the energy form on $`H^1(\Omega) \times H^1(\Omega)`: if
$`A_{ij} \ne 0`, the coordinate functions $`x_j` and $`x_i` pick up the extra term
$`|\Omega| A_{ij}`. For antisymmetric {lean}`A` the energy form is unchanged on
$`H^1(\Omega) \times H^1_0(\Omega)`
({name}`TauCeti.PDE.energyFormH1_add_const_eq_of_transpose_eq_neg`), so there the restriction of the
second argument to $`H^1_0(\Omega)` cannot be dropped. -/
theorem exists_energyFormH1_add_const_ne
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    {A : Matrix ι ι ℝ} (hA : A ≠ 0) :
    ∃ u v : W1p mu Ω 2, energyFormH1 (fun x ↦ a x + A) b c u v ≠ energyFormH1 a b c u v := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  obtain ⟨u, -, hu⟩ := W1p.exists_value_gradient_ae_eq_apply (mu := mu) (p := 2) hΩ j
  obtain ⟨v, -, hv⟩ := W1p.exists_value_gradient_ae_eq_apply (mu := mu) (p := 2) hΩ i
  refine ⟨u, v, ?_⟩
  rw [energyFormH1_add_const_eq_add_of_gradient_ae_eq hcoeff A hu hv, ne_eq, add_eq_left]
  have hpos : 0 < mu.real Ω :=
    ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero mu hne) hΩ.measure_lt_top.ne
  simpa [hpos.ne'] using hij

/-! ### Compactly supported antisymmetric parts -/

/-- The row divergence of a matrix field vanishes at the points of {lean}`Ω` outside the support of
the field. -/
private theorem eq_zero_of_notMem_tsupport_of_eq_sum_fderiv
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ ι} (hxΩ : x ∈ Ω) (hx : x ∉ tsupport K) : g x = 0 := by
  have hK0 : K =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  ext i
  rw [hg x hxΩ i, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hKij : (fun y ↦ K y i j) =ᶠ[𝓝 x] fun _ ↦ 0 := hK0.mono fun y hy ↦ by simp [hy]
  rw [hKij.fderiv_eq]
  simp

/-- A matrix field with entries smooth on {lean}`Ω` and compact topological support inside {lean}`Ω`
is bounded on {lean}`Ω`, and so is its row divergence. -/
private theorem exists_bounds_of_hasCompactSupport
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hKc : HasCompactSupport K) (hKΩ : tsupport K ⊆ Ω) :
    ∃ Λ β : ℝ, (∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ) ∧ ∀ x ∈ Ω, ‖g x‖ ≤ β := by
  obtain ⟨Λ, hΛ⟩ := hKc.isCompact.exists_bound_of_continuousOn
    (f := fun x ↦ ∑ i, ∑ j, |K x i j|) (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ ((hK i j).continuousOn.mono hKΩ).abs)
  obtain ⟨β, hβ⟩ := hKc.isCompact.exists_bound_of_continuousOn
    ((contDiffOn_of_eq_sum_fderiv hK hg).continuousOn.mono hKΩ)
  refine ⟨max Λ 0, max β 0, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hxK : x ∈ tsupport K
    · refine (norm_matrixBilinearForm_le_sum_abs _).trans ((le_abs_self _).trans ?_)
      exact (Real.norm_eq_abs _ ▸ hΛ x hxK).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxK]
      exact (norm_matrixBilinearForm_le_sum_abs _).trans (by simp)
  · by_cases hxK : x ∈ tsupport K
    · exact (hβ x hxK).trans (le_max_left _ _)
    · rw [eq_zero_of_notMem_tsupport_of_eq_sum_fderiv hg hx hxK, norm_zero]
      exact le_max_right _ _

/-- *A compactly supported antisymmetric part of the principal coefficient is a drift*, on all of
$`H^1(\Omega)`. Let {lean}`K` be a matrix field with entries smooth on {lean}`Ω`, antisymmetric
values and compact topological support inside {lean}`Ω`, and let {lean}`g` be its row divergence,
$`g_i = \sum_j \partial_j K_{ij}` on {lean}`Ω`. Then
$`\int_\Omega \langle K \nabla u, \nabla v \rangle = \int_\Omega \langle g, \nabla u \rangle v` for
all $`u, v \in H^1(\Omega)`, with no boundary term, since {lean}`K` vanishes near $`\partial\Omega`.
-/
theorem energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hKc : HasCompactSupport K) (hKΩ : tsupport K ⊆ Ω) (u v : W1p mu Ω 2) :
    energyFormH1 K 0 0 u v = energyFormH1 0 g 0 u v := by
  obtain ⟨Λ, β, hKb, hgb⟩ := exists_bounds_of_hasCompactSupport hK hg hKc hKΩ
  -- A cutoff equal to `1` near the support of `K` moves `v` into `H¹₀(Ω)` without changing its jet
  -- where the coefficients live.
  obtain ⟨χ, M, hχ, -, hχ1, hχc, hχΩ, hM, hχM, hgradM⟩ :=
    hKc.isCompact.exists_contDiff_cutoff_with_bounds Ω.isOpen hKΩ
  set w := W1p.contDiffSMul χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v
  have hw : w ∈ w1p0Submodule mu Ω 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hχ hM _ _ hχc hχΩ v
  have hjet : ∀ᵐ x ∂mu.restrict Ω, x ∈ tsupport K → jetField v x = jetField w x := by
    filter_upwards [W1p.value_contDiffSMul_ae hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v,
      W1p.gradient_contDiffSMul_ae hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v]
      with x hv hgr hx
    have h1 : χ =ᶠ[𝓝 x] fun _ ↦ 1 :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds (hχ1 hx)) fun y hy ↦ interior_subset hy
    have hgr0 : ∇ χ x = 0 := by
      rw [gradient, h1.fderiv_eq]
      simp
    rw [jetField_apply, jetField_apply, hv, hgr, h1.eq_of_nhds, hgr0]
    simp
  rw [energyFormH1_eq_of_ae_jetField_eq (a := K) (b := 0) (c := 0)
      (fun x _ hx ↦ ⟨image_eq_zero_of_notMem_tsupport hx, rfl, rfl⟩) hjet,
    energyFormH1_eq_of_ae_jetField_eq (a := 0) (b := g) (c := 0)
      (fun x hxΩ hx ↦ ⟨rfl, eq_zero_of_notMem_tsupport_of_eq_sum_fderiv hg hxΩ hx, rfl⟩) hjet]
  exact energyFormH1_eq_of_transpose_eq_neg
    (fun i j ↦ ((hK i j).of_le (by simp)).locallyLipschitzOn_of_isOpen Ω.isOpen) hKt
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hg) hKb
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hgb) u ⟨w, hw⟩

/-- *Moving a compactly supported antisymmetric part of the principal coefficient into the drift*,
on all of $`H^1(\Omega)`. Adding to the principal coefficient of a bounded coefficient triple
$`(a, b, c)` a matrix field {lean}`K` with entries smooth on {lean}`Ω`, antisymmetric values and
compact topological support inside {lean}`Ω` has the same effect on the energy form on
$`H^1(\Omega) \times H^1(\Omega)` as adding its row divergence {lean}`g` to the drift. -/
theorem energyFormH1_add_eq_of_transpose_eq_neg_of_hasCompactSupport
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hKc : HasCompactSupport K) (hKΩ : tsupport K ⊆ Ω) (u v : W1p mu Ω 2) :
    energyFormH1 (a + K) b c u v = energyFormH1 a (b + g) c u v := by
  obtain ⟨Λ, β, hKb, hgb⟩ := exists_bounds_of_hasCompactSupport hK hg hKc hKΩ
  exact energyFormH1_add_eq_add_drift_of_eq hcoeff
    (fun i j ↦ ((hK i j).of_le (by simp)).locallyLipschitzOn_of_isOpen Ω.isOpen)
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hg) hKb
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hgb)
    (energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport hK hKt hg hKc hKΩ u v)

/-! ### Witnesses in the plane -/

section Plane

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {mu : Measure (EuclideanSpace ℝ (Fin 2))}
  [mu.IsAddHaarMeasure]

/-- In the plane, the constant coefficient $`1 + k J`, with {forward_lean}`J = !![0, -1; 1, 0]` the
rotation by a right angle, has the energy form of the Laplacian on
$`H^1(\Omega) \times H^1_0(\Omega)`: the weak solutions of
$`\operatorname{div}((1 + k(J)) \nabla u) = f` and of $`\Delta u = f` coincide. -/
theorem energyFormH1_one_add_const_smul_skew (k : ℝ) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 (fun _ ↦ 1 + k • !![0, -1; 1, 0]) 0 0 u v = energyFormH1 1 0 0 u v := by
  refine energyFormH1_add_const_eq_of_transpose_eq_neg (a := 1)
    (memLp_energyIntegrand_const_zero_zero 1) ?_ u v
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In the plane, the variable coefficient $`1 + x_0 J`, with {forward_lean}`J = !![0, -1; 1, 0]`,
satisfies $`\xi \cdot (1 + x_0 J) \xi = \|\xi\|^2`, but on a bounded open set its energy form on
$`H^1(\Omega) \times H^1_0(\Omega)` is that of $`-\Delta u + \partial_1 u`: the Laplacian with the
constant drift $`e_1`. -/
theorem energyFormH1_one_add_coord_smul_skew
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u : W1p mu Ω 2)
    (v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 u v =
      energyFormH1 1 (fun _ ↦ EuclideanSpace.single 1 1) 0 u v := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  have hcoord : ∀ (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
    fun y i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h := energyFormH1_add_eq_of_transpose_eq_neg (a := 1) (b := 0) (c := 0)
    (K := fun x ↦ x 0 • !![0, -1; 1, 0]) (g := fun _ ↦ EuclideanSpace.single 1 1)
    (memLp_energyIntegrand_const_zero_zero 1) (fun i j ↦ ?_) (fun x _ ↦ ?_)
    (ae_of_all _ fun x i ↦ ?_) (Λ := 2 * R) (β := 1) (fun x hx ↦ ?_)
    (ae_of_all _ fun _ ↦ by simp) u v
  · rwa [zero_add] at h
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      contDiff_const).locallyLipschitz.locallyLipschitzOn
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp [((hcoord x 0).mul_const _).fderiv]
  · have h0 : |x 0| ≤ R := (PiLp.norm_apply_le x 0).trans (by simpa using hR hx)
    have hsum : ∑ i, ∑ j, |(x 0 • !![(0 : ℝ), -1; 1, 0]) i j| = 2 * |x 0| := by
      simp [Fin.sum_univ_two, two_mul]
    refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
    rw [hsum]
    linarith

/-- On $`H^1_0(\Omega)` the antisymmetric part of the energy form of $`1 + x_0 J` is twice its drift
$`\partial_1`: $`B(u, v) - B(v, u) = -2 \int_\Omega (\partial_1 v) u`. The Dirichlet part of the
form is symmetric, and the drift form of the constant field $`e_1` is antisymmetric on
$`H^1_0(\Omega)`. -/
private theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (u : W1p mu Ω 2) (v : W1p mu Ω 2) -
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (v : W1p mu Ω 2) (u : W1p mu Ω 2) =
      -2 * energyFormH1 0 (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0
        (v : W1p mu Ω 2) (u : W1p mu Ω 2) := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hD : MemLp (fun x ↦ energyIntegrand
      ((0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) x) ((fun _ ↦ e) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤ (mu.restrict Ω) := by
    simpa using memLp_top_const (μ := mu.restrict Ω) (energyIntegrand 0 e 0)
  -- The form is that of `-Δ + ∂₁`, split into its Dirichlet part and its drift part.
  have hsplit (f g : W1p0 mu Ω 2) :
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (f : W1p mu Ω 2) (g : W1p mu Ω 2) =
        energyFormH1 1 0 0 (f : W1p mu Ω 2) (g : W1p mu Ω 2) +
          energyFormH1 0 (fun _ ↦ e) 0 (f : W1p mu Ω 2) (g : W1p mu Ω 2) := by
    have h := energyFormH1_add (a := 1) (b := 0) (c := 0) (a' := 0) (b' := fun _ ↦ e) (c' := 0)
      (memLp_energyIntegrand_const_zero_zero 1) hD (f : W1p mu Ω 2) (g : W1p mu Ω 2)
    simp only [add_zero, zero_add] at h
    rw [← h]
    exact energyFormH1_one_add_coord_smul_skew hΩ _ g
  rw [hsplit, hsplit, energyFormH1_comm_of_isSymm_ae (a := 1)
    (.of_forall fun _ ↦ Matrix.isSymm_one) (u : W1p mu Ω 2),
    energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule e u.property (v : W1p mu Ω 2)]
  ring

/-- *The antisymmetric part of the energy form of $`1 + x_0 J`.* On a bounded open set of the plane,
for $`u, v \in H^1_0(\Omega)`, the energy form $`B` of the variable coefficient $`1 + x_0 J`, with
{forward_lean}`J = !![0, -1; 1, 0]`, satisfies

$`B(u, v) - B(v, u) = -2 \int_\Omega u \, \partial_1 v`.

So $`B` is symmetric only up to twice the drift $`\partial_1` of its operator
$`-\Delta u + \partial_1 u` ({name}`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew`), although
$`\xi \cdot (1 + x_0 J) \xi = \|\xi\|^2`. -/
theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_setIntegral
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (u : W1p mu Ω 2) (v : W1p mu Ω 2) -
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (v : W1p mu Ω 2) (u : W1p mu Ω 2) =
      -2 * ∫ x in Ω, W1p.value (u : W1p mu Ω 2) x * W1p.gradient (v : W1p mu Ω 2) x 1 ∂mu := by
  rw [energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift hΩ,
    energyFormH1_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply,
    EuclideanSpace.inner_single_left, mul_comm]

/-- On a bounded open set of the plane, the variable coefficient $`1 + x_0 J` gives a form whose
antisymmetric part is twice the drift $`\partial_1`: for a test function {lean}`ψ` and its
derivative $`\partial_1 \psi` along $`e_1`,
$`B(\psi, \partial_1 \psi) - B(\partial_1 \psi, \psi) = 2 \int_\Omega (\partial_1 \psi)^2`. -/
theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (W1p.ofTestFunctionₗ mu Ω 2 ψ)
        (W1p.ofTestFunctionₗ mu Ω 2 (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} ψ)) -
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0
        (W1p.ofTestFunctionₗ mu Ω 2 (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} ψ))
        (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      2 * ∫ x in Ω, (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} ψ) x ^ 2 ∂mu := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine (energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift hΩ
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} ψ)⟩).trans ?_
  -- Moving the drift back from `∂₁ψ` onto `ψ` gives `2 ∫ (∂₁ψ) ∂₁ψ`.
  rw [energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule e
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} ψ)),
    energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ]
  simp only [← sq]
  ring

/-- *The witness $`(\psi, x_1 \psi)` for the nonsymmetry of the energy form of $`1 + x_0 J`.* On a
bounded open set of the plane, for a test function {lean}`ψ` and the test function $`x_1 \psi`, the
energy form $`B` of the variable coefficient $`1 + x_0 J` satisfies
$`B(\psi, x_1 \psi) - B(x_1 \psi, \psi) = -\int_{\Omega} \psi^2`, which is negative for
$`\psi \ne 0` ({name}`TestFunction.setIntegral_norm_sq_pos`). -/
theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (W1p.ofTestFunctionₗ mu Ω 2 ψ)
        (W1p.ofTestFunctionₗ mu Ω 2
          (smulLeftCLM Ω ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ψ)) -
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0
        (W1p.ofTestFunctionₗ mu Ω 2
          (smulLeftCLM Ω ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ψ))
        (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      -∫ x in Ω, ψ x ^ 2 ∂mu := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  set φ := smulLeftCLM Ω ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ψ
  have hx : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hφ (x : EuclideanSpace ℝ (Fin 2)) : φ x = x 1 * ψ x := by
    simp [φ, smulLeftCLM_apply_apply hx]
  -- The product rule `∂₁(x₁ ψ) = ψ + x₁ ∂₁ψ`.
  have hdφ (x : EuclideanSpace ℝ (Fin 2)) : (∂_{e} φ) x = x 1 * (∂_{e} ψ) x + ψ x := by
    have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x =
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.fderiv
    simp [φ, e, lineDerivOp_smulLeftCLM_apply hx, hd]
  have hint (f g : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ f x * g x) (mu.restrict Ω) :=
    ((f.continuous.mul g.continuous).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_left).restrict
  -- With `A = ∫ (∂₁(x₁ ψ)) ψ`, the drift is antisymmetric, `A = -∫ (∂₁ψ) x₁ ψ`, so that
  -- `2 A = ∫ ψ²`, and the antisymmetric part of the form is `-2 A`.
  have hanti := energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule (mu := mu) e
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ) (W1p.ofTestFunctionₗ mu Ω 2 ψ)
  rw [energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ,
    energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ] at hanti
  have htwo : 2 * ∫ x in Ω, (∂_{e} φ) x * ψ x ∂mu = ∫ x in Ω, ψ x ^ 2 ∂mu := by
    rw [two_mul]
    nth_rw 2 [hanti]
    rw [← sub_eq_add_neg, ← integral_sub (hint _ _) (hint _ _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hdφ, hφ]
    ring
  refine (energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift hΩ
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans ?_
  rw [energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ, ← htwo]
  ring

/-- *The coefficient $`1 + x_0 J` gives a nonsymmetric form.* On a nonempty bounded open set of the
plane, the energy form of the variable coefficient $`1 + x_0 J` is not symmetric on
$`H^1_0(\Omega)`, although $`\xi \cdot (1 + x_0 J) \xi = \|\xi\|^2` everywhere: the quadratic form
of a coefficient does not determine the symmetry of its energy form. -/
theorem exists_energyFormH1_one_add_coord_smul_skew_ne
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ∃ u v : W1p0 mu Ω 2,
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (u : W1p mu Ω 2) (v : W1p mu Ω 2) ≠
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (v : W1p mu Ω 2) (u : W1p mu Ω 2) := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  -- A nonzero test function `ψ` on `Ω`; its derivative `∂₁ψ` is nonzero too.
  obtain ⟨ψ, -, -, hψ⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (μ := mu) Ω.isOpen
    hne subset_rfl
  have hψ' : ∂_{e} ψ ≠ 0 :=
    (lineDerivOp_eq_zero_iff (by simp [e])).not.2 fun h ↦ by simp [h] at hψ
  refine ⟨⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩,
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} ψ)⟩, fun h ↦ ?_⟩
  have hsub := energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq (mu := mu) hΩ ψ
  rw [h, sub_self] at hsub
  have hpos := setIntegral_norm_sq_pos (μ := mu) hψ'
  simp only [Real.norm_eq_abs, sq_abs] at hpos
  linarith

/-- The function $`\exp x_1` is the plane wave $`\exp \langle e_1, \cdot \rangle`. -/
private theorem exp_coord_one_eq :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)) =
      fun x ↦ Real.exp ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ := by
  funext x
  simp [EuclideanSpace.inner_single_left]

/-- The derivative of $`\exp x_1` is $`v \mapsto \exp x_1 \cdot v_1`. -/
private theorem fderiv_exp_coord_one_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)) x v = Real.exp (x 1) * v 1 := by
  simp [exp_coord_one_eq, fderiv_comp_inner, EuclideanSpace.inner_single_left, mul_comm]

/-- On a bounded open set of the plane, a function $`u \in H^1(\Omega)` represented by $`\exp x_1`
has Dirichlet form $`\int_{\Omega} \nabla u \cdot \nabla v = -\int_{\Omega} \exp x_1 v` against
every $`v \in H^1_0(\Omega)`, since $`\Delta \exp x_1 = \exp x_1`. -/
private theorem energyFormH1_one_zero_zero_eq_setIntegral_neg_exp_mul
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {u : W1p mu Ω 2}
    (hu : W1p.value u =ᵐ[mu.restrict Ω] fun x ↦ Real.exp (x 1)) (v : W1p0 mu Ω 2) :
    energyFormH1 1 0 0 u (v : W1p mu Ω 2) =
      ∫ x in Ω, -Real.exp (x 1) * W1p.value (v : W1p mu Ω 2) x ∂mu := by
  have hΔ : Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)) = fun x ↦ Real.exp (x 1) := by
    funext x
    simp [exp_coord_one_eq, laplacian_comp_inner, EuclideanSpace.inner_single_left]
  have hw : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1) := by fun_prop
  have h := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul hw.contDiffOn hu ?_ v
  · rwa [hΔ] at h
  rw [hΔ]
  exact (hw.continuous.continuousOn.mono subset_closure).memLp_restrict_of_subset_isCompact
    hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2

/-- *A solution of the drifted equation of $`1 + x_0 J`.* On a bounded open set of the plane, a
function $`u \in H^1(\Omega)` represented by $`\exp x_1` is a weak solution of
$`\operatorname{div}((1 + x_0(J)) \nabla u) = 0`, that is of $`\Delta u - \partial_1 u = 0`, since
$`\Delta \exp x_1 = \partial_1 \exp x_1 = \exp x_1`. -/
theorem energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {u : W1p mu Ω 2}
    (hu : W1p.value u =ᵐ[mu.restrict Ω] fun x ↦ Real.exp (x 1)) (v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 u (v : W1p mu Ω 2) = 0 := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hD : MemLp (fun x ↦ energyIntegrand
      ((0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) x) ((fun _ ↦ e) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤ (mu.restrict Ω) := by
    simpa using memLp_top_const (μ := mu.restrict Ω) (energyIntegrand 0 e 0)
  -- The form is that of `-Δ + ∂₁`: split it into the Dirichlet part and the drift part.
  have hsplit := energyFormH1_add (a := 1) (b := 0) (c := 0) (a' := 0) (b' := fun _ ↦ e)
    (c' := 0) (memLp_energyIntegrand_const_zero_zero 1) hD u v
  simp only [add_zero, zero_add] at hsplit
  -- The drift part is `∫_Ω ∂₁u v = ∫_Ω exp x₁ v`.
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u
    ((by fun_prop : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)).contDiffOn) hu
  have hdrift : energyFormH1 0 (fun _ ↦ e) 0 u (v : W1p mu Ω 2) =
      ∫ x in Ω, Real.exp (x 1) * W1p.value (v : W1p mu Ω 2) x ∂mu := by
    rw [energyFormH1_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with x hx
    simp [energyIntegrand_apply, jetField_apply, driftForm_apply, hx, real_inner_comm _ e,
      inner_gradient_left, fderiv_exp_coord_one_apply, e]
  rw [energyFormH1_one_add_coord_smul_skew hΩ, hsplit, hdrift,
    energyFormH1_one_zero_zero_eq_setIntegral_neg_exp_mul hΩ hu]
  simp only [neg_mul, integral_neg, neg_add_cancel]

/-- *$`1 + x_0 J` and the Laplacian have different weak solutions.* On a nonempty bounded open set
of the plane, a function $`u \in H^1(\Omega)` represented by $`\exp x_1`, which solves
$`\operatorname{div}((1 + x_0(J)) \nabla u) = 0` weakly
({name}`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp`), is not a weak
solution of $`\Delta u = 0`. -/
theorem exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) {u : W1p mu Ω 2}
    (hu : W1p.value u =ᵐ[mu.restrict Ω] fun x ↦ Real.exp (x 1)) :
    ∃ v : W1p0 mu Ω 2, energyFormH1 1 0 0 u (v : W1p mu Ω 2) ≠ 0 := by
  -- Test against a nonnegative `ψ` with `∫ ψ = 1`; on `Ω ⊆ B(0, R)`, `exp x₁ ≥ exp (-R)`.
  obtain ⟨ψ, -, hψ0, hψ⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (μ := mu)
    Ω.isOpen hne subset_rfl
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  refine ⟨⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩, fun h ↦ ?_⟩
  rw [energyFormH1_one_zero_zero_eq_setIntegral_neg_exp_mul hΩ hu] at h
  have hψΩ : ∫ x in Ω, ψ x ∂mu = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (ψ.tsupport_subset hx'), hψ]
  have hv := W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ
  have hint : IntegrableOn (fun x ↦ Real.exp (x 1) * ψ x) Ω mu :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)).mul
      ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left |>.integrableOn
  have hle : Real.exp (-R) * ∫ x in Ω, ψ x ∂mu ≤
      ∫ x in Ω, Real.exp (x 1) * W1p.value (W1p.ofTestFunctionₗ mu Ω 2 ψ) x ∂mu := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on_ae
      ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).integrableOn.const_mul _)
      (hint.congr_fun_ae (hv.mono fun x hx ↦ by simp only [hx])) Ω.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hv] with x hx hxΩ
    rw [hx hxΩ]
    have hx1 : -R ≤ x 1 := (abs_le.1 ((PiLp.norm_apply_le x 1).trans
      (mem_closedBall_zero_iff.1 (hR hxΩ)))).1
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx1) (hψ0 x)
  have hpos : 0 < ∫ x in Ω, Real.exp (x 1) * W1p.value (W1p.ofTestFunctionₗ mu Ω 2 ψ) x ∂mu :=
    lt_of_lt_of_le (by rw [hψΩ, mul_one]; positivity) hle
  simp only [neg_mul, integral_neg, neg_eq_zero] at h
  exact hpos.ne' h

/-- *$`1 + x_0 J` and the Laplacian have different weak solutions.* On a nonempty bounded open set
of the plane, the function $`\exp x_1` lies in $`H^1(\Omega)`, solves
$`\operatorname{div}((1 + x_0(J)) \nabla u) = 0` weakly, and does not solve $`\Delta u = 0` weakly,
although $`\xi \cdot (1 + x_0 J) \xi = \|\xi\|^2` is the quadratic form of the Laplacian. -/
theorem exists_forall_energyFormH1_one_add_coord_smul_skew_eq_zero_and_exists_ne_zero
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ∃ u : W1p mu Ω 2, W1p.value u =ᵐ[mu.restrict Ω] (fun x ↦ Real.exp (x 1)) ∧
      (∀ v : W1p0 mu Ω 2,
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 u (v : W1p mu Ω 2) = 0) ∧
      ∃ v : W1p0 mu Ω 2, energyFormH1 1 0 0 u (v : W1p mu Ω 2) ≠ 0 := by
  obtain ⟨u, hu, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := mu)
    (p := 2) isOpen_univ
    (by fun_prop : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)).contDiffOn
    hΩ.isCompact_closure subset_closure (subset_univ _)
  exact ⟨u, hu, energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp hΩ hu,
    exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp hΩ hne hu⟩

end Plane

end PDE

end TauCeti
