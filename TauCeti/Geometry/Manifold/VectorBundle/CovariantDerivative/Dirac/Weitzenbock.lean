/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weitzenböck formula for the square of a Dirac operator

Let $`V` be a vector bundle over a Riemannian manifold $`M`, with a smooth connection $`\nabla` and
a Clifford multiplication $`c(x) : T_x M \to \operatorname{End}(V(x))`, and let $`\nabla^{T}` be a
connection on the tangent bundle. The Dirac operator $`D \sigma = \sum_i c(e_i) \nabla_{e_i} \sigma`
is {name}`CovariantDerivative.diracOperator`. Assume that $`\nabla^{T}` is compatible with the
metric on all of $`M`, and, at a point $`x`, that $`c` is differentiable and compatible with the two
connections: for smooth vector fields $`v` and smooth sections $`s`, the section $`c(v) s` is
differentiable at $`x` and $`\nabla_w (c(v) s) = c(\nabla^{T}_w v) s + c(v) \nabla_w s`.

Then the covariant derivative of $`D \sigma` at $`x` is the Clifford contraction of the second
covariant derivative
$`\nabla^2\sigma(u, v) = \nabla_u \nabla_v \sigma - \nabla_{\nabla^{T}_u v} \sigma`
({name}`CovariantDerivative.secondCovariantDerivative`) in its second slot:

$`\nabla_w (D \sigma) = \sum_i c(e_i) \nabla^2\sigma(w, e_i)`

({forward}`CovariantDerivative.covariantDerivative_diracOperator_apply`), for every orthonormal
basis $`e_i` of $`T_x M`. If moreover the torsion of $`\nabla^{T}` vanishes at $`x` (for instance,
$`\nabla^{T}` is the Levi-Civita connection) and $`c` satisfies the Clifford relation
$`c(v)^2 = -\langle v, v \rangle` at $`x`, then splitting
$`\sum_k \sum_i c(e_k) c(e_i) \nabla^2\sigma(e_k, e_i)` into its symmetric and antisymmetric parts
gives the *Weitzenböck formula* (the general Bochner–Lichnerowicz–Weitzenböck square formula)

$`D (D \sigma) = \nabla^*\nabla \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma`

({forward}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add`), where
$`\nabla^*\nabla` is the rough Laplacian {name}`CovariantDerivative.roughLaplacian` and $`R` is the
curvature of $`\nabla`. The symmetric part is the negative trace of $`\nabla^2\sigma` because
$`c(e_k) c(e_i) + c(e_i) c(e_k) = -2 \delta_{ki}`, and the antisymmetric part is the curvature by
the Ricci identity ({name}`CovariantDerivative.secondCovariantDerivative_sub_swap`). Since
$`c(e_j) c(e_i) R(e_j, e_i) = c(e_i) c(e_j) R(e_i, e_j)` for $`i \ne j` and the diagonal terms
vanish, the curvature term is the sum $`\sum_{i < j} c(e_i) c(e_j) R(e_i, e_j) \sigma` over
unordered pairs
({forward}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_sum_lt`).

A section with $`D \sigma = 0` near $`x` therefore satisfies
$`\nabla^*\nabla \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma = 0` at $`x`
({forward}`CovariantDerivative.roughLaplacian_add_eq_zero_of_diracOperator_eq_zero`). For a metric
connection $`\nabla` and the Levi-Civita connection $`\nabla^{T}`, pairing with $`\sigma` and using
$`\Delta |\sigma|^2 = 2 \sum_i |\nabla_{e_i} \sigma|^2 - 2 \langle \nabla^*\nabla \sigma, \sigma \rangle`
({name}`CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq`) gives the Bochner identity

$`\Delta |\sigma|^2 / 2 = \sum_i |\nabla_{e_i} \sigma|^2 + \langle (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma, \sigma \rangle`

(in the namespace {name}`CovariantDerivative.IsMetricCompatible`,
{forward (full := CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero)}`laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero`),
the pointwise identity to which the maximum principle is applied to bound $`|\sigma|`.

This is the formula for the Dirac operator induced by the connection: adding a term of order zero to
$`D` changes its square by terms of order one and zero which do not have this form. Its curvature
term is the one computed by the Lichnerowicz formula
$`D^2 = \nabla^*\nabla + \operatorname{Scal} / 4` of a spin manifold, where the curvature of the
spin connection contracts to $`\operatorname{Scal} / 4`
({name (scope := "TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Clifford")}`TauCeti.FourTensor.sum_sum_inv_two_smul_ι_mul_ι_mul_inv_four_smul_sum_sum_smul_ι_mul_ι`),
and by the Weitzenböck formula
$`D_A^2 = \nabla_A^*\nabla_A + \operatorname{Scal} / 4 + c(F_A^+) / 2` of Seiberg–Witten theory,
where the curvature of the twisting line contributes the last term. Those computations of the
curvature of an actual spinor bundle are not made here.

The same formula holds in an orthonormal frame $`e_i` near $`x` whose covariant derivatives vanish
at $`x`, such as a geodesic frame: there the Clifford multiplications $`c(e_i)` pass through
$`\nabla` at $`x`, and $`D^2 \sigma = \sum_i \sum_j c(e_i) c(e_j) \nabla^2\sigma(e_i, e_j)` at $`x`
({forward}`CovariantDerivative.diracOperator_diracOperator_eq_sum_sum_secondCovariantDerivative`,
{forward}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_of_frame`).

## Main results

* {forward}`CovariantDerivative.mdifferentiableAt_diracOperator`: $`D \sigma` is differentiable
  where $`c` is.
* {forward}`CovariantDerivative.covariantDerivative_diracOperator_apply`:
  $`\nabla_w (D \sigma) = \sum_i c(e_i) \nabla^2\sigma(w, e_i)`.
* {forward}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add`: the Weitzenböck
  formula, in every orthonormal basis.
* {forward}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_sum_lt`: the same,
  with the curvature term summed over pairs $`i < j`.
* {forward}`CovariantDerivative.roughLaplacian_add_eq_zero_of_diracOperator_eq_zero`: a section with
  $`D \sigma = 0` near $`x` satisfies
  $`\nabla^*\nabla \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma = 0` at $`x`.
* {forward (full := CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero)}`IsMetricCompatible.laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero`,
  in the namespace {name}`CovariantDerivative`: for such a section and a metric connection, the
  Bochner identity
  $`\Delta |\sigma|^2 / 2 = \sum_i |\nabla_{e_i} \sigma|^2 + \langle (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma, \sigma \rangle`.
* {forward}`CovariantDerivative.diracOperator_diracOperator_eq_sum_sum_secondCovariantDerivative`:
  $`D^2 \sigma = \sum_i \sum_j c(e_i) c(e_j) \nabla^2\sigma(e_i, e_j)` in an orthonormal frame
  parallel at the point.
* {forward}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_of_frame`: the
  Weitzenböck formula in such a frame, for any connection on the tangent bundle whose torsion
  vanishes at the point.

## Proof

Choose smooth vector fields $`Y_i` that form an orthonormal basis of each tangent space near $`x`
({name}`TauCeti.exists_nhds_orthonormal_sections`). Near $`x`,
$`D \sigma = \sum_i c(Y_i) \nabla_{Y_i} \sigma`, so the compatibility of $`c` gives
$`\nabla_w (D \sigma) = \sum_i c(Y_i) \nabla^2\sigma(w, Y_i) + \sum_i (c(\nabla^{T}_w Y_i) \nabla_{Y_i} \sigma + c(Y_i) \nabla_{\nabla^{T}_w Y_i} \sigma)`.
Writing $`\nabla^{T}_w Y_i = \sum_j a_{ij} Y_j`, the last sum is
$`\sum_{ij} a_{ij} (c(Y_j) \nabla_{Y_i} \sigma + c(Y_i) \nabla_{Y_j} \sigma)`: the coefficients are
skew-symmetric because $`\nabla^{T}` is metric and the frame is orthonormal, while the bracket is
symmetric, so the sum vanishes.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, Theorem 8.2.
* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_, 2nd ed., World Scientific, 2007,
  Theorem 12.1.67.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  (cov : _root_.CovariantDerivative I F V)
  (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
  {σ : Π y : M, V y}

section ParallelFrame

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- *The square of the Dirac operator in a frame parallel at a point.* Let $`e_1, \ldots, e_k` be
smooth vector fields forming an orthonormal frame near {lean}`x`, with vanishing covariant
derivatives $`\nabla^{T} e_i = 0` at {lean}`x`. Suppose that each $`c(e_i)` is parallel at {lean}`x`
on the section $`\nabla_{e_i} \sigma`, and that the sections $`c(e_i) \nabla_{e_i} \sigma` are
differentiable at {lean}`x`. Then for a smooth section {lean}`σ`,

$`D (D \sigma) = \sum_i \sum_j c(e_i) c(e_j) \nabla^2\sigma(e_i, e_j)`

at {lean}`x`, where $`\nabla^2\sigma` is the second covariant derivative for $`\nabla` and
$`\nabla^{T}`. -/
theorem diracOperator_diracOperator_eq_sum_sum_secondCovariantDerivative
    (hσ : CMDiff ∞ (T% σ)) {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y)
    (he : ∀ i, CMDiff ∞ (T% (e i))) {x : M}
    (hframe : ∀ᶠ y in 𝓝 x, ∃ b : OrthonormalBasis ι ℝ (TangentSpace I y), ∀ i, b i = e i y)
    (hpar : ∀ i, covT (e i) x = 0)
    (hc : ∀ i u, cov (fun y ↦ c y (e i y) (cov σ y (e i y))) x u =
      c x (e i x) (cov (fun y ↦ cov σ y (e i y)) x u))
    (hdiff : ∀ i, MDiffAt (T% (fun y ↦ c y (e i y) (cov σ y (e i y)))) x) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      ∑ i, ∑ j, c x (e i x) (c x (e j x)
        (cov.secondCovariantDerivative covT σ x (e i x) (e j x))) := by
  -- Near `x` the Dirac operator of `σ` is the frame sum `∑ⱼ c(eⱼ) ∇_{eⱼ} σ`.
  set S : ι → Π y : M, V y := fun j y ↦ c y (e j y) (cov σ y (e j y)) with hS
  have hsum : ∀ᶠ y in 𝓝 x, cov.diracOperator c σ y = (∑ j, S j) y := by
    filter_upwards [hframe] with y ⟨b, hb⟩
    rw [diracOperator_eq_sum cov c σ y b, Finset.sum_apply]
    simp only [hb, hS]
  have hsumdiff : MDiffAt (T% (∑ j, S j)) x := by
    simpa [Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ) fun j _ ↦ hdiff j
  have hDdiff : MDiffAt (T% (cov.diracOperator c σ)) x :=
    hsumdiff.congr_of_eventuallyEq (hsum.mono fun y hy ↦ by simp only [hy])
  -- At `x`, `∇_u (c(eⱼ) ∇_{eⱼ} σ) = c(eⱼ) ∇²σ(u, eⱼ)`, since `∇ᵀ eⱼ = 0` there.
  have hsecond (j : ι) (u : TangentSpace I x) :
      cov.secondCovariantDerivative covT σ x u (e j x) =
        cov (fun y ↦ cov σ y (e j y)) x u := by
    simp [secondCovariantDerivative_apply cov covT hσ x (he j) u, hpar j]
  obtain ⟨b, hb⟩ := hframe.self_of_nhds
  rw [diracOperator_eq_sum cov c _ x b,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hDdiff hsumdiff univ_mem hsum,
    cov.isCovariantDerivativeOnUniv.sum fun j _ ↦ hdiff j]
  simp only [hb, FunLike.coe_sum, Finset.sum_apply, map_sum, hc, hsecond]

/-- The Clifford contraction of the second covariant derivative in an orthonormal basis $`e_i` of
$`T_x M`: if the torsion of $`\nabla^{T}` vanishes at {lean}`x` and
$`c(v)^2 = -\langle v, v \rangle` at {lean}`x`, then
$`\sum_i \sum_j c(e_i) c(e_j) \nabla^2\sigma(e_i, e_j) = \nabla^*\nabla \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma`.
The symmetric part is the negative trace by the Clifford relation, the antisymmetric part the
curvature by the Ricci identity. -/
private theorem sum_sum_secondCovariantDerivative_eq (hσ : CMDiff ∞ (T% σ)) {x : M}
    (htor : covT.torsion x = 0)
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ∑ j, c x (b i) (c x (b j) (cov.secondCovariantDerivative covT σ x (b i) (b j))) =
      cov.roughLaplacian covT σ x +
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) := by
  classical
  rw [cov.roughLaplacian_eq_sum covT σ x b]
  -- The antisymmetric part of `∇²σ` is the curvature, by the Ricci identity.
  have hric (u v : TangentSpace I x) : cov.secondCovariantDerivative covT σ x u v -
      cov.secondCovariantDerivative covT σ x v u = cov.curvatureTensor x u v (σ x) :=
    cov.secondCovariantDerivative_sub_swap_of_torsion_eq_zero covT htor hσ u v
  -- The Clifford multiplications by the basis vectors satisfy the Clifford relations.
  have hγ (i j : ι) (s : V x) : c x (b i) (c x (b j) s) + c x (b j) (c x (b i) s) =
      if i = j then -(2 • s) else 0 := by
    rw [(c x).apply_apply_add_swap_eq_neg_two_inner hcl, b.inner_eq_ite]
    split_ifs <;> simp [two_smul]
  -- The symmetric part contracts to the trace, the antisymmetric part to the curvature.
  have h := TauCeti.two_nsmul_sum_sum_apply_apply_eq (fun i ↦ c x (b i)) hγ
    (fun i j ↦ cov.secondCovariantDerivative covT σ x (b i) (b j))
  simp only [hric, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat] at h
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [← inv_smul_smul₀ h2 (∑ i, ∑ j, _), h, smul_add, smul_neg, inv_smul_smul₀ h2]

/-- *The Weitzenböck formula in a frame parallel at a point.* Let $`\nabla^{T}` be a connection on
the tangent bundle whose torsion vanishes at {lean}`x`, and $`e_1, \ldots, e_k` smooth vector fields
forming an orthonormal frame near {lean}`x`, with $`\nabla^{T} e_i = 0` at {lean}`x`. Suppose that
Clifford multiplication satisfies the Clifford relation $`c(v)^2 = -\langle v, v \rangle` at
{lean}`x`, that each $`c(e_i)` is parallel at {lean}`x` on the section $`\nabla_{e_i} \sigma`, and
that the sections $`c(e_i) \nabla_{e_i} \sigma` are differentiable at {lean}`x`. Then for a smooth
section {lean}`σ`,

$`D (D \sigma) = \nabla^*\nabla \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma`

at {lean}`x`, where $`\nabla^*\nabla` is the rough Laplacian and $`R` the curvature of $`\nabla`. -/
theorem diracOperator_diracOperator_eq_roughLaplacian_add_of_frame
    (hσ : CMDiff ∞ (T% σ)) {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y)
    (he : ∀ i, CMDiff ∞ (T% (e i))) {x : M} (htor : covT.torsion x = 0)
    (hframe : ∀ᶠ y in 𝓝 x, ∃ b : OrthonormalBasis ι ℝ (TangentSpace I y), ∀ i, b i = e i y)
    (hpar : ∀ i, covT (e i) x = 0)
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hc : ∀ i u, cov (fun y ↦ c y (e i y) (cov σ y (e i y))) x u =
      c x (e i x) (cov (fun y ↦ cov σ y (e i y)) x u))
    (hdiff : ∀ i, MDiffAt (T% (fun y ↦ c y (e i y) (cov σ y (e i y)))) x) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      cov.roughLaplacian covT σ x +
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (e i x) (c x (e j x)
          (cov.curvatureTensor x (e i x) (e j x) (σ x))) := by
  obtain ⟨b, hb⟩ := hframe.self_of_nhds
  rw [diracOperator_diracOperator_eq_sum_sum_secondCovariantDerivative cov c covT hσ e he hframe
    hpar hc hdiff]
  simp only [← hb]
  exact sum_sum_secondCovariantDerivative_eq cov c covT hσ htor hcl b

end ParallelFrame

variable {x : M}

section Frame

variable [VectorBundle ℝ F V] [IsManifold I ∞ M] [ContMDiffCovariantDerivative cov ∞]
  (hσ : CMDiff ∞ (T% σ))
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
include hσ hcd

/-- The terms $`c(Y_i) \nabla_{Y_i} \sigma` of the Dirac operator in a smooth frame are
differentiable. -/
private theorem mdifferentiableAt_sum_frame {ι : Type*} [Fintype ι]
    {Y : ι → Π y : M, TangentSpace I y} (hYs : ∀ i, CMDiff ∞ (T% (Y i))) :
    MDiffAt (T% (∑ i, fun y : M ↦ c y (Y i y) (cov σ y (Y i y)))) x := by
  have hσ' : CMDiff (∞ + 1) (T% σ) := by simpa using hσ
  have h (i : ι) : MDiffAt (T% (fun y : M ↦ c y (Y i y) (cov σ y (Y i y)))) x :=
    hcd (hYs i) (cov.contMDiff_apply (hYs i) hσ')
  simpa [Finset.sum_apply] using
    MDifferentiableAt.sum_section (t := fun i (y : M) ↦ c y (Y i y) (cov σ y (Y i y)))
      (s := Finset.univ) fun i _ ↦ h i

end Frame

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- In vector fields $`Y_i` forming an orthonormal basis near {lean}`x`, the Dirac operator is
$`\sum_i c(Y_i) \nabla_{Y_i} \sigma` near {lean}`x`. -/
private theorem eventually_diracOperator_eq {ι : Type*} [Fintype ι]
    {Y : ι → Π y : M, TangentSpace I y}
    (hY : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (Y · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (Y · y))) :
    ∀ᶠ y in 𝓝 x, cov.diracOperator c σ y =
      (∑ i, fun y : M ↦ c y (Y i y) (cov σ y (Y i y))) y := by
  filter_upwards [hY] with y hy
  rw [cov.diracOperator_eq_sum c σ y (OrthonormalBasis.mk hy.1 hy.2), OrthonormalBasis.coe_mk,
    Finset.sum_apply]

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)

include hcovT in
/-- The terms of $`\nabla_w (\sum_i c(Y_i) \nabla_{Y_i} \sigma)` which differentiate the frame
cancel: writing $`\nabla^{T}_w Y_i = \sum_j a_{ij} Y_j`, they are
$`\sum_{ij} a_{ij} (c(Y_j) \nabla_{Y_i} \sigma + c(Y_i) \nabla_{Y_j} \sigma)`, with $`a_{ij}`
skew-symmetric and the bracket symmetric. -/
private theorem sum_frame_eq_zero {ι : Type*} [Fintype ι] {Y : ι → Π y : M, TangentSpace I y}
    (hYs : ∀ i, CMDiff ∞ (T% (Y i)))
    (hY : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (Y · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (Y · y)))
    (w : TangentSpace I x) :
    ∑ i, (c x (covT (Y i) x w) (cov σ x (Y i x)) + c x (Y i x) (cov σ x (covT (Y i) x w))) =
      0 := by
  classical
  set b := OrthonormalBasis.mk hY.self_of_nhds.1 hY.self_of_nhds.2
  have hb (i : ι) : b i = Y i x := by simp [b]
  -- The connection coefficients `aᵢⱼ = ⟪Yⱼ, ∇ᵀ_w Yᵢ⟫` of the orthonormal frame.
  set a : ι → ι → ℝ := fun i j ↦ ⟪b j, covT (Y i) x w⟫ with ha_def
  -- They are skew-symmetric, since `Y` is an orthonormal local frame on an open set around `x`.
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hY
  have hs : IsLocalFrameOn I E ∞ Y t :=
    { linearIndependent := fun hy ↦ (ht _ hy).1.linearIndependent
      generating := fun hy ↦ (ht _ hy).2
      contMDiffOn := fun i ↦ (hYs i).contMDiffOn }
  have ha (i j : ι) : a i j = -a j i := by
    simp only [ha_def, hb, ← hs.coeff_eq_inner hxt (ht x hxt).1]
    exact hs.coeff_covariantDerivative_swap (by simp) hto (fun y hy ↦ (ht y hy).1) hcovT x j i w
  have hexp (i : ι) : covT (Y i) x w = ∑ j, a i j • b j := (b.sum_repr' _).symm
  -- Expanding `∇ᵀ_w Yᵢ` in the frame gives a skew-symmetric sum of symmetric terms.
  have hsum : ∑ i, (c x (covT (Y i) x w) (cov σ x (Y i x)) +
      c x (Y i x) (cov σ x (covT (Y i) x w))) =
      ∑ i, ∑ j, a i j • (c x (b j) (cov σ x (b i)) + c x (b i) (cov σ x (b j))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hexp i, ← hb i]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_add, Finset.sum_add_distrib]
  rw [hsum]
  -- A skew-symmetric sum of symmetric terms vanishes.
  refine Finset.sum_sum_eq_zero_of_diag Finset.univ (fun i _ ↦ ?_) fun i _ j _ _ ↦ ?_
  · rw [show a i i = 0 by linarith [ha i i], zero_smul]
  · rw [ha j i]
    module

variable [T2Space M]

variable [VectorBundle ℝ F V] [ContMDiffCovariantDerivative cov ∞]
  (hσ : CMDiff ∞ (T% σ))
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
include hσ hcd

/-- *The Dirac operator of a smooth section is differentiable* wherever the Clifford
multiplication is: if $`c(v) s` is differentiable at {lean}`x` for all smooth vector fields $`v` and
smooth sections $`s`, then so is $`D \sigma` for every smooth section {lean}`σ`. -/
theorem mdifferentiableAt_diracOperator : MDiffAt (T% (cov.diracOperator c σ)) x := by
  obtain ⟨N, hN, -, Y, hY⟩ := TauCeti.exists_nhds_orthonormal_sections (I := I) (F := E)
    (V := fun y : M ↦ TangentSpace I y) (n := ∞) x
  refine (mdifferentiableAt_sum_frame cov c hσ hcd fun i ↦ (Y i).contMDiff).congr_of_eventuallyEq ?_
  filter_upwards [eventually_diracOperator_eq cov c (Filter.eventually_of_mem hN hY)] with y hy
  rw [hy]

variable (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (covT v x w) (s x) + c x (v x) (cov s x w))
include hcovT hcomp

/-- In vector fields $`Y_i` forming an orthonormal basis near {lean}`x`,
$`\nabla_w (\sum_i c(Y_i) \nabla_{Y_i} \sigma) = \sum_i c(Y_i) \nabla^2\sigma(w, Y_i)` at {lean}`x`.
-/
private theorem covariantDerivative_sum_frame {ι : Type*} [Fintype ι]
    {Y : ι → Π y : M, TangentSpace I y} (hYs : ∀ i, CMDiff ∞ (T% (Y i)))
    (hY : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (Y · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (Y · y)))
    (w : TangentSpace I x) :
    cov (∑ i, fun y : M ↦ c y (Y i y) (cov σ y (Y i y))) x w =
      ∑ i, c x (Y i x) (cov.secondCovariantDerivative covT σ x w (Y i x)) := by
  have hσ' : CMDiff (∞ + 1) (T% σ) := by simpa using hσ
  have hss (i : ι) : CMDiff ∞ (T% (fun y : M ↦ cov σ y (Y i y))) := cov.contMDiff_apply (hYs i) hσ'
  -- `∇_w (∇_{Yᵢ} σ) = ∇²σ(w, Yᵢ) + ∇_{∇ᵀ_w Yᵢ} σ`.
  have h2 (i : ι) : cov (fun y : M ↦ cov σ y (Y i y)) x w =
      cov.secondCovariantDerivative covT σ x w (Y i x) + cov σ x (covT (Y i) x w) := by
    rw [cov.secondCovariantDerivative_apply covT hσ x (hYs i) w, sub_add_cancel]
  rw [cov.isCovariantDerivativeOnUniv.sum fun i _ ↦ hcd (hYs i) (hss i), _root_.sum_apply]
  simp only [hcomp (hYs _) (hss _), h2, map_add]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  convert sum_frame_eq_zero cov c covT hcovT hYs hY w using 2 with i
  abel

/-- *The covariant derivative of the Dirac operator* is the Clifford contraction of the second
covariant derivative in its second slot: for every smooth section {lean}`σ` and every orthonormal
basis $`e_i` of $`T_x M`, $`\nabla_w (D \sigma) = \sum_i c(e_i) \nabla^2\sigma(w, e_i)`. This holds
when $`\nabla^{T}` is metric on all of {lean}`M` and {lean}`c` is differentiable and compatible with
$`\nabla` and $`\nabla^{T}`, $`\nabla_w (c(v) s) = c(\nabla^{T}_w v) s + c(v) \nabla_w s`, at
{lean}`x`. -/
theorem covariantDerivative_diracOperator_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    cov (cov.diracOperator c σ) x w =
      ∑ i, c x (b i) (cov.secondCovariantDerivative covT σ x w (b i)) := by
  obtain ⟨N, hN, -, e, he⟩ := TauCeti.exists_nhds_orthonormal_sections (I := I) (F := E)
    (V := fun y : M ↦ TangentSpace I y) (n := ∞) x
  set Y : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i ↦ e i
  have hYs (i) : CMDiff ∞ (T% (Y i)) := (e i).contMDiff
  have hY : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (Y · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (Y · y)) :=
    Filter.eventually_of_mem hN he
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_diracOperator cov c hσ hcd)
      (mdifferentiableAt_sum_frame cov c hσ hcd hYs) univ_mem
      (eventually_diracOperator_eq cov c hY),
    covariantDerivative_sum_frame cov c covT hcovT hσ hcd hcomp hYs hY w]
  -- Both sums are the contraction of `(p, q) ↦ c(p) ∇²σ(w, q)` with the metric.
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] V x :=
    LinearMap.mk₂ ℝ (fun p q ↦ c x p (cov.secondCovariantDerivative covT σ x w q))
      (fun p p' q ↦ by simp only [map_add, add_apply])
      (fun r p q ↦ by simp only [map_smul, smul_apply])
      (fun p q q' ↦ by simp only [map_add])
      (fun r p q ↦ by simp only [map_smul])
  have hY₀ := hY.self_of_nhds
  calc ∑ i, c x (Y i x) (cov.secondCovariantDerivative covT σ x w (Y i x))
      = LinearMap.BilinMap.metricTrace B := by
        rw [LinearMap.BilinMap.metricTrace_eq_sum B (OrthonormalBasis.mk hY₀.1 hY₀.2)]
        simp [B]
    _ = ∑ i, c x (b i) (cov.secondCovariantDerivative covT σ x w (b i)) := by
        rw [LinearMap.BilinMap.metricTrace_eq_sum B b]
        simp [B]

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] (htor : covT.torsion x = 0)
  (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
include htor hcl

/-- *The Weitzenböck formula for the Dirac operator*, summed over all ordered pairs. Let
$`\nabla^{T}` be metric on all of {lean}`M` with torsion vanishing at {lean}`x` (for instance, the
Levi-Civita connection), and let the Clifford multiplication {lean}`c` satisfy
$`c(v)^2 = -\langle v, v \rangle` at {lean}`x` and be differentiable and compatible with $`\nabla`
and $`\nabla^{T}` there. Then for every smooth section {lean}`σ` and every orthonormal basis $`e_i`
of $`T_x M`,
$`D (D \sigma) = \nabla^*\nabla \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma` at
{lean}`x`, where $`R` is the curvature of $`\nabla`. -/
theorem diracOperator_diracOperator_eq_roughLaplacian_add {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      cov.roughLaplacian covT σ x +
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) := by
  rw [cov.diracOperator_eq_sum c _ x b]
  simp only [covariantDerivative_diracOperator_apply cov c covT hcovT hσ hcd hcomp b, map_sum]
  exact sum_sum_secondCovariantDerivative_eq cov c covT hσ htor hcl b

/-- *The Weitzenböck equation of a solution of the Dirac equation.* Under the hypotheses of
{name}`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add`, if the Dirac operator
$`D \sigma` vanishes near {lean}`x`, then
$`\nabla^*\nabla \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma = 0` at {lean}`x`
for every orthonormal basis $`e_i` of $`T_x M`. -/
theorem roughLaplacian_add_eq_zero_of_diracOperator_eq_zero {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hD : ∀ᶠ y in 𝓝 x, cov.diracOperator c σ y = 0) :
    cov.roughLaplacian covT σ x +
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) =
      0 := by
  rw [← diracOperator_diracOperator_eq_roughLaplacian_add cov c covT hcovT hσ hcd hcomp htor hcl b,
    diracOperator_congr_of_eventuallyEq cov c (mdifferentiableAt_diracOperator cov c hσ hcd)
      (mdifferentiableAt_zeroSection ..) hD]
  exact diracOperator_zero cov c x

/-- *The Weitzenböck formula for the Dirac operator.* Let $`\nabla^{T}` be metric on all of
{lean}`M` with torsion vanishing at {lean}`x` (for instance, the Levi-Civita connection), and let
the Clifford multiplication {lean}`c` satisfy $`c(v)^2 = -\langle v, v \rangle` at {lean}`x` and be
differentiable and compatible with $`\nabla` and $`\nabla^{T}` there. Then for every smooth section
{lean}`σ` and every orthonormal basis $`e_i` of $`T_x M`, indexed by a linear order,
$`D (D \sigma) = \nabla^*\nabla \sigma + \sum_{i < j} c(e_i) c(e_j) R(e_i, e_j) \sigma` at
{lean}`x`, where $`R` is the curvature of $`\nabla`. -/
theorem diracOperator_diracOperator_eq_roughLaplacian_add_sum_lt {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.diracOperator c (cov.diracOperator c σ) x =
      cov.roughLaplacian covT σ x +
        ∑ i, ∑ j with i < j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) := by
  rw [diracOperator_diracOperator_eq_roughLaplacian_add cov c covT hcovT hσ hcd hcomp htor hcl b]
  congr 1
  set f : ι → ι → V x := fun i j ↦ c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x)))
    with hf
  -- `f` vanishes on the diagonal and is symmetric off it.
  have hsymm (i j : ι) (hij : i ≠ j) : f j i = f i j := by
    have h : c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) +
        c x (b j) (c x (b i) (cov.curvatureTensor x (b i) (b j) (σ x))) =
          -(2 * ⟪b i, b j⟫) • cov.curvatureTensor x (b i) (b j) (σ x) :=
      (c x).apply_apply_add_swap_eq_neg_two_inner hcl _ _ _
    simp only [b.inner_eq_ite, hij, ite_false, mul_zero, neg_zero, zero_smul] at h
    simp only [hf, cov.curvatureTensor_antisymm x (b j) (b i), LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -h
  -- Fold the sum over all ordered pairs onto the increasing ones.
  rw [← Fintype.sum_prod_type' f,
    TauCeti.sum_univ_prod_eq_sum_lt_add_swap _ fun i ↦ by simp [hf], Finset.sum_filter,
    Fintype.sum_prod_type]
  simp only [Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [Prod.fst_swap, Prod.snd_swap, hsymm i j h.ne]
    module
  · exact smul_zero _

end CovariantDerivative

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- *The Bochner identity for a solution of the Dirac equation.* Let $`\nabla` be a smooth metric
connection and {lean}`c` a Clifford multiplication satisfying $`c(v)^2 = -\langle v, v \rangle` at
{lean}`x`, differentiable there and compatible with $`\nabla` and the Levi-Civita connection. If the
Dirac operator $`D` of $`\nabla` annihilates the smooth section {lean}`σ` near {lean}`x`, then for
every orthonormal basis $`e_i` of $`T_x M`

$`\Delta |\sigma|^2 / 2 = \sum_i |\nabla_{e_i} \sigma|^2 + \langle (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R(e_i, e_j) \sigma, \sigma \rangle`

at {lean}`x`, where $`\Delta = \operatorname{div} \circ \operatorname{grad}` is the Laplace–Beltrami
operator and $`R` the curvature of $`\nabla`. This is the pointwise identity to which the maximum
principle is applied to bound $`|\sigma|`. -/
theorem laplaceBeltrami_norm_sq_div_two_eq_of_diracOperator_eq_zero
    (hcov : cov.IsMetricCompatible) (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) {x : M}
    (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hD : ∀ᶠ y in 𝓝 x, cov.diracOperator c σ y = 0) :
    TauCeti.Manifold.laplaceBeltrami I (fun y ↦ ‖σ y‖ ^ 2) x / 2 =
      ∑ i, ‖cov σ x (b i)‖ ^ 2 +
        ⟪(2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))),
          σ x⟫ := by
  have h := roughLaplacian_add_eq_zero_of_diracOperator_eq_zero cov c
    (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) hσ hcd hcomp
    (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) hcl b hD
  rw [add_eq_zero_iff_eq_neg] at h
  rw [hcov.laplaceBeltrami_norm_sq hσ x b, h, inner_neg_left]
  ring

end CovariantDerivative.IsMetricCompatible
