/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schouten tensor of a smooth connection

On a Riemannian manifold of dimension $`n`, the Schouten tensor is the bilinear form

$`P = \frac{1}{n - 2}\left(\operatorname{Ric} - \frac{\operatorname{Scal}}{2(n - 1)} g\right)`.

It is the trace-adjusted Ricci tensor for which
$`\operatorname{Ric} = (n - 2) P + (\operatorname{tr}_g P) g`, and it is the part of the curvature
that the Weyl tensor leaves out: $`\operatorname{Rm} = W + P \odot g`. Under a conformal change of
metric it transforms by the Hessian of the conformal factor, which is why it governs conformal
geometry and the Yamabe problem.

As for {name}`CovariantDerivative.ricciTensor` and {name}`CovariantDerivative.scalarCurvature`, the
definition is made for any smooth connection on a Riemannian tangent bundle; symmetry of $`P` needs
a metric-compatible torsion-free connection. The formulas involving $`n - 2` assume $`n \ne 2`, the
dimensions in which the Schouten tensor is defined; in dimension $`2` the definition divides by zero
and returns $`0`.

## Main declarations

* {forward}`CovariantDerivative.schoutenTensor`: the Schouten tensor.
* {forward}`CovariantDerivative.schouten_curvatureFourTensor`: algebraic Schouten form of
  {name}`CovariantDerivative.curvatureFourTensor`.
* {forward}`CovariantDerivative.metricTrace_schoutenTensor`:
  $`\operatorname{tr}_g P = \frac{\operatorname{Scal}}{2 (n - 1)}`.
* {forward}`CovariantDerivative.ricciTensor_eq_smul_schoutenTensor_add`:
  $`\operatorname{Ric} = (n - 2) P + (\operatorname{tr}_g P) g`.
* {forward}`CovariantDerivative.schoutenTensor_eq_of_curvatureTensor_eq_smul_inner_sub`: constant
  curvature $`\kappa` gives $`P = (\kappa / 2) g`.
* {forward}`CovariantDerivative.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero`: zero curvature
  gives $`P = 0`.
* {forward}`CovariantDerivative.mdifferentiableAt_schoutenTensor_apply`: for a smooth metric, $`P`
  pairs differentiable vector fields to differentiable functions.

## References

* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.G.
* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), Section 2.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E)
  (V := TangentSpace I)

/-- The Schouten tensor
$`P = \frac{1}{n - 2}\left(\operatorname{Ric} - \frac{\operatorname{Scal}}{2(n - 1)} g\right)` of a
smooth connection on a Riemannian tangent bundle of real dimension $`n`. -/
def schoutenTensor (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  TauCeti.FourTensor.schouten (cov.curvatureFourTensor x)

/-- The algebraic Schouten form of {name}`curvatureFourTensor` is {name}`schoutenTensor`. -/
@[simp]
theorem schouten_curvatureFourTensor (x : M) :
    TauCeti.FourTensor.schouten (cov.curvatureFourTensor x) = cov.schoutenTensor x :=
  (rfl)

/-- Evaluation of the Schouten tensor. -/
@[simp]
theorem schoutenTensor_apply (x : M) (u v : TangentSpace I x) :
    cov.schoutenTensor x u v =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
        (cov.ricciTensor x u v - cov.scalarCurvature x /
          (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) * inner ℝ u v) := by
  rw [← cov.schouten_curvatureFourTensor x, TauCeti.FourTensor.schouten_apply_apply,
    cov.ricci_curvatureFourTensor, cov.scalar_curvatureFourTensor]

/-- The metric trace of the Schouten tensor is $`\frac{\operatorname{Scal}}{2 (n - 1)}`, away from
dimension $`2`. -/
theorem metricTrace_schoutenTensor (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    LinearMap.BilinMap.metricTrace (cov.schoutenTensor x) =
      cov.scalarCurvature x / (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) := by
  rw [← cov.schouten_curvatureFourTensor x, ← cov.scalar_curvatureFourTensor x]
  exact TauCeti.FourTensor.metricTrace_schouten_of_antisymm_first hn
    (cov.curvatureFourTensor_antisymm_first x)

/-- Away from dimension $`2`, Ricci curvature decomposes as
$`\operatorname{Ric} = (n - 2) P + (\operatorname{tr}_g P) g` in terms of the Schouten tensor $`P`.
-/
theorem ricciTensor_eq_smul_schoutenTensor_add (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    cov.ricciTensor x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) • cov.schoutenTensor x +
        LinearMap.BilinMap.metricTrace (cov.schoutenTensor x) • innerₗ (TangentSpace I x) := by
  rw [← cov.ricci_curvatureFourTensor x, ← cov.schouten_curvatureFourTensor x]
  exact TauCeti.FourTensor.ricci_eq_smul_schouten_add hn fun hn1 ↦
    (cov.scalar_curvatureFourTensor x).trans
      (cov.scalarCurvature_eq_zero_of_finrank_le_one x hn1.le)

/-- The Schouten tensor of a metric-compatible torsion-free connection is a symmetric bilinear
form. -/
theorem IsMetricCompatible.schoutenTensor_isSymm
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0) (x : M) :
    (cov.schoutenTensor x).IsSymm := by
  rw [← cov.schouten_curvatureFourTensor x]
  exact LinearMap.BilinForm.isSymm_iff.mp <|
    TauCeti.FourTensor.isSymm_schouten <|
      LinearMap.BilinForm.isSymm_iff.mpr <| by
        rw [cov.ricci_curvatureFourTensor x]
        exact hcov.ricciTensor_isSymm cov ht x

/-- A point with zero curvature tensor has zero Schouten tensor. -/
theorem schoutenTensor_eq_zero_of_curvatureTensor_eq_zero (x : M) (h : curvature x = 0) :
    cov.schoutenTensor x = 0 := by
  ext u v
  simp [cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x h,
    cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x h]

/-- The Schouten tensor of the constant-curvature model
$`R(w,u)v = \kappa (\langle u,v\rangle w - \langle w,v\rangle u)` is $`(\kappa / 2) g`, in dimension
at least $`3`. -/
theorem schoutenTensor_eq_of_curvatureTensor_eq_smul_inner_sub (x : M) (k : ℝ)
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x))
    (h : ∀ w u v, curvature x w u v =
      k • (inner ℝ u v • w - inner ℝ w v • u)) :
    cov.schoutenTensor x = (k / 2) • innerₗ (TangentSpace I x) := by
  rw [← cov.schouten_curvatureFourTensor x, cov.curvatureFourTensor_eq_smul_constantCurvature x h,
    map_smul, TauCeti.FourTensor.schouten_constantCurvature_of_three_le_finrank hn, smul_smul,
    mul_one_div]

/-- For a smooth metric, the Schouten tensor of a smooth connection pairs two vector fields
differentiable at {lean}`x` to a function differentiable at {lean}`x`. -/
theorem mdifferentiableAt_schoutenTensor_apply
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    {σ τ : Π x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ cov.schoutenTensor y (σ y) (τ y)) x := by
  simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace, div_eq_mul_inv]
  have hS : MDiffAt cov.scalarCurvature x :=
    (cov.contMDiff_scalarCurvature (n := ⊤)).mdifferentiableAt (by simp)
  exact mdifferentiableAt_const.mul ((cov.mdifferentiableAt_ricciTensor_apply hσ hτ).sub
    ((hS.mul mdifferentiableAt_const).mul (TauCeti.Manifold.mdifferentiableAt_inner hσ hτ)))

/-- For a smooth metric, the Schouten tensor of a smooth connection pairs two vector fields that
are $`C^{\infty}` at {lean}`x` to a function that is $`C^{\infty}` at {lean}`x`. -/
theorem contMDiffAt_schoutenTensor_apply
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    {σ τ : Π x : M, TangentSpace I x} {x : M} (hσ : CMDiffAt ∞ (T% σ) x)
    (hτ : CMDiffAt ∞ (T% τ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ cov.schoutenTensor y (σ y) (τ y)) x := by
  simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace, div_eq_mul_inv]
  exact contMDiffAt_const.mul ((cov.contMDiffAt_ricciTensor_apply hσ hτ).sub
    (((cov.contMDiff_scalarCurvature (n := ⊤)).contMDiffAt.mul contMDiffAt_const).mul
      (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
        (b := id) hσ hτ)))

end CovariantDerivative
