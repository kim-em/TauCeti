/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The covariant derivative of the two-form of an endomorphism

Let $`V` be a Riemannian vector bundle with a metric connection $`\nabla`, and let $`A` be a section
of $`\operatorname{End}(V)`. The bilinear form $`(a, b) \mapsto \langle A(a), b \rangle` is a
two-form on $`V` exactly when $`A` is skew-adjoint, as for an orthogonal almost complex structure
$`J`, whose form is the Kähler form $`\omega(a, b) = \langle J(a), b \rangle`. Metric compatibility
says that the covariant derivative of such a form is the form of the covariant derivative of $`A`:

$`(\nabla_w \varphi)(a, b) = \langle (\nabla_w A)(a), b \rangle` when
$`\varphi(a, b) = \langle A(a), b \rangle` near the point

({forward}`CovariantDerivative.IsMetricCompatible.continuousAlternatingMap_apply_eq_inner_hom_apply`),
for the connection induced on two-forms with the flat connection on the trivial line
({name}`CovariantDerivative.continuousAlternatingMap`) and the connection induced on
$`\operatorname{End}(V)` ({name}`CovariantDerivative.hom`). For the Kähler form of an almost
Hermitian manifold and the Levi-Civita connection, this identifies $`\nabla\omega` with $`\nabla J`,
the intrinsic torsion of the structure.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, GTM 176, Springer, 2018,
  Chapter 4 (induced connections on tensor bundles and compatibility with the metric).
-/

public section

open Bundle FiberBundle Filter
open scoped Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V}

/-- *The covariant derivative of the two-form of an endomorphism.* For a metric connection
$`\nabla`, if the two-form {lean}`φ` is $`\varphi(a, b) = \langle A(a), b \rangle` near {lean}`x`
for a section {lean}`A` of $`\operatorname{End}(V)`, then at {lean}`x`
$`(\nabla_w \varphi)(a, b) = \langle (\nabla_w A)(a), b \rangle`. -/
theorem IsMetricCompatible.continuousAlternatingMap_apply_eq_inner_hom_apply
    (hcov : cov.IsMetricCompatible) {A : Π x : M, V x →L[ℝ] V x} {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)) x)
    {φ : Π x : M, V x [⋀^Fin 2]→L[ℝ] ℝ}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφA : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪A y a, b⟫) (w : TangentSpace I x) (a b : V x) :
    cov.continuousAlternatingMap (Fin 2) (trivial ℝ) φ x w ![a, b] = ⟪cov.hom cov A x w a, b⟫ := by
  set S := extend F a
  set T := extend F b
  have hS : MDiffAt (T% S) x := mdifferentiableAt_extend I F a
  have hT : MDiffAt (T% T) x := mdifferentiableAt_extend I F b
  have hAS : MDiffAt (T% fun y ↦ A y (S y)) x := hA.clm_bundle_apply hS
  have hs : ∀ i, MDiffAt (T% (![S, T] i)) x := fun i ↦ by fin_cases i <;> simp [hS, hT]
  have h := cov.continuousAlternatingMap_apply (trivial ℝ) hφ hs w
  have hab : (fun i ↦ ![S, T] i x) = ![a, b] := by
    funext i; fin_cases i <;> simp [S, T]
  -- Near `x` the evaluated form is the inner product `⟪A S, T⟫`, differentiated by the metric.
  have hfun : (fun y ↦ φ y (fun i ↦ ![S, T] i y)) =ᶠ[𝓝 x] fun y ↦ ⟪A y (S y), T y⟫ :=
    hφA.mono fun y hy ↦ by
      simp only [← hy]
      congr 1
      funext i; fin_cases i <;> simp
  have hd := hcov.mvfderiv_inner_eq (fun _ ↦ w) hAS hT
  have hφx := hφA.self_of_nhds
  rw [hab, trivial_apply, hfun.mvfderiv_eq] at h
  have hu₀ (p : V x) : Function.update ![a, b] 0 p = ![p, b] := by
    funext i; fin_cases i <;> simp
  have hu₁ (p : V x) : Function.update ![a, b] 1 p = ![a, p] := by
    funext i; fin_cases i <;> simp
  rw [h, Fin.sum_univ_two, hd, hu₀, hu₁, hφx, hφx]
  beta_reduce
  rw [covariantDerivative_clm_apply cov cov hA hS]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, S, T, extend_apply_self, inner_add_left]
  ring

end CovariantDerivative
