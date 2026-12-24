/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bochner formula for functions

For a smooth function $`f` on a Riemannian manifold with Levi-Civita connection $`\nabla`, the
*Bochner formula* is

$`\frac{1}{2} \Delta |\operatorname{grad} f|^2 = |\operatorname{Hess} f|^2 + \langle \operatorname{grad} f, \operatorname{grad} \Delta f \rangle + \operatorname{Ric}(\operatorname{grad} f, \operatorname{grad} f)`,

where $`\Delta = \operatorname{div} \circ \operatorname{grad}` is
{name}`TauCeti.Manifold.laplaceBeltrami` and
$`|\operatorname{Hess} f|^2 = \sum_{i,j} \operatorname{Hess} f(e_i, e_j)^2` in an orthonormal basis
$`e_i`. With the nonnegative Laplacian $`\Delta^+ = -\Delta` it reads
$`\Delta^+ |df|^2 + 2 |\operatorname{Hess} f|^2 + 2 \operatorname{Ric}(\operatorname{grad} f, \operatorname{grad} f) = 2 \langle df, d \Delta^+ f \rangle`.
The statement is pointwise: it needs neither compactness nor completeness, and it holds in every
dimension, including zero and one. Integrated over a closed manifold it is the source of the
Lichnerowicz eigenvalue estimate and of Bochner's vanishing theorems.

The formula combines three local identities for the gradient $`G = \operatorname{grad}(f)`, all
stated with the second covariant derivative
$`\nabla^2 G(u, v) = \nabla_u \nabla_V G - \nabla_{\nabla_u V} G`
({name}`CovariantDerivative.secondCovariantDerivative`).

* For every smooth vector field $`X`, metric compatibility gives
  $`\operatorname{Hess} |X|^2(u, v) = 2 \langle \nabla^2 X(u, v), X \rangle + 2 \langle \nabla_u X, \nabla_v X \rangle`;
  tracing gives the first term.
* Since $`\operatorname{Hess} f(v, w) = \langle \nabla_v G, w \rangle` is symmetric, so is
  $`w \mapsto \langle \nabla^2 G(u, v), w \rangle` in $`(v, w)`: the third covariant derivative of
  $`f` is symmetric in its last two slots.
* The Ricci identity $`\nabla^2 G(u, v) - \nabla^2 G(v, u) = R(u, v) G` moves the traced direction
  past the free one, and the trace of $`\nabla_w \operatorname{Hess} f` is $`d(\Delta f)(w)`
  ({name}`CovariantDerivative.IsMetricCompatible.mvfderiv_metricTrace`). Together they give the
  contracted identity
  $`\sum_i \langle \nabla^2 G(e_i, e_i), w \rangle = d(\Delta f)(w) + \operatorname{Ric}(w, G)`,
  which says that the rough Laplacian of $`\operatorname{grad}(f)` is
  $`\operatorname{grad} \Delta f + \operatorname{Ric}(\operatorname{grad} f)`.

The first identity is the tangent-bundle case of
{name}`CovariantDerivative.IsMetricCompatible.hessian_norm_sq`, which holds for every smooth section
of a Riemannian vector bundle with a metric connection. The second,
{name}`TauCeti.Manifold.inner_secondCovariantDerivative_mgradient_comm`, holds for every smooth
function. Both live with the other Hessian identities.

## Main results

* {forward}`TauCeti.Manifold.sum_inner_secondCovariantDerivative_mgradient_self`: the contracted
  Ricci identity
  $`\sum_i \langle \nabla^2(\operatorname{grad} f)(e_i, e_i), w \rangle = d(\Delta f)(w) + \operatorname{Ric}(w, \operatorname{grad} f)`.
* {forward}`TauCeti.Manifold.laplaceBeltrami_norm_sq_mgradient`: *the Bochner formula*.

## References

* P. Petersen, _Riemannian Geometry_, 3rd ed., Springer GTM 171 (2016), Chapter 9 (the Bochner
  technique).
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the Ricci identities).
-/

public section

open Bundle
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Gradient

variable {f : M → ℝ}

omit [T2Space M] in
/-- The Hessian form of a smooth function pairs vector fields differentiable at {lean}`x` to a
function differentiable at {lean}`x`. -/
private theorem mdifferentiableAt_hessianForm_apply_of_contMDiff (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {x : M} {σ τ : Π y : M, TangentSpace I y} (hσ : MDiffAt (T% σ) x)
    (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ I.hessianForm f y (σ y) (τ y)) x :=
  mdifferentiableAt_hessianForm_apply_of_contMDiffAt (m := ∞) (k := ∞) (by simp) (by simp)
    ((hf.of_le (by simp)).contMDiffAt) hσ hτ

/-- Pairing the second covariant derivative of $`\operatorname{grad}(f)` with a vector is the
covariant derivative of the Hessian:
$`\langle\!\langle \nabla^2(\operatorname{grad} f)(u, v), w \rangle\!\rangle = (\nabla_u \operatorname{Hess} f)(v, w)`.
-/
private theorem inner_secondCovariantDerivative_mgradient_eq (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (u v w : TangentSpace I x) :
    letI cov := CovariantDerivative.leviCivitaConnection I M
    ⟪cov.secondCovariantDerivative cov (mgradient I f) x u v, w⟫_ℝ =
      cov.derivBilinearTensor (I.hessianForm f) x v w u := by
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hWd : MDiffAt (T% W) x := hW.mdifferentiable (by simp) x
  rw [inner_secondCovariantDerivative_mgradient_eq_mvfderiv_hessian hf hV hWd,
    (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor_apply
      (fun _ _ ↦ mdifferentiableAt_hessianForm_apply_of_contMDiff hf)
      (hV.mdifferentiable (by simp) x) hWd u]
  simp only [I.hessianForm_apply]

/-- *The contracted Ricci identity for the gradient.* In every orthonormal basis $`e_i` of the
tangent space at {lean}`x`,
$`\sum_i \langle\!\langle \nabla^2(\operatorname{grad} f)(e_i, e_i), w \rangle\!\rangle = d(\Delta f)(w) + \operatorname{Ric}(w, \operatorname{grad} f)`,
where $`\Delta = \operatorname{div} \circ \operatorname{grad}` is
{name}`TauCeti.Manifold.laplaceBeltrami`. Equivalently, the rough Laplacian of
$`\operatorname{grad}(f)` is
$`\operatorname{grad} \Delta f + \operatorname{Ric}(\operatorname{grad} f)`. -/
theorem sum_inner_secondCovariantDerivative_mgradient_self (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    letI cov := CovariantDerivative.leviCivitaConnection I M
    ∑ i, ⟪cov.secondCovariantDerivative cov (mgradient I f) x (b i) (b i), w⟫_ℝ =
      mvfderiv I (laplaceBeltrami I f) x w + cov.ricciTensor x w (mgradient I f x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have ht : cov.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)
  -- Move the traced direction past `w` by symmetry and the Ricci identity.
  have hswap (i : ι) :
      ⟪cov.secondCovariantDerivative cov (mgradient I f) x (b i) (b i), w⟫_ℝ =
        cov.derivBilinearTensor (I.hessianForm f) x (b i) (b i) w +
          ⟪b i, cov.curvatureTensor x (b i) w (mgradient I f x)⟫_ℝ := by
    have hR := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hG x (b i) w
    simp only [cov] at hR ⊢
    rw [inner_secondCovariantDerivative_mgradient_comm hf,
      ← inner_secondCovariantDerivative_mgradient_eq hf, ← hR, inner_sub_right,
      real_inner_comm (b i), real_inner_comm (b i)]
    ring
  -- The trace of `∇_w Hess f` is `d(Δ f)(w)`.
  have hlap : (fun y ↦ LinearMap.BilinMap.metricTrace
      (ContinuousLinearMap.toLinearMap₁₂ (I.hessianForm f y))) = laplaceBeltrami I f :=
    funext fun y ↦ (I.laplaceBeltrami_eq_metricTrace_hessianForm f y).symm
  have htr := hcov.mvfderiv_metricTrace_apply_eq_sum
    (fun _ _ ↦ mdifferentiableAt_hessianForm_apply_of_contMDiff hf) b w
  rw [hlap] at htr
  rw [Finset.sum_congr rfl fun i _ ↦ hswap i, Finset.sum_add_distrib, ← htr,
    cov.ricciTensor_eq_sum_inner x b]

/-- *The Bochner formula.* For a smooth function {lean}`f` and every orthonormal basis $`e_i` of the
tangent space at {lean}`x`,
$`\Delta |\operatorname{grad} f|^2 = 2 \sum_{i,j} \operatorname{Hess} f(e_i, e_j)^2 + 2\, d(\Delta f)(\operatorname{grad} f) + 2 \operatorname{Ric}(\operatorname{grad} f, \operatorname{grad} f)`,
where $`\Delta = \operatorname{div} \circ \operatorname{grad}` is
{name}`TauCeti.Manifold.laplaceBeltrami` and $`\operatorname{Ric}` is the Ricci tensor of the
Levi-Civita connection. For the nonnegative Laplacian $`\Delta^+ = -\Delta` this is
$`\Delta^+ |df|^2 + 2 |\operatorname{Hess} f|^2 + 2 \operatorname{Ric}(\operatorname{grad} f, \operatorname{grad} f) = 2 \langle df, d \Delta^+ f \rangle`.
-/
theorem laplaceBeltrami_norm_sq_mgradient (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x =
      2 * ∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2 +
        2 * mvfderiv I (laplaceBeltrami I f) x (mgradient I f x) +
        2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (mgradient I f x)
          (mgradient I f x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  -- `‖∇_{eᵢ} grad f‖² = ∑ⱼ Hess f(eᵢ, eⱼ)²`.
  have hnorm (i : ι) :
      ⟪CovariantDerivative.leviCivitaConnection I M (mgradient I f) x (b i),
          CovariantDerivative.leviCivitaConnection I M (mgradient I f) x (b i)⟫_ℝ =
        ∑ j, hessian I f x (b i) (b j) ^ 2 := by
    rw [← b.sum_inner_mul_inner]
    simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_comm (b _), sq]
  rw [laplaceBeltrami_eq_sum_hessian I _ x b]
  simp only [(CovariantDerivative.isMetricCompatible_leviCivitaConnection I).hessian_norm_sq hG x,
    hnorm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_inner_secondCovariantDerivative_mgradient_self hf x b]
  ring

end Gradient

end TauCeti.Manifold
