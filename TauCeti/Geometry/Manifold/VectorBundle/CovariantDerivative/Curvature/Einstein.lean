/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Einstein's constancy theorem

Let $`\nabla` be a smooth metric-compatible torsion-free connection on the tangent bundle of a
Riemannian manifold $`M` of dimension $`n`, such as its Levi-Civita connection, and suppose that its
Ricci tensor is pointwise proportional to the metric, $`\operatorname{Ric} = a g` for a function
$`a : M \to \mathbb{R}`. If $`n \ne 2`, then $`da = 0`; hence $`a` is constant when $`M` is
connected, and an Einstein metric in dimension at least three has constant Einstein factor.

The proof contracts the second Bianchi identity twice. With
$`(\nabla_X R)(Y, Z) \sigma = \nabla_X (R(Y, Z) \sigma) - R(\nabla_X Y, Z) \sigma - R(Y, \nabla_X Z) \sigma - R(Y, Z) (\nabla_X \sigma)`,
contracting the direction $`X` against the output turns the identity into
$`(\operatorname{div} R)(Y, Z) W = (\nabla_Y \operatorname{Ric})(Z, W) - (\nabla_Z \operatorname{Ric})(Y, W)`,
and contracting $`Z` with $`W` through the metric, using pair symmetry, turns the left side into
$`(\operatorname{div} \operatorname{Ric})(Y)`: this is the contracted Bianchi identity
$`2 \operatorname{div} \operatorname{Ric} = d \operatorname{Scal}`. For $`\operatorname{Ric} = a g`,
metric compatibility gives $`(\nabla_X \operatorname{Ric})(Y, Z) = da(X) \langle Y, Z \rangle`, and
the twice contracted identity reads $`da = n\, da - da`, that is $`(n - 2)\, da = 0`. In dimension
two every metric has $`\operatorname{Ric} = K g` for its Gaussian curvature $`K`, which need not be
constant.

The contractions are taken in an orthonormal basis of the tangent space at the point, using the
covariant derivative of the curvature tensor: the Riemannian divergence formula
{name}`CovariantDerivative.IsMetricCompatible.sum_inner_derivCurvatureTensor_self_eq_sub`, pair
interchange {name}`CovariantDerivative.IsMetricCompatible.inner_derivCurvatureTensor_swap_pairs`,
and the trace identity
{name}`CovariantDerivative.sum_inner_derivCurvatureTensor_eq_derivRicciTensor`.

## Main results

* {forward}`CovariantDerivative.hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner`: if
  $`\operatorname{Ric} = a g` near a point $`x` and $`n \ne 2`, then $`a` is differentiable at $`x`
  with $`da = 0`.
* {forward}`CovariantDerivative.eq_of_ricciTensor_eq_smul_inner`: *Einstein's constancy theorem*; on
  a preconnected manifold of dimension other than two, $`\operatorname{Ric} = a g` forces $`a` to be
  constant.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the contracted Bianchi identity and Einstein metrics).
-/

public section

open Bundle
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- For a metric-compatible connection whose Ricci tensor is $`a g` near {lean}`x`, the covariant
derivative of the Ricci tensor at {lean}`x` is
$`(\nabla_X \operatorname{Ric})(B, C) = da(X) \langle B, C \rangle`. -/
private theorem IsMetricCompatible.covariantDerivative_ricciTensor_eq
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {a : M → ℝ} {x : M} (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • innerₗ (TangentSpace I y))
    (X : Π y : M, TangentSpace I y)
    {B C : Π y : M, TangentSpace I y} (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
    mvfderiv I (fun y ↦ cov.ricciTensor y (B y) (C y)) x (X x) -
        cov.ricciTensor x (cov B x (X x)) (C x) - cov.ricciTensor x (B x) (cov C x (X x)) =
      mvfderiv I a x (X x) * ⟪B x, C x⟫_ℝ := by
  have hax : MDifferentiableAt I 𝓘(ℝ) a x :=
    (cov.contMDiffAt_of_eventually_ricciTensor_eq_smul_inner ha).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ cov.ricciTensor y (B y) (C y)) =ᶠ[𝓝 x] a * fun y ↦ ⟪B y, C y⟫_ℝ := by
    filter_upwards [ha] with y hy
    simp [hy]
  -- The bundle argument of `ContMDiff.inner_bundle` is not inferred through `TangentSpace`.
  have hBC' : CMDiff ∞ fun y ↦ ⟪B y, C y⟫_ℝ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hB hC
  have hBC : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ⟪B y, C y⟫_ℝ) x := hBC'.mdifferentiableAt (by simp)
  have hd : mvfderiv I (fun y ↦ ⟪B y, C y⟫_ℝ) x (X x) =
      ⟪cov B x (X x), C x⟫_ℝ + ⟪B x, cov C x (X x)⟫_ℝ :=
    hcov.mvfderiv_inner_eq X (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  rw [hfun.mvfderiv_eq, mvfderiv_mul hax hBC]
  simp only [add_apply, smul_apply, smul_eq_mul, hd, ha.self_of_nhds, LinearMap.smul_apply,
    innerₗ_apply_apply]
  ring

/-- For a metric-compatible connection whose Ricci tensor is $`a g` near {lean}`x`, the covariant
derivative of the Ricci tensor at {lean}`x` is
$`(\nabla_v \operatorname{Ric})(u, w) = da(v) \langle u, w \rangle`. -/
private theorem IsMetricCompatible.derivRicciTensor_eq_mvfderiv_mul_inner
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {a : M → ℝ} {x : M} (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • innerₗ (TangentSpace I y))
    (u w v : TangentSpace I x) :
    cov.derivRicciTensor x u w v = mvfderiv I a x v * ⟪u, w⟫_ℝ := by
  obtain ⟨B, hB, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨C, hC, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have h := hcov.covariantDerivative_ricciTensor_eq ha (FiberBundle.extend E v) hB hC
  rw [FiberBundle.extend_apply_self] at h
  rw [derivRicciTensor_apply cov (hB.mdifferentiableAt (by simp))
    (hC.mdifferentiableAt (by simp)), h]

/-- The twice contracted second Bianchi identity for a metric-compatible torsion-free connection
with Ricci tensor $`\operatorname{Ric} = a g` near {lean}`x`: in dimension $`n`, $`(n - 2)\, da = 0`
at {lean}`x`. -/
private theorem IsMetricCompatible.finrank_sub_two_mul_mvfderiv_eq_zero
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • innerₗ (TangentSpace I y))
    (v : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 2) * mvfderiv I a x v = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hD := hcov.derivRicciTensor_eq_mvfderiv_mul_inner ha
  have hv : ∑ i, mvfderiv I a x (b i) * ⟪b i, v⟫_ℝ = mvfderiv I a x v := by
    conv_rhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  -- Contract `∑ᵢ (∇_{bᵢ} Rm)(bᵢ, u, w, v) = (∇_v Ric)(u, w) - (∇_w Ric)(u, v)` over `u = w = bⱼ`;
  -- the right side sums to `n da(v) - da(v)`.
  have h₁ : ∑ j, ∑ i, ⟪cov.derivCurvatureTensor cov x (b i) (b i) (b j) (b j), v⟫_ℝ =
      Module.finrank ℝ E * mvfderiv I a x v - mvfderiv I a x v := by
    simp only [hcov.sum_inner_derivCurvatureTensor_self_eq_sub ht, hD, b.inner_eq_one, mul_one,
      Finset.sum_sub_distrib, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, TauCeti.finrank_tangentSpace]
  -- After pair interchange, the left side is the contraction `∑ᵢ (∇_{bᵢ} Ric)(v, bᵢ) = da(v)`.
  have h₂ : ∑ j, ∑ i, ⟪cov.derivCurvatureTensor cov x (b i) (b i) (b j) (b j), v⟫_ℝ =
      mvfderiv I a x v := by
    simp only [hcov.inner_derivCurvatureTensor_swap_pairs ht x (b _) (b _) (b _) (b _) v,
      real_inner_comm (b _)]
    rw [Finset.sum_comm]
    simpa only [cov.sum_inner_derivCurvatureTensor_eq_derivRicciTensor, hD, real_inner_comm v]
      using hv
  linarith

/-- *Einstein's constancy theorem*, local form. Let a metric-compatible torsion-free connection have
Ricci tensor $`\operatorname{Ric} = a g` near a point {lean}`x`, for a function {lean}`a`, in
dimension other than two. Then {lean}`a` is differentiable at {lean}`x` with derivative $`0`. -/
theorem hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E ≠ 2) {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • innerₗ (TangentSpace I y)) :
    HasMFDerivAt I 𝓘(ℝ) a x 0 := by
  have hax : MDifferentiableAt I 𝓘(ℝ) a x :=
    (cov.contMDiffAt_of_eventually_ricciTensor_eq_smul_inner ha).mdifferentiableAt (by simp)
  have h2 : ((Module.finrank ℝ E : ℝ) - 2) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hdim
  have hzero (v : TangentSpace I x) : mvfderiv I a x v = 0 :=
    (mul_eq_zero.1 (hcov.finrank_sub_two_mul_mvfderiv_eq_zero ht ha v)).resolve_left h2
  have hd : mfderiv I 𝓘(ℝ) a x = 0 := by
    ext v
    simpa [mvfderiv] using hzero v
  simpa [hd] using hax.hasMFDerivAt

/-- *Einstein's constancy theorem.* Let a metric-compatible torsion-free connection on a
preconnected manifold, of dimension other than two, have Ricci tensor $`\operatorname{Ric} = a g`
for a function {lean}`a`. Then {lean}`a` is constant. -/
theorem eq_of_ricciTensor_eq_smul_inner [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E ≠ 2)
    {a : M → ℝ} (ha : ∀ y, cov.ricciTensor y = a y • innerₗ (TangentSpace I y)) (x y : M) :
    a x = a y := by
  have had : MDifferentiable I 𝓘(ℝ) a := fun z ↦
    (cov.contMDiffAt_of_eventually_ricciTensor_eq_smul_inner (.of_forall ha)).mdifferentiableAt
      (by simp)
  exact had.apply_eq_of_mfderiv_eq_zero (fun z ↦
    (hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner hcov ht hdim (.of_forall ha)).mfderiv) x y

end CovariantDerivative
