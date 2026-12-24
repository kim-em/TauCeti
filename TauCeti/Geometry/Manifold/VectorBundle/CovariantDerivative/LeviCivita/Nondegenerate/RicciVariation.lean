/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of the Ricci tensor of a family of nondegenerate metrics

Let $`g` be a smooth family of nondegenerate metrics on $`M`, of any signature, parametrized by a
manifold $`P`, let $`c` be a parameter curve which is $`C^2` at $`t`, and let $`\nabla^s` be a
Levi-Civita connection of $`g_{c s}` for $`s` near $`t`. Write $`\Gamma'` for the derivative at
$`s = t` of the difference tensors $`\nabla^s - \nabla^t`, the variation of the Levi-Civita
connection, so that $`\Gamma'(Z, Y) = \partial_s \nabla^s_Y Z`, and $`\nabla^t \Gamma'` for its
covariant derivative, with $`(\nabla^t_u \Gamma')(w, v)` the value $`\nabla^t \Gamma'(x, u, w, v)`
of the connection induced by $`\nabla^t` on $`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))`.
This file proves the *Palatini identity*

$`\partial_s \operatorname{Ric}^s(u, v) = \operatorname{tr}(w \mapsto (\nabla^t_w \Gamma')(v, u)) - \operatorname{tr}(w \mapsto (\nabla^t_u \Gamma')(v, w))`
at $`s = t`,

in index notation $`\partial_t R_{ij} = \nabla_k {\Gamma'}^k_{ij} - \nabla_i {\Gamma'}^k_{kj}` with
$`\Gamma'(\partial_j, \partial_i) = {\Gamma'}^k_{ij} \partial_k`. It is the Palatini identity for
families of connections, {name}`TauCeti.Manifold.hasDerivAt_ricciTensor_of_hasDerivAt_difference`,
whose hypotheses hold for Levi-Civita connections as in
{name (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.hasDerivAt_curvatureTensor_of_isLeviCivitaConnection)}`ContMDiffNondegenerateMetricFamily.hasDerivAt_curvatureTensor_of_isLeviCivitaConnection`.
The traces are also expanded as sums of coordinates in an arbitrary basis of $`T_x M`, as in
{name}`CovariantDerivative.ricciTensor_eq_sum`.

Combined with the first variation formula of the Levi-Civita connection
({name (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.two_mul_apply_deriv_difference_eq_derivBilinearTensor)}`ContMDiffNondegenerateMetricFamily.two_mul_apply_deriv_difference_eq_derivBilinearTensor`),
which expresses $`\Gamma'` through the covariant derivative of $`h = \partial_t g`, this is the
starting point of the variation formulas for the Ricci and scalar curvature along a family of
metrics. As a first consequence, the Ricci tensor is stationary to first order where the metric
variation is parallel, for instance along the conformal variation $`h = \lambda g` by a constant
$`\lambda`.

## Main results

In the namespace {name}`TauCeti.Manifold.ContMDiffNondegenerateMetricFamily`:

* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.hasDerivAt_ricciTensor_of_isLeviCivitaConnection)}`hasDerivAt_ricciTensor_of_isLeviCivitaConnection`:
  the Palatini identity for the first variation of the Ricci tensor.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.hasDerivAt_ricciTensor_sum_of_isLeviCivitaConnection)}`hasDerivAt_ricciTensor_sum_of_isLeviCivitaConnection`:
  the Palatini identity in a basis.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.hasDerivAt_ricciTensor_zero_of_derivBilinearTensor_eq_zero)}`hasDerivAt_ricciTensor_zero_of_derivBilinearTensor_eq_zero`:
  the Ricci tensor has zero first variation at points near which the metric variation is parallel.

## References

* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.K, Theorem 1.174.
* B. Chow and D. Knopf, _The Ricci Flow: An Introduction_, AMS (2004), Chapter 3.
* P. Topping, _Lectures on the Ricci Flow_, LMS Lecture Note Series 325, CUP (2006), Section 2.3.
-/

public section

noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  (g : ContMDiffNondegenerateMetricFamily I M IP P) {c : ℝ → P}
  {cov : ℝ → CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {t : ℝ}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]

/-- *The Palatini identity: the first variation of the Ricci tensor.* Let {lean}`g` be a smooth
family of nondegenerate metrics parametrized by {lean}`P`, let {lean}`c` be a parameter curve which
is $`C^2` at {lean}`t`, and let $`\nabla^s` be a Levi-Civita connection of $`g_{c s}` for $`s` near
{lean}`t`. Write $`\Gamma'` for the derivative at {lean}`t` of the difference tensors
$`\nabla^s - \nabla^t`, and $`\nabla^t \Gamma'` for its covariant derivative along the connection
induced by $`\nabla^t` on $`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))`, so that
$`\nabla^t \Gamma'(x, u, w, v)` is $`(\nabla^t_u \Gamma')(w, v)`. Then for $`u, v \in T_x M`,

$`\partial_s \operatorname{Ric}^s(u, v) = \operatorname{tr}(w \mapsto (\nabla^t_w \Gamma')(v, u)) - \operatorname{tr}(w \mapsto (\nabla^t_u \Gamma')(v, w))`
at $`s = t`.

The first trace is that of the endomorphism $`w \mapsto \nabla^t \Gamma'(x, w, v, u)`, obtained from
$`\nabla^t \Gamma'(x)` by flipping its arguments, and the second that of
$`\nabla^t \Gamma'(x, u, v)`. For the expansion in a basis see
{forward}`hasDerivAt_ricciTensor_sum_of_isLeviCivitaConnection`.

The smoothness instances of the connections $`\nabla^s` are needed to state the Ricci tensor; they
hold for Levi-Civita connections of smooth metrics by
{name}`ContMDiffNondegenerateMetric.IsLeviCivitaConnection.contMDiffCovariantDerivative`. -/
theorem hasDerivAt_ricciTensor_of_isLeviCivitaConnection
    (hc : ContMDiffAt 𝓘(ℝ) IP 2 c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s)) (x : M)
    (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (LinearMap.trace ℝ (TangentSpace I x)
          (((((cov t).hom ((cov t).hom (cov t))
            (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) x).toLinearMap₁₂.compr₂
              (ContinuousLinearMap.coeLM ℝ)).flip v).flip u) -
        LinearMap.trace ℝ (TangentSpace I x)
          ((cov t).hom ((cov t).hom (cov t))
            (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) x u v)) t :=
  hasDerivAt_ricciTensor_of_hasDerivAt_difference
    (Eventually.of_forall (g.hasDerivAt_difference_of_isLeviCivitaConnection
      (hc.mdifferentiableAt (by norm_num)) hcov))
    (congrFun hcov.self_of_nhds.torsion x)
    (fun _ _ hX hZ ↦ g.contMDiffAt_covariantDerivative_apply_of_isLeviCivitaConnection
      hc hcov
      ((hX x).of_le (by simp)) ((hZ x).of_le (by simp)))
    u v

/-- *The Palatini identity in a basis.* In the setting of
{name}`hasDerivAt_ricciTensor_of_isLeviCivitaConnection`, for every basis {lean}`b` of $`T_x M`,

$`\partial_s \operatorname{Ric}^s(u, v) = \sum_i b_i^*((\nabla^t_{b_i} \Gamma')(v, u) - (\nabla^t_u \Gamma')(v, b_i))`
at $`s = t`,

where $`b_i^*` is the $`i`-th coordinate in {lean}`b`. -/
theorem hasDerivAt_ricciTensor_sum_of_isLeviCivitaConnection
    (hc : ContMDiffAt 𝓘(ℝ) IP 2 c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s)) (x : M)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (∑ i, b.repr ((cov t).hom ((cov t).hom (cov t))
          (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) x (b i) v u -
        (cov t).hom ((cov t).hom (cov t))
          (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) x u v (b i)) i) t := by
  classical
  refine (g.hasDerivAt_ricciTensor_of_isLeviCivitaConnection hc hcov x u v).congr_deriv ?_
  rw [← map_sub, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- *The Ricci tensor is stationary where the metric variation is parallel.* Let {lean}`g` be a
smooth family of nondegenerate metrics parametrized by {lean}`P`, let {lean}`c` be a parameter curve
which is $`C^2` at {lean}`t`, and let $`\nabla^s` be a Levi-Civita connection of $`g_{c s}` for $`s`
near {lean}`t`. If the first variation $`h = \delta_{c'(t)} g` is parallel for $`\nabla^t` near
{lean}`x`, as for the conformal variation $`h = \lambda g_{c t}` by a constant $`\lambda`, then
$`s \mapsto \operatorname{Ric}^s_x(u, v)` has derivative zero at {lean}`t`. -/
theorem hasDerivAt_ricciTensor_zero_of_derivBilinearTensor_eq_zero
    (hc : ContMDiffAt 𝓘(ℝ) IP 2 c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s)) {x : M}
    (hh : ∀ᶠ y in 𝓝 x,
      (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) y = 0)
    (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v) 0 t := by
  -- `Γ'` vanishes near `x`, so its covariant derivative vanishes at `x`.
  have hD : (cov t).hom ((cov t).hom (cov t))
      (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) x = 0 := by
    rw [((cov t).hom ((cov t).hom (cov t))).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((g.contMDiff_deriv_difference_of_isLeviCivitaConnection
        (hc.mdifferentiableAt (by norm_num)) hcov x).mdifferentiableAt
        (by simp)) (mdifferentiableAt_zeroSection ℝ _) Filter.univ_mem
      (hh.mono fun _ hy ↦ g.deriv_difference_eq_zero_of_derivBilinearTensor_eq_zero
        (hc.mdifferentiableAt (by norm_num)) hcov hy)]
    exact congrFun (CovariantDerivative.zero _) x
  have h := hasDerivAt_ricciTensor_of_hasDerivAt_curvatureTensor (D := 0) fun w ↦ by
    simpa [hD] using g.hasDerivAt_curvatureTensor_of_isLeviCivitaConnection hc hcov x w u v
  simpa only [map_zero] using h

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
