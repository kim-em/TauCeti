/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import scripts.DocRoles

set_option doc.verso true

/-!
# The second fundamental form of an immersion into a level set

Let $`f : M \to N` be a map into a manifold with a Riemannian metric and a metric-compatible
covariant derivative $`\nabla` on $`TN`. If an ambient vector field $`Y` is normal to $`f` near
$`x`, the pointwise Weingarten equation ({name}`TauCeti.inner_alongMap_mfderiv_of_eventually_mem`)
applied to the pulled-back field $`Y \circ f`, whose covariant derivative along $`f` is
$`\nabla_{df(v)} Y` ({name}`CovariantDerivative.alongMap_pullback`), gives

$`\langle B_x(v, w), Y(f(x)) \rangle = -\langle \nabla_{df(v)} Y, df(w) \rangle`

({forward}`TauCeti.inner_immersionSecondFundamentalFormAt_eq_neg_inner`).

If $`f` takes values in a level set of a $`C^2` function $`\rho : N \to \mathbb{R}` near $`x`, the
gradient of $`\rho` is such a field, and for the Levi-Civita connection
$`\langle \nabla_u \operatorname{grad}(\rho), w \rangle` is the Hessian of $`\rho`
({name}`ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient`). Hence

$`\langle B_x(v, w), \operatorname{grad}(\rho) \rangle = -\operatorname{Hess}(\rho)(df(v), df(w))`

({forward}`TauCeti.inner_immersionSecondFundamentalFormAt_mgradient`). In codimension one, with
$`\operatorname{grad}(\rho) \ne 0` at $`f(x)`, the normal space is the line spanned by
$`\operatorname{grad}(\rho)`, so

$`B_x(v, w) = -\left(\operatorname{Hess}(\rho)(df(v), df(w)) / |\operatorname{grad}(\rho)|^2\right) \operatorname{grad}(\rho)`

({forward}`TauCeti.immersionSecondFundamentalFormAt_eq_smul_mgradient`), and the shape operator of
the unit normal $`\nu = \operatorname{grad}(\rho) / |\operatorname{grad}(\rho)|` satisfies
$`\langle S_\nu v, w \rangle = -\operatorname{Hess}(\rho)(df(v), df(w)) / |\operatorname{grad}(\rho)|`
({forward}`TauCeti.inner_immersionShapeOperatorAt_normalize_mgradient`). The last formula holds in
any codimension, and both of its sides vanish where $`\operatorname{grad}(\rho) = 0`.

For a regular sublevel $`D = \{\rho \le a\}` the inclusion carries the inward unit normal to
$`-\operatorname{grad}(\rho) / |\operatorname{grad}(\rho)|`
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary")}`TauCeti.mfderiv_inwardUnitNormal_scalarRegularSublevel`)
and the boundary second fundamental form is
$`\mathrm{II} = \operatorname{Hess}(\rho) / |\operatorname{grad}(\rho)|` on the boundary tangent
space
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary")}`TauCeti.boundarySecondFundamentalForm_scalarRegularSublevel_apply`).
So for an immersion with values in the level set $`\{\rho = a\}` these formulas read
$`\langle B, \nu_{\mathrm{in}} \rangle = \mathrm{II}` and
$`\langle S_{\nu_{\mathrm{in}}} v, w \rangle = \mathrm{II}`, and in codimension one
$`B = \mathrm{II}\, \nu_{\mathrm{in}}`.

## Main results

* {forward}`TauCeti.inner_immersionSecondFundamentalFormAt_eq_neg_inner`: the Weingarten equation
  for an ambient field normal along $`f`.
* {forward}`TauCeti.inner_immersionSecondFundamentalFormAt_mgradient`:
  $`\langle B, \operatorname{grad}(\rho) \rangle = -\operatorname{Hess}(\rho)` on a level set.
* {forward}`TauCeti.immersionSecondFundamentalFormAt_eq_smul_mgradient`: the second fundamental form
  of a hypersurface in a level set.
* {forward}`TauCeti.inner_immersionShapeOperatorAt_normalize_mgradient`: the shape operator of an
  immersion into a level set in the direction
  $`\operatorname{grad}(\rho) / |\operatorname{grad}(\rho)|`, in any codimension.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the Weingarten equation and hypersurfaces).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Module
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {x : M}

/-- *The Weingarten equation for an ambient normal field.* For a metric-compatible covariant
derivative $`\nabla`, a map {lean}`f` which is $`C^2` at {lean}`x` and an ambient vector field
{lean}`Y`, differentiable at {lean}`f x` and normal to {lean}`f` near {lean}`x`,
$`\langle B_x(v, w), Y(f(x)) \rangle = -\langle \nabla_{df(v)} Y, df(w) \rangle`. -/
theorem inner_immersionSecondFundamentalFormAt_eq_neg_inner
    {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hf : ContMDiffAt I J 2 f x) {Y : Π y : N, TangentSpace J y} (hY : MDiffAt (T% Y) (f x))
    (hYn : ∀ᶠ y in 𝓝 x, Y (f y) ∈ orthogonalNormalSpace I J f y) (v w : TangentSpace I x) :
    ⟪immersionSecondFundamentalFormAt cov f x v w, Y (f x)⟫_ℝ =
      -⟪cov Y (f x) (mfderiv I J f x v), mfderiv I J f x w⟫_ℝ := by
  have hf1 : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  have hν := mdifferentiableAt_sectionCoord (F := F) f (fun y ↦ Y (f y)) (hY.comp x hf1)
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  have h := inner_alongMap_mfderiv_of_eventually_mem hcov hf hν hYn v w
  rw [alongMap_pullback cov f hf1 hY, ContinuousLinearMap.comp_apply] at h
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The gradient of a function {lean}`ρ` which is constant along {lean}`f` near {lean}`x` is normal
to {lean}`f` near {lean}`x`. -/
theorem eventually_mgradient_mem_orthogonalNormalSpace {ρ : N → ℝ}
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) :
    ∀ᶠ y in 𝓝 x, mgradient J ρ (f y) ∈ orthogonalNormalSpace I J f y := by
  filter_upwards [hlevel.eventually_nhds] with y hly
  exact mem_orthogonalNormalSpace_iff.2 fun u ↦ by
    rw [real_inner_comm]
    exact inner_mgradient_mfderiv_eq_zero_of_eventuallyEq_const y u hly

/-- *The second fundamental form paired with the gradient of a level function.* If {lean}`f` is
$`C^2` at {lean}`x` and takes values in a level set of a $`C^2` function {lean}`ρ` near {lean}`x`,
then
$`\langle B_x(v, w), \operatorname{grad}(\rho) \rangle = -\operatorname{Hess}(\rho)(df(v), df(w))`
for the Levi-Civita connection of {lean}`N`. -/
theorem inner_immersionSecondFundamentalFormAt_mgradient (hf : ContMDiffAt I J 2 f x)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) (v w : TangentSpace I x) :
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection J N) f x v w,
        mgradient J ρ (f x)⟫_ℝ =
      -hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [inner_immersionSecondFundamentalFormAt_eq_neg_inner
      (isMetricCompatible_leviCivitaConnection J (M := N)) hf (mdifferentiableAt_mgradient hρ)
      (eventually_mgradient_mem_orthogonalNormalSpace hlevel) v w,
    J.hessian_eq_inner_leviCivitaConnection_mgradient]

/-- *The second fundamental form of a hypersurface in a level set.* If the normal space of {lean}`f`
at {lean}`x` is a line, {lean}`f` takes values in a level set of a $`C^2` function {lean}`ρ` near
{lean}`x` and $`\operatorname{grad}(\rho) \ne 0` at {lean}`f x`, then
$`B_x(v, w) = -\left(\operatorname{Hess}(\rho)(df(v), df(w)) / |\operatorname{grad}(\rho)|^2\right) \operatorname{grad}(\rho)`.
-/
theorem immersionSecondFundamentalFormAt_eq_smul_mgradient (hf : ContMDiffAt I J 2 f x)
    (hline : finrank ℝ (orthogonalNormalSpace I J f x) = 1)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) (hne : mgradient J ρ (f x) ≠ 0)
    (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection J N) f x v w =
      -(hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) /
          ‖mgradient J ρ (f x)‖ ^ 2) • mgradient J ρ (f x) := by
  have hmem : mgradient J ρ (f x) ∈ orthogonalNormalSpace I J f x :=
    (eventually_mgradient_mem_orthogonalNormalSpace hlevel).self_of_nhds
  rw [immersionSecondFundamentalFormAt_eq_inner_div_norm_sq_smul hline hmem hne v w,
    inner_immersionSecondFundamentalFormAt_mgradient hf hρ hlevel v w, neg_div]

/-- *The shape operator of an immersion into a level set.* If {lean}`f` is $`C^2` at {lean}`x` and
takes values in a level set of a $`C^2` function {lean}`ρ` near {lean}`x`, then in the direction
$`\nu = \operatorname{grad}(\rho) / |\operatorname{grad}(\rho)|` the shape operator satisfies
$`\langle S_\nu v, w \rangle = -\operatorname{Hess}(\rho)(df(v), df(w)) / |\operatorname{grad}(\rho)|`.
This holds in any codimension; where $`\operatorname{grad}(\rho) = 0` both sides vanish. -/
theorem inner_immersionShapeOperatorAt_normalize_mgradient
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] (hf : ContMDiffAt I J 2 f x)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) (v w : TangentSpace I x) :
    ⟪immersionShapeOperatorAt (leviCivitaConnection J N) f x
        (NormedSpace.normalize (mgradient J ρ (f x))) v, w⟫_ℝ =
      -hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) /
        ‖mgradient J ρ (f x)‖ := by
  rw [inner_immersionShapeOperatorAt, NormedSpace.normalize, inner_smul_right,
    inner_immersionSecondFundamentalFormAt_mgradient hf hρ hlevel v w]
  ring

end TauCeti
