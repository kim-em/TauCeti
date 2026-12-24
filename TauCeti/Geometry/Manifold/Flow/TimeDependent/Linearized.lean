/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized flow along a solution

Let $`X` be a jointly $`C^1` time-dependent vector field on a boundaryless manifold $`M` modelled on
a complete normed space, and let $`\gamma : \mathbb{R} \to M` be a solution defined for all time,
$`\gamma'(u) = X(u, \gamma(u))`. The time map $`\varphi_{0,t}`, the value of
{name}`TauCeti.timeDependentFlowOf` at $`X`, $`0` and $`t`, is defined near $`\gamma 0` and carries
it to $`\gamma t`, and it is a local diffeomorphism there, with local inverse the time map from $`t`
back to $`0` ({name}`TauCeti.isLocalDiffeomorphAt_timeDependentFlowOf`). Its differential is
therefore a continuous linear equivalence

$`\Phi(t) = d\varphi_{0,t}(\gamma(0)) : T_{\gamma(0)} M \simeq T_{\gamma(t)} M`,

the *linearized flow along $`\gamma`* ({forward}`TauCeti.linearizedFlowAlong`). Unlike
{name}`TauCeti.timeDependentFlowMFDerivEquiv`, which is defined at every point for a field with
complete suspension, no completeness of the field is needed: only the flow along $`\gamma` is used.
It starts at the identity ({forward}`TauCeti.linearizedFlowAlong_zero`), and the tangent vector
$`\Phi(t) v` at $`\gamma t` depends continuously on the pair $`(t, v)`
({forward}`TauCeti.continuous_linearizedFlowAlong`): this is the regularity of $`\Phi` as a family
of linear maps along the curve that the Conley–Zehnder index of a capped orbit takes as input.

For a solution with $`\gamma T = \gamma 0` (for instance a $`T`-periodic one), $`\Phi(T)` is the
differential of the return map $`\varphi_{0,T}` at its fixed point $`\gamma 0`, and the solution is
nondegenerate, in the sense that $`\gamma 0` is a nondegenerate fixed point of the return map,
exactly when $`\Phi(T)` fixes no nonzero tangent vector
({forward}`TauCeti.isNondegenerateFixedPt_iff_linearizedFlowAlong`).

For a contractible $`1`-periodic solution $`x`, the family $`\Phi(t)`, $`t \in [0, 1]`, is read
along the based loop $`\operatorname{orbitLoop}(x)` of the orbit
({forward}`TauCeti.orbitLinearizedFlow`), the form in which the Conley–Zehnder index of the cap
classes of the orbit takes it.

Running the solution backwards, $`\gamma' u = \gamma (\theta - u)`, solves the equation of the field
$`X' u = -X (\theta - u)`. When the suspension of $`X` is complete, the flow of $`X'` is the flow of
$`X` with reversed times, so the linearized flow along $`\gamma'` satisfies
$`\Phi'(t) \circ \Phi(\theta) = \Phi(\theta - t)`
({forward}`TauCeti.linearizedFlowAlong_comp_const_sub_apply`). Along the loop of the reflected orbit
{name}`TauCeti.reflectOrbit` this reads $`\Phi'(t) \circ \Phi(1) = \Phi(1 - t)`
({forward}`TauCeti.orbitLinearizedFlow_reflectOrbit_apply`), the relation under which reflecting a
capped orbit negates its Conley–Zehnder index.

## Main definitions

* {forward}`TauCeti.linearizedFlowAlong`: the linearized flow along a solution.
* {forward}`TauCeti.orbitLinearizedFlow`: the linearized flow along the loop of a contractible
  orbit.

## Main results

* {forward}`TauCeti.linearizedFlowAlong_apply`: it is the differential of the time map of the flow.
* {forward}`TauCeti.continuous_linearizedFlowAlong`: it is continuous as a family of tangent
  vectors.
* {forward}`TauCeti.isNondegenerateFixedPt_iff_linearizedFlowAlong`: nondegeneracy of a solution
  returning to its starting point, in terms of its linearized flow up to the return time.
* {forward}`TauCeti.continuous_orbitLinearizedFlow`,
  {forward}`TauCeti.isNondegenerateFixedPt_iff_orbitLinearizedFlow`: the same along the loop of an
  orbit.
* {forward}`TauCeti.linearizedFlowAlong_comp_const_sub_apply`,
  {forward}`TauCeti.orbitLinearizedFlow_reflectOrbit_apply`: the linearized flow along the solution
  run backwards, and along the loop of the reflected orbit.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (the linearized flow along a periodic orbit, whose
  Conley–Zehnder index grades the orbit).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] {X : ℝ → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  {γ : ℝ → M} (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))

/-- The *linearized flow along a solution* {lean}`γ` of a jointly $`C^1` time-dependent field
{lean}`X`: the differential $`d\varphi_{0,t}(\gamma(0)) : T_{\gamma(0)} M \simeq T_{\gamma(t)} M` of
the time map of the flow from $`0` to {lean}`t`, which is a local diffeomorphism at {lean}`γ 0`
carrying it to {lean}`γ t`. Tangent spaces of {lean}`M` are the model space {lean}`E` by definition,
so the differential, valued in the tangent space at $`\varphi_{0,t}(\gamma 0)`, is read in the
tangent space at the same point {lean}`γ t`. -/
def linearizedFlowAlong (t : ℝ) : TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t) :=
  (isLocalDiffeomorphAt_timeDependentFlowOf le_rfl hX
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 t)).mfderivToContinuousLinearEquiv
    (by simp)

/-- The linearized flow along a solution is the differential of the time map of the flow. -/
@[simp]
theorem linearizedFlowAlong_apply (t : ℝ) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX hγ t v = mfderiv I I (timeDependentFlowOf X 0 t) (γ 0) v :=
  (rfl)

/-- The linearized flow along a solution starts at the identity. -/
theorem linearizedFlowAlong_zero (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX hγ 0 v = v := by
  rw [linearizedFlowAlong_apply, mfderiv_timeDependentFlowOf_self]
  exact ContinuousLinearMap.id_apply v

/-- *The linearized flow is continuous along the solution.* The tangent vector $`\Phi(t) v` at
$`\gamma t` is a continuous function of the time $`t` and the vector $`v`. -/
theorem continuous_linearizedFlowAlong :
    Continuous fun q : ℝ × TangentSpace I (γ 0) ↦
      (⟨γ q.1, linearizedFlowAlong hX hγ q.1 q.2⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  have h := (contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod (m := 0) (by simp) hX q.2
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 q.1)).continuousAt
  refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  -- The flow carries `γ 0` to `γ t`, so the two tangent vectors have the same base point.
  rw [linearizedFlowAlong_apply, timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ 0 p.1]

/-- *Nondegeneracy of a returning solution through its linearized flow.* A solution {lean}`γ` that
returns to its starting point at time {lean}`T` (for instance a {lean}`T`-periodic solution) is
nondegenerate, in the sense that {lean}`γ 0` is a nondegenerate fixed point of the return map
$`\varphi_{0,T}`, exactly when the linearized flow up to time {lean}`T` fixes no nonzero tangent
vector. -/
theorem isNondegenerateFixedPt_iff_linearizedFlowAlong {T : ℝ} (hγT : γ T = γ 0) :
    IsNondegenerateFixedPt I (timeDependentFlowOf X 0 T) (γ 0) ↔
      ∀ v : TangentSpace I (γ 0), linearizedFlowAlong hX hγ T v = v → v = 0 := by
  have hfix : Function.IsFixedPt (timeDependentFlowOf X 0 T) (γ 0) :=
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ 0 T).trans hγT
  simp only [isNondegenerateFixedPt_iff, hfix, mdifferentiableAt_timeDependentFlowOf hX
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 T), linearizedFlowAlong_apply,
    true_and]
  -- The two sides differ only in reading `dφ_{0,T}(γ 0) v` in `T_(γ 0) M` or in `T_(γ T) M`,
  -- both of which are the model space `E`.
  exact Iff.rfl

/-- *The linearized flow along the solution run backwards.* If the suspension of {lean}`X` is
complete, {lean}`X'` is {lean}`X` run backwards from the time {lean}`θ`, $`X' u = -X (\theta - u)`,
and $`\gamma'` is the solution $`u \mapsto \gamma (\theta - u)` of {lean}`X'`, then the linearized
flow $`\Phi'` along $`\gamma'` is read off the linearized flow $`\Phi` along {lean}`γ`:
$`\Phi'(t) (\Phi(\theta) v) = \Phi(\theta - t) v`. Both sides are the differential at {lean}`γ 0` of
the flow of {lean}`X` from $`0` to $`\theta - t`, the left side factored through the time {lean}`θ`.
-/
theorem linearizedFlowAlong_comp_const_sub_apply
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    {X' : ℝ → (x : M) → TangentSpace I x}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    {θ : ℝ} (hX'X : ∀ u y, X' u y = -X (θ - u) y)
    (hγ' : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ γ (θ - u)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (γ (θ - u)))))
    (t : ℝ) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX' hγ' t (linearizedFlowAlong hX hγ θ v) =
      linearizedFlowAlong hX hγ (θ - t) v := by
  have hdom (s t : ℝ) (y : M) : ((s, t), y) ∈ timeDependentFlowDomain X :=
    mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _)
  have hpt : γ (θ - 0) = timeDependentFlowOf X 0 θ (γ 0) := by
    rw [sub_zero, timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ]
  have hflow : timeDependentFlowOf X' 0 t = timeDependentFlowOf X θ (θ - t) := by
    rw [timeDependentFlowOf_eq_timeDependentFlowOf_sub hcomplete hX hX' hX'X, sub_zero]
  -- Unfold the three linearized flows to differentials of time maps (`linearizedFlowAlong_apply`,
  -- which holds by `rfl`). The inner vector lies in the tangent space at `γ θ` and the outer
  -- differential starts at `γ (θ - 0)`; the goal is well typed only because both tangent spaces
  -- are the model space `E`, so `rw`/`simp` with `linearizedFlowAlong_apply` reject it, and the
  -- differentials are read as maps of `E` here.
  change (mfderiv I I (timeDependentFlowOf X' 0 t) (γ (θ - 0)) : E →L[ℝ] E)
      (mfderiv I I (timeDependentFlowOf X 0 θ) (γ 0) v) =
    (mfderiv I I (timeDependentFlowOf X 0 (θ - t)) (γ 0) : E →L[ℝ] E) v
  rw [hflow, mfderiv_timeDependentFlowOf_trans_of_mem hX (hdom 0 θ (γ 0)) (hdom θ (θ - t) _)]
  -- The flow of `X` carries `γ 0` to `γ θ`, the starting point of `γ'`.
  exact congrArg (fun y ↦ (mfderiv I I (timeDependentFlowOf X θ (θ - t)) y : E →L[ℝ] E)
    (mfderiv I I (timeDependentFlowOf X 0 θ) (γ 0) v)) hpt

omit hγ

/-! ### The linearized flow along the loop of a contractible orbit -/

/-- The *linearized flow along the loop of a contractible $`1`-periodic solution* {lean}`x`: the
linearized flow $`\Phi(t) : T_{x 0} M \simeq T_{x t} M` along {lean}`x`
({name}`TauCeti.linearizedFlowAlong`), for the times $`t \in [0, 1]` that parametrize the loop
{lean}`TauCeti.orbitLoop x`. Tangent spaces of {lean}`M` are the model space {lean}`E` by
definition, so it is read between the tangent spaces at the points of the loop.
-/
def orbitLinearizedFlow (x : contractiblePeriodicSolutions X 1) (t : unitInterval) :
    TangentSpace I (orbitLoop x 0) ≃L[ℝ] TangentSpace I (orbitLoop x t) :=
  linearizedFlowAlong hX
    (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1 t

/-- The linearized flow along the loop of an orbit is the differential of the time map of the
flow. -/
@[simp]
theorem orbitLinearizedFlow_apply (x : contractiblePeriodicSolutions X 1) (t : unitInterval)
    (v : TangentSpace I (orbitLoop x 0)) :
    orbitLinearizedFlow hX x t v = mfderiv I I (timeDependentFlowOf X 0 t) (x.val 0) v :=
  linearizedFlowAlong_apply hX _ t v

/-- The linearized flow along the loop of an orbit starts at the identity. -/
theorem orbitLinearizedFlow_zero (x : contractiblePeriodicSolutions X 1)
    (v : TangentSpace I (orbitLoop x 0)) : orbitLinearizedFlow hX x 0 v = v :=
  linearizedFlowAlong_zero hX _ v

/-- *The linearized flow is continuous along the loop of an orbit.* The tangent vector $`\Phi(t) v`
at the point $`t` of the loop of {lean}`x` is a continuous function of $`t \in [0, 1]` and of $`v`.
-/
theorem continuous_orbitLinearizedFlow (x : contractiblePeriodicSolutions X 1) :
    Continuous fun q : unitInterval × TangentSpace I (orbitLoop x 0) ↦
      (⟨orbitLoop x q.1, orbitLinearizedFlow hX x q.1 q.2⟩ : TangentBundle I M) := by
  have hx := (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1
  refine ((continuous_linearizedFlowAlong hX hx).comp
    (continuous_subtypeVal.prodMap continuous_id)).congr fun q ↦ ?_
  -- The point `t` of the loop is `x t`; the tangent vectors over it are elements of `E`.
  have h : ∀ (b : M) (w : E), b = x.val q.1 →
      (⟨x.val q.1, w⟩ : TangentBundle I M) = ⟨b, w⟩ := by
    rintro _ _ rfl
    rfl
  exact h _ _ (orbitLoop_apply x q.1)

/-- *Nondegeneracy of a contractible orbit through its linearized flow.* A contractible
$`1`-periodic solution {lean}`x` is nondegenerate, in the sense that {lean}`x.val 0` is a
nondegenerate fixed point of the return map $`\varphi_{0,1}`, exactly when the linearized flow at
the end of its loop fixes no nonzero tangent vector. -/
theorem isNondegenerateFixedPt_iff_orbitLinearizedFlow (x : contractiblePeriodicSolutions X 1) :
    IsNondegenerateFixedPt I (timeDependentFlowOf X 0 1) (x.val 0) ↔
      ∀ v : TangentSpace I (orbitLoop x 0), orbitLinearizedFlow hX x 1 v = v → v = 0 :=
  isNondegenerateFixedPt_iff_linearizedFlowAlong hX _ <| by
    simpa using (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2 0

/-- *The linearized flow along the reflected orbit.* If the suspension of {lean}`X` is complete and
{lean}`X' t = -X (1 - t)`, the linearized flow $`\Phi'` along the loop of the reflected orbit
{name}`TauCeti.reflectOrbit`, $`t \mapsto x (1 - t)`, is read off the linearized flow $`\Phi` along
the loop of {lean}`x`: $`\Phi'(t) \circ \Phi(1) = \Phi(1 - t)`. This is the relation between the two
families under which the Conley–Zehnder indices of reflected caps are opposite
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.Grading")}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_reflect`).
-/
theorem orbitLinearizedFlow_reflectOrbit_apply
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    {X' : ℝ → (x : M) → TangentSpace I x}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    (hX'X : ∀ t y, X' t y = -X (1 - t) y) (x : contractiblePeriodicSolutions X 1)
    (t : unitInterval) (v : TangentSpace I (orbitLoop x 0)) :
    orbitLinearizedFlow hX' (reflectOrbit hX'X x) t (orbitLinearizedFlow hX x 1 v) =
      orbitLinearizedFlow hX x (unitInterval.symm t) v := by
  -- The reflected orbit is the solution `t ↦ x (1 - t)` of `X'`.
  have key : ∀ x' : contractiblePeriodicSolutions X' 1, x'.val = (fun t ↦ x.val (1 - t)) →
      orbitLinearizedFlow hX' x' t (orbitLinearizedFlow hX x 1 v) =
        orbitLinearizedFlow hX x (unitInterval.symm t) v := by
    rintro ⟨_, _⟩ rfl
    -- The time `unitInterval.symm t` of the loop is `1 - t`.
    rw [orbitLinearizedFlow_apply hX x (unitInterval.symm t) v, unitInterval.coe_symm_eq]
    -- `orbitLinearizedFlow` is by definition `linearizedFlowAlong` along the orbit, whose loop
    -- starts at `x 0`, and `linearizedFlowAlong_apply` holds by `rfl`.
    exact linearizedFlowAlong_comp_const_sub_apply hX _ hcomplete hX' hX'X _ t v
  exact key _ (funext (reflectOrbit_apply hX'X x))

end TauCeti
