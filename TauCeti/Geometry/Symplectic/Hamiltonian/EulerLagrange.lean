/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler–Lagrange equations and Hamilton's equations

Let $`E` be a real normed space, the configuration space of a mechanical system, and let
$`L : E \times E \to \mathbb{R}` be a Lagrangian, a function of positions $`q` and velocities $`v`.
Its *Legendre map* $`FL(q, v) = (q, \partial_v L(q, v))` ({forward}`TauCeti.linearLegendreMap`)
takes values in the linear cotangent space $`E \times E'`, with $`E'` the continuous dual, which
carries the canonical symplectic form $`\omega((q, p), (q', p')) = p'(q) - p(q')`
({name}`TauCeti.strongDualCotangentSymplecticForm`). This is the bundle-chart description of the
Legendre map $`TM \to T^*M` of a Lagrangian on a manifold
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Basic")}`TauCeti.legendreMap`),
whose charts identify the canonical symplectic form of $`T\cdot M` with this linear one.

Suppose the momentum $`p = \partial_v L(q, v)` can be solved for the velocity, by a map $`w` with
$`\partial_v L(q, w(q, p)) = p`; for a hyperregular Lagrangian, whose Legendre map is a bijection,
$`w(q, p)` is the velocity component of $`FL^{-1}(q, p)`. The *Hamiltonian* of $`L` is then

$`H(q, p) = p(w(q, p)) - L(q, w(q, p))` ({forward}`TauCeti.legendreHamiltonian`),

the energy $`E_L(q, v) = \partial_v L(q, v)(v) - L(q, v)` expressed in the momentum
({forward}`TauCeti.legendreHamiltonian_linearLegendreMap`). At a point where $`w` and $`L` are
differentiable and $`w` solves for the velocity, the derivative of $`w` drops out of the derivative
of $`H`, which is $`(\delta q, \delta p) \mapsto -\partial_q L(q, w) \delta q + \delta p(w)`
({forward}`TauCeti.hasFDerivAt_legendreHamiltonian`). These results, and energy conservation below,
hold for an arbitrary real normed space $`E`. The Hamiltonian vector field and the trajectory
results that follow assume in addition that $`E` is finite-dimensional, as the Hamiltonian vector
field API on $`E \times E'` does. With the convention $`\iota_{X_H} \omega = dH`, the Hamiltonian
vector field of $`H` is therefore

$`X_H(q, p) = (w(q, p), \partial_q L(q, w(q, p)))`

({forward}`TauCeti.hamiltonianVectorField_legendreHamiltonian`): Hamilton's equations
$`q' = \partial_p H`, $`p' = -\partial_q H` read $`q' = w(q, p)` and
$`p' = \partial_q L(q, w(q, p))`.

For finite-dimensional $`E`, this gives the equivalence of the Lagrangian and Hamiltonian
descriptions of the motion. A curve $`q` with velocity $`v` satisfies the *Euler–Lagrange
equations*

$`\frac{d}{dt} \partial_v L(q, v) = \partial_q L(q, v)`

exactly when its Legendre lift $`t \mapsto FL(q(t), v(t))` is an integral curve of $`X_H`
({forward}`TauCeti.hasDerivAt_linearLegendreMap_iff`). Conversely, the first equation of Hamilton is
the *second-order property*: along an integral curve of $`X_H` the position moves with the velocity
$`w(q, p)` ({forward}`TauCeti.hasDerivAt_fst_of_hasDerivAt_hamiltonianVectorField`). Hence, if $`w`
solves the momentum for the velocity along an integral curve $`\gamma = (q, p)` of $`X_H` near a
time $`t`, then the velocity field $`v = w \circ \gamma` satisfies $`q'(t) = v(t)`, the Legendre
lift $`FL(q(t), v(t))` is $`\gamma t`, and the Euler–Lagrange equation for $`q` and $`v` holds at
$`t` ({forward}`TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField`). The energy $`E_L`,
which is $`H` along the Legendre lift, is conserved along every solution of the Euler–Lagrange
equations with differentiable velocity ({forward}`TauCeti.energy_eq_of_eulerLagrange`); this needs
neither an inverse $`w` nor finite dimensionality.

Energy conservation and the equivalence of the Euler–Lagrange and Hamilton equations are the
constant case of statements about a time-dependent Lagrangian
$`L : \mathbb{R} \to E \times E \to \mathbb{R}`, which are proved first. Write $`\partial_t L` for
its time derivative $`\operatorname{timeFDeriv}(\operatorname{uncurry}(L))`. By the chain rule
$`\frac{d}{dt} L(t, q, v) = \partial_t L + \partial_q L(q') + \partial_v L(v')`
({forward}`TauCeti.hasDerivAt_timeDependent_comp_prodMk`), along a solution of the time-dependent
Euler–Lagrange equations $`\frac{d}{dt} \partial_v L(t, q, v) = \partial_q L(t, q, v)` the energy
changes at the rate $`-\partial_t L` ({forward}`TauCeti.hasDerivAt_energy_of_eulerLagrange`). These
equations hold at $`t` exactly when the Legendre lift $`s \mapsto FL_s(q(s), v(s))` solves the
Hamilton equations of $`H_t` at $`t`
({forward}`TauCeti.hasDerivAt_timeDependent_linearLegendreMap_iff`). Their form on the extended
phase space is in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.TimeDependent`.

The Euler–Lagrange equations also come directly from the Lagrangian side. Let $`X` be a vector at
$`(q, v)` with base component $`v`. It solves the Lagrangian equation
$`\omega(dFL\, X, dFL\, W) = dE_L(W)` for every $`W`, that is $`\iota_X (FL^* \omega) = dE_L`,
exactly when the momentum changes along $`X` by the force,
$`d(\partial_v L)(X) = \partial_q L(q, v)`
({forward}`TauCeti.symplecticForm_fderiv_linearLegendreMap_apply_eq_iff`): pairing with a horizontal
direction $`(b, 0)`, the mixed second derivatives of $`L` occur on both sides and cancel. So a curve
$`(q, v)` with velocity $`X` at $`t` satisfies the Euler–Lagrange equation at $`t`
({forward}`TauCeti.eulerLagrange_of_hasDerivAt_of_symplecticForm`). Conversely, the velocity of a
solution of the Euler–Lagrange equation solves the Lagrangian equation
({forward}`TauCeti.symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange`). This needs
no inverse of the Legendre map; it is the coordinate form of the Lagrangian vector field of a
Lagrangian on a manifold.

No convexity or global invertibility of the Legendre map is assumed: all statements are pointwise
along the curve, so they apply equally to a local inverse of the Legendre map of a regular
Lagrangian.

For the Lagrangian $`L(q, v) = (m / 2) \|v\|^2 - U(q)` of a particle of nonzero mass $`m` in a
potential $`U` on an inner product space, the momentum is $`m \langle v, \cdot \rangle`, the
velocity is recovered as $`m^{-1} p^\sharp` from the Riesz representative $`p^\sharp` of $`p`, and
the Hamiltonian is the total energy $`\|p\|^2 / (2 m) + U(q)`
({forward}`TauCeti.legendreHamiltonian_kinetic_sub_potential`).

## Main definitions

* {forward}`TauCeti.linearLegendreMap` $`L`: the Legendre map
  $`(q, v) \mapsto (q, \partial_v L(q, v))`.
* {forward}`TauCeti.legendreHamiltonian` $`L` $`w`: the Hamiltonian
  $`(q, p) \mapsto p(w(q, p)) - L(q, w(q, p))`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 12, 14 and 15.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 7.3 and 7.4.
-/

public section

namespace TauCeti

open ContinuousLinearMap Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The Legendre map and the Hamiltonian -/

/-- The *Legendre map* of a Lagrangian $`L : E \times E \to \mathbb{R}` on a linear configuration
space, $`(q, v) \mapsto (q, \partial_v L(q, v))`, with values in the linear cotangent space
$`E \times E'`. -/
noncomputable def linearLegendreMap (L : E × E → ℝ) (x : E × E) : E × StrongDual ℝ E :=
  (x.1, fderiv ℝ (fun v ↦ L (x.1, v)) x.2)

@[simp]
theorem linearLegendreMap_fst (L : E × E → ℝ) (x : E × E) : (linearLegendreMap L x).1 = x.1 :=
  (rfl)

@[simp]
theorem linearLegendreMap_snd (L : E × E → ℝ) (x : E × E) :
    (linearLegendreMap L x).2 = fderiv ℝ (fun v ↦ L (x.1, v)) x.2 :=
  (rfl)

/-- Lagrangians that agree near {lean}`x` have Legendre maps that agree near {lean}`x`. -/
theorem _root_.Filter.EventuallyEq.linearLegendreMap {L₁ L₂ : E × E → ℝ} {x : E × E}
    (h : L₁ =ᶠ[𝓝 x] L₂) : linearLegendreMap L₁ =ᶠ[𝓝 x] linearLegendreMap L₂ := by
  filter_upwards [h.eventually_nhds] with y hy
  refine Prod.ext rfl ?_
  rw [linearLegendreMap_snd, linearLegendreMap_snd]
  exact Filter.EventuallyEq.fderiv_eq
    (((continuous_const.prodMk continuous_id).tendsto y.2).eventually hy)

/-- Lagrangians that agree near {lean}`x` have energies
$`E_L(q, v) = \partial_v L(q, v)(v) - L(q, v)` that agree near {lean}`x`. -/
theorem _root_.Filter.EventuallyEq.linearLegendreMap_snd_apply_sub {L₁ L₂ : E × E → ℝ}
    {x : E × E} (h : L₁ =ᶠ[𝓝 x] L₂) :
    (fun y ↦ (linearLegendreMap L₁ y).2 y.2 - L₁ y) =ᶠ[𝓝 x]
      fun y ↦ (linearLegendreMap L₂ y).2 y.2 - L₂ y :=
  (h.linearLegendreMap.and h).mono fun y hy ↦ by dsimp only; rw [hy.1, hy.2]

/-- The *Hamiltonian* of a Lagrangian {lean}`L`, given a map {lean}`w` solving the momentum for the
velocity: $`H(q, p) = p(w(q, p)) - L(q, w(q, p))`. When $`\partial_v L(q, w(q, p)) = p`, this is the
energy of {lean}`L` at the velocity $`w(q, p)`
({forward}`TauCeti.legendreHamiltonian_linearLegendreMap`).
-/
noncomputable def legendreHamiltonian (L : E × E → ℝ) (w : E × StrongDual ℝ E → E)
    (z : E × StrongDual ℝ E) : ℝ :=
  z.2 (w z) - L (z.1, w z)

theorem legendreHamiltonian_apply (L : E × E → ℝ) (w : E × StrongDual ℝ E → E)
    (z : E × StrongDual ℝ E) : legendreHamiltonian L w z = z.2 (w z) - L (z.1, w z) :=
  (rfl)

/-- On the image of the Legendre map, the Hamiltonian is the energy
$`E_L(q, v) = \partial_v L(q, v)(v) - L(q, v)`, provided {lean}`w` recovers the velocity. -/
theorem legendreHamiltonian_linearLegendreMap {L : E × E → ℝ} {w : E × StrongDual ℝ E → E}
    {x : E × E} (hw : w (linearLegendreMap L x) = x.2) :
    legendreHamiltonian L w (linearLegendreMap L x) =
      fderiv ℝ (fun v ↦ L (x.1, v)) x.2 x.2 - L x := by
  simp [legendreHamiltonian_apply, hw]

/-- *The derivative of the Hamiltonian.* If {lean}`w` solves the momentum $`p` for the velocity at
$`z = (q, p)`, that is $`\partial_v L(q, w(z)) = p`, then the derivative of the Hamiltonian at
{lean}`z` is $`(\delta q, \delta p) \mapsto -\partial_q L(q, w(z)) \delta q + \delta p(w(z))`. The
derivative of {lean}`w` does not contribute. -/
theorem hasFDerivAt_legendreHamiltonian {L : E × E → ℝ} {w : E × StrongDual ℝ E → E}
    {z : E × StrongDual ℝ E} (hw : DifferentiableAt ℝ w z)
    (hL : DifferentiableAt ℝ L (z.1, w z))
    (hp : fderiv ℝ (fun v ↦ L (z.1, v)) (w z) = z.2) :
    HasFDerivAt (legendreHamiltonian L w)
      ((-fderiv ℝ (fun q ↦ L (q, w z)) z.1).coprod (apply ℝ ℝ (w z))) z := by
  have h₁ := (hasFDerivAt_snd (p := z)).clm_apply hw.hasFDerivAt
  have h₂ : HasFDerivAt (fun y : E × StrongDual ℝ E ↦ L (y.1, w y))
      ((fderiv ℝ L (z.1, w z)).comp ((fst ℝ E (StrongDual ℝ E)).prod (fderiv ℝ w z))) z :=
    hL.hasFDerivAt.comp z (hasFDerivAt_fst.prodMk hw.hasFDerivAt)
  unfold legendreHamiltonian
  refine (h₁.sub h₂).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  -- Split the derivative of `L` into its slices; the fibre slice at `w z` is `p = z.2`.
  have hr := congrArg (fun f : E →L[ℝ] ℝ ↦ f (fderiv ℝ w z δ)) (fderiv_slice_right hL)
  have hl := congrArg (fun f : E →L[ℝ] ℝ ↦ f δ.1) (fderiv_slice_left hL)
  simp only [hp, coe_comp, Function.comp_apply, inr_apply, inl_apply] at hr hl
  have hsplit : fderiv ℝ L (z.1, w z) (δ.1, fderiv ℝ w z δ) =
      fderiv ℝ L (z.1, w z) (δ.1, 0) + fderiv ℝ L (z.1, w z) (0, fderiv ℝ w z δ) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [sub_apply, add_apply, coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, coe_fst', flip_apply, coe_snd', apply_apply, coprod_apply,
    neg_apply, hsplit, ← hr, hl]
  ring

/-! ### Energy balance and conservation of energy -/

/-- *The chain rule for a time-dependent Lagrangian along a curve.* Let
$`L : \mathbb{R} \to E \times E \to \mathbb{R}` be jointly differentiable at {lean}`(t, q t, v t)`,
and let {lean}`q` and {lean}`v` have derivatives {lean}`q'` and {lean}`v'` at {lean}`t`. Then
$`s \mapsto L(s, q s, v s)` has derivative $`\partial_t L + \partial_q L(q') + \partial_v L(v')` at
{lean}`t`. -/
theorem hasDerivAt_timeDependent_comp_prodMk {L : ℝ → E × E → ℝ} {q v : ℝ → E} {q' v' : E}
    {t : ℝ} (hL : DifferentiableAt ℝ (Function.uncurry L) (t, (q t, v t)))
    (hq : HasDerivAt q q' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ L s (q s, v s))
      (timeFDeriv (Function.uncurry L) t (q t, v t) + fderiv ℝ (fun y ↦ L t (y, v t)) (q t) q' +
        fderiv ℝ (fun u ↦ L t (q t, u)) (v t) v') t := by
  have hLc := hasDerivAt_comp_prodMk hL (hq.prodMk hv)
  rw [← fderiv_timeSlice hL, fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
    (hasFDerivAt_timeSlice hL).differentiableAt] at hLc
  simpa only [Function.uncurry_apply_pair, add_assoc] using hLc

/-- *Energy balance.* Let {lean}`q` solve the time-dependent Euler–Lagrange equation
$`\frac{d}{dt} \partial_v L(t, q, v) = \partial_q L(t, q, v)` at {lean}`t` with velocity {lean}`v`
differentiable at {lean}`t`, and let {lean}`L` be jointly differentiable at {lean}`(t, q t, v t)`.
Then the energy $`E_L(s) = \partial_v L(s, q(s), v(s))(v(s)) - L(s, q(s), v(s))` has derivative
$`-\partial_t L(t, q(t), v(t))` at {lean}`t`. -/
theorem hasDerivAt_energy_of_eulerLagrange {L : ℝ → E × E → ℝ} {q v : ℝ → E} {t : ℝ}
    (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ (Function.uncurry L) (t, (q t, v t))) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s) (v s) - L s (q s, v s))
      (-timeFDeriv (Function.uncurry L) t (q t, v t)) t :=
  ((hEL.clm_apply hv.hasDerivAt).sub
    (hasDerivAt_timeDependent_comp_prodMk hL hq hv.hasDerivAt)).congr_deriv (by abel)

/-- *Conservation of energy.* Let {lean}`q` solve the Euler–Lagrange equations with a differentiable
velocity {lean}`v` at every time, with {lean}`L` differentiable along the curve. Then the energy
$`E_L(q, v) = \partial_v L(q, v)(v) - L(q, v)` is constant along the curve. -/
theorem energy_eq_of_eulerLagrange {L : E × E → ℝ} {q v : ℝ → E}
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t)
    (hL : ∀ t, DifferentiableAt ℝ L (q t, v t)) (hv : ∀ t, DifferentiableAt ℝ v t) (s t : ℝ) :
    fderiv ℝ (fun u ↦ L (q s, u)) (v s) (v s) - L (q s, v s) =
      fderiv ℝ (fun u ↦ L (q t, u)) (v t) (v t) - L (q t, v t) := by
  -- The energy balance for the constant family `fun _ ↦ L`, whose time derivative vanishes.
  have hderiv (r : ℝ) : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s) (v s) - L (q s, v s)) 0 r := by
    have hL' : DifferentiableAt ℝ (Function.uncurry fun _ : ℝ ↦ L) (r, (q r, v r)) := by
      simpa only [Function.uncurry_def, Function.comp_def] using
        (hL r).comp (r, (q r, v r)) differentiableAt_snd
    have h := hasDerivAt_energy_of_eulerLagrange (L := fun _ ↦ L) (hq r) (hEL r) hL' (hv r)
    rwa [(hasDerivAt_parameterCurve hL').unique (hasDerivAt_const r (L (q r, v r))),
      neg_zero] at h
  exact is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) s t

/-! ### The Lagrangian vector field

The Lagrangian vector field $`X` of $`L` solves $`\iota_X (FL^* \omega) = dE_L` for the energy
$`E_L(q, v) = \partial_v L(q, v)(v) - L(q, v)`. In bundle charts of a tangent bundle this is the
equation satisfied by the Lagrangian vector field of a Lagrangian on a manifold. -/

/-- *The Legendre map of a $`C^2` Lagrangian is differentiable.* Near a point where {lean}`L` is
$`C^2`, the momentum $`\partial_v L` is the restriction of $`dL` to the velocity factor. -/
theorem differentiableAt_linearLegendreMap {L : E × E → ℝ} {x : E × E}
    (hL : ContDiffAt ℝ 2 L x) : DifferentiableAt ℝ (linearLegendreMap L) x := by
  have hmom : (fun y ↦ (linearLegendreMap L y).2) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ L y).comp (ContinuousLinearMap.inr ℝ E E) := by
    filter_upwards [hL.eventually (by simp)] with y hy
    rw [linearLegendreMap_snd]
    exact fderiv_slice_right (hy.differentiableAt (by norm_num))
  have hF : DifferentiableAt ℝ (fun y ↦ (linearLegendreMap L y).2) x :=
    (((hL.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_comp
      (differentiableAt_const _)).congr_of_eventuallyEq hmom
  exact differentiableAt_fst.prodMk hF

/-- *The Lagrangian equation is the force law, pointwise.* Let {lean}`L` be $`C^2` at $`x = (q, v)`
and let {lean}`X` be a vector with base component {lean}`X.1` $`= v`. Then {lean}`X` solves the
Lagrangian equation $`\omega(dFL\, X, dFL\, W) = dE_L(W)` for every $`W`, where $`\omega` is the
canonical symplectic form of $`E \times E'`, exactly when the momentum changes along {lean}`X` by
the force: $`d(\partial_v L)(X) = \partial_q L(q, v)`. -/
theorem symplecticForm_fderiv_linearLegendreMap_apply_eq_iff {L : E × E → ℝ} {x X : E × E}
    (hL : ContDiffAt ℝ 2 L x) (hX₁ : X.1 = x.2) :
    (∀ W, strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) x X)
      (fderiv ℝ (linearLegendreMap L) x W) =
        fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) x W) ↔
      (fderiv ℝ (linearLegendreMap L) x X).2 = fderiv ℝ (fun q ↦ L (q, x.2)) x.1 := by
  have hF : DifferentiableAt ℝ (fun y ↦ (linearLegendreMap L y).2) x :=
    (differentiableAt_linearLegendreMap hL).snd
  have hLd : DifferentiableAt ℝ L x := hL.differentiableAt (by norm_num)
  have hFL : HasFDerivAt (linearLegendreMap L)
      ((ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ (fun y ↦ (linearLegendreMap L y).2) x)) x :=
    hasFDerivAt_fst.prodMk hF.hasFDerivAt
  have hE : HasFDerivAt (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) _ x :=
    (hF.hasFDerivAt.clm_apply hasFDerivAt_snd).sub hLd.hasFDerivAt
  constructor
  · -- Pair `X` with the horizontal vector `(b, 0)`: the mixed second derivatives of `L` along `b`
    -- occur on both sides and cancel, as `X.1 = v`, leaving `d(∂_v L)(X) b = ∂_q L b`.
    intro hX
    ext b
    have h := hX (b, 0)
    rw [hFL.fderiv, hE.fderiv, strongDualCotangentSymplecticForm_apply] at h
    have hslice : fderiv ℝ L x (b, 0) = fderiv ℝ (fun q ↦ L (q, x.2)) x.1 b := by
      rw [fderiv_slice_left hLd]
      simp only [coe_comp, Function.comp_apply, inl_apply]
    simp only [ContinuousLinearMap.prod_apply, coe_fst', coe_snd', sub_apply, add_apply,
      comp_apply, map_zero, flip_apply, hslice, hX₁] at h
    rw [hFL.fderiv]
    simp only [ContinuousLinearMap.prod_apply]
    linarith
  · -- `dL(W)` splits into the force `∂_q L(W.1)` and the momentum `∂_v L(W.2)`; the momentum term
    -- cancels in `dE_L(W)`, and the force term matches the pairing of `dFL X` with `W.1`.
    intro hX W
    have hsplit : fderiv ℝ L x W =
        fderiv ℝ (fun q ↦ L (q, x.2)) x.1 W.1 + (linearLegendreMap L x).2 W.2 :=
      fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hLd W
    rw [hFL.fderiv] at hX
    simp only [ContinuousLinearMap.prod_apply] at hX
    rw [hFL.fderiv, hE.fderiv, strongDualCotangentSymplecticForm_apply]
    simp only [ContinuousLinearMap.prod_apply, coe_fst', sub_apply, add_apply, comp_apply,
      flip_apply, coe_snd', hX, hX₁, hsplit]
    ring

/-- *Integral curves of the Lagrangian vector field satisfy the Euler–Lagrange equation.* Let
{lean}`L` be $`C^2` at {lean}`(q t, v t)`, and let the curve $`s \mapsto (q s, v s)` have velocity
{lean}`X` at {lean}`t`, where {lean}`X.1 = v t` and {lean}`X` solves the Lagrangian equation
$`\omega(dFL\, X, dFL\, W) = dE_L(W)` for every $`W`. Then $`q'(t) = v(t)` and
$`\frac{d}{dt} \partial_v L(q, v) = \partial_q L(q, v)` at {lean}`t`. -/
theorem eulerLagrange_of_hasDerivAt_of_symplecticForm {L : E × E → ℝ} {q v : ℝ → E} {X : E × E}
    {t : ℝ} (hL : ContDiffAt ℝ 2 L (q t, v t)) (hγ : HasDerivAt (fun s ↦ (q s, v s)) X t)
    (hX₁ : X.1 = v t)
    (hX : ∀ W, strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) (q t, v t) X)
      (fderiv ℝ (linearLegendreMap L) (q t, v t) W) =
        fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) (q t, v t) W) :
    HasDerivAt q (v t) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t := by
  refine ⟨hX₁ ▸ hγ.fst, ?_⟩
  have h : HasDerivAt (fun s ↦ linearLegendreMap L (q s, v s))
      (fderiv ℝ (linearLegendreMap L) (q t, v t) X) t :=
    (differentiableAt_linearLegendreMap hL).hasFDerivAt.comp_hasDerivAt_of_eq t hγ rfl
  rw [← (symplecticForm_fderiv_linearLegendreMap_apply_eq_iff hL hX₁).1 hX]
  exact h.snd

/-- *Solutions of the Euler–Lagrange equation solve the Lagrangian equation.* Let {lean}`L` be
$`C^2` at {lean}`(q t, v t)`, and let the curve $`s \mapsto (q s, v s)` have velocity {lean}`X` at
{lean}`t`. If $`q'(t) = v(t)` and $`\frac{d}{dt} \partial_v L(q, v) = \partial_q L(q, v)` at
{lean}`t`, then {lean}`X.1 = v t` and {lean}`X` solves the Lagrangian equation
$`\omega(dFL\, X, dFL\, W) = dE_L(W)` for every $`W`. This is the converse of
{name}`TauCeti.eulerLagrange_of_hasDerivAt_of_symplecticForm`. -/
theorem symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange {L : E × E → ℝ}
    {q v : ℝ → E} {X : E × E} {t : ℝ} (hL : ContDiffAt ℝ 2 L (q t, v t))
    (hγ : HasDerivAt (fun s ↦ (q s, v s)) X t) (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t) :
    X.1 = v t ∧ ∀ W, strongDualCotangentSymplecticForm
        (fderiv ℝ (linearLegendreMap L) (q t, v t) X)
        (fderiv ℝ (linearLegendreMap L) (q t, v t) W) =
      fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) (q t, v t) W := by
  have hX₁ : X.1 = v t := HasDerivAt.unique hγ.fst hq
  -- The momentum along the curve is the second component of its Legendre lift.
  have h : HasDerivAt (fun s ↦ linearLegendreMap L (q s, v s))
      (fderiv ℝ (linearLegendreMap L) (q t, v t) X) t :=
    (differentiableAt_linearLegendreMap hL).hasFDerivAt.comp_hasDerivAt_of_eq t hγ rfl
  exact ⟨hX₁, (symplecticForm_fderiv_linearLegendreMap_apply_eq_iff hL hX₁).2
    (HasDerivAt.unique h.snd hEL)⟩

/-! ### Hamilton's equations

From here on $`E` is finite-dimensional, as the Hamiltonian vector field API requires. -/

variable [FiniteDimensional ℝ E]

/-- *Hamilton's equations of a Lagrangian system.* If {lean}`w` solves the momentum for the velocity
at $`z = (q, p)`, the Hamiltonian vector field of $`H(q, p) = p(w) - L(q, w)` at {lean}`z`, for the
canonical symplectic form of $`E \times E'`, is $`(w(z), \partial_q L(q, w(z)))`: the position moves
with the velocity {lean}`w z`, and the momentum changes by the force $`\partial_q L`. -/
theorem hamiltonianVectorField_legendreHamiltonian {L : E × E → ℝ} {w : E × StrongDual ℝ E → E}
    {z : E × StrongDual ℝ E} (hw : DifferentiableAt ℝ w z)
    (hL : DifferentiableAt ℝ L (z.1, w z))
    (hp : fderiv ℝ (fun v ↦ L (z.1, v)) (w z) = z.2) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (legendreHamiltonian L w) z = (w z, fderiv ℝ (fun q ↦ L (q, w z)) z.1) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_legendreHamiltonian hw hL hp).fderiv]
  intro δ
  simp only [strongDualCotangentSymplecticForm_apply, coprod_apply, neg_apply, apply_apply]
  ring

/-- *Euler–Lagrange equations versus the nonautonomous Hamilton equations.* Let {lean}`L` be a
time-dependent Lagrangian and {lean}`q` a curve with velocity field {lean}`v`, and suppose that
{lean}`w t` recovers the velocity from the Legendre lift at time {lean}`t`. Then the Legendre lift
$`s \mapsto FL_s(q(s), v(s))` solves the Hamilton equations of the Hamiltonian
$`H_t = p(w t) - L(t, q, w t)` at {lean}`t` exactly when {lean}`v` is the velocity of {lean}`q` at
{lean}`t` and the time-dependent Euler–Lagrange equation
$`\frac{d}{dt} \partial_v L(t, q, v) = \partial_q L(t, q, v)` holds at {lean}`t`. -/
theorem hasDerivAt_timeDependent_linearLegendreMap_iff {L : ℝ → E × E → ℝ}
    {w : ℝ → E × StrongDual ℝ E → E} {q v : ℝ → E} {t : ℝ}
    (hw : DifferentiableAt ℝ (w t) (linearLegendreMap (L t) (q t, v t)))
    (hL : DifferentiableAt ℝ (L t) (q t, v t))
    (hwv : w t (linearLegendreMap (L t) (q t, v t)) = v t) :
    HasDerivAt (fun s ↦ linearLegendreMap (L s) (q s, v s))
        ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
          (legendreHamiltonian (L t) (w t)) (linearLegendreMap (L t) (q t, v t))) t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t := by
  have hfun : (fun s ↦ linearLegendreMap (L s) (q s, v s)) =
      fun s ↦ (q s, fderiv ℝ (fun u ↦ L s (q s, u)) (v s)) :=
    funext fun s ↦ Prod.ext (linearLegendreMap_fst _ _) (linearLegendreMap_snd _ _)
  rw [hfun, hamiltonianVectorField_legendreHamiltonian hw (by simpa [hwv] using hL)
    (by simp [hwv])]
  simp only [linearLegendreMap_fst, hwv]
  exact ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun h ↦ h.1.prodMk h.2⟩

/-- *Euler–Lagrange equations versus Hamilton's equations.* Let {lean}`q` be a curve with velocity
field {lean}`v`, and suppose that {lean}`w` recovers the velocity from the Legendre lift at time
{lean}`t`. Then the Legendre lift $`s \mapsto FL(q(s), v(s))` solves Hamilton's equations at
{lean}`t` exactly when {lean}`v` is the velocity of {lean}`q` at {lean}`t` and the Euler–Lagrange
equation $`\frac{d}{dt} \partial_v L(q, v) = \partial_q L(q, v)` holds at {lean}`t`. This is
{name}`TauCeti.hasDerivAt_timeDependent_linearLegendreMap_iff` for a constant family. -/
theorem hasDerivAt_linearLegendreMap_iff {L : E × E → ℝ} {w : E × StrongDual ℝ E → E}
    {q v : ℝ → E} {t : ℝ} (hw : DifferentiableAt ℝ w (linearLegendreMap L (q t, v t)))
    (hL : DifferentiableAt ℝ L (q t, v t)) (hwv : w (linearLegendreMap L (q t, v t)) = v t) :
    HasDerivAt (fun s ↦ linearLegendreMap L (q s, v s))
        ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
          (legendreHamiltonian L w) (linearLegendreMap L (q t, v t))) t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t :=
  hasDerivAt_timeDependent_linearLegendreMap_iff (L := fun _ ↦ L) (w := fun _ ↦ w) hw hL hwv

/-- *The second-order property.* Along an integral curve $`\gamma = (q, p)` of the Hamiltonian
vector field of a Lagrangian system, the position $`q` moves with the velocity $`w(q, p)` recovered
from the momentum. -/
theorem hasDerivAt_fst_of_hasDerivAt_hamiltonianVectorField {L : E × E → ℝ}
    {w : E × StrongDual ℝ E → E} {γ : ℝ → E × StrongDual ℝ E} {t : ℝ}
    (hγ : HasDerivAt γ ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
      (legendreHamiltonian L w) (γ t)) t)
    (hw : DifferentiableAt ℝ w (γ t)) (hL : DifferentiableAt ℝ L ((γ t).1, w (γ t)))
    (hp : fderiv ℝ (fun v ↦ L ((γ t).1, v)) (w (γ t)) = (γ t).2) :
    HasDerivAt (fun s ↦ (γ s).1) (w (γ t)) t := by
  rw [hamiltonianVectorField_legendreHamiltonian hw hL hp] at hγ
  exact hγ.fst

/-- *Hamiltonian trajectories satisfy the Euler–Lagrange equation.* Let {lean}`γ` be an integral
curve of the Hamiltonian vector field of a Lagrangian system at time {lean}`t`, and let {lean}`w`
solve the momentum for the velocity along {lean}`γ` near {lean}`t`. Write $`q = \gamma_1` for the
position curve and $`v = w \circ \gamma` for the velocity field recovered from the momentum. Then
$`q'(t) = v(t)`, the Legendre lift $`FL(q(t), v(t))` equals {lean}`γ t`, and the momentum
$`s \mapsto \partial_v L(q(s), v(s))` has derivative $`\partial_q L(q(t), v(t))` at {lean}`t`: the
Euler–Lagrange equation $`\frac{d}{dt} \partial_v L(q, v) = \partial_q L(q, v)` holds at {lean}`t`.
-/
theorem eulerLagrange_of_hasDerivAt_hamiltonianVectorField {L : E × E → ℝ}
    {w : E × StrongDual ℝ E → E} {γ : ℝ → E × StrongDual ℝ E} {t : ℝ}
    (hγ : HasDerivAt γ ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
      (legendreHamiltonian L w) (γ t)) t)
    (hw : DifferentiableAt ℝ w (γ t)) (hL : DifferentiableAt ℝ L ((γ t).1, w (γ t)))
    (hp : ∀ᶠ s in 𝓝 t, fderiv ℝ (fun v ↦ L ((γ s).1, v)) (w (γ s)) = (γ s).2) :
    HasDerivAt (fun s ↦ (γ s).1) (w (γ t)) t ∧
      linearLegendreMap L ((γ t).1, w (γ t)) = γ t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((γ s).1, u)) (w (γ s)))
        (fderiv ℝ (fun y ↦ L (y, w (γ t))) (γ t).1) t := by
  have hlift : (fun s ↦ linearLegendreMap L ((γ s).1, w (γ s))) =ᶠ[𝓝 t] γ :=
    hp.mono fun s hs ↦ Prod.ext rfl hs
  have hlift_t : linearLegendreMap L ((γ t).1, w (γ t)) = γ t := hlift.self_of_nhds
  refine ⟨hasDerivAt_fst_of_hasDerivAt_hamiltonianVectorField hγ hw hL hp.self_of_nhds,
    hlift_t, ?_⟩
  have hγ' : HasDerivAt (fun s ↦ linearLegendreMap L ((γ s).1, w (γ s)))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (legendreHamiltonian L w) (linearLegendreMap L ((γ t).1, w (γ t)))) t := by
    rw [hlift_t]
    exact hγ.congr_of_eventuallyEq hlift
  exact ((hasDerivAt_linearLegendreMap_iff (q := fun s ↦ (γ s).1) (v := fun s ↦ w (γ s))
    (by rw [hlift_t]; exact hw) hL (by rw [hlift_t])).1 hγ').2

/-! ### Kinetic minus potential energy -/

section KineticSubPotential

open InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Legendre map of the Lagrangian $`L(q, v) = (m / 2) \|v\|^2 - U(q)` of a particle of mass
{lean}`m` in a potential {lean}`U` is $`(q, v) \mapsto (q, m \langle v, \cdot \rangle)`. -/
theorem linearLegendreMap_kinetic_sub_potential (m : ℝ) (U : F → ℝ) (x : F × F) :
    linearLegendreMap (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1) x = (x.1, m • innerSL ℝ x.2) := by
  refine Prod.ext rfl ?_
  rw [linearLegendreMap_snd,
    (((hasStrictFDerivAt_norm_sq x.2).hasFDerivAt.const_mul (m / 2)).sub_const (U x.1)).fderiv]
  ext u
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

variable [CompleteSpace F]

/-- For a nonzero mass, the momentum $`p = m \langle v, \cdot \rangle` of the Lagrangian
$`L(q, v) = (m / 2) \|v\|^2 - U(q)` is solved for the velocity by $`v = m^{-1} p^\sharp`, where
$`p^\sharp` is the Riesz representative of $`p`. -/
theorem linearLegendreMap_kinetic_sub_potential_toDual_symm {m : ℝ} (hm : m ≠ 0) (U : F → ℝ)
    (z : F × StrongDual ℝ F) :
    linearLegendreMap (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1) (z.1, m⁻¹ • (toDual ℝ F).symm z.2) =
      z := by
  rw [linearLegendreMap_kinetic_sub_potential]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun u ↦ ?_)
  simp [toDual_symm_apply, hm]

/-- The Hamiltonian of the Lagrangian $`L(q, v) = (m / 2) \|v\|^2 - U(q)`, for a nonzero mass
{lean}`m`, is the total energy $`H(q, p) = \|p\|^2 / (2 m) + U(q)`. -/
theorem legendreHamiltonian_kinetic_sub_potential {m : ℝ} (hm : m ≠ 0) (U : F → ℝ)
    (z : F × StrongDual ℝ F) :
    legendreHamiltonian (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1)
        (fun z ↦ m⁻¹ • (toDual ℝ F).symm z.2) z = ‖z.2‖ ^ 2 / (2 * m) + U z.1 := by
  have hp : z.2 ((toDual ℝ F).symm z.2) = ‖z.2‖ ^ 2 := by
    rw [← toDual_symm_apply, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  rw [legendreHamiltonian_apply, map_smul, smul_eq_mul, hp, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

end KineticSubPotential

end TauCeti
