/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Manifold.Energy
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Order.Monotone.Basic
import TauCeti.Topology.Constructions.SumProd
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of Floer cylinders in a manifold and the action of their loops

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M` and
$`H : \mathbb{R} \to M \to \mathbb{R}` a $`C^1` time-dependent Hamiltonian. A Floer cylinder for
$`H` is a map $`u : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in $`t`, solving
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0`, with the convention $`\iota_{X_H} \omega = dH`.
It is the inhomogeneous Floer equation for the *cylindrical perturbation* $`K = H_t dt`, whose $`ds`
component vanishes and whose $`dt` component does not depend on $`s`; the curvature of such a
perturbation vanishes ({name}`TauCeti.SmoothTwoForm.hamiltonianCurvature_cylindrical`).

The energy identity for manifold targets
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity`) then says that the Floer
energy of a $`C^1` map over $`[a, b] \times [0, 1]` is its symplectic area plus the Hamiltonian
terms of its two boundary loops $`\gamma_a = u(a, \cdot)` and $`\gamma_b = u(b, \cdot)`:

$`E(u) = \int u^* \omega + \int_0^1 H(t, \gamma_b(t))\, dt - \int_0^1 H(t, \gamma_a(t))\, dt`

({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cylindrical`). This
file rewrites the right-hand side as a difference of actions of the two loops, in five settings.

* For an arbitrary nondegenerate form, such as the symplectic form of a closed monotone manifold,
  and a $`C^1` map $`v` with $`v (0, \cdot) = \gamma_b`, the energy is
  $`A_H(\gamma_a, w \# v) - A_H(\gamma_b, v)` for the action
  $`A_H(\gamma, u) = \int u^* \omega - \int_0^1 H(t, \gamma(t))\, dt` of $`\gamma` measured against
  $`u` ({name}`TauCeti.cylinderAction`), where $`w` is $`u` on $`[a, b] \times \mathbb{R}` rescaled
  to $`[0, 1] \times \mathbb{R}`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub`).
  When $`v` is a cap of $`\gamma_b`, $`w \# v` is a cap of $`\gamma_a`, and the energy is the drop
  of the capped action. For an $`s`-dependent family $`G_z` (see continuation cylinders below) the
  two actions are taken for the Hamiltonians $`G(a, \cdot)` and $`G(b, \cdot)` at the two ends and
  the integrated curvature is subtracted
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`).
* For an arbitrary form, such as the symplectic form of a closed symplectic manifold, the actions
  depend on caps. For a disc $`D` bounding $`\gamma_a`, the map $`u` glued to $`D` is a disc
  $`D \star u` bounding $`\gamma_b`, and the energy is
  $`A_H(\gamma_b, D \star u) - A_H(\gamma_a, D)` for the capped action
  $`A_H(\gamma, D) = \int D^* \omega + \int_0^1 H(t, \gamma(t))\, dt`
  ({name}`TauCeti.cappedLoopAction`)
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`).
  With reference discs $`D_a` of $`\gamma_a` and $`D_b` of $`\gamma_b` chosen independently, the
  energy is $`A_H(\gamma_b, D_b) - A_H(\gamma_a, D_a) + \omega(A)` for the sphere
  $`A = D_a \star u \star D_b^{-1}`, the class of the cylinder relative to its reference discs
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add`).
* For a weakly exact form ({name}`TauCeti.IsWeaklyExact`, the area half of symplectic asphericity)
  and a $`C^2` cylinder whose loop $`\gamma_b` bounds a cap, the energy is
  $`A_H(\gamma_a) - A_H(\gamma_b)` for the action
  $`A_H(\gamma) = \int v^* \omega - \int_0^1 H(t, \gamma(t))\, dt` of contractible loops
  ({name}`TauCeti.contractibleLoopAction`), the cap $`v` running from $`\gamma` to its centre
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`).
* For an exact form $`\omega = d\alpha`, such as the form of a Liouville domain, no cap is needed:
  for every $`C^2` cylinder the energy is $`A_H(\gamma_a) - A_H(\gamma_b)` for the action
  $`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt` of arbitrary loops
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`).
  For an $`s`-dependent perturbation $`K = G_z dt` the energy is
  $`A_{G(a, \cdot)}(\gamma_a) - A_{G(b, \cdot)}(\gamma_b)` minus the integral of the curvature
  $`\partial_s G` along $`u`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq)}`IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`).
* For a form vanishing on tori ({name}`TauCeti.VanishesOnTori`, the area half of symplectic
  atoroidality) and a smooth map $`u` whose loop $`\gamma_b` is joined to a reference loop
  $`\gamma_0` by a smooth cylinder, the energy is
  $`\mathcal{A}_H(\gamma_a) - \mathcal{A}_H(\gamma_b)` for the action
  $`\mathcal{A}_H(\gamma) = \int \Gamma^* \omega - \int_0^1 H(t, \gamma(t))\, dt` relative to
  $`\gamma_0` ({name}`TauCeti.SmoothTwoForm.referenceAction`), the cylinder $`\Gamma` running from
  $`\gamma` to $`\gamma_0`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub`).
  Choosing one reference loop in each free homotopy class, this is the energy identity on the whole
  free loop space, not only on contractible loops.

*Seamed strips.* The Floer theory of a symplectomorphism $`f` replaces loops by $`f`-seamed paths,
$`\gamma 1 = f (\gamma 0)`, and Floer cylinders by strips through them, $`u(s, 1) = f(u(s, 0))`. The
energy identity over $`[a, b] \times [0, 1]` needs no periodicity, so it applies to these strips as
it stands. For a form vanishing on $`f`-seamed tori ({name}`TauCeti.VanishesOnSeamedTori`) and a
strip whose path $`\gamma_b` is joined to a reference path $`\gamma_0` by a smooth $`f`-seamed
cylinder, the energy is $`\mathcal{A}_H(\gamma_a) - \mathcal{A}_H(\gamma_b)` for the action of
seamed paths relative to $`\gamma_0` ({name}`TauCeti.SmoothTwoForm.seamedReferenceAction`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`);
for an $`s`-dependent family $`G_z` the integral of $`\partial_s G` along $`u` is subtracted
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral)}`IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral`).
The action relative to a reference loop is the case $`f = \operatorname{id}`. As for loops, the
action relative to $`\gamma_0` decreases along seamed Floer strips
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction`),
monotone homotopies preserve this filtration
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone)}`SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone`),
and a seamed continuation strip from $`H_0` to $`H_1` shifts it by at most $`\int_0^1 h` when
$`H_0 - H_1 \le h`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy)}`IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy`).

For a solution of the Floer equation and almost complex structures tamed by $`\omega`, the energy
density is nonnegative
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_nonneg`), so the capped
action decreases along a Floer cylinder when the caps are glued along it
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction`), for a weakly
exact form the contractible action of the loops decreases
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction`),
and for a form vanishing on tori so does the action relative to a reference loop
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.referenceAction_le_referenceAction`). In the
opposite convention of {name}`TauCeti.cappedLoopAction`, the capped action increases along a Floer
cylinder when the disc is transported along it
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cappedLoopAction_le_cappedLoopAction`). This
monotonicity underlies the action filtration of the Floer complex.

*Continuation cylinders.* For an $`s`-dependent family of Hamiltonians $`G_z`, $`z = (s, t)`, the
perturbation $`K = G_z dt` has curvature $`\partial_s G`, and the energy picks up the integral of
$`-\partial_s G` along $`u`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_zero_left`). For a
weakly exact form,

$`E(u) = A_{G(a, \cdot)}(\gamma_a) - A_{G(b, \cdot)}(\gamma_b) - \iint (\partial_s G)(s, t, u(s, t))`

({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral)}`IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`),
so along a solution the action at $`s = b` is at most the action at $`s = a` minus the integral of
$`\partial_s G`. Hence:

* *monotone homotopies preserve the action filtration*: if every $`s \mapsto G_{(s, t)}(x)` is
  monotone, the action decreases along the cylinder
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone)}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone`);
* *general homotopies shift it by at most a Hofer-type bound*: for the continuation homotopy
  $`G = H_0 + \beta(s) (H_1 - H_0)` ({name}`TauCeti.Floer.continuationHomotopy`) and a cylinder over
  $`[a, b] \times [0, 1]` with $`a \le 0` and $`1 \le b`, if $`H_0 - H_1 \le h` for an integrable
  $`h` on $`[0, 1]`, then $`A_{H_1}(\gamma_b) \le A_{H_0}(\gamma_a) + \int_0^1 h`, whatever the
  length of the cylinder
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy)}`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy`).
  When $`h(t) = \sup_x (H_0 - H_1)(t, x)` is finite and integrable on $`[0, 1]`, for instance on a
  compact manifold, this is the shift $`\int_0^1 \sup_x (H_0 - H_1)\, dt` of the filtration by
  continuation maps.

These are the manifold-target, capped-action versions of the estimates of
{module}`TauCeti.Geometry.Symplectic.Floer.Continuation` for a symplectic vector space. The
curvature $`\partial_s G(z, u(z))` along a $`C^1` map is continuous, as a partial derivative of the
$`C^1` map $`(z, y) \mapsto G(z, u(y))` on $`\mathbb{R}^2 \times \mathbb{R}^2`, so no integrability
hypothesis is needed. The existence, compactness and counting of continuation cylinders are not
treated here.

*The whole cylinder.* All of the above concern a rectangle $`[a, b] \times [0, 1]`. Letting
$`a \to -\infty` and $`b \to \infty` gives the identity for a solution asymptotic to loops $`x_0` at
$`s = -\infty` and $`x_1` at $`s = \infty`. Take a perturbation $`K = K_s ds + K_t dt` equal to
$`H_0(t) dt` for $`s \le -c` and $`H_1(t) dt` for $`s \ge c`, bounded for $`t \in [0, 1]`, and a
$`C^1` map $`u` along whose two edges the $`ds` components agree,
$`K_s(s, 1)(u(s, 1)) = K_s(s, 0)(u(s, 0))`, as for a loop of loops with $`K_s(s, 1) = K_s(s, 0)` or
for a strip through $`f`-seamed paths with $`K_s(s, 1) \circ f = K_s(s, 0)`. On a rectangle reaching
the two cylindrical ends the boundary terms are those of $`H_0` and $`H_1`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`). So if the
area and curvature densities of $`u` are integrable over the strip $`\mathbb{R} \times [0, 1]`, a
nonnegative energy density, as for a solution of the Floer equation, is integrable there too, its
integrals over the rectangles being bounded
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_univ_prod`). For
$`u` whose energy, area and curvature densities are integrable over the strip,

$`\int E = \int u^*\omega + \int_0^1 H_1(t, x_1(t))\, dt - \int_0^1 H_0(t, x_0(t))\, dt - \int R_K(u)`

({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_univ_prod`), as soon as
the loops $`u(a i, \cdot)` and $`u(b i, \cdot)` converge pointwise to $`x_0` and $`x_1` along some
$`a i \to -\infty` and $`b i \to \infty`, for instance along sequences. For a Floer cylinder,
$`K = H_t dt`, the curvature term vanishes and no condition relates $`u(s, 1)` to $`u(s, 0)`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cylindrical_univ_prod)}`IsNondegenerate.integral_floerEnergyDensity_cylindrical_univ_prod`),
and nonnegativity of the energy gives
$`\int_0^1 H(t, x_0(t))\, dt \le \int u^*\omega + \int_0^1 H(t, x_1(t))\, dt`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.intervalIntegral_le_integral_add_intervalIntegral_of_cylindrical)}`IsNondegenerate.intervalIntegral_le_integral_add_intervalIntegral_of_cylindrical`):
the capped action increases from the negative to the positive asymptotic orbit, with the cap glued
along the whole cylinder.

## Main results

* {forward}`TauCeti.Floer.neg_setIntegral_fderiv_le_setIntegral`: the integrated curvature of a
  homotopy along a map is bounded below by $`-\int_a^b c` for $`-\partial_s G \le c(s)`.
* {forward}`TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le`: the integrated curvature of a
  linear homotopy with a monotone profile along a map is bounded below by
  $`-(\beta(b) - \beta(a)) \int_0^1 B` for $`H_0 - H_1 \le B`.
* {forward}`TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le_integral`: the same bound is
  $`\int_0^1 B` for a profile which is $`0` for $`s \le a` and $`1` for $`s \ge b`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_zero_left`: the energy
  of a map over $`[a, b] \times [0, 1]` for a perturbation $`K = G_z dt`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cylindrical`: the
  energy of a map over $`[a, b] \times [0, 1]` for a cylindrical perturbation.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`: the energy
  of a map over a rectangle reaching the cylindrical ends of the perturbation.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_univ_prod`: a
  nonnegative energy density is integrable over the whole cylinder once the area and curvature
  densities are.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_univ_prod`: the energy
  of a map over the whole cylinder, with the Hamiltonian terms at its asymptotic loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub`:
  the energy of a cylinder is the drop of the capped action, for any nondegenerate form.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`:
  the same for a perturbation $`K = G_z dt`, corrected by the curvature.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction`: the capped
  action decreases along Floer cylinders.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral)}`IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`:
  for a weakly exact form, the energy of a cylinder is the drop of the contractible action,
  corrected by the curvature for an $`s`-dependent perturbation.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`:
  the energy of a cylinder is the increase of the capped action, with the disc transported along it.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add`:
  the energy of a cylinder with reference discs at both ends.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq)}`IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`:
  for an exact form, the energy of a cylinder is the drop of the action of its loops, corrected by
  the curvature for an $`s`-dependent perturbation.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction`:
  the contractible action decreases along Floer cylinders.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cappedLoopAction_le_cappedLoopAction`: the capped
  action increases along Floer cylinders.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral)}`IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`:
  for a form vanishing on $`f`-seamed tori, the energy of a strip through $`f`-seamed paths is the
  drop of the action relative to a reference path, corrected by the curvature for an $`s`-dependent
  perturbation.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_sub_integral)}`SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_sub_integral`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone)}`SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone`:
  the action relative to a reference path along seamed Floer strips, and its monotone case.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_linearHomotopy)}`IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_linearHomotopy`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy)}`IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy`:
  the action shift along seamed strips of a linear homotopy and of the continuation homotopy.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub`:
  for a form vanishing on tori, the energy of a cylinder is the drop of the action relative to a
  reference loop.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.referenceAction_le_referenceAction`: the action
  relative to a reference loop decreases along Floer cylinders.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral)}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone)}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone`:
  the action estimate along a Floer cylinder for an $`s`-dependent perturbation, and its monotone
  case.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_linearHomotopy)}`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_linearHomotopy`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy)}`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy`:
  the action shift along cylinders of a linear homotopy and of the continuation homotopy.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the energy identity for Floer cylinders, with the sign
  conventions used here).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS, 2012,
  Section 8.1 and the chapter on Floer homology.
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the energy of Floer cylinders between capped
  orbits.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 and Corollaries 3.24 and 3.25.
* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611, on the action and energy of strips through paths seamed by a symplectomorphism.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
-/

public noncomputable section

open Set MeasureTheory Function Real
open scoped Manifold Interval

namespace TauCeti.Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- The cylindrical family $`(s, t) \mapsto H_t` of a $`C^n` time-dependent Hamiltonian on a
manifold, independent of $`s`, is a $`C^n` family of Hamiltonians. -/
theorem contMDiff_uncurry_comp_snd {n : ℕ∞} {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry fun w : ℝ × ℝ ↦ H w.2) :=
  hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The linear homotopy $`H_0 + \beta(s) (H_1 - H_0)` of two $`C^n` time-dependent Hamiltonians on a
manifold with a $`C^n` profile {lean}`β` is a $`C^n` family of Hamiltonians. -/
theorem contMDiff_uncurry_linearHomotopy {n : ℕ∞} {H₀ H₁ : ℝ → M → ℝ} {β : ℝ → ℝ}
    (hβ : ContDiff ℝ n β) (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₁)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry (linearHomotopy β H₀ H₁)) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n fun p : (ℝ × ℝ) × M ↦ β p.1.1 :=
    (hβ.comp contDiff_fst).contMDiff.comp contMDiff_fst
  exact ((contMDiff_uncurry_comp_snd hH₀).add (hs.smul ((contMDiff_uncurry_comp_snd hH₁).sub
    (contMDiff_uncurry_comp_snd hH₀)))).congr fun p ↦ linearHomotopy_def β p.1 p.2

/-- The continuation homotopy $`H_0 + \beta(s) (H_1 - H_0)` of two $`C^n` time-dependent
Hamiltonians on a manifold is a $`C^n` family of Hamiltonians. -/
theorem contMDiff_uncurry_continuationHomotopy {n : ℕ∞} {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₁)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry (continuationHomotopy H₀ H₁)) := by
  rw [continuationHomotopy_eq_linearHomotopy]
  exact contMDiff_uncurry_linearHomotopy smoothTransition.contDiff hH₀ hH₁

/-- The reparametrization $`(s, t) \mapsto K_{(\beta(s), t)}` of a $`C^n` family of Hamiltonians on
a manifold by a $`C^n` function {lean}`β` is a $`C^n` family of Hamiltonians. -/
theorem contMDiff_uncurry_reparam {n : ℕ∞} {K : ℝ × ℝ → M → ℝ} {β : ℝ → ℝ}
    (hβ : ContDiff ℝ n β) (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry K)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry fun w : ℝ × ℝ ↦ K (β w.1, w.2)) :=
  hK.comp ((((hβ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd)

/-- *The integrated curvature of a homotopy along a map.* Let $`G_z`, $`z = (s, t)`, be a $`C^1`
family of Hamiltonians on a manifold and {lean}`u` a $`C^1` map. If
$`-\partial_s G(s, t, u(s, t)) \le c(s)` on $`[a, b] \times [0, 1]` for a function {lean}`c`
integrable on $`[a, b]`, then minus the integral of the curvature $`\partial_s G` along {lean}`u`
over the rectangle is at most $`\int_a^b c`. -/
theorem neg_setIntegral_fderiv_le_setIntegral {G : ℝ × ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} {c : ℝ → ℝ} (hc : IntegrableOn c (Icc a b))
    (hGc : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun s ↦ G (s, z.2) (u z)) z.1 ≤ c z.1) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal ≤
      ∫ s in Icc a b, c s := by
  have hcurv : Continuous fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal :=
    (continuous_fderiv_of_contMDiff hu hG).clm_apply continuous_const
  -- On the rectangle, the restricted Lebesgue measure is the product of the restrictions.
  have hci : IntegrableOn (fun z : ℝ × ℝ ↦ c z.1) (Icc a b ×ˢ Icc 0 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_fst hc _
  have hle : ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
      -fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal ≤ ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, c z.1 :=
    setIntegral_mono_on hcurv.neg.integrableOn_Icc_prod_Icc hci
      (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ by
        have hd : ContDiff ℝ 1 fun w ↦ G w (u z) :=
          contMDiff_iff_contDiff.mp (hG.comp (contMDiff_id.prodMk contMDiff_const))
        rw [stdComplexLineReal_eq,
          fderiv_apply_mk_one_zero (hd.differentiable one_ne_zero z)]
        exact hGc z hz
  have hrhs : ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, c z.1 = ∫ s in Icc a b, c s := by
    simpa using setIntegral_Icc_prod_comp_fst c zero_le_one
  rwa [integral_neg, hrhs] at hle

/-- *The integrated curvature of a linear homotopy along a map.* Let {lean}`H₀` and {lean}`H₁` be
$`C^1` time-dependent Hamiltonians on a manifold, {lean}`β` a monotone $`C^1` profile and {lean}`u`
a continuous map. If $`H_0 - H_1 \le B` along {lean}`u` on $`[a, b] \times [0, 1]` for a function
{lean}`B` integrable on $`[0, 1]`, then minus the integral of the $`s`-derivative
$`\partial_s H(u) = \beta'(s) (H_1 - H_0)(t, u)` of the linear homotopy
$`H = H_0 + \beta(s) (H_1 - H_0)` over the rectangle is at most $`(\beta(b) - \beta(a)) \int_0^1 B`.
-/
theorem neg_setIntegral_fderiv_linearHomotopy_le {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {u : ℝ × ℝ → M} (hu : Continuous u) {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z
        stdComplexLineReal ≤
      (β b - β a) * ∫ t in Icc 0 1, B t := by
  have hd {K : ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) (t : ℝ) (x : M) :
      DifferentiableAt ℝ (fun t ↦ K t x) t :=
    (contMDiff_iff_contDiff.mp (hK.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      one_ne_zero t
  have hcurv (z : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z stdComplexLineReal =
        deriv β z.1 * (H₁ z.2 (u z) - H₀ z.2 (u z)) :=
    fderiv_linearHomotopy_stdComplexLineReal (hd hH₀ _ _) (hd hH₁ _ _)
  simp only [hcurv]
  have hp : Continuous fun z : ℝ × ℝ ↦ (z.2, u z) := continuous_snd.prodMk hu
  have hle := neg_mul_setIntegral_le_setIntegral_deriv_mul
    (f := fun z ↦ H₁ z.2 (u z) - H₀ z.2 (u z)) hβ hβm hab
    ((hH₁.continuous.comp hp).sub (hH₀.continuous.comp hp)).continuousOn hB
    fun z hz ↦ by linarith [hHB z hz]
  linarith

/-- *The integrated curvature of a linear homotopy from {lean}`H₀` to {lean}`H₁`.* Under the
hypotheses of {name}`TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le`, if the profile
{lean}`β` is $`0` for $`s \le a` and $`1` for $`s \ge b`, so that the homotopy runs from {lean}`H₀`
to {lean}`H₁` over $`[a, b]`, then minus the integral of $`\partial_s H(u)` over
$`[a, b] \times [0, 1]` is at most $`\int_0^1 B`. -/
theorem neg_setIntegral_fderiv_linearHomotopy_le_integral {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    {u : ℝ × ℝ → M} (hu : Continuous u) {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z
        stdComplexLineReal ≤
      ∫ t in Icc 0 1, B t := by
  have h := neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu
    (le_of_forall_le_eq_of_forall_ge_eq hβ₀ hβ₁ zero_ne_one) hB hHB
  rwa [hβ₀ a le_rfl, hβ₁ b le_rfl, sub_zero, one_mul] at h

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M]

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {G : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
  {f : M → M}

/-! ### The energy identity for perturbations without $`ds` component -/

section Energy

variable [FiniteDimensional ℝ E]

/-- *The energy identity for a perturbation without $`ds` component.* Let $`G_z`, $`z = (s, t)`, be
a $`C^1` family of Hamiltonians and {lean}`u` a $`C^1` map, for a nondegenerate two-form on a
finite-dimensional manifold. For the perturbation $`K = G_z dt`, the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` is its symplectic area over the rectangle, plus the Hamiltonian term of the
loop at $`s = b` for $`G(b, \cdot)`, minus that of the loop at $`s = a` for $`G(a, \cdot)`, minus
the integral of the curvature $`\partial_s G` along {lean}`u`. Neither periodicity of {lean}`u` in
$`t` nor closedness of the form is needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_zero_left (hω : ω.IsNondegenerate)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      rectangleIntegral ω.val u (a, 0) (b, 1) + (∫ t in 0..1, G (b, t) (u (b, t))) -
        (∫ t in 0..1, G (a, t) (u (a, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hR : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := Icc_prod_Icc _ _ _ _
  have hab' : ((a, 0) : ℝ × ℝ) ≤ (b, 1) := Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- The symplectic area density is the integrand of the rectangle integral.
  let area : ℝ × ℝ → ℝ := fun z ↦ SmoothBundleForm.eval₂ ω (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)
  have harea_cont : Continuous area := continuous_eval₂_mfderiv ω hu
  -- The derivative term `d(K(u))` is continuous, since `K_t(u)` is `C¹`.
  have hf : ContDiff ℝ 1 fun w ↦ G w (u w) :=
    contMDiff_iff_contDiff.mp (hG.comp (contMDiff_id.prodMk hu))
  have hdK : Continuous fun z ↦ fderiv ℝ (fun w ↦ G w (u w)) z stdComplexLineReal :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcurv : Continuous fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal :=
    (continuous_fderiv_of_contMDiff hu hG).clm_apply continuous_const
  -- Pointwise, the energy density is the area density plus `d(K(u))` minus the curvature.
  have hpt (z : ℝ × ℝ) : ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      area z + fderiv ℝ (fun w ↦ G w (u w)) z stdComplexLineReal -
        fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
    rw [hω.floerEnergyDensity_eq ((hu z).mdifferentiableAt one_ne_zero)
      (contMDiffAt_const.mdifferentiableAt one_ne_zero)
      ((hG _).mdifferentiableAt one_ne_zero), hamiltonianCurvature_zero_left]
    simp [area]
  have hE : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) G u) :=
    ((harea_cont.add hdK).sub hcurv).congr fun z ↦ (hpt z).symm
  have h := hω.integral_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := G) isOpen_univ
    hu.contMDiffOn contMDiffOn_const hG.contMDiffOn hab' (subset_univ _)
    (hE.continuousOn.integrableOn_compact isCompact_Icc)
    (by simpa only [hamiltonianCurvature_zero_left] using
      hcurv.continuousOn.integrableOn_compact isCompact_Icc)
  simp only [hamiltonianCurvature_zero_left, intervalIntegral.integral_zero] at h
  rw [hR, h, ← hω₀.setIntegral_eq_rectangleIntegral hu hab']
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]
  ring

/-- *The energy identity for a cylindrical perturbation.* Let {lean}`H` be a $`C^1` time-dependent
Hamiltonian and {lean}`u` a $`C^1` map, for a nondegenerate two-form on a finite-dimensional
manifold. For the cylindrical perturbation $`K = H_t dt`, the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` is its symplectic area over the rectangle, plus the Hamiltonian term of the
loop at $`s = b`, minus that of the loop at $`s = a`. Neither periodicity of {lean}`u` in $`t` nor
closedness of the form is needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cylindrical (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      rectangleIntegral ω.val u (a, 0) (b, 1) + (∫ t in 0..1, H t (u (b, t))) -
        ∫ t in 0..1, H t (u (a, t)) := by
  rw [hω.integral_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH) hu hab]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- *The energy of a Floer cylinder for a perturbation without $`ds` component, with caps.* Let
$`G_z`, $`z = (s, t)`, be a $`C^1` family of Hamiltonians on a finite-dimensional manifold with a
nondegenerate two-form, {lean}`u` a $`C^1` map, and {lean}`v` an arbitrary $`C^1` map with
$`v (0, \cdot) = \gamma_b`, where $`\gamma_b = u(b, \cdot)`. Rescaling $`[a, b]` to $`[0, 1]` makes
{lean}`u` a map $`w` from $`\gamma_a = u(a, \cdot)` to $`\gamma_b`, glued to {lean}`v` as $`w \# v`
({name}`TauCeti.rectangleTrans`). For the perturbation $`K = G_z dt` the Floer energy of {lean}`u`
over $`[a, b] \times [0, 1]` is $`A_{G(a, \cdot)}(\gamma_a, w \# v) - A_{G(b, \cdot)}(\gamma_b, v)`
minus the integral of the curvature $`\partial_s G` along {lean}`u`, for the action
{name}`TauCeti.cylinderAction` of a loop measured against a map, the two actions being taken for the
Hamiltonians at the two ends. When {lean}`v` is a cap of $`\gamma_b`, $`w \# v` is a cap of
$`\gamma_a`. Neither weak exactness nor closedness of {lean}`ω` is needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      cylinderAction ω.val (fun t ↦ G (a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        cylinderAction ω.val (fun t ↦ G (b, t)) v -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- Rescale `[a, b]` to `[0, 1]` to view `u` as a cylinder from `γ_a` to `γ_b`.
  have hw := hu.comp (contMDiff_prodMap_affine (n := 1) a b)
  rw [hω.integral_floerEnergyDensity_zero_left hG hu hab,
    cylinderAction_rectangleTrans hω₀ _ hw hv fun t ↦ by simp [hv₀],
    cylinderAction_def, cylinderAction_def,
    rectangleIntegral_comp_prodMap_affine hω₀ hu a b 0 1]
  simp only [Function.comp_apply, Prod.map_apply, id_eq, mul_zero, add_zero, hv₀]
  ring

/-- *The energy of a Floer cylinder is the drop of the capped action.* Let {lean}`ω` be a
nondegenerate two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` time-dependent
Hamiltonian and {lean}`u` a $`C^1` map. Let {lean}`v` be an arbitrary $`C^1` map with
$`v (0, \cdot) = \gamma_b`, where $`\gamma_b = u(b, \cdot)`. Rescaling $`[a, b]` to $`[0, 1]` makes
{lean}`u` a map $`w` from $`\gamma_a = u(a, \cdot)` to $`\gamma_b`, which is glued to {lean}`v` as
$`w \# v` ({name}`TauCeti.rectangleTrans`). The Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` for the cylindrical perturbation $`K = H_t dt` is
$`A_H(\gamma_a, w \# v) - A_H(\gamma_b, v)`, for the action {name}`TauCeti.cylinderAction` of a loop
measured against a map. When {lean}`v` is a cap of $`\gamma_b`, $`w \# v` is a cap of $`\gamma_a`,
and this is the energy identity for capped loops: the energy is the drop of the capped action.
Neither weak exactness nor closedness of {lean}`ω` is needed, and neither {lean}`u` nor {lean}`v`
needs to be periodic. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      cylinderAction ω.val H (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        cylinderAction ω.val H v := by
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral
    (Floer.contMDiff_uncurry_comp_snd hH) hu hab hv hv₀]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- *The energy of a Floer cylinder for an $`s`-dependent perturbation.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a finite-dimensional manifold, $`G_z`, $`z = (s, t)`, a
$`C^1` family of Hamiltonians, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate.
If the loop $`\gamma_b = u(b, \cdot)` bounds a cap, the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` for the perturbation $`K = G_z dt` is
$`A_{G(a, \cdot)}(\gamma_a) - A_{G(b, \cdot)}(\gamma_b)` minus the integral of $`\partial_s G` along
{lean}`u`, where $`\gamma_a = u(a, \cdot)` and $`A` is the action
{name}`TauCeti.contractibleLoopAction` of contractible loops. The loop $`\gamma_a` is capped by
gluing {lean}`u` to the cap of $`\gamma_b`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      contractibleLoopAction ω.val (fun t ↦ G (a, t)) (fun t ↦ u (a, t)) -
        contractibleLoopAction ω.val (fun t ↦ G (b, t)) (fun t ↦ u (b, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- Rescale `[a, b]` to `[0, 1]` to view `u` as a cylinder from `γ_a` to `γ_b`.
  let σ : ℝ → ℝ := fun s ↦ a + (b - a) * s
  have hσ (s : ℝ) : HasDerivAt σ (b - a) s := by
    have h := ((hasDerivAt_id s).const_mul (b - a)).const_add a
    rwa [mul_one] at h
  have hw : IsLoopCylinder I (u ∘ Prod.map σ id) (fun t ↦ u (a, t)) fun t ↦ u (b, t) :=
    { contMDiff := hu.comp
        (((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMap contDiff_id).contMDiff)
      apply_add_one := fun z ↦ hper (σ z.1, z.2)
      apply_zero := fun t ↦ by simp [σ]
      apply_one := fun t ↦ by simp [σ] }
  have hrect : rectangleIntegral ω.val (u ∘ Prod.map σ id) (0, 0) (1, 1) =
      rectangleIntegral ω.val u (a, 0) (b, 1) := by
    rw [rectangleIntegral_comp_prodMap hω₀ (hu.of_le one_le_two) (fun s _ ↦ hσ s)
      continuousOn_const]
    simp [σ]
  rw [hω.integral_floerEnergyDensity_zero_left hG (hu.of_le one_le_two) hab,
    contractibleLoopAction_def, contractibleLoopAction_def,
    hωe.capArea_eq_rectangleIntegral_add hω₀ hw hv, hrect]
  ring

/-- *The energy of a Floer cylinder is the increase of the capped action.* Let {lean}`ω` be a
nondegenerate two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` time-dependent
Hamiltonian, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate. Let {lean}`D` be a
disc bounding the loop $`\gamma_a = u(a, \cdot)`. Gluing to {lean}`D` the cylinder swept by
{lean}`u` from $`\gamma_a` to $`\gamma_b = u(b, \cdot)` gives a disc $`D \star u` bounding
$`\gamma_b`, and the Floer energy of {lean}`u` over $`[a, b] \times [0, 1]` for the cylindrical
perturbation $`K = H_t dt` is $`A_H(\gamma_b, D \star u) - A_H(\gamma_a, D)`, for the capped action
{name}`TauCeti.cappedLoopAction`. No exactness of {lean}`ω` is assumed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ}
    (hab : a ≤ b) {D : ℝ × ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (a, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      cappedLoopAction ω.val H (fun t ↦ u (b, t))
          (rectangleTrans D (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id)) -
        cappedLoopAction ω.val H (fun t ↦ u (a, t)) D := by
  rw [hω.integral_floerEnergyDensity_cylindrical hH (hu.of_le one_le_two) hab,
    cappedLoopAction_rectangleTrans_sub_cappedLoopAction (ω.isSmoothForm.of_le (by simp)) H hD
      (isLoopCylinder_comp_prodMap hu hper a b),
    rectangleIntegral_comp_prodMap_affine (ω.isSmoothForm.of_le (by simp)) (hu.of_le one_le_two) a b
      0 1]

/-- *The energy of a Floer cylinder between reference discs.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`,
let $`D_a` and $`D_b` be discs bounding the loops $`\gamma_a = u(a, \cdot)` and
$`\gamma_b = u(b, \cdot)`, chosen independently. Gluing $`D_a`, the cylinder swept by {lean}`u`, and
$`D_b` run backwards gives a sphere $`A = D_a \star u \star D_b^{-1}`
({name}`TauCeti.IsLoopCylinder.trans`, {name}`TauCeti.IsLoopCylinder.symm`), the class of the
cylinder relative to the reference discs, and the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` is $`A_H(\gamma_b, D_b) - A_H(\gamma_a, D_a) + \omega(A)`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ}
    (hab : a ≤ b) {Da Db : ℝ × ℝ → M} {xa xb : M}
    (hDa : IsLoopCylinder I Da (fun _ ↦ xa) fun t ↦ u (a, t))
    (hDb : IsLoopCylinder I Db (fun _ ↦ xb) fun t ↦ u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      cappedLoopAction ω.val H (fun t ↦ u (b, t)) Db -
          cappedLoopAction ω.val H (fun t ↦ u (a, t)) Da +
        rectangleIntegral ω.val
          (rectangleTrans (rectangleTrans Da (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id))
            (Db ∘ Prod.map (fun s ↦ 1 - s) id)) (0, 0) (1, 1) := by
  rw [hω.integral_floerEnergyDensity_eq_cappedLoopAction_sub hH hu hper hab hDa,
    ← cappedLoopAction_sub_cappedLoopAction (ω.isSmoothForm.of_le (by simp)) H hDb
      (hDa.trans (isLoopCylinder_comp_prodMap hu hper a b))]
  ring

/-- *The capped action increases along Floer cylinders.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`,
if {lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`,
then the capped action of $`(\gamma_a, D)` is at most that of $`\gamma_b` capped by the transported
disc $`D \star u`. -/
theorem IsNondegenerate.cappedLoopAction_le_cappedLoopAction (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {D : ℝ × ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (a, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    cappedLoopAction ω.val H (fun t ↦ u (a, t)) D ≤
      cappedLoopAction ω.val H (fun t ↦ u (b, t))
        (rectangleTrans D (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id)) := by
  have h := hω.integral_floerEnergyDensity_eq_cappedLoopAction_sub hH hu hper hab hD
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJ z hz)
      (hfloer z hz)
  linarith

/-- *The energy of a Floer cylinder is the drop of the contractible action.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a finite-dimensional manifold, {lean}`H` a $`C^1`
time-dependent Hamiltonian, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate. If
the loop $`\gamma_b = u(b, \cdot)` bounds a cap, the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` for the cylindrical perturbation $`K = H_t dt` is
$`A_H(\gamma_a) - A_H(\gamma_b)`, where $`\gamma_a = u(a, \cdot)` and $`A_H` is the action
{name}`TauCeti.contractibleLoopAction` of contractible loops. The loop $`\gamma_a` is capped by
gluing {lean}`u` to the cap of $`\gamma_b`, so both actions are computed with genuine caps. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      contractibleLoopAction ω.val H (fun t ↦ u (a, t)) -
        contractibleLoopAction ω.val H (fun t ↦ u (b, t)) := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  obtain ⟨x, hv'⟩ := isCap_iff.1 hv
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub hH (hu.of_le one_le_two) hab
      (hv'.contMDiff.of_le one_le_two) hv'.apply_zero,
    hωe.contractibleLoopAction_eq hω₀ H ((isLoopCylinder_comp_prodMap hu hper a b).trans hv').isCap,
    hωe.contractibleLoopAction_eq hω₀ H hv'.isCap]

/-- *The capped action decreases along Floer cylinders.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub`, if
{lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the loop at $`s = b` measured against the arbitrary $`C^1` map {lean}`v` is at
most the action of the loop at $`s = a` measured against the glued map. When {lean}`v` is a cap of
the loop at $`s = b`, the glued map is a cap of the loop at $`s = a`, and this says that the capped
action decreases. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    cylinderAction ω.val H v ≤
      cylinderAction ω.val H (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) := by
  have h := hω.integral_floerEnergyDensity_eq_cylinderAction_sub hH hu hab hv hv₀
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJ z hz)
      (hfloer z hz)
  linarith

/-- *The energy of a continuation cylinder for an exact form.* Let $`\omega = d\alpha` be a
nondegenerate exact two-form on a finite-dimensional manifold, $`G_z`, $`z = (s, t)`, a $`C^1`
family of Hamiltonians, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate. With the
action $`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt` of an arbitrary loop,
the Floer energy of {lean}`u` over $`[a, b] \times [0, 1]` for the perturbation $`K = G_z dt` is
$`A_{G(a, \cdot)}(\gamma_a) - A_{G(b, \cdot)}(\gamma_b)` minus the integral of the curvature
$`\partial_s G` along {lean}`u`, for the loops $`\gamma_a = u(a, \cdot)` and
$`\gamma_b = u(b, \cdot)`. No cap of the loops is needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) {α : SmoothForm I M ℝ 1} (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      (-pathIntegral α.val (fun t ↦ u (a, t)) 0 1 - ∫ t in 0..1, G (a, t) (u (a, t))) -
        (-pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, G (b, t) (u (b, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  -- The two horizontal sides of the rectangle are the same curve, by periodicity.
  have hside : (fun s ↦ u (s, 1)) = fun s ↦ u (s, 0) :=
    funext fun s ↦ by simpa using hper (s, 0)
  rw [hω.integral_floerEnergyDensity_zero_left hG (hu.of_le one_le_two) hab, ← hα,
    rectangleIntegral_mextDeriv (α.isSmoothForm.of_le (by simp)) hu, hside, sub_self, sub_zero]
  ring

/-- *The energy of a Floer cylinder for an exact form.* Let $`\omega = d\alpha` be a nondegenerate
exact two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` time-dependent Hamiltonian, and
{lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate. With the action
$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt` of an arbitrary loop, the Floer
energy of {lean}`u` over $`[a, b] \times [0, 1]` for the cylindrical perturbation $`K = H_t dt` is
$`A_H(\gamma_a) - A_H(\gamma_b)`, for the loops $`\gamma_a = u(a, \cdot)` and
$`\gamma_b = u(b, \cdot)`. No cap of the loops is needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) {α : SmoothForm I M ℝ 1} (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      (-pathIntegral α.val (fun t ↦ u (a, t)) 0 1 - ∫ t in 0..1, H t (u (a, t))) -
        (-pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, H t (u (b, t))) := by
  rw [hω.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq hα
    (Floer.contMDiff_uncurry_comp_snd hH) hu hper hab]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- *The contractible action decreases along Floer cylinders.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`,
if {lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the loop at $`s = b` is at most that of the loop at $`s = a`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    contractibleLoopAction ω.val H (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val H (fun t ↦ u (a, t)) := by
  have h := hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper hab hv
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJ z hz)
      (hfloer z hz)
  linarith

/-! ### The action of seamed paths relative to a reference path -/

/-- *The energy of a seamed Floer strip for an $`s`-dependent perturbation.* Let {lean}`ω` be a
nondegenerate two-form vanishing on {lean}`f`-seamed tori on a finite-dimensional manifold, $`G_z`,
$`z = (s, t)`, a $`C^1` family of Hamiltonians, and {lean}`u` a smooth map through {lean}`f`-seamed
paths, $`u(s, 1) = f(u(s, 0))`. If the path $`\gamma_b = u(b, \cdot)` is joined to the reference
path {lean}`γ₀` by a smooth {lean}`f`-seamed cylinder, the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` for the perturbation $`K = G_z dt` is
$`\mathcal{A}_{G(a, \cdot)}(\gamma_a) - \mathcal{A}_{G(b, \cdot)}(\gamma_b)` minus the integral of
the curvature $`\partial_s G` along {lean}`u`, where $`\gamma_a = u(a, \cdot)` and $`\mathcal{A}` is
the action {name}`TauCeti.SmoothTwoForm.seamedReferenceAction` relative to {lean}`γ₀`. The path
$`\gamma_a` is joined to {lean}`γ₀` by gluing {lean}`u` to the seamed cylinder from $`\gamma_b`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      ω.seamedReferenceAction f (fun t ↦ G (a, t)) γ₀ (fun t ↦ u (a, t)) -
        ω.seamedReferenceAction f (fun t ↦ G (b, t)) γ₀ (fun t ↦ u (b, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  -- Rescale `[a, b]` to `[0, 1]` and glue the result to `v`: a seamed cylinder from `γ_a` to `γ₀`.
  have hw := (isSmoothSeamedCylinder_comp_prodMap_affine hu hseam a b).trans hv
    fun t ↦ by simp [hv.apply_zero]
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral hG (hu.of_le (by simp))
    hab (hv.contMDiff.of_le (by simp)) hv.apply_zero, seamedReferenceAction_eq hωf hw,
    seamedReferenceAction_eq hωf hv]

/-- *The energy of a seamed Floer strip is the drop of the action relative to a reference path.* Let
{lean}`ω` be a nondegenerate two-form vanishing on {lean}`f`-seamed tori on a finite-dimensional
manifold, {lean}`H` a $`C^1` time-dependent Hamiltonian, and {lean}`u` a smooth map through
{lean}`f`-seamed paths, $`u(s, 1) = f(u(s, 0))`. If the path $`\gamma_b = u(b, \cdot)` is joined to
the reference path {lean}`γ₀` by a smooth {lean}`f`-seamed cylinder, the Floer energy of {lean}`u`
over $`[a, b] \times [0, 1]` for the cylindrical perturbation $`K = H_t dt` is
$`\mathcal{A}_H(\gamma_a) - \mathcal{A}_H(\gamma_b)`, where $`\gamma_a = u(a, \cdot)` and
$`\mathcal{A}_H` is the action {name}`TauCeti.SmoothTwoForm.seamedReferenceAction` relative to
{lean}`γ₀`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.seamedReferenceAction f H γ₀ (fun t ↦ u (a, t)) -
        ω.seamedReferenceAction f H γ₀ (fun t ↦ u (b, t)) := by
  rw [hω.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral hωf
    (Floer.contMDiff_uncurry_comp_snd hH) hu hseam hab hv]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- *The action estimate along a seamed Floer strip for an $`s`-dependent perturbation.* Under the
hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral`, if
{lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the path at $`s = b` for $`G(b, \cdot)` relative to {lean}`γ₀` is at most that of
the path at $`s = a` for $`G(a, \cdot)` minus the integral of $`\partial_s G` along {lean}`u`. -/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_sub_integral
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    ω.seamedReferenceAction f (fun t ↦ G (b, t)) γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f (fun t ↦ G (a, t)) γ₀ (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have h := hω.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral hωf hG hu
    hseam hab hv
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- *The action relative to a reference path decreases along seamed Floer strips.* Under the
hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`,
if {lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the path at $`s = b` relative to {lean}`γ₀` is at most that of the path at
$`s = a`.
-/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ω.seamedReferenceAction f H γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f H γ₀ (fun t ↦ u (a, t)) := by
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_sub_integral hωf
    (Floer.contMDiff_uncurry_comp_snd hH) hu hseam hab hv J hJ hfloer
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using h

/-- *Monotone homotopies preserve the action filtration of seamed paths.* Under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_sub_integral`,
if every $`s \mapsto G_{(s, t)}(x)` is monotone, then the action of the path at $`s = b` for
$`G(b, \cdot)` relative to {lean}`γ₀` is at most that of the path at $`s = a` for $`G(a, \cdot)`. -/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    ω.seamedReferenceAction f (fun t ↦ G (b, t)) γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f (fun t ↦ G (a, t)) γ₀ (fun t ↦ u (a, t)) := by
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_sub_integral hωf hG hu hseam hab
    hv J hJ hfloer
  have hc := Floer.neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG
    (hu.of_le (by simp)) integrableOn_zero fun z _ ↦
      neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- *The action shift of a linear homotopy along a seamed Floer strip.* Let {lean}`ω` be a
nondegenerate two-form vanishing on {lean}`f`-seamed tori on a finite-dimensional manifold,
{lean}`H₀` and {lean}`H₁` $`C^1` time-dependent Hamiltonians, {lean}`β` a monotone $`C^1` profile
and $`G = H_0 + \beta(s) (H_1 - H_0)` the linear homotopy. Let {lean}`u` be a smooth map through
{lean}`f`-seamed paths whose path at $`s = b` is joined to the reference path {lean}`γ₀` by a smooth
{lean}`f`-seamed cylinder, solving the Floer equation
$`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` on $`[a, b] \times [0, 1]` for almost complex
structures tamed by {lean}`ω`. If $`H_0 - H_1 \le B` along {lean}`u` for a function {lean}`B`
integrable on $`[0, 1]`, then the action of the path at $`s = b` for $`G(b, \cdot)` relative to
{lean}`γ₀` is at most that of the path at $`s = a` for $`G(a, \cdot)` plus
$`(\beta(b) - \beta(a)) \int_0^1 B`. -/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u)
    (hseam : ∀ s, u (s, 1) = f (u (s, 0))) {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M}
    {v : ℝ × ℝ → M} (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    ω.seamedReferenceAction f (fun t ↦ Floer.linearHomotopy β H₀ H₁ (b, t)) γ₀
        (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f (fun t ↦ Floer.linearHomotopy β H₀ H₁ (a, t)) γ₀
          (fun t ↦ u (a, t)) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_sub_integral hωf
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hu hseam hab hv J hJ hfloer
  linarith [Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous hab hB hHB]

/-- *The action shift of a seamed continuation strip.* Let {lean}`ω` be a nondegenerate two-form
vanishing on {lean}`f`-seamed tori on a finite-dimensional manifold, and {lean}`H₀` and {lean}`H₁`
$`C^1` time-dependent Hamiltonians with $`H_0 - H_1 \le h` on $`[0, 1]`, uniformly on the manifold,
for a function {lean}`h` integrable on $`[0, 1]`. Let {lean}`u` be a smooth map through
{lean}`f`-seamed paths whose path at $`s = b` is joined to the reference path {lean}`γ₀` by a smooth
{lean}`f`-seamed cylinder, solving the Floer equation
$`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` on $`[a, b] \times [0, 1]`, with $`a \le 0` and
$`1 \le b`, for the continuation homotopy $`G` from {lean}`H₀` to {lean}`H₁` and almost complex
structures tamed by {lean}`ω`. Then
$`\mathcal{A}_{H_1}(u(b, \cdot)) \le \mathcal{A}_{H_0}(u(a, \cdot)) + \int_0^1 h` for the actions
relative to {lean}`γ₀`. When $`H_0 \le H_1`, taking $`h = 0` shows that seamed continuation strips
preserve the action filtration. -/
theorem
    IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) :
    ω.seamedReferenceAction f H₁ γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f H₀ γ₀ (fun t ↦ u (a, t)) + ∫ t in Icc 0 1, h t := by
  rw [Floer.continuationHomotopy_eq_linearHomotopy] at hfloer
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_add_of_linearHomotopy hωf hH₀ hH₁
    (smoothTransition.contDiff (n := 1)) smoothTransition.monotone hu hseam
    (ha.trans (zero_le_one.trans hb)) hv J hJ hfloer hhi fun z hz ↦ hh z.2 hz.2 (u z)
  simpa [← Floer.continuationHomotopy_eq_linearHomotopy,
    Floer.continuationHomotopy_eq_left_of_nonpos ha,
    Floer.continuationHomotopy_eq_right_of_one_le hb,
    smoothTransition.zero_of_nonpos ha, smoothTransition.one_of_one_le hb] using h

/-! ### The action relative to a reference loop -/

/-- *The energy of a Floer cylinder is the drop of the action relative to a reference loop.* Let
{lean}`ω` be a nondegenerate two-form vanishing on tori on a finite-dimensional manifold, {lean}`H`
a $`C^1` time-dependent Hamiltonian, and {lean}`u` a smooth map whose loops $`u (s, \cdot)` close
up, $`u(s, 1) = u(s, 0)`. If the loop $`\gamma_b = u(b, \cdot)` is joined to the reference loop
{lean}`γ₀` by a smooth cylinder, the Floer energy of {lean}`u` over $`[a, b] \times [0, 1]` for the
cylindrical perturbation $`K = H_t dt` is $`\mathcal{A}_H(\gamma_a) - \mathcal{A}_H(\gamma_b)`,
where $`\gamma_a = u(a, \cdot)` and $`\mathcal{A}_H` is the action
{name}`TauCeti.SmoothTwoForm.referenceAction` relative to {lean}`γ₀`. This is the case
$`f = \operatorname{id}` of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`.
-/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub
    (hω : ω.IsNondegenerate) (hωt : VanishesOnTori ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s, u (s, 1) = u (s, 0))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t ↦ u (b, t)) γ₀ v) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.referenceAction H γ₀ (fun t ↦ u (a, t)) - ω.referenceAction H γ₀ (fun t ↦ u (b, t)) := by
  simpa only [seamedReferenceAction_id] using
    hω.integral_floerEnergyDensity_eq_seamedReferenceAction_sub
      ((vanishesOnSeamedTori_id_iff _).mpr hωt) hH hu hper hab
      (isSmoothSeamedCylinder_id_iff.mpr hv)

/-- *The action relative to a reference loop decreases along Floer cylinders.* Under the hypotheses
of {name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub`,
if {lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the loop at $`s = b` relative to {lean}`γ₀` is at most that of the loop at
$`s = a`. This is the case $`f = \operatorname{id}` of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction`. -/
theorem IsNondegenerate.referenceAction_le_referenceAction
    (hω : ω.IsNondegenerate) (hωt : VanishesOnTori ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s, u (s, 1) = u (s, 0))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ω.referenceAction H γ₀ (fun t ↦ u (b, t)) ≤ ω.referenceAction H γ₀ (fun t ↦ u (a, t)) := by
  simpa only [seamedReferenceAction_id] using
    hω.seamedReferenceAction_le_seamedReferenceAction ((vanishesOnSeamedTori_id_iff _).mpr hωt) hH
      hu hper hab (isSmoothSeamedCylinder_id_iff.mpr hv) J hJ hfloer

/-! ### Continuation cylinders and the action filtration -/

/-- *The action estimate along a Floer cylinder for an $`s`-dependent perturbation.* Under the
hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`, if
{lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the loop at $`s = b` for $`G(b, \cdot)` is at most that of the loop at $`s = a`
for $`G(a, \cdot)` minus the integral of $`\partial_s G` along {lean}`u`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    contractibleLoopAction ω.val (fun t ↦ G (b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ G (a, t)) (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have h := hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral hωe hG hu
    hper hab hv
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- *Monotone homotopies preserve the action filtration.* Under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral`,
if every $`s \mapsto G_{(s, t)}(x)` is monotone, then the action of the loop at $`s = b` for
$`G(b, \cdot)` is at most that of the loop at $`s = a` for $`G(a, \cdot)`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    contractibleLoopAction ω.val (fun t ↦ G (b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ G (a, t)) (fun t ↦ u (a, t)) := by
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe hG hu hper hab hv
    J hJ hfloer
  have hc := Floer.neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG
    (hu.of_le one_le_two) integrableOn_zero fun z _ ↦
      neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- *The action shift of a linear homotopy.* Let {lean}`ω` be a nondegenerate weakly exact two-form
on a finite-dimensional manifold, {lean}`H₀` and {lean}`H₁` $`C^1` time-dependent Hamiltonians,
{lean}`β` a monotone $`C^1` profile and $`G = H_0 + \beta(s) (H_1 - H_0)` the linear homotopy. Let
{lean}`u` be a $`C^2` map, $`1`-periodic in its second coordinate, whose loop at $`s = b` bounds a
cap, solving the Floer equation $`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures tamed by {lean}`ω`. If $`H_0 - H_1 \le B`
along {lean}`u` for a function {lean}`B` integrable on $`[0, 1]`, then the action of the loop at
$`s = b` for $`G(b, \cdot)` is at most that of the loop at $`s = a` for $`G(a, \cdot)` plus
$`(\beta(b) - \beta(a)) \int_0^1 B`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    contractibleLoopAction ω.val (fun t ↦ Floer.linearHomotopy β H₀ H₁ (b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ Floer.linearHomotopy β H₀ H₁ (a, t))
          (fun t ↦ u (a, t)) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hu hper hab hv J hJ hfloer
  linarith [Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous hab hB hHB]

/-- *The action shift of a continuation cylinder.* Let {lean}`ω` be a nondegenerate weakly exact
two-form on a finite-dimensional manifold, and {lean}`H₀` and {lean}`H₁` $`C^1` time-dependent
Hamiltonians with $`H_0 - H_1 \le h` on $`[0, 1]`, uniformly on the manifold, for a function
{lean}`h` integrable on $`[0, 1]`. Let {lean}`u` be a $`C^2` map, $`1`-periodic in its second
coordinate, whose loop at $`s = b` bounds a cap, solving the Floer equation
$`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` on $`[a, b] \times [0, 1]`, with $`a \le 0` and
$`1 \le b`, for the continuation homotopy $`G` from {lean}`H₀` to {lean}`H₁` and almost complex
structures tamed by {lean}`ω`. Then $`A_{H_1}(u(b, \cdot)) \le A_{H_0}(u(a, \cdot)) + \int_0^1 h`.
When $`h(t) = \sup_x (H_0 - H_1)(t, x)` is finite and integrable on $`[0, 1]` (for instance when
{lean}`M` is compact), continuation cylinders shift the action filtration by at most
$`\int_0^1 \sup_x (H_0 - H_1)\, dt`; when $`H_0 \le H_1`, taking $`h = 0` shows that they preserve
it. -/
theorem
    IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b)
    {v : ℝ × ℝ → M} (hv : IsCap I v fun t ↦ u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) :
    contractibleLoopAction ω.val H₁ (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val H₀ (fun t ↦ u (a, t)) + ∫ t in Icc 0 1, h t := by
  rw [Floer.continuationHomotopy_eq_linearHomotopy] at hfloer
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_add_of_linearHomotopy hωe hH₀ hH₁
    (smoothTransition.contDiff (n := 1)) smoothTransition.monotone hu hper
    (ha.trans (zero_le_one.trans hb)) hv J hJ hfloer hhi fun z hz ↦ hh z.2 hz.2 (u z)
  simpa [← Floer.continuationHomotopy_eq_linearHomotopy,
    Floer.continuationHomotopy_eq_left_of_nonpos ha,
    Floer.continuationHomotopy_eq_right_of_one_le hb,
    smoothTransition.zero_of_nonpos ha, smoothTransition.one_of_one_le hb] using h

/-! ### The energy over the whole cylinder -/

section WholeCylinder

open Filter Topology

variable {ι : Type*} {Ks Kt : ℝ × ℝ → M → ℝ}

/-- *The energy identity on a rectangle reaching the cylindrical ends.* Let {lean}`ω` be a
nondegenerate two-form on a finite-dimensional manifold and $`K = K_s ds + K_t dt` a $`C^1`
perturbation with $`K_t = H_0` for $`s \le c_0` and $`K_t = H_1` for $`s \ge c_1`, and let
$`a \le b` with $`a \le c_0` and $`c_1 \le b`. Let {lean}`u` be a $`C^1` map along whose two edges
the $`ds` components agree over $`[a, b]`, $`K_s(s, 1)(u(s, 1)) = K_s(s, 0)(u(s, 0))`. Then

$`\int E = \int u^*\omega + \int_0^1 H_1(t, u(b, t))\, dt - \int_0^1 H_0(t, u(a, t))\, dt - \int R_K(u)`

over the rectangle: the boundary terms of the edges $`t = 0` and $`t = 1` cancel, and those of the
loops at $`s = b` and $`s = a` are the Hamiltonian terms of {lean}`H₁` and {lean}`H₀`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_Icc_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    {H₀ H₁ : ℝ → M → ℝ} {c₀ c₁ : ℝ}
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₁ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ}
    (hKsu : ∀ s ∈ Icc a b, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hab : a ≤ b) (ha : a ≤ c₀) (hb : c₁ ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in Icc a b ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H₁ t (u (b, t))) - (∫ t in 0..1, H₀ t (u (a, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  have hR' : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := Icc_prod_Icc _ _ _ _
  -- The curvature is continuous, hence integrable over the compact rectangle, and so is the
  -- energy density.
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (Icc a b ×ˢ Icc 0 1) :=
    ((hω.continuousOn_hamiltonianCurvature_comp isOpen_univ (fun _ _ _ ↦ hKs.contMDiffAt)
      (fun _ _ _ ↦ hKt.contMDiffAt) hu.continuous.continuousOn).mono
        (subset_univ _)).integrableOn_compact hK
  have hE := hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs.contMDiffOn
    hKt.contMDiffOn hK (subset_univ _) hR
  have h := hω.integral_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs.contMDiffOn
    hKt.contMDiffOn (Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩) (subset_univ _) (hR' ▸ hE) (hR' ▸ hR)
  rw [← hR'] at h
  rw [h]
  -- The `ds` terms along the edges `t = 0` and `t = 1` cancel, and the `dt` terms along
  -- `s = b` and `s = a` are those of `H₁` and `H₀`.
  have hs : ∫ s in a..b, Ks (s, 1) (u (s, 1)) = ∫ s in a..b, Ks (s, 0) (u (s, 0)) :=
    intervalIntegral.integral_congr fun s hs ↦ hKsu s (uIcc_of_le hab ▸ hs)
  have hbt : ∫ t in (0 : ℝ)..1, Kt (b, t) (u (b, t)) = ∫ t in (0 : ℝ)..1, H₁ t (u (b, t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [hK₁ (b, t) hb]
  have hat : ∫ t in (0 : ℝ)..1, Kt (a, t) (u (a, t)) = ∫ t in (0 : ℝ)..1, H₀ t (u (a, t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [hK₀ (a, t) ha]
  rw [hs, hbt, hat]
  ring

/-- *A nonnegative energy density is integrable over the whole cylinder.* Let {lean}`ω` be a
nondegenerate two-form on a finite-dimensional manifold and $`K = K_s ds + K_t dt` a $`C^1`
perturbation with $`K_t = H_0` for $`s \le -c` and $`K_t = H_1` for $`s \ge c`, where
$`|H_0| \le B_0` and $`|H_1| \le B_1` for $`t \in [0, 1]`. Let {lean}`u` be a $`C^1` map along whose
two edges the $`ds` components agree, whose symplectic area density and curvature are integrable
over the strip $`\mathbb{R} \times [0, 1]`, and whose Floer energy density is nonnegative there, as
it is for a solution of the Floer equation with almost complex structures tamed by {lean}`ω`. Then
the energy density is integrable over the strip: by the energy identity on the rectangles
$`[-n, n] \times [0, 1]`
({name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`), its integral over each
of them is at most $`\int |u^*\omega| + B_1 + B_0 + \int |R_K(u)|` over the strip. No convergence of
the loops of {lean}`u` is assumed. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_univ_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    {H₀ H₁ : ℝ → M → ℝ} {c : ℝ}
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c ≤ z.1 → Kt z = H₁ z.2)
    {B₀ B₁ : ℝ} (hB₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₀ t x| ≤ B₀)
    (hB₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₁ t x| ≤ B₁)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (he : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, 0 ≤ ω.floerEnergyDensity Ks Kt u z)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1)) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1) := by
  have hQ (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  -- The integrals over a rectangle are bounded by those of the norms over the strip.
  have hint {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (univ ×ˢ Icc 0 1) volume) (n : ℕ) :
      |∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1, f z| ≤ ∫ z in univ ×ˢ Icc 0 1, ‖f z‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (setIntegral_mono_set (Integrable.norm hf) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun z (hz : z ∈ _) ↦ hQ n hz))
  have hloop {H : ℝ → M → ℝ} {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B) (s : ℝ) :
      |∫ t in 0..1, H t (u (s, t))| ≤ B := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      fun t ht ↦ (Real.norm_eq_abs _).trans_le
        (hB t (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)) _)
  -- Over each rectangle `[-n, n] × [0, 1]` the energy density is integrable, the other terms of
  -- the energy identity being continuous there.
  refine integrableOn_univ_prod_of_setIntegral_Icc_prod_le measurableSet_Icc (C := (∫ z in
      univ ×ˢ Icc 0 1, ‖(SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)‖) + B₁ + B₀ +
      ∫ z in univ ×ˢ Icc 0 1, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖) he
    (fun n ↦ hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs.contMDiffOn
      hKt.contMDiffOn (isCompact_Icc.prod isCompact_Icc) (subset_univ _) (hR.mono_set (hQ n))) ?_
  -- Far out, the energy over the rectangle is at most the area and curvature over the strip plus
  -- the bounds of the Hamiltonian terms.
  filter_upwards [eventually_ge_atTop ⌈|c|⌉₊] with n hn
  have hcn : |c| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  rw [hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ hu (fun s _ ↦ hKsu s)
    (by linarith [abs_nonneg c]) (by linarith [le_abs_self c]) (by linarith [le_abs_self c])]
  linarith [abs_le.1 (hint hA n), abs_le.1 (hint hR n), abs_le.1 (hloop hB₁ n),
    abs_le.1 (hloop hB₀ (-n))]

/-- *The energy identity over the whole cylinder.* Let {lean}`ω` be a nondegenerate two-form on a
finite-dimensional manifold, such as a closed symplectic manifold, and let $`K = K_s ds + K_t dt` be
a $`C^1` perturbation which is cylindrical on the two ends: $`K_t = H_0` for $`s \le -c` and
$`K_t = H_1` for $`s \ge c`, with {lean}`H₀` and {lean}`H₁` bounded for $`t \in [0, 1]`. Let
{lean}`u` be a $`C^1` map whose energy density, symplectic area density and curvature are integrable
over the strip $`\mathbb{R} \times [0, 1]`, and along whose two edges the $`ds` components agree,
$`K_s(s, 1)(u(s, 1)) = K_s(s, 0)(u(s, 0))`. This holds for a loop of loops, $`u(s, 1) = u(s, 0)`,
when $`K_s(s, 1) = K_s(s, 0)`, and for a strip through $`f`-seamed paths, $`u(s, 1) = f(u(s, 0))`,
when $`K_s(s, 1) \circ f = K_s(s, 0)`. If along a countably generated filter $`a i \to -\infty` and
$`b i \to \infty`, and the paths $`u(a i, \cdot)` and $`u(b i, \cdot)` converge pointwise to paths
{lean}`x₀` and {lean}`x₁`, then

$`\int E = \int u^*\omega + \int_0^1 H_1(t, x_1(t))\, dt - \int_0^1 H_0(t, x_0(t))\, dt - \int R_K(u)`

over the strip. This is the energy identity of a Floer cylinder, or of a seamed Floer strip,
asymptotic to {lean}`x₀` and {lean}`x₁`: the boundary term $`\int_\partial K(u)` is evaluated at the
two asymptotic paths. The paths need only converge along sequences, as they do at the ends of a
finite-energy Floer cylinder before nondegeneracy is used. -/
theorem IsNondegenerate.integral_floerEnergyDensity_univ_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    {H₀ H₁ : ℝ → M → ℝ} {c : ℝ}
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c ≤ z.1 → Kt z = H₁ z.2)
    {B₀ B₁ : ℝ} (hB₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₀ t x| ≤ B₀)
    (hB₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₁ t x| ≤ B₁)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {a b : ι → ℝ} (ha : Tendsto a l atBot)
    (hb : Tendsto b l atTop) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₁ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1)) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H₁ t (x₁ t)) - (∫ t in 0..1, H₀ t (x₀ t)) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The end Hamiltonians are restrictions of `K_t`, hence continuous.
  have hH₀c : Continuous (uncurry H₀) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₀ (-c, t) le_rfl
  have hH₁c : Continuous (uncurry H₁) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₁ (c, t) le_rfl
  -- Along converging loops, the Hamiltonian terms converge by dominated convergence.
  have hloop {H : ℝ → M → ℝ} (hHc : Continuous (uncurry H)) {B : ℝ}
      (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B)
      {d : ι → ℝ} {x : ℝ → M} (hx : ∀ t, Tendsto (fun i ↦ u (d i, t)) l (𝓝 (x t))) :
      Tendsto (fun i ↦ ∫ t in 0..1, H t (u (d i, t))) l (𝓝 (∫ t in 0..1, H t (x t))) :=
    tendsto_intervalIntegral_comp_of_tendsto_of_norm_le hHc
      (Eventually.of_forall fun i ↦ (hu.continuous.comp (by fun_prop)).continuousOn)
      (Eventually.of_forall fun i t ht ↦ (Real.norm_eq_abs _).trans_le
        (hB t (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)) _))
      fun t _ ↦ hx t
  -- Far out on the ends, the identity holds on the rectangle `[a i, b i] × [0, 1]`.
  have hrect : ∀ᶠ i in l, ∫ z in Icc (a i) (b i) ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in Icc (a i) (b i) ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H₁ t (u (b i, t))) - (∫ t in 0..1, H₀ t (u (a i, t))) -
        ∫ z in Icc (a i) (b i) ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
    filter_upwards [ha.eventually_le_atBot (-|c|), hb.eventually_ge_atTop |c|] with i hai hbi
    exact hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ hu (fun s _ ↦ hKsu s)
      (by linarith [abs_nonneg c]) (hai.trans (neg_le_neg (le_abs_self c)))
      ((le_abs_self c).trans hbi)
  -- Both sides are limits of the two sides of the rectangle identity.
  refine tendsto_nhds_unique (tendsto_setIntegral_Icc_prod ha hb measurableSet_Icc hE) ?_
  refine ((((tendsto_setIntegral_Icc_prod ha hb measurableSet_Icc hA).add
    (hloop hH₁c hB₁ hx₁)).sub (hloop hH₀c hB₀ hx₀)).sub
    (tendsto_setIntegral_Icc_prod ha hb measurableSet_Icc hR)).congr' ?_
  filter_upwards [hrect] with i hi
  exact hi.symm

/-- *The energy identity of a Floer cylinder over the whole cylinder.* For the cylindrical
perturbation $`K = H_t dt` of a $`C^1` Hamiltonian bounded for $`t \in [0, 1]`, under the hypotheses
of {name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_univ_prod`, the curvature
vanishes and the energy of {lean}`u` over the strip $`\mathbb{R} \times [0, 1]` is its symplectic
area plus the Hamiltonian terms of the asymptotic loops:

$`\int E = \int u^*\omega + \int_0^1 H(t, x_1(t))\, dt - \int_0^1 H(t, x_0(t))\, dt`.

The perturbation has no $`ds` component, so nothing relates $`u(s, 1)` to $`u(s, 0)`: this is also
the energy identity of a strip through $`f`-seamed paths asymptotic to the paths {lean}`x₀` and
{lean}`x₁`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cylindrical_univ_prod
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₁ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1)) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H t (x₁ t)) - ∫ t in 0..1, H t (x₀ t) := by
  have h := hω.integral_floerEnergyDensity_univ_prod (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2)
    (c := 0) contMDiff_const (Floer.contMDiff_uncurry_comp_snd hH) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hB hB hu (fun _ ↦ rfl) ha hb hx₀ hx₁ hE hA
    (by simp only [hamiltonianCurvature_cylindrical]; exact integrableOn_zero)
  simpa only [hamiltonianCurvature_cylindrical, integral_zero, sub_zero] using h

/-- *The action of the asymptotic loops along a Floer cylinder.* Under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cylindrical_univ_prod`, if
{lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on the strip
for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω`, then its energy is
nonnegative, so

$`\int_0^1 H(t, x_0(t))\, dt \le \int u^*\omega + \int_0^1 H(t, x_1(t))\, dt`.

For a disc $`D` bounding {lean}`x₀`, this says that the capped action
$`\int D^*\omega + \int_0^1 H(t, x_0(t))\, dt` of the output is at most that of the input capped by
$`D` glued to {lean}`u`: the action increases along Floer cylinders, from the negative end to the
positive end. -/
theorem IsNondegenerate.intervalIntegral_le_integral_add_intervalIntegral_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₁ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) :
    ∫ t in 0..1, H t (x₀ t) ≤
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∫ t in 0..1, H t (x₁ t) := by
  have hpos := setIntegral_nonneg (μ := volume) (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  rw [hω.integral_floerEnergyDensity_cylindrical_univ_prod hH hB hu ha hb hx₀ hx₁ hE hA]
    at hpos
  linarith

end WholeCylinder

end Energy

end TauCeti.SmoothTwoForm
