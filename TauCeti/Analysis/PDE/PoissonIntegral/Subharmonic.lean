/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled
import scripts.DocRoles

set_option doc.verso true

/-!
# The Poisson integral of a subharmonic function minus the function

Let $`u : \mathbb{R}^n \to \operatorname{EReal}` be subharmonic on the ball
$`\operatorname{ball}(c, R)` in the sense of functions with values in $`[-\infty, \infty)`
({name}`TauCeti.ESubharmonicOn`), and finite somewhere in the ball. Write $`P_{c,R}[u] =`
{name}`TauCeti.rescaledBallPoissonIntegral` applied to $`c`, $`R` and
$`y \mapsto \operatorname{toReal}(u(y))` for the Poisson integral of the restriction of $`u` to the
sphere $`\operatorname{sphere}(c, R)`. This file shows that

$`P_{c,R}[u] - u`

is superharmonic on $`\operatorname{ball}(c, R)`
({forward}`TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub`): the Poisson
integral is harmonic in the ball ({name}`TauCeti.harmonicOnNhd_rescaledBallPoissonIntegral`), and a
harmonic function minus a subharmonic function finite somewhere on each connected component is
superharmonic ({name}`TauCeti.ESubharmonicOn.isSuperharmonicOn_sub`).

In the Riesz representation $`u = P_{c,R}[u] - \int G_{c,R}(\cdot, y) \, d\mu_u(y)` of a subharmonic
function on a ball, both $`P_{c,R}[u] - u` and the Green potential
$`\int G_{c,R}(\cdot, y) \, d\mu_u(y)` are superharmonic on the ball. Two superharmonic functions
that agree almost everywhere on an open set agree everywhere
({name}`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`), so this superharmonicity is what turns the
representation almost everywhere into the representation at every point of the ball.

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4, Proposition 4.22.
-/

public section

namespace TauCeti

open InnerProductSpace Metric

variable {n : ℕ}

/-- *The Poisson integral of a subharmonic function minus the function is superharmonic.* Let
{lean}`u` be subharmonic on {lean}`ball c R` in $`\mathbb{R}^n`, in the sense of functions with
values in $`[-\infty, \infty)`, and finite at some point of the ball. Then $`P_{c,R}[u] - u` is
superharmonic on {lean}`ball c R`, where $`P_{c,R}[u]` is the Poisson integral of the ball of the
real part of {lean}`u`. -/
theorem ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub
    {u : EuclideanSpace ℝ (Fin n) → EReal} {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hu : ESubharmonicOn u (ball c R)) (hfin : ∃ y ∈ ball c R, u y ≠ ⊥) :
    IsSuperharmonicOn
      (fun x ↦ (rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x : EReal) - u x)
      (ball c R) :=
  hu.isSuperharmonicOn_sub
    (fun x hx ↦ harmonicOnNhd_rescaledBallPoissonIntegral c (pos_of_mem_ball hx).le _ x
      (mem_ball.1 hx).ne)
    isOpen_ball fun x hx ↦ by
      -- The ball is connected, so `u` is finite somewhere on the component of each point.
      rw [(convex_ball c R).isPreconnected.connectedComponentIn hx]
      exact hfin

end TauCeti
