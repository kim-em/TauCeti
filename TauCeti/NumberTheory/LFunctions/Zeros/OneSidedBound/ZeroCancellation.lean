/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Poles
import scripts.DocRoles

set_option doc.verso true

/-!
# A two-sided bound for $`R_q` makes the zeros of the two families cancel

Let $`d` be an odd prime, $`\chi_K = (\cdot / d)`, $`q` coprime to $`d`, and $`R_q` the remainder
{name}`TauCeti.OneSidedBound.primeRemainder` applied to $`d` and $`q`. The function
{name}`TauCeti.OneSidedBound.primeRemainderTransform` applied to $`d` and $`q`, evaluated at $`s`,
continues the Laplace transform of $`u \mapsto R_q(\exp u)` evaluated at $`s - 1`. At
$`\rho \ne 0, 1` its residue is
$`\sum_{\psi} (\operatorname{ord}_{\rho} E_{\psi} - \operatorname{ord}_{\rho} E_{\psi\chi_K}) / (\varphi(q) \rho (1 - \rho))`,
and at $`1` it is analytic. If $`|R_q(y)| \le C y^{\beta - 1}` for all large $`y`, the two-sided
Landau theorem shows that the transform has no pole in $`\operatorname{Re} s > \beta`, so these
residues vanish there: counted with multiplicity, the zeros of the $`L(s, \psi)` and of the
$`L(s, \psi\chi_K)`, $`\psi` running over the Dirichlet characters modulo $`q`, agree at every
$`\rho \ne 0` with $`\operatorname{Re} \rho > \beta`. If $`\beta \ge 0`, every such $`\rho` is
nonzero. So a two-sided bound for one $`d` gives equality of total multiplicities: at such a
$`\rho`, no $`L(s, \psi)` vanishes if and only if no $`L(s, \psi\chi_K)` vanishes, so nonvanishing
of either family transfers to the other.

## Main results

* {forward}`TauCeti.OneSidedBound.sum_analyticOrderNatAt_LFunction_eq_sum_quadraticTwist_of_eventually_abs_le`:
  under the two-sided bound, the total orders of
  vanishing of the $`L(\cdot, \psi)` and of the $`L(\cdot, \psi\chi_K)` agree at every $`\rho \ne 0`
  with $`\operatorname{Re} \rho > \beta`.

## Related results

The analytic input is
{name}`TauCeti.OneSidedBound.analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_abs_le`,
the two-sided form of
{name}`TauCeti.OneSidedBound.analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_le`,
and the pole structure is {name}`TauCeti.OneSidedBound.analyticAt_primeRemainderTransform_iff`.
-/

public section

open DirichletCharacter Filter

namespace TauCeti.OneSidedBound

variable {d q : ℕ} [Fact d.Prime] [NeZero q]

/-- *Cancellation of zeros under a two-sided bound.* Let {lean}`d` be an odd prime coprime to
{lean}`q`. If $`|R_q(x)| \le C x^{\beta - 1}` for all large $`x`, then at every $`\rho \ne 0` with
$`\operatorname{Re} \rho > \beta`, the sum over the Dirichlet characters $`\psi` modulo {lean}`q` of
the orders of vanishing of $`L(\cdot, \psi)` at {lean}`ρ` equals that of $`L(\cdot, \psi\chi_K)`. At
$`\rho = 1` both sums are $`0`, the order of the principal L-function at its pole being $`0` by the
convention of {name}`analyticOrderAt`; at $`\rho \ne 1` these orders are the meromorphic orders, by
{name}`DirichletCharacter.meromorphicOrderAt_LFunction_eq_analyticOrderNatAt`. The same holds for
the entire functions $`E_{\psi}`, which have the same orders
({name}`DirichletCharacter.analyticOrderNatAt_entireLFunction`). -/
theorem sum_analyticOrderNatAt_LFunction_eq_sum_quadraticTwist_of_eventually_abs_le
    (hd : d ≠ 2) (hc : q.Coprime d) {β C : ℝ}
    (hR : ∀ᶠ x : ℝ in atTop, |primeRemainder d q x| ≤ C * x ^ (β - 1)) {ρ : ℂ}
    (hρ : β < ρ.re) (h₀ : ρ ≠ 0) :
    ∑ ψ : DirichletCharacter ℂ q, analyticOrderNatAt ψ.LFunction ρ =
      ∑ ψ : DirichletCharacter ℂ q, analyticOrderNatAt (quadraticTwist d ψ).LFunction ρ := by
  simpa only [DirichletCharacter.analyticOrderNatAt_entireLFunction] using
    (analyticAt_primeRemainderTransform_iff d q h₀).mp
      (analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_abs_le d q hd hc hR hρ).1

end TauCeti.OneSidedBound
