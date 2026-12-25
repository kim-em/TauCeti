/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal units of $`O_p` are pro-$`p`

Let $`O_p = \mathbb{Z}_p \otimes_{\mathbb{Z}} \mathcal{O} K` be the integral $`p`-adic algebra of a
number field $`K`. Its principal unit groups $`H_r = 1 + p^r O_p` are open and compact and form a
basis of neighbourhoods of $`1` in $`O_p^x`
({name}`TauCeti.NumberField.PadicIntegralAlgebra.hasBasis_nhds_one_principalUnits`), so $`O_p^x` is
a nonarchimedean topological group and each $`H_r` is a profinite group.

For $`r \ge 1` the group $`H_r` is moreover *pro-$`p`*: every continuous finite quotient of $`H_r`
is a $`p`-group. Indeed every $`u \in H_1` satisfies $`u^{p^n} \to 1`, so its image in a finite
quotient by an open subgroup is killed by a power of $`p`
({name}`TauCeti.isProP_of_tendsto_pow_pow`). This holds for every prime $`p`, including $`p = 2` and
primes ramified in $`K`.

A pro-$`p` group carries $`p`-adic powers $`u^z`, $`z \in \mathbb{Z}_p`
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow")}`TauCeti.IsProP.padicPow`),
and an abelian one is a $`\mathbb{Z}_p`-module
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow")}`TauCeti.IsProP.module`).
These are the coordinates in which a weight $`\kappa : O_p^x \to R^x` is restricted to the
one-parameter subgroups $`z \mapsto u^z` of the principal units, as in the analytic theory of
weights.

## Main results

* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.isProP_principalUnits`: $`H_r` is pro-$`p` for
  $`r \ne 0`.

## References

* F. Andreatta, A. Iovita, V. Pilloni, _The adic, cuspidal, Hilbert eigenvarieties_, Res. Math.
  Sci. 3 (2016), §2.
-/

public section

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- *The principal units of $`O_p` are pro-{lean}`p`.* For $`r \ne 0` every continuous finite
quotient of $`H_r = 1 + p^r O_p` is a {lean}`p`-group, since $`u^{p^n} \to 1` for every
$`u \in H_r`. -/
theorem isProP_principalUnits {r : ℕ} (hr : r ≠ 0) : IsProP p (principalUnits K p r) :=
  isProP_of_tendsto_pow_pow fun u ↦ tendsto_subtype_rng.mpr <| by
    simpa using tendsto_pow_prime_pow_of_mem_principalUnits
      (principalUnits_antitone K p (Nat.one_le_iff_ne_zero.mpr hr) u.property)

end TauCeti.NumberField.PadicIntegralAlgebra
