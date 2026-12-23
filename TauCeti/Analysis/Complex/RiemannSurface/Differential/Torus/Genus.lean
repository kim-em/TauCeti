/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Torus.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# The analytic genus of a complex torus

Let $`L` be a lattice in $`\mathbb{C}` and $`X = \mathbb{C} / L` the complex torus. The holomorphic
$`1`-forms on $`X` are the multiples of $`dz`, so $`h^0(K) = 1`
({name}`TauCeti.RiemannSurface.finrank_holomorphicOneForms_torus`), and on a compact connected
Riemann surface $`h^0(K) = g_{an}`
({name}`TauCeti.RiemannSurface.finrank_holomorphicOneForms_eq_analyticGenus`). So the analytic genus
$`g_{an} = \dim H^1(X, \mathcal{O})` of $`X` is $`1`.

This is a separate file so that
{module}`TauCeti.Analysis.Complex.RiemannSurface.Differential.Torus.Basic` does not depend on Serre
duality.

## Main results

* {forward}`TauCeti.RiemannSurface.analyticGenus_torus`: $`g_{an}(\mathbb{C} / L) = 1`.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §17.
-/

public section

namespace TauCeti.RiemannSurface

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]

/-- *$`g_{an} = 1` on a complex torus*: the analytic genus $`\dim H^1(\mathcal{O})` of
$`\mathbb{C} / L` is $`h^0(K) = 1`. -/
@[simp]
theorem analyticGenus_torus : analyticGenus (AddAction.orbitRel.Quotient L ℂ) = 1 := by
  rw [← finrank_holomorphicOneForms_eq_analyticGenus, finrank_holomorphicOneForms_torus]

end TauCeti.RiemannSurface
