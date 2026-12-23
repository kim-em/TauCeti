/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The first cohomology of the divisor sheaf $`\mathcal{O}_0` of the Riemann sphere vanishes

The divisor sheaf $`\mathcal{O}_0` of the zero divisor is the structure sheaf
({name}`TauCeti.RiemannSurface.divisorSheafZeroIso`), whose degree one Čech cohomology on the
Riemann sphere vanishes by Laurent splitting on a two-disc cover
({name}`TauCeti.RiemannSurface.isZero_cechCohomology_one_holomorphicStructureSheafModules_sphere`).
So $`h^1(\mathcal{O}) = 0` on $`\mathbb{P}^1`.

## Main results

* {forward}`TauCeti.RiemannSurface.isZero_divisorCechCohomology_zero_one_sphere` and
  {forward}`TauCeti.RiemannSurface.finrank_divisorCechCohomology_zero_one_sphere`: the degree one
  Čech cohomology of $`\mathcal{O}_0` on $`\mathbb{P}^1` vanishes, so $`h^1(\mathcal{O}) = 0`.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  Theorem 13.5 ($`H^1(\mathbb{P}^1, \mathcal{O}) = 0`).
-/

public noncomputable section

open CategoryTheory Limits TauCeti.Topology

namespace TauCeti.RiemannSurface

/-- *$`h^1(\mathcal{O}) = 0` on $`\mathbb{P}^1`.* The degree one Čech cohomology of the divisor
sheaf $`\mathcal{O}_0`, the structure sheaf, of the Riemann sphere vanishes. -/
theorem isZero_divisorCechCohomology_zero_one_sphere :
    IsZero (divisorCechCohomology (0 : AlgebraicGeometry.WeilDivisor (OnePoint ℂ)) 1) :=
  isZero_cechCohomology_one_holomorphicStructureSheafModules_sphere.of_iso
    (divisorCechCohomologyZeroIso (OnePoint ℂ) 1)

/-- The degree one Čech cohomology of the divisor sheaf $`\mathcal{O}_0` of the Riemann sphere has
dimension zero. -/
theorem finrank_divisorCechCohomology_zero_one_sphere :
    Module.finrank ℂ (divisorCechCohomology (0 : AlgebraicGeometry.WeilDivisor (OnePoint ℂ)) 1) =
      0 :=
  have := ModuleCat.isZero_iff_subsingleton.1 isZero_divisorCechCohomology_zero_one_sphere
  Module.finrank_zero_of_subsingleton

end TauCeti.RiemannSurface
