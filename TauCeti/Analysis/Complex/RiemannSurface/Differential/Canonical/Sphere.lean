/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Canonical divisors of the Riemann sphere and $`h^1(\mathcal{O})`

Every canonical divisor $`K` of $`\mathbb{P}^1` = {lean}`OnePoint ℂ`, for example $`-2[\infty]`
({name}`TauCeti.RiemannSurface.isCanonicalDivisor_neg_two_infty`), has degree $`-2`
({name}`TauCeti.RiemannSurface.IsCanonicalDivisor.degree_eq_neg_two_of_sphere`), which is
$`2 h^1(\mathcal{O}) - 2`. Having negative degree, it has no nonzero global sections, so
$`h^0(K) = h^1(\mathcal{O})`, both being zero.

## Main results

All declarations are in the namespace {name}`TauCeti.RiemannSurface.IsCanonicalDivisor`.

* {forward (full := TauCeti.RiemannSurface.IsCanonicalDivisor.finrank_divisorSheaf_globalSections_eq_finrank_divisorCechCohomology_zero_one_of_sphere)}`finrank_divisorSheaf_globalSections_eq_finrank_divisorCechCohomology_zero_one_of_sphere`:
  every canonical divisor $`K` of $`\mathbb{P}^1` has $`h^0(K) = h^1(\mathcal{O})`.
* {forward (full := TauCeti.RiemannSurface.IsCanonicalDivisor.degree_eq_two_mul_finrank_divisorCechCohomology_zero_one_sub_two_of_sphere)}`degree_eq_two_mul_finrank_divisorCechCohomology_zero_one_sub_two_of_sphere`:
  every canonical divisor $`K` of $`\mathbb{P}^1` has $`\deg K = 2 h^1(\mathcal{O}) - 2`.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §17.
-/

public section

open CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace TauCeti.RiemannSurface

namespace IsCanonicalDivisor

/-- Every canonical divisor {lean}`K` of $`\mathbb{P}^1` has $`h^0(K) = h^1(\mathcal{O})`, both
being zero. -/
theorem finrank_divisorSheaf_globalSections_eq_finrank_divisorCechCohomology_zero_one_of_sphere
    {K : WeilDivisor (OnePoint ℂ)} (hK : IsCanonicalDivisor K) :
    Module.finrank ℂ ((divisorSheaf K).obj.obj (op ⊤)) =
      Module.finrank ℂ (divisorCechCohomology (0 : WeilDivisor (OnePoint ℂ)) 1) := by
  rw [finrank_divisorSheaf_eq_zero_of_degree_neg (by simp [hK.degree_eq_neg_two_of_sphere]),
    finrank_divisorCechCohomology_zero_one_sphere]

/-- Every canonical divisor of $`\mathbb{P}^1` has degree $`2 h^1(\mathcal{O}) - 2`, the value $`-2`
for $`h^1(\mathcal{O}) = 0`. -/
theorem degree_eq_two_mul_finrank_divisorCechCohomology_zero_one_sub_two_of_sphere
    {K : WeilDivisor (OnePoint ℂ)} (hK : IsCanonicalDivisor K) :
    WeilDivisor.degree K =
      2 * (Module.finrank ℂ (divisorCechCohomology (0 : WeilDivisor (OnePoint ℂ)) 1) : ℤ) - 2 := by
  rw [hK.degree_eq_neg_two_of_sphere, finrank_divisorCechCohomology_zero_one_sphere]
  norm_num

end IsCanonicalDivisor

end TauCeti.RiemannSurface
