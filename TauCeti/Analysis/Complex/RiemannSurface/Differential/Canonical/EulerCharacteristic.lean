/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Sphere
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a canonical divisor is minus the Euler characteristic

Let $`X` be a compact connected Riemann surface admitting a finite holomorphic map
$`f : X \to \mathbb{P}^1`. The topological Riemann--Hurwitz formula over the sphere gives
$`-2 \deg f + \deg R_f = -\chi(X)`
({name (full := TauCeti.RiemannSurface.FiniteHolomorphicMap.neg_two_mul_degree_add_ramificationDegree_eq_neg_eulerChar)}`FiniteHolomorphicMap.neg_two_mul_degree_add_ramificationDegree_eq_neg_eulerChar`,
in the namespace TauCeti.RiemannSurface, proved in
{module}`TauCeti.Analysis.Complex.RiemannSurface.Branch.Sphere`).

The canonical-divisor form of Riemann--Hurwitz says that every canonical divisor $`K` of $`X` has
degree $`-2 \deg f + \deg R_f`
({name}`TauCeti.RiemannSurface.IsCanonicalDivisor.degree_eq_neg_two_mul_degree_add_ramificationDegree`).
Comparing the two analytic and topological counts gives $`\deg K = -\chi(X)`
({forward}`TauCeti.RiemannSurface.IsCanonicalDivisor.degree_eq_neg_eulerChar_of_finiteHolomorphicMap`).
Riemann–Roch provides the finite map, so every canonical divisor has degree $`-\chi(X)`
({forward}`TauCeti.RiemannSurface.IsCanonicalDivisor.degree_eq_neg_eulerChar`).

With the topological genus defined by $`\chi(X) = 2 - 2g` this is $`\deg K = 2g - 2`. Identifying
$`g` with the analytic genus $`\dim H^1(X, \mathcal{O})` needs Serre duality and is not done here.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §17 (the Riemann--Hurwitz formula, analytic and topological forms).
* Rick Miranda, _Algebraic Curves and Riemann Surfaces_, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II §4 and Chapter IV §2.
-/

public section

open OnePoint
open scoped Manifold

namespace TauCeti.RiemannSurface

open TauCeti.AlgebraicGeometry

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]

namespace IsCanonicalDivisor

variable [ConnectedSpace X] {K : WeilDivisor X}

/-- *The degree of a canonical divisor is minus the Euler characteristic.* If a compact connected
Riemann surface {lean}`X` admits a finite holomorphic map to $`\mathbb{P}^1`, then every canonical
divisor {lean}`K` of {lean}`X` has $`\deg K = -\chi(X)`. -/
theorem degree_eq_neg_eulerChar_of_finiteHolomorphicMap (hK : IsCanonicalDivisor K)
    (f : FiniteHolomorphicMap X (OnePoint ℂ)) : WeilDivisor.degree K = -eulerChar X := by
  rw [hK.degree_eq_neg_two_mul_degree_add_ramificationDegree f,
    f.neg_two_mul_degree_add_ramificationDegree_eq_neg_eulerChar]

/-- *The degree of a canonical divisor is minus the Euler characteristic.* On a compact
connected Riemann surface, every canonical divisor {lean}`K` has $`\deg K = -\chi(X)`. -/
theorem degree_eq_neg_eulerChar (hK : IsCanonicalDivisor K) :
    WeilDivisor.degree K = -eulerChar X := by
  obtain ⟨F, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := X)
  exact hK.degree_eq_neg_eulerChar_of_finiteHolomorphicMap F

/-- On the Riemann sphere, the canonical divisor `-2[∞]` has degree `-2 = -χ(S²)`. -/
example : WeilDivisor.degree (-2 • WeilDivisor.ofPoint (∞ : OnePoint ℂ)) =
    -eulerChar (OnePoint ℂ) := by
  rw [isCanonicalDivisor_neg_two_infty.degree_eq_neg_two_of_sphere, eulerChar_onePoint,
    Complex.finrank_real_complex]
  norm_num

end IsCanonicalDivisor

end TauCeti.RiemannSurface
