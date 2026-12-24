/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Genus
import scripts.DocRoles

set_option doc.verso true

/-!
# The virtual dimension of a multiple cover

A nonconstant closed pseudoholomorphic curve $`u` factors as $`u = v \circ f` through a simple curve
$`v` and a finite holomorphic map $`f` of some degree $`d`. The unmarked virtual dimension
$`D(g, c) = (m - 3)(2 - 2 g) + 2 c` of a closed curve of genus $`g` and first Chern number $`c` in a
target of complex dimension $`m` ({forward}`TauCeti.unmarkedVirtualDimension`) relates those of $`u`
and $`v`: by Riemann–Hurwitz, $`D(v \circ f) = \deg f \cdot D(v) - (m - 3) R(f)` when the Chern
number of $`v \circ f` is $`\deg f` times that of $`v`, where $`R(f)` is the ramification degree of
$`f`.

The Chern number of the composite is a parameter here: the statement is the arithmetic identity
for the genera related by Riemann–Hurwitz.

## Main results

* {forward}`TauCeti.unmarkedVirtualDimension`: the unmarked virtual dimension
  $`(m - 3)(2 - 2 g) + 2 c`.
* {forward (full := TauCeti.RiemannSurface.FiniteHolomorphicMap.unmarkedVirtualDimension_eq_degree_mul_unmarkedVirtualDimension_sub)}`FiniteHolomorphicMap.unmarkedVirtualDimension_eq_degree_mul_unmarkedVirtualDimension_sub`:
  the unmarked virtual dimension of a multiple cover.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.5 (simple curves and multiple covers).
-/

public section

open scoped Manifold

universe u

namespace TauCeti

/-- The unmarked virtual dimension $`(m - 3)(2 - 2 g) + 2 c` of a closed pseudoholomorphic curve of
genus {lean}`g` and first Chern number {lean}`c` in a target of complex dimension {lean}`m`. -/
def unmarkedVirtualDimension (m : ℤ) (g : ℕ) (c : ℤ) : ℤ :=
  (m - 3) * (2 - 2 * g) + 2 * c

/-- The defining formula of {name}`TauCeti.unmarkedVirtualDimension`. -/
theorem unmarkedVirtualDimension_def (m : ℤ) (g : ℕ) (c : ℤ) :
    unmarkedVirtualDimension m g c = (m - 3) * (2 - 2 * g) + 2 * c := by
  rw [unmarkedVirtualDimension]

namespace RiemannSurface

namespace FiniteHolomorphicMap

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y]
  [FiniteCWType Y] (f : FiniteHolomorphicMap X Y)

/-- *The unmarked virtual dimension of a multiple cover.* Let $`f : X \to Y` be a finite holomorphic
map of compact connected Riemann surfaces. Then
$`D(\operatorname{genus}(X), \deg f \cdot c) = \deg f \cdot D(\operatorname{genus}(Y), c) - (m - 3) R(f)`
for every integer {lean}`c`, where $`D` is {lean}`TauCeti.unmarkedVirtualDimension m`. For a curve
$`v` on {lean}`Y` with Chern number {lean}`c` whose composite $`v \circ f` has Chern number
$`\deg f \cdot c`, this is $`D(v \circ f) = \deg f \cdot D(v) - (m - 3) R(f)`. -/
theorem unmarkedVirtualDimension_eq_degree_mul_unmarkedVirtualDimension_sub [ConnectedSpace X]
    (m c : ℤ) :
    unmarkedVirtualDimension m (genus X) (degree f * c) =
      degree f * unmarkedVirtualDimension m (genus Y) c - (m - 3) * ramificationDegree f := by
  rw [unmarkedVirtualDimension_def, unmarkedVirtualDimension_def]
  linear_combination (3 - m) * riemannHurwitz f

end FiniteHolomorphicMap

end RiemannSurface

end TauCeti
