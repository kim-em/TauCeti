/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Cubical
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Singular.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The cubical class of the standard loop of the circle

For the circle $`S^1`, oriented by the standard loop $`t \mapsto (\cos 2\pi t, \sin 2\pi t)`, the
cubical–simplicial comparison {name}`TauCeti.singularCubicalHomologyIso` sends the cubical class of
the standard loop to minus the fundamental class {name}`TauCeti.circleFundamentalClass`
({forward}`TauCeti.singularCubicalHomologyIso_inv_cubicalHurewicz_circleGenLoop`). The sign comes
from the two boundary conventions: the cubical boundary of a $`1`-cube $`c` is $`c(0) - c(1)`, while
the simplicial boundary of a $`1`-simplex $`\sigma` is $`\sigma(1) - \sigma(0)`, and the fundamental
class of the circle is the class of the standard loop read as a singular simplex.

Through the same comparison and the homotopy invariance of normalized cubical chains, a space
homotopy equivalent to the circle has no normalized cubical homology in degrees $`n \ge 2`
({forward}`TauCeti.isZero_normalizedCubicalChainComplex_homology_of_homotopyEquiv_circle`).

## Main results

* {forward}`TauCeti.singularCubicalHomologyIso_inv_cubicalHurewicz_circleGenLoop`: the cubical class
  of the standard loop of the circle is minus its fundamental class.
* {forward}`TauCeti.isZero_normalizedCubicalChainComplex_homology_of_homotopyEquiv_circle`: a space
  homotopy equivalent to the circle has no normalized cubical homology in degrees $`n \ge 2`.

## References

* W. S. Massey, _Singular Homology Theory_, GTM 70, Springer, 1980, Chapters II and VII.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace TauCeti

variable (k : Type) [Ring k]

/-- *The cubical class of the standard loop of the circle is minus its fundamental class*: over
every ring {lean}`k`, the cubical–simplicial comparison carries the class of the $`1`-cube
$`t \mapsto (\cos 2\pi t, \sin 2\pi t)` in normalized cubical homology to $`-[S^1]`, the negative of
{name}`TauCeti.circleFundamentalClass`. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewicz_circleGenLoop :
    (singularCubicalHomologyIso k (TopCat.of Sphere1) 1).inv
        (GenLoop.cubicalHurewicz k circleGenLoop) =
      -(circleFundamentalClass (ModuleCat.of k k)).hom 1 := by
  rw [GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz, hurewicz_circleGenLoop,
    ModuleCat.hom_neg, LinearMap.neg_apply]

/-- A space homotopy equivalent to the circle has no normalized cubical homology in degrees
$`n \ge 2`. -/
theorem isZero_normalizedCubicalChainComplex_homology_of_homotopyEquiv_circle
    {Y : Type} [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv Circle Y) {n : ℕ}
    (hn : 2 ≤ n) :
    Limits.IsZero (((normalizedCubicalChainComplex k).obj (TopCat.of Y)).homology n) :=
  ((isZero_singularHomology_circle_of_two_le (ModuleCat.of k k) hn).of_iso
    (singularCubicalHomologyIso k (TopCat.of Circle) n).symm).of_iso
    ((ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv k e).toHomologyIso
      n).symm

end TauCeti
