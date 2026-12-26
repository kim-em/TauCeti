/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.Join
public import TauCeti.Topology.Constructions.UnreducedSuspension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf construction

The *Hopf construction* of a map $`\mu : X \times Y \to Z` is the map

$`H(\mu) : X * Y \to SZ`, $`[x, y, t] \mapsto [\mu (x, y), t]`

from the join of $`X` and $`Y` to the unreduced suspension of $`Z`
({forward}`TauCeti.Join.hopfConstruction`). It is well defined because both ends of the join go to
the two cone points of $`SZ`, whatever $`\mu` does. When $`X`, $`Y` and $`Z` are spheres, the join
$`S^n \cdot S^m` is $`S^{n+m+1}` and the suspension of $`S^n` is $`S^{n+1}`, so $`H(\mu)` is a map
of spheres ({name (scope := "TauCeti.Topology.Sphere.HopfConstruction")}`TauCeti.sphereHopfMap`).
Applied to the multiplications of $`\mathbb{C}` and of $`\mathbb{H}` on their unit spheres it gives
$`(a, b) \mapsto (2 a b, \|a\|^2 - \|b\|^2)`
({name (scope := "TauCeti.Topology.Sphere.HopfConstruction")}`TauCeti.coe_sphereHopfMap_mul`), which
up to conjugating one coordinate are the Hopf fibrations $`S^3 \to S^2` and $`S^7 \to S^4`.
Classically, applied to a multiplication on $`S^n` with a two-sided unit it gives a map
$`S^{2n+1} \to S^{n+1}` of Hopf invariant $`\pm1`, which is how a tangent frame on $`S^n` leads to a
map of Hopf invariant one.

The construction is natural in $`X`, $`Y` and $`Z`
({forward}`TauCeti.Join.hopfConstruction_comp_map` and
{forward}`TauCeti.Join.hopfConstruction_comp`).

## References

* H. Hopf, _Über die Abbildungen von Sphären auf Sphären niedrigerer Dimension_, Fund. Math. 25
  (1935), 427–440.
* A. Hatcher, [_Vector Bundles and K-Theory_](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  §2.3, the Hopf construction.
-/

public section

noncomputable section

namespace TauCeti

namespace Join

open unitInterval

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The *Hopf construction* $`[x, y, t] \mapsto [\mu (x, y), t]` of a map $`\mu : X \times Y \to Z`,
from the join of {lean}`X` and {lean}`Y` to the unreduced suspension of {lean}`Z`. -/
def hopfConstruction (μ : C(X × Y, Z)) : C(Join X Y, UnreducedSuspension Z) :=
  lift ⟨fun p => UnreducedSuspension.mk Z (μ (p.1, p.2.1), p.2.2), by fun_prop⟩
    (fun _ _ _ => UnreducedSuspension.mk_zero_eq _ _)
    (fun _ _ _ => UnreducedSuspension.mk_one_eq _ _)

@[simp]
theorem hopfConstruction_mk (μ : C(X × Y, Z)) (x : X) (y : Y) (t : I) :
    hopfConstruction μ (mk X Y (x, y, t)) = UnreducedSuspension.mk Z (μ (x, y), t) := by
  simp [hopfConstruction]

/-- The Hopf construction is natural in the two factors of the join: precomposing {lean}`μ` with
$`f \times g` precomposes its Hopf construction with the map of joins $`f \cdot g`. -/
theorem hopfConstruction_comp_map {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    (μ : C(X × Y, Z)) (f : C(X', X)) (g : C(Y', Y)) :
    hopfConstruction (μ.comp (f.prodMap g)) = (hopfConstruction μ).comp (map f g) :=
  hom_ext fun ⟨_, _, _⟩ => by simp

/-- The Hopf construction is natural in the target: postcomposing {lean}`μ` with {lean}`h`
postcomposes its Hopf construction with the suspension of {lean}`h`. -/
theorem hopfConstruction_comp {Z' : Type*} [TopologicalSpace Z'] (h : C(Z, Z'))
    (μ : C(X × Y, Z)) :
    hopfConstruction (h.comp μ) = (UnreducedSuspension.map h).comp (hopfConstruction μ) :=
  hom_ext fun ⟨_, _, _⟩ => by simp

end Join

end TauCeti
