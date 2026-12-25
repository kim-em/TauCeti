/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.MaslovIndex
import Mathlib.GroupTheory.Perm.Cycle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The triple diagram of three lines on the torus

On the torus $`\mathbb{R}^2 / \mathbb{Z}^2` let $`\alpha` be the line $`y = 0` oriented by
increasing $`x`, $`\beta` the line $`x = 0` oriented by increasing $`y`, and $`\gamma` the line
$`x + y = 1 / 2` oriented from $`(1 / 2, 0)` towards $`(0, 1 / 2)`. The three lines meet pairwise
once: $`\alpha \cap \beta = \{(0, 0)\}`, $`\beta \cap \gamma = \{(0, 1 / 2)\}` and
$`\alpha \cap \gamma = \{(1 / 2, 0)\}`. They cut the torus into three discs: the triangle $`\Delta`
with these three vertices, the triangle $`\Delta'` with vertices $`(1 / 2, 1)`, $`(1, 1)` and
$`(1, 1 / 2)`, and a hexagon. Each line carries two intersection points, so each curve is cut into
two arcs.

{forward}`TauCeti.HeegaardTripleRegionSystem.torusTriple` records this incidence data, with the
regions $`\Delta`, $`\Delta'` and the hexagon labelled $`0`, $`1` and $`2`, and the basepoint in the
hexagon. The boundary of $`\Delta`, oriented with $`\Delta` on its left, runs along $`\alpha` from
$`(0, 0)` to $`(1 / 2, 0)`, along $`\gamma` to $`(0, 1 / 2)` and along $`\beta` back to $`(0, 0)`,
so $`\Delta` is a triangle domain. It is the standard small triangle of a holomorphic triangle map,
and Sarkar's formula gives it Maslov index zero
({forward}`TauCeti.HeegaardTripleRegionSystem.maslovIndex_torusTriple_single_zero`): its Euler
measure is $`1 - 3 / 4 = 1 / 4`, its point measures at the corners $`(0, 0)` and $`(1 / 2, 0)` are
$`1 / 4` each, the intersection number $`\partial_\beta \Delta \cdot \partial_\gamma \Delta` is
$`-1 / 4`, and $`n / 2 = 1 / 2`. Adding the whole torus gives Maslov index two. As for the other
region systems, the identification of the labels with the complementary regions of the three lines
is geometric and is not formalized here.

## Main definitions

* {forward}`TauCeti.HeegaardTripleRegionSystem.torusTriple`: the incidence data of the three lines.

## Main results

* {forward}`TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_torusTriple_single_zero`: the
  triangle $`\Delta` is a triangle domain.
* {forward}`TauCeti.HeegaardTripleRegionSystem.maslovIndex_torusTriple_single_zero`: it has Maslov
  index zero.
* {forward}`TauCeti.HeegaardTripleRegionSystem.maslovIndex_torusTriple_one_add_single_zero`:
  together with the whole torus it has Maslov index two.

## References

* S. Sarkar, _Maslov index formulas for Whitney n-gons_, J. Symplectic Geom. *9* (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), Theorem 3.5: a domain of a triangle
  that is a disjoint union of small triangles has Maslov index zero.
-/

public section

namespace TauCeti

namespace HeegaardTripleRegionSystem

/-- The intersection data of two closed curves meeting once. -/
def torusIntersection : HeegaardIntersectionSystem 1 Unit where
  pointFintype := inferInstance
  alpha _ := 0
  beta _ := 0

/-- The incidence data of the three lines $`y = 0`, $`x = 0` and $`x + y = 1 / 2` on the torus, with
the triangle with vertices $`(0, 0)`, $`(1 / 2, 0)`, $`(0, 1 / 2)` labelled $`0`, the triangle with
vertices $`(1 / 2, 1)`, $`(1, 1)`, $`(1, 1 / 2)` labelled $`1`, the hexagon labelled $`2` and the
basepoint in the hexagon. On each curve the two points are {lean}`Sum.inl ()` and
{lean}`Sum.inr ()`: on $`\alpha` the points $`(0, 0)` and $`(1 / 2, 0)`, on $`\beta` the points
$`(0, 0)` and $`(0, 1 / 2)`, on $`\gamma` the points $`(0, 1 / 2)` and $`(1 / 2, 0)`. -/
def torusTriple : HeegaardTripleRegionSystem 1 Unit Unit Unit (Fin 3) Unit where
  alphaBeta := torusIntersection
  betaGamma := torusIntersection
  alphaGamma := torusIntersection
  alphaNext := Equiv.swap (.inl ()) (.inr ())
  alphaNext_isCycleOn := isCycleOn_swap_fiber (by rintro (⟨⟩ | ⟨⟩) <;> simp) _
  betaNext := Equiv.swap (.inl ()) (.inr ())
  betaNext_isCycleOn := isCycleOn_swap_fiber (by rintro (⟨⟩ | ⟨⟩) <;> simp) _
  gammaNext := Equiv.swap (.inl ()) (.inr ())
  gammaNext_isCycleOn := isCycleOn_swap_fiber (by rintro (⟨⟩ | ⟨⟩) <;> simp) _
  alphaLeft := Sum.elim (fun _ => 0) (fun _ => 2)
  alphaRight := Sum.elim (fun _ => 2) (fun _ => 1)
  betaLeft := Sum.elim (fun _ => 2) (fun _ => 1)
  betaRight := Sum.elim (fun _ => 0) (fun _ => 2)
  gammaLeft := Sum.elim (fun _ => 2) (fun _ => 0)
  gammaRight := Sum.elim (fun _ => 1) (fun _ => 2)
  crossing_alphaBeta := by simp only [HeegaardRegionSystem.isCrossingCompatible_iff]; decide
  crossing_betaGamma := by simp only [HeegaardRegionSystem.isCrossingCompatible_iff]; decide
  crossing_alphaGamma := by simp only [HeegaardRegionSystem.isCrossingCompatible_iff]; decide
  basepoint _ := 2

/-- Every intersection point is the unique point of every generator of a curve meeting another
once. -/
@[simp]
theorem generatorChain_torusIntersection (g : torusIntersection.Generator) :
    torusIntersection.generatorChain g = 1 := by
  classical
  ext q
  simp [HeegaardIntersectionSystem.generatorChain_apply]

/-- The triangle with vertices $`(0, 0)`, $`(1 / 2, 0)` and $`(0, 1 / 2)` is a triangle domain. -/
theorem isTriangleDomain_torusTriple_single_zero (x : torusTriple.alphaBeta.Generator)
    (y : torusTriple.betaGamma.Generator) (w : torusTriple.alphaGamma.Generator) :
    torusTriple.IsTriangleDomain x y w (Pi.single 0 1) := by
  refine isTriangleDomain_iff.mpr ⟨?_, ?_, ?_⟩ <;>
  · ext (⟨⟩ | ⟨⟩) <;>
      simp [torusTriple, generatorChain_torusIntersection x, generatorChain_torusIntersection y,
        generatorChain_torusIntersection w]

/-- The small triangle with vertices $`(0, 0)`, $`(1 / 2, 0)` and $`(0, 1 / 2)` has Maslov index
zero, all three regions being discs. -/
theorem maslovIndex_torusTriple_single_zero (x : torusTriple.alphaBeta.Generator)
    (w : torusTriple.alphaGamma.Generator) :
    torusTriple.maslovIndex 1 x w (Pi.single 0 1) = 0 := by
  rw [maslovIndex_apply, eulerMeasure_apply, alphaBetaGeneratorPointMeasure_apply,
    alphaGammaGeneratorPointMeasure_apply, betaGammaIntersection_apply]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit,
    alphaBetaPointMeasure_apply, betaGammaPointMeasure_apply, alphaGammaPointMeasure_apply,
    gammaBoundary_apply]
  norm_num [torusTriple, Pi.single_apply]

/-- The small triangle together with the whole torus has Maslov index two. -/
theorem maslovIndex_torusTriple_one_add_single_zero (x : torusTriple.alphaBeta.Generator)
    (y : torusTriple.betaGamma.Generator) (w : torusTriple.alphaGamma.Generator) :
    torusTriple.maslovIndex 1 x w (1 + Pi.single 0 1) = 2 := by
  rw [(isTriangleDomain_torusTriple_single_zero x y w).maslovIndex_one_add (by simp),
    maslovIndex_torusTriple_single_zero, zero_add]

end HeegaardTripleRegionSystem

end TauCeti
