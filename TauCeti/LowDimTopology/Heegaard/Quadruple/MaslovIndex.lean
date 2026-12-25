/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Quadruple.Intersection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov index of a rectangle domain

The associativity of the holomorphic triangle maps of Heegaard Floer homology is proved by counting
Whitney rectangles in a Heegaard quadruple diagram $`(\Sigma, \alpha, \beta, \gamma, \delta, z)`.
The rectangles of Maslov index $`-1` give the homotopy between the two composites of triangle maps,
and the ends of the one-dimensional moduli spaces of rectangles of index $`0` are pairs of triangles
of index $`0` and juxtapositions of a disk of index $`1` with a rectangle of index $`-1`. Both rest
on the additivity of the Maslov index under these degenerations. Sarkar computes the Maslov index of
a Whitney polygon from its domain alone. This file defines his expression for rectangle domains and
for the triangle domains of the four triples of the quadruple, for the abstract incidence data
{name}`TauCeti.HeegaardQuadrupleRegionSystem`, and proves its additivity.

For a rectangle domain $`D` with corners $`x \in T_{\alpha} \cap T_{\beta}`,
$`y \in T_{\beta} \cap T_{\gamma}`, $`v \in T_{\gamma} \cap T_{\delta}` and
$`u \in T_{\alpha} \cap T_{\delta}`
({name}`TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain`), whose boundary runs along
$`\alpha` from $`x` to $`u`, along $`\delta` from $`u` to $`v`, along $`\gamma` from $`v` to $`y`
and along $`\beta` from $`y` to $`x`, the index is

$`\mu(D) = e(D) + n_x(D) + n_u(D) + \partial_{\beta} D \cdot \partial_{\gamma} D + \partial_{\beta} D \cdot \partial_{\delta} D + \partial_{\gamma} D \cdot \partial_{\delta} D - n`

({forward}`TauCeti.HeegaardQuadrupleRegionSystem.rectangleMaslovIndex`), with the point measures and
intersection numbers of {module}`TauCeti.LowDimTopology.Heegaard.Quadruple.Intersection` and the
Euler measure $`e(D)`, in which every corner at each of the six kinds of intersection points
contributes a quarter. The corners $`y` and $`v` enter only through the corner conditions on $`D`.
The triangle indices are the same expression for three-sided domains, with $`n / 2` in place of
$`n`; for the triple $`(\alpha, \beta, \gamma)` it is the formula of
{name (scope := "TauCeti.LowDimTopology.Heegaard.Triple.MaslovIndex")}`TauCeti.HeegaardTripleRegionSystem.maslovIndex`,
read in the regions of the quadruple, which are also cut by the $`\delta`-curves.

The proofs combine Sarkar's point measure identity (Theorem 3.1) along the edges of the polygons,
proved below for rectangle, triangle and disk domains from
{name}`TauCeti.HeegaardQuadrupleRegionSystem.sum_mul_pointMeasure_of_alphaArcBoundary_eq` and its
counterparts, with the vanishing of the intersection number of the full boundaries of two domains
({name}`TauCeti.HeegaardQuadrupleRegionSystem.sum_intersection_comm`). The Euler characteristics
$`\chi(R)` of the regions are not determined by the incidence data, so they are an explicit
argument, as for disks and triangles. The identification of $`\mu(D)` with the expected dimension of
the moduli space of holomorphic rectangles with fixed conformal structure in the class with domain
$`D` is Sarkar's Theorem 4.1, and is not formalized here.

## Main definitions

In the namespace {name}`TauCeti.HeegaardQuadrupleRegionSystem`:

* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.eulerMeasure)}`eulerMeasure`: the Euler
  measure $`e(D)`.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.rectangleMaslovIndex)}`rectangleMaslovIndex`:
  Sarkar's Maslov index of a rectangle domain.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.alphaBetaGammaMaslovIndex)}`alphaBetaGammaMaslovIndex`,
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.alphaGammaDeltaMaslovIndex)}`alphaGammaDeltaMaslovIndex`,
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.alphaBetaDeltaMaslovIndex)}`alphaBetaDeltaMaslovIndex`
  and
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.betaGammaDeltaMaslovIndex)}`betaGammaDeltaMaslovIndex`:
  Sarkar's Maslov index of a triangle domain of each of the four triples of the quadruple.

## Main results

In the namespace {name}`TauCeti.HeegaardQuadrupleRegionSystem`:

* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain.alphaDeltaGeneratorPointMeasure_sub)}`IsRectangleDomain.alphaDeltaGeneratorPointMeasure_sub`
  and its three counterparts: Sarkar's point measure identity along the four edges of a rectangle
  domain.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsAlphaBetaGammaTriangleDomain.alphaGammaGeneratorPointMeasure_sub)}`IsAlphaBetaGammaTriangleDomain.alphaGammaGeneratorPointMeasure_sub`
  and its eleven counterparts: the same identity along the three edges of the triangle domains of
  the four triples.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsAlphaBetaDomainBetween.alphaBetaGeneratorPointMeasure_sub)}`IsAlphaBetaDomainBetween.alphaBetaGeneratorPointMeasure_sub`
  and its three counterparts: the same identity for the disk domains of the four Heegaard diagrams
  at the corners of a rectangle.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsAlphaBetaGammaTriangleDomain.rectangleMaslovIndex_add)}`IsAlphaBetaGammaTriangleDomain.rectangleMaslovIndex_add`
  and
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsBetaGammaDeltaTriangleDomain.rectangleMaslovIndex_add)}`IsBetaGammaDeltaTriangleDomain.rectangleMaslovIndex_add`:
  the Maslov index of a rectangle domain that degenerates into a pair of triangle domains is the sum
  of their Maslov indices.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsAlphaBetaDomainBetween.rectangleMaslovIndex_add)}`IsAlphaBetaDomainBetween.rectangleMaslovIndex_add`,
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsBetaGammaDomainBetween.rectangleMaslovIndex_add)}`IsBetaGammaDomainBetween.rectangleMaslovIndex_add`,
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsGammaDeltaDomainBetween.rectangleMaslovIndex_add)}`IsGammaDeltaDomainBetween.rectangleMaslovIndex_add`
  and
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain.rectangleMaslovIndex_add)}`IsRectangleDomain.rectangleMaslovIndex_add`:
  additivity under juxtaposition with a disk domain at each of the four corners.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.rectangleMaslovIndex_add_zsmul_one)}`rectangleMaslovIndex_add_zsmul_one`
  and
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.rectangleMaslovIndex_add_one)}`rectangleMaslovIndex_add_one`:
  adding $`k` copies of the whole surface adds $`2k` to the rectangle Maslov index on a closed
  surface of genus $`n`.

## References

* S. Sarkar, _Maslov index formulas for Whitney n-gons_, J. Symplectic Geom. *9* (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673): the formula
  $`\mu(D) = e(D) + n_{p^{k,1}}(D) + n_{p^{1,2}}(D) + \sum_{k \ge j > l > 1} \partial_j D \cdot \partial_l D - g(k - 2) / 2`
  for a $`k`-gon in a genus-$`g` diagram (§2), the point measure identity (Theorem 3.1) and
  additivity (Theorem 3.3). For rectangles, with the tori ordered
  $`T_{\alpha}, T_{\delta}, T_{\gamma}, T_{\beta}` so that $`p^{4,1} = x` and $`p^{1,2} = u`, this
  is the formula above.
* R. Lipshitz, _A cylindrical reformulation of Heegaard Floer homology_, Geom. Topol. *10*
  (2006), [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), Corollary 4.10, the index
  formula $`e(D) + n_x(D) + n_y(D)` for disks, added at the corners.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.4, the associativity of the
  triangle maps by counting rectangles.
-/

public section

open Finset

namespace TauCeti

namespace HeegaardQuadrupleRegionSystem

universe u₁ u₂ u₃ u₄ u₅ u₆ v w

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointCD : Type u₃} {PointAD : Type u₄}
  {PointAC : Type u₅} {PointBD : Type u₆} {Region : Type v} {Basepoint : Type w}
  {Q : HeegaardQuadrupleRegionSystem n PointAB PointBC PointCD PointAD PointAC PointBD Region
    Basepoint}
  {x x' : Q.alphaBeta.Generator} {y y' : Q.betaGamma.Generator}
  {v v' : Q.gammaDelta.Generator} {u u' : Q.alphaDelta.Generator} {w : Q.alphaGamma.Generator}
  {t : Q.betaDelta.Generator} {D E : Region → ℤ}

section PointMeasureIdentity

/-- Sarkar's point measure identity along the $`\alpha`-edge of a rectangle domain: the boundary of
the $`\alpha`-part of $`\partial D` runs from {lean}`x` to {lean}`u`, so for every domain {lean}`Y`,
$`n_u(Y) - n_x(Y) = \partial Y \cdot \partial_{\alpha} D = -\partial_{\alpha} D \cdot \partial_{\beta} Y - \partial_{\alpha} D \cdot \partial_{\gamma} Y - \partial_{\alpha} D \cdot \partial_{\delta} Y`.
-/
theorem IsRectangleDomain.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u Y - Q.alphaBetaGeneratorPointMeasure x Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_alphaArcBoundary_eq (isRectangleDomain_iff.mp hD).1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, alphaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\beta`-edge of a rectangle domain: the boundary of
the $`\beta`-part of $`\partial D` runs from {lean}`y` to {lean}`x`, so for every domain {lean}`Y`,
$`n_x(Y) - n_y(Y) = \partial Y \cdot \partial_{\beta} D = \partial_{\alpha} Y \cdot \partial_{\beta} D - \partial_{\beta} D \cdot \partial_{\gamma} Y - \partial_{\beta} D \cdot \partial_{\delta} Y`.
-/
theorem IsRectangleDomain.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_betaArcBoundary_eq (isRectangleDomain_iff.mp hD).2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\gamma`-edge of a rectangle domain: the boundary of
the $`\gamma`-part of $`\partial D` runs from {lean}`v` to {lean}`y`, so for every domain {lean}`Y`,
$`n_y(Y) - n_v(Y) = \partial Y \cdot \partial_{\gamma} D = \partial_{\alpha} Y \cdot \partial_{\gamma} D + \partial_{\beta} Y \cdot \partial_{\gamma} D - \partial_{\gamma} D \cdot \partial_{\delta} Y`.
-/
theorem IsRectangleDomain.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_gammaArcBoundary_eq (isRectangleDomain_iff.mp hD).2.2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaGammaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\delta`-edge of a rectangle domain: the boundary of
the $`\delta`-part of $`\partial D` runs from {lean}`u` to {lean}`v`, so for every domain {lean}`Y`,
$`n_v(Y) - n_u(Y) = \partial Y \cdot \partial_{\delta} D = \partial_{\alpha} Y \cdot \partial_{\delta} D + \partial_{\beta} Y \cdot \partial_{\delta} D + \partial_{\gamma} Y \cdot \partial_{\delta} D`.
-/
theorem IsRectangleDomain.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_mul_pointMeasure_of_deltaArcBoundary_eq (isRectangleDomain_iff.mp hD).2.2.2 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\alpha`-edge of a triangle domain of
$`(\alpha, \beta, \gamma)`: the boundary of the $`\alpha`-part of $`\partial D` runs from {lean}`x`
to {lean}`w`, so for every domain {lean}`Y`,
$`n_w(Y) - n_x(Y) = \partial Y \cdot \partial_{\alpha} D = -\partial_{\alpha} D \cdot \partial_{\beta} Y - \partial_{\alpha} D \cdot \partial_{\gamma} Y - \partial_{\alpha} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaBetaGammaTriangleDomain.alphaGammaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D) (Y : Region → ℤ) :
    Q.alphaGammaGeneratorPointMeasure w Y - Q.alphaBetaGeneratorPointMeasure x Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_alphaArcBoundary_eq
      (isAlphaBetaGammaTriangleDomain_iff.mp hD).1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, alphaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\beta`-edge of a triangle domain of
$`(\alpha, \beta, \gamma)`: the boundary of the $`\beta`-part of $`\partial D` runs from {lean}`y`
to {lean}`x`, so for every domain {lean}`Y`,
$`n_x(Y) - n_y(Y) = \partial Y \cdot \partial_{\beta} D = \partial_{\alpha} Y \cdot \partial_{\beta} D - \partial_{\beta} D \cdot \partial_{\gamma} Y - \partial_{\beta} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaBetaGammaTriangleDomain.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_betaArcBoundary_eq
      (isAlphaBetaGammaTriangleDomain_iff.mp hD).2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\gamma`-edge of a triangle domain of
$`(\alpha, \beta, \gamma)`: the boundary of the $`\gamma`-part of $`\partial D` runs from {lean}`w`
to {lean}`y`, so for every domain {lean}`Y`,
$`n_y(Y) - n_w(Y) = \partial Y \cdot \partial_{\gamma} D = \partial_{\alpha} Y \cdot \partial_{\gamma} D + \partial_{\beta} Y \cdot \partial_{\gamma} D - \partial_{\gamma} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaBetaGammaTriangleDomain.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y Y - Q.alphaGammaGeneratorPointMeasure w Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_gammaArcBoundary_eq
      (isAlphaBetaGammaTriangleDomain_iff.mp hD).2.2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaGammaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\alpha`-edge of a triangle domain of
$`(\alpha, \gamma, \delta)`: the boundary of the $`\alpha`-part of $`\partial D` runs from {lean}`w`
to {lean}`u`, so for every domain {lean}`Y`,
$`n_u(Y) - n_w(Y) = \partial Y \cdot \partial_{\alpha} D = -\partial_{\alpha} D \cdot \partial_{\beta} Y - \partial_{\alpha} D \cdot \partial_{\gamma} Y - \partial_{\alpha} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaGammaDeltaTriangleDomain.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaGammaDeltaTriangleDomain w v u D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u Y - Q.alphaGammaGeneratorPointMeasure w Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_alphaArcBoundary_eq
      (isAlphaGammaDeltaTriangleDomain_iff.mp hD).1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, alphaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\gamma`-edge of a triangle domain of
$`(\alpha, \gamma, \delta)`: the boundary of the $`\gamma`-part of $`\partial D` runs from {lean}`v`
to {lean}`w`, so for every domain {lean}`Y`,
$`n_w(Y) - n_v(Y) = \partial Y \cdot \partial_{\gamma} D = \partial_{\alpha} Y \cdot \partial_{\gamma} D + \partial_{\beta} Y \cdot \partial_{\gamma} D - \partial_{\gamma} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaGammaDeltaTriangleDomain.alphaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsAlphaGammaDeltaTriangleDomain w v u D) (Y : Region → ℤ) :
    Q.alphaGammaGeneratorPointMeasure w Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_gammaArcBoundary_eq
      (isAlphaGammaDeltaTriangleDomain_iff.mp hD).2.2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaGammaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\delta`-edge of a triangle domain of
$`(\alpha, \gamma, \delta)`: the boundary of the $`\delta`-part of $`\partial D` runs from {lean}`u`
to {lean}`v`, so for every domain {lean}`Y`,
$`n_v(Y) - n_u(Y) = \partial Y \cdot \partial_{\delta} D = \partial_{\alpha} Y \cdot \partial_{\delta} D + \partial_{\beta} Y \cdot \partial_{\delta} D + \partial_{\gamma} Y \cdot \partial_{\delta} D`.
-/
theorem IsAlphaGammaDeltaTriangleDomain.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsAlphaGammaDeltaTriangleDomain w v u D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_mul_pointMeasure_of_deltaArcBoundary_eq
      (isAlphaGammaDeltaTriangleDomain_iff.mp hD).2.2.2 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\alpha`-edge of a triangle domain of
$`(\alpha, \beta, \delta)`: the boundary of the $`\alpha`-part of $`\partial D` runs from {lean}`x`
to {lean}`u`, so for every domain {lean}`Y`,
$`n_u(Y) - n_x(Y) = \partial Y \cdot \partial_{\alpha} D = -\partial_{\alpha} D \cdot \partial_{\beta} Y - \partial_{\alpha} D \cdot \partial_{\gamma} Y - \partial_{\alpha} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaBetaDeltaTriangleDomain.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaBetaDeltaTriangleDomain x t u D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u Y - Q.alphaBetaGeneratorPointMeasure x Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_alphaArcBoundary_eq
      (isAlphaBetaDeltaTriangleDomain_iff.mp hD).1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, alphaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\beta`-edge of a triangle domain of
$`(\alpha, \beta, \delta)`: the boundary of the $`\beta`-part of $`\partial D` runs from {lean}`t`
to {lean}`x`, so for every domain {lean}`Y`,
$`n_x(Y) - n_t(Y) = \partial Y \cdot \partial_{\beta} D = \partial_{\alpha} Y \cdot \partial_{\beta} D - \partial_{\beta} D \cdot \partial_{\gamma} Y - \partial_{\beta} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaBetaDeltaTriangleDomain.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsAlphaBetaDeltaTriangleDomain x t u D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.betaDeltaGeneratorPointMeasure t Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_betaArcBoundary_eq
      (isAlphaBetaDeltaTriangleDomain_iff.mp hD).2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, betaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\delta`-edge of a triangle domain of
$`(\alpha, \beta, \delta)`: the boundary of the $`\delta`-part of $`\partial D` runs from {lean}`u`
to {lean}`t`, so for every domain {lean}`Y`,
$`n_t(Y) - n_u(Y) = \partial Y \cdot \partial_{\delta} D = \partial_{\alpha} Y \cdot \partial_{\delta} D + \partial_{\beta} Y \cdot \partial_{\delta} D + \partial_{\gamma} Y \cdot \partial_{\delta} D`.
-/
theorem IsAlphaBetaDeltaTriangleDomain.betaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsAlphaBetaDeltaTriangleDomain x t u D) (Y : Region → ℤ) :
    Q.betaDeltaGeneratorPointMeasure t Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_mul_pointMeasure_of_deltaArcBoundary_eq
      (isAlphaBetaDeltaTriangleDomain_iff.mp hD).2.2.2 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, betaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\beta`-edge of a triangle domain of
$`(\beta, \gamma, \delta)`: the boundary of the $`\beta`-part of $`\partial D` runs from {lean}`y`
to {lean}`t`, so for every domain {lean}`Y`,
$`n_t(Y) - n_y(Y) = \partial Y \cdot \partial_{\beta} D = \partial_{\alpha} Y \cdot \partial_{\beta} D - \partial_{\beta} D \cdot \partial_{\gamma} Y - \partial_{\beta} D \cdot \partial_{\delta} Y`.
-/
theorem IsBetaGammaDeltaTriangleDomain.betaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D) (Y : Region → ℤ) :
    Q.betaDeltaGeneratorPointMeasure t Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_betaArcBoundary_eq
      (isBetaGammaDeltaTriangleDomain_iff.mp hD).2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaDeltaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\gamma`-edge of a triangle domain of
$`(\beta, \gamma, \delta)`: the boundary of the $`\gamma`-part of $`\partial D` runs from {lean}`v`
to {lean}`y`, so for every domain {lean}`Y`,
$`n_y(Y) - n_v(Y) = \partial Y \cdot \partial_{\gamma} D = \partial_{\alpha} Y \cdot \partial_{\gamma} D + \partial_{\beta} Y \cdot \partial_{\gamma} D - \partial_{\gamma} D \cdot \partial_{\delta} Y`.
-/
theorem IsBetaGammaDeltaTriangleDomain.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_gammaArcBoundary_eq
      (isBetaGammaDeltaTriangleDomain_iff.mp hD).2.2.1 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaGammaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the $`\delta`-edge of a triangle domain of
$`(\beta, \gamma, \delta)`: the boundary of the $`\delta`-part of $`\partial D` runs from {lean}`t`
to {lean}`v`, so for every domain {lean}`Y`,
$`n_v(Y) - n_t(Y) = \partial Y \cdot \partial_{\delta} D = \partial_{\alpha} Y \cdot \partial_{\delta} D + \partial_{\beta} Y \cdot \partial_{\delta} D + \partial_{\gamma} Y \cdot \partial_{\delta} D`.
-/
theorem IsBetaGammaDeltaTriangleDomain.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v Y - Q.betaDeltaGeneratorPointMeasure t Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_mul_pointMeasure_of_deltaArcBoundary_eq
      (isBetaGammaDeltaTriangleDomain_iff.mp hD).2.2.2 Y]
  simp only [Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero, neg_mul, zero_mul,
    sum_neg_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaDeltaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain {lean}`D` from {lean}`x` to {lean}`x'` in
$`(\Sigma, \alpha, \beta)`: the boundary of the $`\beta`-part of $`\partial D` runs from {lean}`x'`
to {lean}`x`, so for every domain {lean}`Y`,
$`n_x(Y) - n_{x'}(Y) = \partial Y \cdot \partial_{\beta} D = \partial_{\alpha} Y \cdot \partial_{\beta} D - \partial_{\beta} D \cdot \partial_{\gamma} Y - \partial_{\beta} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaBetaDomainBetween.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsAlphaBetaDomainBetween x x' D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.alphaBetaGeneratorPointMeasure x' Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_betaArcBoundary_eq
      ((isAlphaBetaDomainBetween_iff.mp hD).2.1.trans (congrArg _ Sum.elim_zero_zero.symm)) Y]
  simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero, sub_mul, zero_mul,
    sum_sub_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain {lean}`D` from {lean}`y` to {lean}`y'` in
$`(\Sigma, \beta, \gamma)`: the boundary of the $`\beta`-part of $`\partial D` runs from {lean}`y`
to {lean}`y'`, so for every domain {lean}`Y`,
$`n_{y'}(Y) - n_y(Y) = \partial Y \cdot \partial_{\beta} D = \partial_{\alpha} Y \cdot \partial_{\beta} D - \partial_{\beta} D \cdot \partial_{\gamma} Y - \partial_{\beta} D \cdot \partial_{\delta} Y`.
-/
theorem IsBetaGammaDomainBetween.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsBetaGammaDomainBetween y y' D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y' Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_betaArcBoundary_eq (isBetaGammaDomainBetween_iff.mp hD).2.1 Y]
  simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero, sub_mul, zero_mul,
    sum_sub_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain {lean}`D` from {lean}`v` to {lean}`v'` in
$`(\Sigma, \gamma, \delta)`: the boundary of the $`\gamma`-part of $`\partial D` runs from {lean}`v`
to {lean}`v'`, so for every domain {lean}`Y`,
$`n_{v'}(Y) - n_v(Y) = \partial Y \cdot \partial_{\gamma} D = \partial_{\alpha} Y \cdot \partial_{\gamma} D + \partial_{\beta} Y \cdot \partial_{\gamma} D - \partial_{\gamma} D \cdot \partial_{\delta} Y`.
-/
theorem IsGammaDeltaDomainBetween.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsGammaDeltaDomainBetween v v' D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v' Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_gammaArcBoundary_eq (isGammaDeltaDomainBetween_iff.mp hD).2.2.1 Y]
  simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero, sub_mul, zero_mul,
    sum_sub_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain {lean}`D` from {lean}`u` to {lean}`u'` in
$`(\Sigma, \alpha, \delta)`: the boundary of the $`\alpha`-part of $`\partial D` runs from {lean}`u`
to {lean}`u'`, so for every domain {lean}`Y`,
$`n_{u'}(Y) - n_u(Y) = \partial Y \cdot \partial_{\alpha} D = -\partial_{\alpha} D \cdot \partial_{\beta} Y - \partial_{\alpha} D \cdot \partial_{\gamma} Y - \partial_{\alpha} D \cdot \partial_{\delta} Y`.
-/
theorem IsAlphaDeltaDomainBetween.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaDeltaDomainBetween u u' D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u' Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_mul_pointMeasure_of_alphaArcBoundary_eq (isAlphaDeltaDomainBetween_iff.mp hD).1 Y]
  simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero, sub_mul, zero_mul,
    sum_sub_distrib, sum_const_zero, HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply]
  ring

end PointMeasureIdentity

section MaslovIndex

variable [Fintype PointAB] [Fintype PointBC] [Fintype PointCD] [Fintype PointAD]
  [Fintype PointAC] [Fintype PointBD] [Fintype Region]

variable (Q) in
/-- The Euler measure $`e(D) = \sum \chi(R) D(R) - \sum_p n_p(D)` of a domain, the second sum
running over the intersection points of all six kinds, where $`\chi(R)` is the Euler characteristic
of the region $`R`, supplied as {lean}`χ`. Each of the four corners at a point contributes a quarter
of the multiplicity of its region to the point measure there, so this is
$`\sum D(R) (\chi(R) - k(R) / 4)`, where $`k(R)` is the number of corners of $`R`. -/
def eulerMeasure (χ : Region → ℤ) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ r, (χ r : ℚ) * D r - ∑ p, Q.alphaBetaPointMeasure D p -
    ∑ p, Q.betaGammaPointMeasure D p - ∑ p, Q.gammaDeltaPointMeasure D p -
    ∑ p, Q.alphaDeltaPointMeasure D p - ∑ p, Q.alphaGammaPointMeasure D p -
    ∑ p, Q.betaDeltaPointMeasure D p
  map_zero' := by simp
  map_add' D E := by
    simp only [map_add, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
    ring

variable (Q) in
@[simp]
theorem eulerMeasure_apply (χ : Region → ℤ) (D : Region → ℤ) :
    Q.eulerMeasure χ D = ∑ r, (χ r : ℚ) * D r - ∑ p, Q.alphaBetaPointMeasure D p -
      ∑ p, Q.betaGammaPointMeasure D p - ∑ p, Q.gammaDeltaPointMeasure D p -
      ∑ p, Q.alphaDeltaPointMeasure D p - ∑ p, Q.alphaGammaPointMeasure D p -
      ∑ p, Q.betaDeltaPointMeasure D p :=
  (rfl)

variable (Q) in
/-- The Euler measure of the whole surface is $`\sum \chi(R)` minus the number of intersection
points of all six kinds, the Euler characteristic of the surface assembled from the regions, the
arcs and the intersection points. -/
theorem eulerMeasure_one (χ : Region → ℤ) :
    Q.eulerMeasure χ 1 = ∑ r, (χ r : ℚ) - Fintype.card PointAB - Fintype.card PointBC -
      Fintype.card PointCD - Fintype.card PointAD - Fintype.card PointAC -
      Fintype.card PointBD := by
  simp [eulerMeasure_apply]

variable (Q) in
/-- Sarkar's Maslov index
$`\mu(D) = e(D) + n_x(D) + n_u(D) + \partial_{\beta} D \cdot \partial_{\gamma} D + \partial_{\beta} D \cdot \partial_{\delta} D + \partial_{\gamma} D \cdot \partial_{\delta} D - n`
of a domain {lean}`D` of a rectangle with corners $`x \in T_{\alpha} \cap T_{\beta}`,
$`y \in T_{\beta} \cap T_{\gamma}`, $`v \in T_{\gamma} \cap T_{\delta}` and
$`u \in T_{\alpha} \cap T_{\delta}`, for the Euler characteristics {lean}`χ` of the regions. The
corners $`y` and $`v` enter only through the corner conditions on {lean}`D`. -/
def rectangleMaslovIndex (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
    Q.alphaDeltaGeneratorPointMeasure u D + Q.betaGammaIntersection D D +
    Q.betaDeltaIntersection D D + Q.gammaDeltaIntersection D D - n

variable (Q) in
@[simp]
theorem rectangleMaslovIndex_apply (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) :
    Q.rectangleMaslovIndex χ x u D = Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
      Q.alphaDeltaGeneratorPointMeasure u D + Q.betaGammaIntersection D D +
      Q.betaDeltaIntersection D D + Q.gammaDeltaIntersection D D - n :=
  (rfl)

variable (Q) in
/-- Sarkar's Maslov index
$`\mu(D) = e(D) + n_x(D) + n_w(D) + \partial_{\beta} D \cdot \partial_{\gamma} D - n / 2` of a
domain {lean}`D` of a triangle of the triple $`(\alpha, \beta, \gamma)` with corners
$`x \in T_{\alpha} \cap T_{\beta}`, $`y \in T_{\beta} \cap T_{\gamma}` and
$`w \in T_{\alpha} \cap T_{\gamma}`, read in the regions of the quadruple, as
{name (scope := "TauCeti.LowDimTopology.Heegaard.Triple.MaslovIndex")}`TauCeti.HeegaardTripleRegionSystem.maslovIndex`
is for a triple. -/
def alphaBetaGammaMaslovIndex (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (w : Q.alphaGamma.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
    Q.alphaGammaGeneratorPointMeasure w D + Q.betaGammaIntersection D D - n / 2

variable (Q) in
/-- Sarkar's Maslov index
$`\mu(D) = e(D) + n_w(D) + n_u(D) + \partial_{\gamma} D \cdot \partial_{\delta} D - n / 2` of a
domain {lean}`D` of a triangle of the triple $`(\alpha, \gamma, \delta)` with corners
$`w \in T_{\alpha} \cap T_{\gamma}`, $`v \in T_{\gamma} \cap T_{\delta}` and
$`u \in T_{\alpha} \cap T_{\delta}`, whose boundary runs along $`\alpha` from {lean}`w` to
{lean}`u`, along $`\delta` from {lean}`u` to $`v` and along $`\gamma` from $`v` to {lean}`w`. -/
def alphaGammaDeltaMaslovIndex (χ : Region → ℤ) (w : Q.alphaGamma.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaGammaGeneratorPointMeasure w D +
    Q.alphaDeltaGeneratorPointMeasure u D + Q.gammaDeltaIntersection D D - n / 2

variable (Q) in
/-- Sarkar's Maslov index
$`\mu(D) = e(D) + n_x(D) + n_u(D) + \partial_{\beta} D \cdot \partial_{\delta} D - n / 2` of a
domain {lean}`D` of a triangle of the triple $`(\alpha, \beta, \delta)` with corners
$`x \in T_{\alpha} \cap T_{\beta}`, $`t \in T_{\beta} \cap T_{\delta}` and
$`u \in T_{\alpha} \cap T_{\delta}`, whose boundary runs along $`\alpha` from {lean}`x` to
{lean}`u`, along $`\delta` from {lean}`u` to $`t` and along $`\beta` from $`t` to {lean}`x`. -/
def alphaBetaDeltaMaslovIndex (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
    Q.alphaDeltaGeneratorPointMeasure u D + Q.betaDeltaIntersection D D - n / 2

variable (Q) in
/-- Sarkar's Maslov index
$`\mu(D) = e(D) + n_y(D) + n_t(D) + \partial_{\gamma} D \cdot \partial_{\delta} D - n / 2` of a
domain {lean}`D` of a triangle of the triple $`(\beta, \gamma, \delta)` with corners
$`y \in T_{\beta} \cap T_{\gamma}`, $`v \in T_{\gamma} \cap T_{\delta}` and
$`t \in T_{\beta} \cap T_{\delta}`, whose boundary runs along $`\beta` from {lean}`y` to {lean}`t`,
along $`\delta` from {lean}`t` to $`v` and along $`\gamma` from $`v` to {lean}`y`. -/
def betaGammaDeltaMaslovIndex (χ : Region → ℤ) (y : Q.betaGamma.Generator)
    (t : Q.betaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.betaGammaGeneratorPointMeasure y D +
    Q.betaDeltaGeneratorPointMeasure t D + Q.gammaDeltaIntersection D D - n / 2

variable (Q) in
@[simp]
theorem alphaBetaGammaMaslovIndex_apply (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (w : Q.alphaGamma.Generator) (D : Region → ℤ) :
    Q.alphaBetaGammaMaslovIndex χ x w D = Q.eulerMeasure χ D +
      Q.alphaBetaGeneratorPointMeasure x D + Q.alphaGammaGeneratorPointMeasure w D +
        Q.betaGammaIntersection D D - n / 2 :=
  (rfl)

variable (Q) in
@[simp]
theorem alphaGammaDeltaMaslovIndex_apply (χ : Region → ℤ) (w : Q.alphaGamma.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) :
    Q.alphaGammaDeltaMaslovIndex χ w u D = Q.eulerMeasure χ D +
      Q.alphaGammaGeneratorPointMeasure w D + Q.alphaDeltaGeneratorPointMeasure u D +
        Q.gammaDeltaIntersection D D - n / 2 :=
  (rfl)

variable (Q) in
@[simp]
theorem alphaBetaDeltaMaslovIndex_apply (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) :
    Q.alphaBetaDeltaMaslovIndex χ x u D = Q.eulerMeasure χ D +
      Q.alphaBetaGeneratorPointMeasure x D + Q.alphaDeltaGeneratorPointMeasure u D +
        Q.betaDeltaIntersection D D - n / 2 :=
  (rfl)

variable (Q) in
@[simp]
theorem betaGammaDeltaMaslovIndex_apply (χ : Region → ℤ) (y : Q.betaGamma.Generator)
    (t : Q.betaDelta.Generator) (D : Region → ℤ) :
    Q.betaGammaDeltaMaslovIndex χ y t D = Q.eulerMeasure χ D +
      Q.betaGammaGeneratorPointMeasure y D + Q.betaDeltaGeneratorPointMeasure t D +
        Q.gammaDeltaIntersection D D - n / 2 :=
  (rfl)

/-- *Additivity at the first degeneration of a rectangle.* The Maslov index of the rectangle domain
obtained by juxtaposing a triangle domain {lean}`D` of $`(\alpha, \beta, \gamma)` with corners
{lean}`x`, {lean}`y`, {lean}`w` and a triangle domain {lean}`E` of $`(\alpha, \gamma, \delta)` with
corners {lean}`w`, {lean}`v`, {lean}`u` is the sum of their Maslov indices. -/
theorem IsAlphaBetaGammaTriangleDomain.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D)
    (hE : Q.IsAlphaGammaDeltaTriangleDomain w v u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.alphaBetaGammaMaslovIndex χ x w D + Q.alphaGammaDeltaMaslovIndex χ w u E := by
  obtain ⟨-, -, -, hDδ⟩ := isAlphaBetaGammaTriangleDomain_iff.mp hD
  obtain ⟨-, hEβ, -, -⟩ := isAlphaGammaDeltaTriangleDomain_iff.mp hE
  have hα := hD.alphaGammaGeneratorPointMeasure_sub E
  have hα' := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  simp only [rectangleMaslovIndex_apply, alphaBetaGammaMaslovIndex_apply,
    alphaGammaDeltaMaslovIndex_apply, map_add, AddMonoidHom.add_apply,
    Q.alphaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ,
    Q.betaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ,
    Q.gammaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ,
    Q.alphaBetaIntersection_eq_zero_of_betaBoundary_eq_zero hEβ,
    Q.betaGammaIntersection_eq_zero_of_betaBoundary_eq_zero hEβ,
    Q.betaDeltaIntersection_eq_zero_of_betaBoundary_eq_zero hEβ] at hα hα' hcomm ⊢
  linarith

/-- *Additivity at the second degeneration of a rectangle.* The Maslov index of the rectangle domain
obtained by juxtaposing a triangle domain {lean}`D` of $`(\beta, \gamma, \delta)` with corners
{lean}`y`, {lean}`v`, {lean}`t` and a triangle domain {lean}`E` of $`(\alpha, \beta, \delta)` with
corners {lean}`x`, {lean}`t`, {lean}`u` is the sum of their Maslov indices. -/
theorem IsBetaGammaDeltaTriangleDomain.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D)
    (hE : Q.IsAlphaBetaDeltaTriangleDomain x t u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.betaGammaDeltaMaslovIndex χ y t D + Q.alphaBetaDeltaMaslovIndex χ x u E := by
  obtain ⟨hDα, -, -, -⟩ := isBetaGammaDeltaTriangleDomain_iff.mp hD
  obtain ⟨-, -, hEγ, -⟩ := isAlphaBetaDeltaTriangleDomain_iff.mp hE
  have hβ := hD.betaDeltaGeneratorPointMeasure_sub D
  have hβ' := hE.alphaBetaGeneratorPointMeasure_sub D
  have hδ' := hE.betaDeltaGeneratorPointMeasure_sub D
  simp only [rectangleMaslovIndex_apply, betaGammaDeltaMaslovIndex_apply,
    alphaBetaDeltaMaslovIndex_apply, map_add, AddMonoidHom.add_apply,
    Q.alphaBetaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.alphaDeltaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.betaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero hEγ,
    Q.gammaDeltaIntersection_eq_zero_of_gammaBoundary_eq_zero hEγ] at hβ hβ' hδ' ⊢
  linarith

/-- Additivity at the corner {lean}`x`: juxtaposing a disk domain {lean}`D` from {lean}`x` to
{lean}`x'` in $`(\Sigma, \alpha, \beta)` with a rectangle domain {lean}`E` at the corner {lean}`x'`
adds the Lipshitz index $`e(D) + n_x(D) + n_{x'}(D)` of {lean}`D` to the Maslov index. -/
theorem IsAlphaBetaDomainBetween.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsAlphaBetaDomainBetween x x' D) (hE : Q.IsRectangleDomain x' y v u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
        Q.alphaBetaGeneratorPointMeasure x' D + Q.rectangleMaslovIndex χ x' u E := by
  obtain ⟨-, -, hDγ, hDδ⟩ := isAlphaBetaDomainBetween_iff.mp hD
  have hβ := hD.alphaBetaGeneratorPointMeasure_sub E
  have hα := hE.alphaDeltaGeneratorPointMeasure_sub D
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply,
    Q.alphaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero hDγ,
    Q.betaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero hDγ,
    Q.gammaDeltaIntersection_eq_zero_of_gammaBoundary_eq_zero hDγ,
    Q.alphaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ,
    Q.betaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ,
    Q.gammaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ] at hβ hα ⊢
  linarith

/-- Additivity at the corner {lean}`y`: juxtaposing a disk domain {lean}`D` from {lean}`y` to
{lean}`y'` in $`(\Sigma, \beta, \gamma)` with a rectangle domain {lean}`E` at the corner {lean}`y'`
adds the Lipshitz index $`e(D) + n_y(D) + n_{y'}(D)` of {lean}`D` to the Maslov index. -/
theorem IsBetaGammaDomainBetween.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsBetaGammaDomainBetween y y' D) (hE : Q.IsRectangleDomain x y' v u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.eulerMeasure χ D + Q.betaGammaGeneratorPointMeasure y D +
        Q.betaGammaGeneratorPointMeasure y' D + Q.rectangleMaslovIndex χ x u E := by
  obtain ⟨hDα, -, -, hDδ⟩ := isBetaGammaDomainBetween_iff.mp hD
  have hβ := hD.betaGammaGeneratorPointMeasure_sub D
  have hEβ := hE.alphaBetaGeneratorPointMeasure_sub D
  have hEα := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply,
    Q.alphaBetaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.alphaGammaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.alphaDeltaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.alphaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ,
    Q.betaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ,
    Q.gammaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero hDδ] at hβ hEβ hEα hcomm ⊢
  linarith

/-- Additivity at the corner {lean}`v`: juxtaposing a disk domain {lean}`D` from {lean}`v` to
{lean}`v'` in $`(\Sigma, \gamma, \delta)` with a rectangle domain {lean}`E` at the corner {lean}`v'`
adds the Lipshitz index $`e(D) + n_v(D) + n_{v'}(D)` of {lean}`D` to the Maslov index. -/
theorem IsGammaDeltaDomainBetween.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsGammaDeltaDomainBetween v v' D) (hE : Q.IsRectangleDomain x y v' u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.eulerMeasure χ D + Q.gammaDeltaGeneratorPointMeasure v D +
        Q.gammaDeltaGeneratorPointMeasure v' D + Q.rectangleMaslovIndex χ x u E := by
  obtain ⟨hDα, hDβ, -, -⟩ := isGammaDeltaDomainBetween_iff.mp hD
  have hγ := hD.gammaDeltaGeneratorPointMeasure_sub D
  have hEγ := hE.betaGammaGeneratorPointMeasure_sub D
  have hEβ := hE.alphaBetaGeneratorPointMeasure_sub D
  have hEα := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply,
    Q.alphaBetaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.alphaGammaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.alphaDeltaIntersection_eq_zero_of_alphaBoundary_eq_zero hDα,
    Q.alphaBetaIntersection_eq_zero_of_betaBoundary_eq_zero hDβ,
    Q.betaGammaIntersection_eq_zero_of_betaBoundary_eq_zero hDβ,
    Q.betaDeltaIntersection_eq_zero_of_betaBoundary_eq_zero hDβ] at hγ hEγ hEβ hEα hcomm ⊢
  linarith

/-- Additivity at the corner {lean}`u`: juxtaposing a rectangle domain {lean}`E` at the corner
{lean}`u` with a disk domain {lean}`D` from {lean}`u` to {lean}`u'` in $`(\Sigma, \alpha, \delta)`
adds the Lipshitz index $`e(D) + n_u(D) + n_{u'}(D)` of {lean}`D` to the Maslov index. -/
theorem IsRectangleDomain.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hE : Q.IsRectangleDomain x y v u E) (hD : Q.IsAlphaDeltaDomainBetween u u' D) :
    Q.rectangleMaslovIndex χ x u' (E + D) =
      Q.rectangleMaslovIndex χ x u E + (Q.eulerMeasure χ D +
        Q.alphaDeltaGeneratorPointMeasure u D + Q.alphaDeltaGeneratorPointMeasure u' D) := by
  obtain ⟨-, hDβ, hDγ, -⟩ := isAlphaDeltaDomainBetween_iff.mp hD
  have hα := hD.alphaDeltaGeneratorPointMeasure_sub E
  have hEα := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply,
    Q.alphaBetaIntersection_eq_zero_of_betaBoundary_eq_zero hDβ,
    Q.betaGammaIntersection_eq_zero_of_betaBoundary_eq_zero hDβ,
    Q.betaDeltaIntersection_eq_zero_of_betaBoundary_eq_zero hDβ,
    Q.alphaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero hDγ,
    Q.betaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero hDγ,
    Q.gammaDeltaIntersection_eq_zero_of_gammaBoundary_eq_zero hDγ] at hα hEα hcomm ⊢
  linarith

/-- Adding {lean}`k` copies of the whole surface to a domain adds $`2k` to its rectangle Maslov
index, when the region Euler characteristics are those of a closed surface of genus {lean}`n`. -/
theorem rectangleMaslovIndex_add_zsmul_one {χ : Region → ℤ}
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointCD -
      Fintype.card PointAD - Fintype.card PointAC - Fintype.card PointBD = 2 - 2 * (n : ℤ))
    (x : Q.alphaBeta.Generator) (u : Q.alphaDelta.Generator) (E : Region → ℤ) (k : ℤ) :
    Q.rectangleMaslovIndex χ x u (E + k • 1) = Q.rectangleMaslovIndex χ x u E + 2 * k := by
  have hχ' : ∑ r, (χ r : ℚ) - Fintype.card PointAB - Fintype.card PointBC -
      Fintype.card PointCD - Fintype.card PointAD - Fintype.card PointAC -
      Fintype.card PointBD = 2 - 2 * n := by exact_mod_cast hχ
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply,
    Q.betaGammaIntersection_eq_zero_of_betaBoundary_eq_zero Q.betaBoundary_one,
    Q.betaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero Q.gammaBoundary_one,
    Q.betaDeltaIntersection_eq_zero_of_betaBoundary_eq_zero Q.betaBoundary_one,
    Q.betaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero Q.deltaBoundary_one,
    Q.gammaDeltaIntersection_eq_zero_of_gammaBoundary_eq_zero Q.gammaBoundary_one,
    Q.gammaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero Q.deltaBoundary_one, map_zsmul,
    AddMonoidHom.smul_apply, smul_zero, add_zero, eulerMeasure_one,
    alphaBetaGeneratorPointMeasure_one, alphaDeltaGeneratorPointMeasure_one]
  linear_combination (k : ℚ) * hχ'

/-- Adding the whole surface to a domain adds two to its rectangle Maslov index, when the region
Euler characteristics are those of a closed surface of genus {lean}`n`, that is when $`\sum \chi(R)`
minus the number of intersection points of all six kinds is $`2 - 2n`. -/
theorem rectangleMaslovIndex_add_one {χ : Region → ℤ}
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointCD -
      Fintype.card PointAD - Fintype.card PointAC - Fintype.card PointBD = 2 - 2 * (n : ℤ))
    (x : Q.alphaBeta.Generator) (u : Q.alphaDelta.Generator) (E : Region → ℤ) :
    Q.rectangleMaslovIndex χ x u (E + 1) = Q.rectangleMaslovIndex χ x u E + 2 := by
  simpa using Q.rectangleMaslovIndex_add_zsmul_one hχ x u E 1

end MaslovIndex

end HeegaardQuadrupleRegionSystem

end TauCeti
