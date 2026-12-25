/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CrossingPairing
public import TauCeti.LowDimTopology.Heegaard.Triple.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov index of a triangle domain

The holomorphic triangle maps of Heegaard Floer homology count the Whitney triangles of Maslov index
zero, and their grading properties rest on the additivity of the Maslov index under juxtaposition
with Whitney disks. Sarkar computes the Maslov index of a Whitney triangle from its domain alone,
extending Lipshitz's formula $`\mu = e(D) + n_x(D) + n_y(D)` for disks
({name (scope := "TauCeti.LowDimTopology.Heegaard.MaslovIndex")}`TauCeti.HeegaardRegionSystem.maslovIndex`).
This file defines Sarkar's expression for the abstract incidence data
{name}`TauCeti.HeegaardTripleRegionSystem` of a triple diagram $`(\Sigma, \alpha, \beta, \gamma, z)`
with $`n` curves in each family, and proves its additivity at each of the three corners.

For a triangle domain $`D` with corners $`x \in T_{\alpha} \cap T_{\beta}`,
$`y \in T_{\beta} \cap T_{\gamma}` and $`w \in T_{\alpha} \cap T_{\gamma}`
({name}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain`), whose boundary runs along $`\alpha`
from $`x` to $`w`, along $`\gamma` from $`w` to $`y` and along $`\beta` from $`y` to $`x`, the index
is

$`\mu(D) = e(D) + n_x(D) + n_w(D) + \partial_\beta D \cdot \partial_\gamma D - n / 2`

({forward}`TauCeti.HeegaardTripleRegionSystem.maslovIndex`). Here $`e(D)` is the Euler measure, in
which every corner contributes a quarter; $`n_p(D)` is the point measure, the average multiplicity
of $`D` at the four corners at the point $`p`, summed over the points of a generator; and
$`\partial_\beta D \cdot \partial_\gamma D` is the intersection number of the $`\beta`- and
$`\gamma`-parts of the boundary of $`D`. The corner $`y` enters only through the corner conditions
on $`D`.

The two $`1`-chains in an intersection number $`\partial_\beta D \cdot \partial_\gamma E` meet at
points of $`\beta \cap \gamma`, where they may have endpoints, so Sarkar averages the intersection
numbers of the four small diagonal translates of the first chain with the second. At a crossing this
contributes the sum of the coefficients of $`\partial_\beta D` on the two $`\beta`-arcs there times
the sum of the coefficients of $`\partial_\gamma E` on the two $`\gamma`-arcs, divided by four, with
the sign of the crossing. In terms of the region multiplicities, the sum of the coefficients of
$`\partial_\gamma E` times that sign is the change, across $`\gamma`, of the sum of the
multiplicities of $`E` on the two sides of $`\beta`. So the intersection numbers below are defined
from the region labels alone, with no separate record of crossing signs
({forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaIntersection`,
{forward}`TauCeti.HeegaardTripleRegionSystem.betaGammaIntersection`,
{forward}`TauCeti.HeegaardTripleRegionSystem.gammaAlphaIntersection`, instances of
{name}`TauCeti.HeegaardRegionSystem.crossingPairing`). Each can be read along either of its two
curves, and the two readings agree at every compatible crossing.

The key identity, Sarkar's Theorem 3.1, compares point measures at the two ends of a boundary arc:
if the $`\alpha`-part of the boundary of $`D` runs from $`x` to $`w`, then for every domain $`E`,
$`n_w(E) - n_x(E) = \partial E \cdot \partial_\alpha D`. It follows by summation by parts along the
curves. Together with the antisymmetry of the intersection numbers it gives:

* the formula is cyclically symmetric: $`n_x + n_w + \partial_\beta D \cdot \partial_\gamma D`,
  $`n_w + n_y + \partial_\alpha D \cdot \partial_\beta D` and
  $`n_y + n_x + \partial_\gamma D \cdot \partial_\alpha D` agree for a triangle domain;
* the index is additive under juxtaposition with a disk domain at each corner, with the disk
  domain contributing its Lipshitz index $`e + n + n`; in particular adding the whole surface adds
  two when the region Euler characteristics are those of a closed surface of genus $`n`.

The Euler characteristics $`\chi(R)` of the regions are not determined by the incidence data, so
they are an explicit argument, as for disks. The identification of $`\mu(D)` with the expected
dimension of the moduli space of holomorphic triangles in the class with domain $`D` is Sarkar's
Theorem 4.1, and is not formalized here.

## Main definitions

* {forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaPointMeasure`,
  {forward}`TauCeti.HeegaardTripleRegionSystem.betaGammaPointMeasure`,
  {forward}`TauCeti.HeegaardTripleRegionSystem.alphaGammaPointMeasure`: the point measures at the
  points of $`\alpha \cap \beta`, $`\beta \cap \gamma` and $`\alpha \cap \gamma`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaGeneratorPointMeasure` and its two
  counterparts: the point measures $`n_x(D)`, $`n_y(D)`, $`n_w(D)` of generators.
* {forward}`TauCeti.HeegaardTripleRegionSystem.eulerMeasure`: the Euler measure $`e(D)`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaIntersection`,
  {forward}`TauCeti.HeegaardTripleRegionSystem.betaGammaIntersection`,
  {forward}`TauCeti.HeegaardTripleRegionSystem.gammaAlphaIntersection`: the intersection numbers
  $`\partial_\alpha D \cdot \partial_\beta E`, $`\partial_\beta D \cdot \partial_\gamma E` and
  $`\partial_\gamma D \cdot \partial_\alpha E`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.maslovIndex`: Sarkar's Maslov index of a triangle
  domain.

## Main results

* {forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaIntersection_apply_alpha` and its two
  counterparts: each intersection number read along its other curve.
* {forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.alphaGammaGeneratorPointMeasure_sub`
  and its two counterparts: Sarkar's point measure identity along the three edges of a triangle
  domain.
* {forward}`TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween.alphaBetaGeneratorPointMeasure_sub`
  and its two counterparts: the same identity for the disk domains of the three Heegaard diagrams of
  the triple.
* {forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.maslovIndex_eq_alphaBetaIntersection`
  and
  {forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.maslovIndex_eq_gammaAlphaIntersection`:
  the two cyclically rotated forms of the formula.
* {forward}`TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween.maslovIndex_add`,
  {forward}`TauCeti.HeegaardTripleRegionSystem.IsBetaGammaDomainBetween.maslovIndex_add` and
  {forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.maslovIndex_add`: additivity under
  juxtaposition with a disk domain at the corners $`x`, $`y` and $`w`.
* {forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.maslovIndex_zsmul_one_add` and
  {forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.maslovIndex_one_add`: adding $`k`
  copies of the whole surface adds $`2k` to the Maslov index of a triangle domain on a closed
  surface of genus $`n`.

## References

* S. Sarkar, _Maslov index formulas for Whitney n-gons_, J. Symplectic Geom. *9* (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673): the formula
  $`\mu(D) = \iota(D) + 2e(D) - k(n - 2)/2` with
  $`\iota(D) = \mu_{p^{n,1}}(D) + \mu_{p^{1,2}}(D) + \sum_{n \ge j > l > 1} \partial_j D \cdot \partial_l D - e(D)`
  (§2), the corner-averaged intersection numbers (§2), the point measure identity (Theorem 3.1),
  cyclic symmetry (Theorem 3.2) and additivity (Theorem 3.3). For triangles, with the tori ordered
  $`T_{\alpha}, T_{\gamma}, T_{\beta}` so that $`p^{1,2} = w`, $`p^{2,3} = y` and $`p^{3,1} = x`,
  and with $`k = n`, this is the formula above.
* R. Lipshitz, _A cylindrical reformulation of Heegaard Floer homology_, Geom. Topol. *10*
  (2006), [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), Corollary 4.10, the index
  formula for disks.
-/

public section

open Finset

namespace TauCeti

namespace HeegaardTripleRegionSystem

universe u₁ u₂ u₃ v w

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)

section PointMeasure

/-- The point measure $`n_p(D)` at a point $`p` of $`\alpha \cap \beta`: the average multiplicity of
$`D` at the four corners at $`p`, read along the $`\alpha`-arcs ending and starting at $`p`
({name}`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def alphaBetaPointMeasure : (Region → ℤ) →+ PointAB → ℚ :=
  HeegaardRegionSystem.crossingPointMeasure T.alphaNext T.alphaLeft T.alphaRight Sum.inl

/-- The point measure $`n_p(D)` at a point $`p` of $`\beta \cap \gamma`: the average multiplicity of
$`D` at the four corners at $`p`, read along the $`\beta`-arcs ending and starting at $`p`
({name}`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def betaGammaPointMeasure : (Region → ℤ) →+ PointBC → ℚ :=
  HeegaardRegionSystem.crossingPointMeasure T.betaNext T.betaLeft T.betaRight Sum.inr

/-- The point measure $`n_p(D)` at a point $`p` of $`\alpha \cap \gamma`: the average multiplicity
of $`D` at the four corners at $`p`, read along the $`\alpha`-arcs ending and starting at $`p`
({name}`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def alphaGammaPointMeasure : (Region → ℤ) →+ PointAC → ℚ :=
  HeegaardRegionSystem.crossingPointMeasure T.alphaNext T.alphaLeft T.alphaRight Sum.inr

@[simp]
theorem alphaBetaPointMeasure_apply (D : Region → ℤ) (p : PointAB) :
    T.alphaBetaPointMeasure D p = ((D (T.alphaLeft (T.alphaNext.symm (.inl p))) +
      D (T.alphaRight (T.alphaNext.symm (.inl p))) + (D (T.alphaLeft (.inl p)) +
        D (T.alphaRight (.inl p))) : ℤ) : ℚ) / 4 := by
  simp only [alphaBetaPointMeasure, HeegaardRegionSystem.crossingPointMeasure_apply]

@[simp]
theorem betaGammaPointMeasure_apply (D : Region → ℤ) (p : PointBC) :
    T.betaGammaPointMeasure D p = ((D (T.betaLeft (T.betaNext.symm (.inr p))) +
      D (T.betaRight (T.betaNext.symm (.inr p))) + (D (T.betaLeft (.inr p)) +
        D (T.betaRight (.inr p))) : ℤ) : ℚ) / 4 := by
  simp only [betaGammaPointMeasure, HeegaardRegionSystem.crossingPointMeasure_apply]

@[simp]
theorem alphaGammaPointMeasure_apply (D : Region → ℤ) (p : PointAC) :
    T.alphaGammaPointMeasure D p = ((D (T.alphaLeft (T.alphaNext.symm (.inr p))) +
      D (T.alphaRight (T.alphaNext.symm (.inr p))) + (D (T.alphaLeft (.inr p)) +
        D (T.alphaRight (.inr p))) : ℤ) : ℚ) / 4 := by
  simp only [alphaGammaPointMeasure, HeegaardRegionSystem.crossingPointMeasure_apply]

/-- The point measure at a point of $`\alpha \cap \beta` can also be read along the $`\beta`-arcs.
-/
theorem alphaBetaPointMeasure_apply_beta (D : Region → ℤ) (p : PointAB) :
    T.alphaBetaPointMeasure D p = ((D (T.betaLeft (T.betaNext.symm (.inl p))) +
      D (T.betaRight (T.betaNext.symm (.inl p))) + (D (T.betaLeft (.inl p)) +
        D (T.betaRight (.inl p))) : ℤ) : ℚ) / 4 := by
  rw [alphaBetaPointMeasure_apply, (T.crossing_alphaBeta p).corner_sum_eq D]

/-- The point measure at a point of $`\beta \cap \gamma` can also be read along the $`\gamma`-arcs.
-/
theorem betaGammaPointMeasure_apply_gamma (D : Region → ℤ) (p : PointBC) :
    T.betaGammaPointMeasure D p = ((D (T.gammaLeft (T.gammaNext.symm (.inl p))) +
      D (T.gammaRight (T.gammaNext.symm (.inl p))) + (D (T.gammaLeft (.inl p)) +
        D (T.gammaRight (.inl p))) : ℤ) : ℚ) / 4 := by
  rw [betaGammaPointMeasure_apply, (T.crossing_betaGamma p).corner_sum_eq D]

/-- The point measure at a point of $`\alpha \cap \gamma` can also be read along the $`\gamma`-arcs.
-/
theorem alphaGammaPointMeasure_apply_gamma (D : Region → ℤ) (p : PointAC) :
    T.alphaGammaPointMeasure D p = ((D (T.gammaLeft (T.gammaNext.symm (.inr p))) +
      D (T.gammaRight (T.gammaNext.symm (.inr p))) + (D (T.gammaLeft (.inr p)) +
        D (T.gammaRight (.inr p))) : ℤ) : ℚ) / 4 := by
  rw [alphaGammaPointMeasure_apply, (T.crossing_alphaGamma p).corner_sum_eq D]

/-- The whole surface has point measure one at every point of $`\alpha \cap \beta`. -/
@[simp]
theorem alphaBetaPointMeasure_one : T.alphaBetaPointMeasure 1 = 1 := by
  ext p
  simp only [alphaBetaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The whole surface has point measure one at every point of $`\beta \cap \gamma`. -/
@[simp]
theorem betaGammaPointMeasure_one : T.betaGammaPointMeasure 1 = 1 := by
  ext p
  simp only [betaGammaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The whole surface has point measure one at every point of $`\alpha \cap \gamma`. -/
@[simp]
theorem alphaGammaPointMeasure_one : T.alphaGammaPointMeasure 1 = 1 := by
  ext p
  simp only [alphaGammaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The point measure $`n_x(D) = \sum_i n_{x_i}(D)` of a generator {lean}`x` of
$`(\Sigma, \alpha, \beta)` ({name}`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def alphaBetaGeneratorPointMeasure (x : T.alphaBeta.Generator) : (Region → ℤ) →+ ℚ :=
  HeegaardRegionSystem.sumPointMeasure T.alphaBetaPointMeasure (T.alphaBeta.point x)

/-- The point measure $`n_y(D) = \sum_i n_{y_i}(D)` of a generator {lean}`y` of
$`(\Sigma, \beta, \gamma)` ({name}`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def betaGammaGeneratorPointMeasure (y : T.betaGamma.Generator) : (Region → ℤ) →+ ℚ :=
  HeegaardRegionSystem.sumPointMeasure T.betaGammaPointMeasure (T.betaGamma.point y)

/-- The point measure $`n_w(D) = \sum_i n_{w_i}(D)` of a generator {lean}`w` of
$`(\Sigma, \alpha, \gamma)` ({name}`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def alphaGammaGeneratorPointMeasure (w : T.alphaGamma.Generator) : (Region → ℤ) →+ ℚ :=
  HeegaardRegionSystem.sumPointMeasure T.alphaGammaPointMeasure (T.alphaGamma.point w)

@[simp]
theorem alphaBetaGeneratorPointMeasure_apply (x : T.alphaBeta.Generator) (D : Region → ℤ) :
    T.alphaBetaGeneratorPointMeasure x D = ∑ i, T.alphaBetaPointMeasure D (T.alphaBeta.point x i) :=
  HeegaardRegionSystem.sumPointMeasure_apply _ _ D

@[simp]
theorem betaGammaGeneratorPointMeasure_apply (y : T.betaGamma.Generator) (D : Region → ℤ) :
    T.betaGammaGeneratorPointMeasure y D =
      ∑ i, T.betaGammaPointMeasure D (T.betaGamma.point y i) :=
  HeegaardRegionSystem.sumPointMeasure_apply _ _ D

@[simp]
theorem alphaGammaGeneratorPointMeasure_apply (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    T.alphaGammaGeneratorPointMeasure w D =
      ∑ i, T.alphaGammaPointMeasure D (T.alphaGamma.point w i) :=
  HeegaardRegionSystem.sumPointMeasure_apply _ _ D

/-- The point measure of the whole surface at a generator of $`(\Sigma, \alpha, \beta)` is
{lean}`n`. -/
theorem alphaBetaGeneratorPointMeasure_one (x : T.alphaBeta.Generator) :
    T.alphaBetaGeneratorPointMeasure x 1 = n :=
  HeegaardRegionSystem.sumPointMeasure_one T.alphaBetaPointMeasure_one _

/-- The point measure of the whole surface at a generator of $`(\Sigma, \beta, \gamma)` is
{lean}`n`. -/
theorem betaGammaGeneratorPointMeasure_one (y : T.betaGamma.Generator) :
    T.betaGammaGeneratorPointMeasure y 1 = n :=
  HeegaardRegionSystem.sumPointMeasure_one T.betaGammaPointMeasure_one _

/-- The point measure of the whole surface at a generator of $`(\Sigma, \alpha, \gamma)` is
{lean}`n`. -/
theorem alphaGammaGeneratorPointMeasure_one (w : T.alphaGamma.Generator) :
    T.alphaGammaGeneratorPointMeasure w 1 = n :=
  HeegaardRegionSystem.sumPointMeasure_one T.alphaGammaPointMeasure_one _

end PointMeasure

section Intersection

/-- The intersection number $`\partial_\alpha D \cdot \partial_\beta E` of the $`\alpha`-part of the
boundary of $`D` with the $`\beta`-part of the boundary of $`E`, in Sarkar's convention averaging
over the four diagonal translates of the first chain. It is computed along the $`\beta`-arcs: at
each point of $`\alpha \cap \beta`, the sum of the coefficients of $`\partial_\beta E` on the two
$`\beta`-arcs there times the change across $`\alpha` of the sum of the multiplicities of $`D` on
the two sides of $`\beta`, divided by four.
{forward}`TauCeti.HeegaardTripleRegionSystem.alphaBetaIntersection_apply_alpha` computes it along
the $`\alpha`-arcs. -/
def alphaBetaIntersection [Fintype PointAB] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  HeegaardRegionSystem.crossingPairing T.betaNext T.betaLeft T.betaRight Sum.inl

/-- The intersection number $`\partial_\beta D \cdot \partial_\gamma E` of the $`\beta`-part of the
boundary of $`D` with the $`\gamma`-part of the boundary of $`E`, computed along the $`\gamma`-arcs:
at each point of $`\beta \cap \gamma`, the sum of the coefficients of $`\partial_\gamma E` on the
two $`\gamma`-arcs there times the change across $`\beta` of the sum of the multiplicities of $`D`
on the two sides of $`\gamma`, divided by four.
{forward}`TauCeti.HeegaardTripleRegionSystem.betaGammaIntersection_apply_beta` computes it along the
$`\beta`-arcs. -/
def betaGammaIntersection [Fintype PointBC] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  HeegaardRegionSystem.crossingPairing T.gammaNext T.gammaLeft T.gammaRight Sum.inl

/-- The intersection number $`\partial_\gamma D \cdot \partial_\alpha E` of the $`\gamma`-part of
the boundary of $`D` with the $`\alpha`-part of the boundary of $`E`, computed along the
$`\alpha`-arcs: at each point of $`\alpha \cap \gamma`, the sum of the coefficients of
$`\partial_\alpha E` on the two $`\alpha`-arcs there times the change across $`\gamma` of the sum of
the multiplicities of $`D` on the two sides of $`\alpha`, divided by four.
{forward}`TauCeti.HeegaardTripleRegionSystem.gammaAlphaIntersection_apply_gamma` computes it along
the $`\gamma`-arcs. -/
def gammaAlphaIntersection [Fintype PointAC] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  HeegaardRegionSystem.crossingPairing T.alphaNext T.alphaLeft T.alphaRight Sum.inr

theorem alphaBetaIntersection_apply [Fintype PointAB] (D E : Region → ℤ) :
    T.alphaBetaIntersection D E =
      ((∑ p : PointAB, (T.betaBoundary E (T.betaNext.symm (.inl p)) + T.betaBoundary E (.inl p)) *
        (D (T.betaLeft (.inl p)) + D (T.betaRight (.inl p)) -
          (D (T.betaLeft (T.betaNext.symm (.inl p))) +
            D (T.betaRight (T.betaNext.symm (.inl p))))) : ℤ) : ℚ) / 4 := by
  simp only [alphaBetaIntersection, HeegaardRegionSystem.crossingPairing_apply, betaBoundary_apply]

theorem betaGammaIntersection_apply [Fintype PointBC] (D E : Region → ℤ) :
    T.betaGammaIntersection D E =
      ((∑ p : PointBC,
        (T.gammaBoundary E (T.gammaNext.symm (.inl p)) + T.gammaBoundary E (.inl p)) *
          (D (T.gammaLeft (.inl p)) + D (T.gammaRight (.inl p)) -
            (D (T.gammaLeft (T.gammaNext.symm (.inl p))) +
              D (T.gammaRight (T.gammaNext.symm (.inl p))))) : ℤ) : ℚ) / 4 := by
  simp only [betaGammaIntersection, HeegaardRegionSystem.crossingPairing_apply, gammaBoundary_apply]

theorem gammaAlphaIntersection_apply [Fintype PointAC] (D E : Region → ℤ) :
    T.gammaAlphaIntersection D E =
      ((∑ p : PointAC,
        (T.alphaBoundary E (T.alphaNext.symm (.inr p)) + T.alphaBoundary E (.inr p)) *
          (D (T.alphaLeft (.inr p)) + D (T.alphaRight (.inr p)) -
            (D (T.alphaLeft (T.alphaNext.symm (.inr p))) +
              D (T.alphaRight (T.alphaNext.symm (.inr p))))) : ℤ) : ℚ) / 4 := by
  simp only [gammaAlphaIntersection, HeegaardRegionSystem.crossingPairing_apply,
    alphaBoundary_apply]

/-- The intersection number $`\partial_\alpha D \cdot \partial_\beta E` computed along the
$`\alpha`-arcs: it is minus the sum, over the points of $`\alpha \cap \beta`, of the coefficients of
$`\partial_\alpha D` on the two $`\alpha`-arcs there times the change across $`\beta` of the sum of
the multiplicities of {lean}`E` on the two sides of $`\alpha`, divided by four. -/
theorem alphaBetaIntersection_apply_alpha [Fintype PointAB] (D E : Region → ℤ) :
    T.alphaBetaIntersection D E =
      -((∑ p : PointAB,
        (T.alphaBoundary D (T.alphaNext.symm (.inl p)) + T.alphaBoundary D (.inl p)) *
          (E (T.alphaLeft (.inl p)) + E (T.alphaRight (.inl p)) -
            (E (T.alphaLeft (T.alphaNext.symm (.inl p))) +
              E (T.alphaRight (T.alphaNext.symm (.inl p))))) : ℤ) : ℚ) / 4 := by
  rw [alphaBetaIntersection, HeegaardRegionSystem.crossingPairing_eq_neg T.crossing_alphaBeta,
    HeegaardRegionSystem.crossingPairing_apply]
  simp only [alphaBoundary_apply, neg_div]

/-- The intersection number $`\partial_\beta D \cdot \partial_\gamma E` computed along the
$`\beta`-arcs: it is minus the sum, over the points of $`\beta \cap \gamma`, of the coefficients of
$`\partial_\beta D` on the two $`\beta`-arcs there times the change across $`\gamma` of the sum of
the multiplicities of {lean}`E` on the two sides of $`\beta`, divided by four. -/
theorem betaGammaIntersection_apply_beta [Fintype PointBC] (D E : Region → ℤ) :
    T.betaGammaIntersection D E =
      -((∑ p : PointBC,
        (T.betaBoundary D (T.betaNext.symm (.inr p)) + T.betaBoundary D (.inr p)) *
          (E (T.betaLeft (.inr p)) + E (T.betaRight (.inr p)) -
            (E (T.betaLeft (T.betaNext.symm (.inr p))) +
              E (T.betaRight (T.betaNext.symm (.inr p))))) : ℤ) : ℚ) / 4 := by
  rw [betaGammaIntersection, HeegaardRegionSystem.crossingPairing_eq_neg T.crossing_betaGamma,
    HeegaardRegionSystem.crossingPairing_apply]
  simp only [betaBoundary_apply, neg_div]

/-- The intersection number $`\partial_\gamma D \cdot \partial_\alpha E` computed along the
$`\gamma`-arcs: it is minus the sum, over the points of $`\alpha \cap \gamma`, of the coefficients
of $`\partial_\gamma D` on the two $`\gamma`-arcs there times the change across $`\alpha` of the sum
of the multiplicities of {lean}`E` on the two sides of $`\gamma`, divided by four. -/
theorem gammaAlphaIntersection_apply_gamma [Fintype PointAC] (D E : Region → ℤ) :
    T.gammaAlphaIntersection D E =
      -((∑ p : PointAC,
        (T.gammaBoundary D (T.gammaNext.symm (.inr p)) + T.gammaBoundary D (.inr p)) *
          (E (T.gammaLeft (.inr p)) + E (T.gammaRight (.inr p)) -
            (E (T.gammaLeft (T.gammaNext.symm (.inr p))) +
              E (T.gammaRight (T.gammaNext.symm (.inr p))))) : ℤ) : ℚ) / 4 := by
  rw [gammaAlphaIntersection,
    neg_eq_iff_eq_neg.mp
      (HeegaardRegionSystem.crossingPairing_eq_neg T.crossing_alphaGamma E D).symm,
    HeegaardRegionSystem.crossingPairing_apply]
  simp only [gammaBoundary_apply, neg_div]

/-- Sarkar's point measure identity along $`\alpha`: pairing the boundary of $`\partial_\alpha X`
with the point measures of {lean}`Y` gives
$`\partial Y \cdot \partial_\alpha X = -\partial_\alpha X \cdot \partial_\beta Y + \partial_\gamma Y \cdot \partial_\alpha X`.
-/
private theorem sum_alphaArcBoundary_mul [Fintype PointAB] [Fintype PointAC]
    (X Y : Region → ℤ) :
    ∑ q, (T.alphaArcBoundary (T.alphaBoundary X) q : ℚ) *
        Sum.elim (T.alphaBetaPointMeasure Y) (T.alphaGammaPointMeasure Y) q =
      -T.alphaBetaIntersection X Y + T.gammaAlphaIntersection Y X := by
  rw [HeegaardRegionSystem.sum_mul_cornerSum_div_four T.alphaNext T.alphaLeft T.alphaRight X Y
      _ _
      (fun q => by simp only [alphaArcBoundary_apply, alphaBoundary_apply])
      (by rintro (p | p) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, alphaBetaPointMeasure_apply,
          alphaGammaPointMeasure_apply]),
    Fintype.sum_sum_type, alphaBetaIntersection_apply_alpha, gammaAlphaIntersection_apply]
  simp only [alphaBoundary_apply]
  push_cast
  ring

/-- Sarkar's point measure identity along $`\beta`: pairing the boundary of $`\partial_\beta X` with
the point measures of {lean}`Y` gives
$`\partial Y \cdot \partial_\beta X = \partial_\alpha Y \cdot \partial_\beta X - \partial_\beta X \cdot \partial_\gamma Y`.
-/
private theorem sum_betaArcBoundary_mul [Fintype PointAB] [Fintype PointBC]
    (X Y : Region → ℤ) :
    ∑ q, (T.betaArcBoundary (T.betaBoundary X) q : ℚ) *
        Sum.elim (T.alphaBetaPointMeasure Y) (T.betaGammaPointMeasure Y) q =
      T.alphaBetaIntersection Y X - T.betaGammaIntersection X Y := by
  rw [HeegaardRegionSystem.sum_mul_cornerSum_div_four T.betaNext T.betaLeft T.betaRight X Y
      _ _
      (fun q => by simp only [betaArcBoundary_apply, betaBoundary_apply])
      (by rintro (p | p) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, alphaBetaPointMeasure_apply_beta,
          betaGammaPointMeasure_apply]),
    Fintype.sum_sum_type, alphaBetaIntersection_apply, betaGammaIntersection_apply_beta]
  simp only [betaBoundary_apply]
  push_cast
  ring

/-- Sarkar's point measure identity along $`\gamma`: pairing the boundary of $`\partial_\gamma X`
with the point measures of {lean}`Y` gives
$`\partial Y \cdot \partial_\gamma X = \partial_\beta Y \cdot \partial_\gamma X - \partial_\gamma X \cdot \partial_\alpha Y`.
-/
private theorem sum_gammaArcBoundary_mul [Fintype PointBC] [Fintype PointAC]
    (X Y : Region → ℤ) :
    ∑ q, (T.gammaArcBoundary (T.gammaBoundary X) q : ℚ) *
        Sum.elim (T.betaGammaPointMeasure Y) (T.alphaGammaPointMeasure Y) q =
      T.betaGammaIntersection Y X - T.gammaAlphaIntersection X Y := by
  rw [HeegaardRegionSystem.sum_mul_cornerSum_div_four T.gammaNext T.gammaLeft T.gammaRight X Y
      _ _
      (fun q => by simp only [gammaArcBoundary_apply, gammaBoundary_apply])
      (by rintro (p | p) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, betaGammaPointMeasure_apply_gamma,
          alphaGammaPointMeasure_apply_gamma]),
    Fintype.sum_sum_type, betaGammaIntersection_apply, gammaAlphaIntersection_apply_gamma]
  simp only [gammaBoundary_apply]
  push_cast
  ring

variable {T} in
/-- Sarkar's point measure identity along the $`\alpha`-edge of a triangle domain: the boundary of
the $`\alpha`-part of $`\partial D` runs from {lean}`x` to {lean}`w`, so for every domain {lean}`Y`,
$`n_w(Y) - n_x(Y) = \partial Y \cdot \partial_\alpha D = -\partial_\alpha D \cdot \partial_\beta Y + \partial_\gamma Y \cdot \partial_\alpha D`.
-/
theorem IsTriangleDomain.alphaGammaGeneratorPointMeasure_sub [Fintype PointAB] [Fintype PointAC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (Y : Region → ℤ) :
    T.alphaGammaGeneratorPointMeasure w Y - T.alphaBetaGeneratorPointMeasure x Y =
      -T.alphaBetaIntersection D Y + T.gammaAlphaIntersection Y D := by
  rw [← T.sum_alphaArcBoundary_mul D Y, (isTriangleDomain_iff.mp hD).1, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib,
    HeegaardIntersectionSystem.sum_generatorChain_mul, alphaBetaGeneratorPointMeasure_apply,
    alphaGammaGeneratorPointMeasure_apply]
  ring

variable {T} in
/-- Sarkar's point measure identity along the $`\beta`-edge of a triangle domain: the boundary of
the $`\beta`-part of $`\partial D` runs from {lean}`y` to {lean}`x`, so for every domain {lean}`Y`,
$`n_x(Y) - n_y(Y) = \partial Y \cdot \partial_\beta D = \partial_\alpha Y \cdot \partial_\beta D - \partial_\beta D \cdot \partial_\gamma Y`.
-/
theorem IsTriangleDomain.alphaBetaGeneratorPointMeasure_sub [Fintype PointAB] [Fintype PointBC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (Y : Region → ℤ) :
    T.alphaBetaGeneratorPointMeasure x Y - T.betaGammaGeneratorPointMeasure y Y =
      T.alphaBetaIntersection Y D - T.betaGammaIntersection D Y := by
  rw [← T.sum_betaArcBoundary_mul D Y, (isTriangleDomain_iff.mp hD).2.1, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib,
    HeegaardIntersectionSystem.sum_generatorChain_mul, alphaBetaGeneratorPointMeasure_apply,
    betaGammaGeneratorPointMeasure_apply]
  ring

variable {T} in
/-- Sarkar's point measure identity along the $`\gamma`-edge of a triangle domain: the boundary of
the $`\gamma`-part of $`\partial D` runs from {lean}`w` to {lean}`y`, so for every domain {lean}`Y`,
$`n_y(Y) - n_w(Y) = \partial Y \cdot \partial_\gamma D = \partial_\beta Y \cdot \partial_\gamma D - \partial_\gamma D \cdot \partial_\alpha Y`.
-/
theorem IsTriangleDomain.betaGammaGeneratorPointMeasure_sub [Fintype PointBC] [Fintype PointAC]
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}
    {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) (Y : Region → ℤ) :
    T.betaGammaGeneratorPointMeasure y Y - T.alphaGammaGeneratorPointMeasure w Y =
      T.betaGammaIntersection Y D - T.gammaAlphaIntersection D Y := by
  rw [← T.sum_gammaArcBoundary_mul D Y, (isTriangleDomain_iff.mp hD).2.2, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib,
    HeegaardIntersectionSystem.sum_generatorChain_mul, betaGammaGeneratorPointMeasure_apply,
    alphaGammaGeneratorPointMeasure_apply]
  ring

variable {T} in
/-- Sarkar's point measure identity for a disk domain {lean}`D` from {lean}`x` to {lean}`x'` in
$`(\Sigma, \alpha, \beta)`: the boundary of the $`\beta`-part of $`\partial D` runs from {lean}`x'`
to {lean}`x`, so for every domain {lean}`Y`,
$`n_x(Y) - n_{x'}(Y) = \partial Y \cdot \partial_\beta D = \partial_\alpha Y \cdot \partial_\beta D - \partial_\beta D \cdot \partial_\gamma Y`.
-/
theorem IsAlphaBetaDomainBetween.alphaBetaGeneratorPointMeasure_sub [Fintype PointAB]
    [Fintype PointBC] {x x' : T.alphaBeta.Generator} {D : Region → ℤ}
    (hD : T.IsAlphaBetaDomainBetween x x' D) (Y : Region → ℤ) :
    T.alphaBetaGeneratorPointMeasure x Y - T.alphaBetaGeneratorPointMeasure x' Y =
      T.alphaBetaIntersection Y D - T.betaGammaIntersection D Y := by
  rw [← T.sum_betaArcBoundary_mul D Y, (isAlphaBetaDomainBetween_iff.mp hD).2.1,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, Int.cast_sub,
    Int.cast_zero, sub_mul, zero_mul, sum_sub_distrib, sum_const_zero, add_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul, alphaBetaGeneratorPointMeasure_apply]

variable {T} in
/-- Sarkar's point measure identity for a disk domain {lean}`D` from {lean}`y` to {lean}`y'` in
$`(\Sigma, \beta, \gamma)`: the boundary of the $`\beta`-part of $`\partial D` runs from {lean}`y`
to {lean}`y'`, so for every domain {lean}`Y`,
$`n_{y'}(Y) - n_y(Y) = \partial Y \cdot \partial_\beta D = \partial_\alpha Y \cdot \partial_\beta D - \partial_\beta D \cdot \partial_\gamma Y`.
-/
theorem IsBetaGammaDomainBetween.betaGammaGeneratorPointMeasure_sub [Fintype PointAB]
    [Fintype PointBC] {y y' : T.betaGamma.Generator} {D : Region → ℤ}
    (hD : T.IsBetaGammaDomainBetween y y' D) (Y : Region → ℤ) :
    T.betaGammaGeneratorPointMeasure y' Y - T.betaGammaGeneratorPointMeasure y Y =
      T.alphaBetaIntersection Y D - T.betaGammaIntersection D Y := by
  rw [← T.sum_betaArcBoundary_mul D Y, (isBetaGammaDomainBetween_iff.mp hD).2.1,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, Int.cast_sub,
    Int.cast_zero, sub_mul, zero_mul, sum_sub_distrib, sum_const_zero, zero_add,
    HeegaardIntersectionSystem.sum_generatorChain_mul, betaGammaGeneratorPointMeasure_apply]

variable {T} in
/-- Sarkar's point measure identity for a disk domain {lean}`D` from {lean}`w` to {lean}`w'` in
$`(\Sigma, \alpha, \gamma)`: the boundary of the $`\gamma`-part of $`\partial D` runs from
{lean}`w'` to {lean}`w`, so for every domain {lean}`Y`,
$`n_w(Y) - n_{w'}(Y) = \partial Y \cdot \partial_\gamma D = \partial_\beta Y \cdot \partial_\gamma D - \partial_\gamma D \cdot \partial_\alpha Y`.
-/
theorem IsAlphaGammaDomainBetween.alphaGammaGeneratorPointMeasure_sub [Fintype PointBC]
    [Fintype PointAC] {w w' : T.alphaGamma.Generator} {D : Region → ℤ}
    (hD : T.IsAlphaGammaDomainBetween w w' D) (Y : Region → ℤ) :
    T.alphaGammaGeneratorPointMeasure w Y - T.alphaGammaGeneratorPointMeasure w' Y =
      T.betaGammaIntersection Y D - T.gammaAlphaIntersection D Y := by
  rw [← T.sum_gammaArcBoundary_mul D Y, (isAlphaGammaDomainBetween_iff.mp hD).2.2,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, Int.cast_sub,
    Int.cast_zero, sub_mul, zero_mul, sum_sub_distrib, sum_const_zero, zero_add,
    HeegaardIntersectionSystem.sum_generatorChain_mul, alphaGammaGeneratorPointMeasure_apply]

end Intersection

section MaslovIndex

variable [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region]

/-- The Euler measure $`e(D) = \sum \chi(R) D(R) - \sum_p n_p(D)` of a domain, the second sum
running over the intersection points of all three kinds, where $`\chi(R)` is the Euler
characteristic of the region $`R`, supplied as {lean}`χ`. Each of the four corners at a point
contributes a quarter of the multiplicity of its region to the point measure there, so this is
$`\sum D(R) (\chi(R) - k(R) / 4)`, where $`k(R)` is the number of corners of $`R`. -/
def eulerMeasure (χ : Region → ℤ) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ r, (χ r : ℚ) * D r - ∑ p, T.alphaBetaPointMeasure D p -
    ∑ p, T.betaGammaPointMeasure D p - ∑ p, T.alphaGammaPointMeasure D p
  map_zero' := by simp
  map_add' D E := by
    simp only [map_add, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
    ring

@[simp]
theorem eulerMeasure_apply (χ : Region → ℤ) (D : Region → ℤ) :
    T.eulerMeasure χ D = ∑ r, (χ r : ℚ) * D r - ∑ p, T.alphaBetaPointMeasure D p -
      ∑ p, T.betaGammaPointMeasure D p - ∑ p, T.alphaGammaPointMeasure D p :=
  (rfl)

/-- The Euler measure of the whole surface is
$`\sum \chi(R) - \#(\alpha \cap \beta) - \#(\beta \cap \gamma) - \#(\alpha \cap \gamma)`, the Euler
characteristic of the surface assembled from the regions, the arcs and the intersection points. -/
theorem eulerMeasure_one (χ : Region → ℤ) :
    T.eulerMeasure χ 1 = ∑ r, (χ r : ℚ) - Fintype.card PointAB - Fintype.card PointBC -
      Fintype.card PointAC := by
  simp [eulerMeasure_apply]

/-- Sarkar's Maslov index
$`\mu(D) = e(D) + n_x(D) + n_w(D) + \partial_\beta D \cdot \partial_\gamma D - n / 2` of a domain
{lean}`D` of a triangle with corners $`x \in T_{\alpha} \cap T_{\beta}`,
$`y \in T_{\beta} \cap T_{\gamma}` and $`w \in T_{\alpha} \cap T_{\gamma}`, for the Euler
characteristics {lean}`χ` of the regions. The corner $`y` enters only through the corner conditions
on {lean}`D`;
{forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.maslovIndex_eq_alphaBetaIntersection`
and
{forward}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.maslovIndex_eq_gammaAlphaIntersection`
give the forms in which $`y` appears. -/
def maslovIndex (χ : Region → ℤ) (x : T.alphaBeta.Generator) (w : T.alphaGamma.Generator)
    (D : Region → ℤ) : ℚ :=
  T.eulerMeasure χ D + T.alphaBetaGeneratorPointMeasure x D +
    T.alphaGammaGeneratorPointMeasure w D + T.betaGammaIntersection D D - n / 2

@[simp]
theorem maslovIndex_apply (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    T.maslovIndex χ x w D = T.eulerMeasure χ D + T.alphaBetaGeneratorPointMeasure x D +
      T.alphaGammaGeneratorPointMeasure w D + T.betaGammaIntersection D D - n / 2 :=
  (rfl)

/-- The Maslov index of a triangle domain does not involve the basepoints. -/
@[simp]
theorem maslovIndex_withBasepoints {B : Type*} (b : B → Region) (χ : Region → ℤ)
    (x : T.alphaBeta.Generator) (w : T.alphaGamma.Generator) :
    (T.withBasepoints b).maslovIndex χ x w = T.maslovIndex χ x w :=
  (rfl)

variable {T} {x x' : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator}
  {w w' : T.alphaGamma.Generator} {D E : Region → ℤ}

/-- Cyclic symmetry of Sarkar's formula: for a triangle domain,
$`\mu(D) = e(D) + n_w(D) + n_y(D) + \partial_\alpha D \cdot \partial_\beta D - n / 2`. -/
theorem IsTriangleDomain.maslovIndex_eq_alphaBetaIntersection (χ : Region → ℤ)
    (hD : T.IsTriangleDomain x y w D) :
    T.maslovIndex χ x w D = T.eulerMeasure χ D + T.alphaGammaGeneratorPointMeasure w D +
      T.betaGammaGeneratorPointMeasure y D + T.alphaBetaIntersection D D - n / 2 := by
  have := hD.alphaBetaGeneratorPointMeasure_sub D
  rw [maslovIndex_apply]
  linarith

/-- Cyclic symmetry of Sarkar's formula: for a triangle domain,
$`\mu(D) = e(D) + n_y(D) + n_x(D) + \partial_\gamma D \cdot \partial_\alpha D - n / 2`. -/
theorem IsTriangleDomain.maslovIndex_eq_gammaAlphaIntersection (χ : Region → ℤ)
    (hD : T.IsTriangleDomain x y w D) :
    T.maslovIndex χ x w D = T.eulerMeasure χ D + T.betaGammaGeneratorPointMeasure y D +
      T.alphaBetaGeneratorPointMeasure x D + T.gammaAlphaIntersection D D - n / 2 := by
  have := hD.betaGammaGeneratorPointMeasure_sub D
  rw [maslovIndex_apply]
  linarith

/-- Additivity at the corner {lean}`x`: juxtaposing a disk domain {lean}`D` from {lean}`x` to
{lean}`x'` in $`(\Sigma, \alpha, \beta)` with a triangle domain {lean}`E` at the corner {lean}`x'`
adds the Lipshitz index $`e(D) + n_x(D) + n_{x'}(D)` of {lean}`D` to the Maslov index. -/
theorem IsAlphaBetaDomainBetween.maslovIndex_add (χ : Region → ℤ)
    (hD : T.IsAlphaBetaDomainBetween x x' D) (hE : T.IsTriangleDomain x' y w E) :
    T.maslovIndex χ x w (D + E) =
      T.eulerMeasure χ D + T.alphaBetaGeneratorPointMeasure x D +
        T.alphaBetaGeneratorPointMeasure x' D + T.maslovIndex χ x' w E := by
  obtain ⟨-, -, hDγ⟩ := isAlphaBetaDomainBetween_iff.mp hD
  have hβ := hD.alphaBetaGeneratorPointMeasure_sub E
  have hα := hE.alphaGammaGeneratorPointMeasure_sub D
  -- `D` has no `γ`-boundary, so its intersection numbers with `γ`-parts vanish.
  have h₁ : T.gammaAlphaIntersection D E = 0 := by
    rw [gammaAlphaIntersection_apply_gamma, hDγ]; simp
  have h₂ : ∀ X, T.betaGammaIntersection X D = 0 := fun X => by
    rw [betaGammaIntersection_apply, hDγ]; simp
  simp only [maslovIndex_apply, map_add, AddMonoidHom.add_apply, h₂]
  linarith

/-- Additivity at the corner {lean}`y`: juxtaposing a disk domain {lean}`D` from {lean}`y` to
{lean}`y'` in $`(\Sigma, \beta, \gamma)` with a triangle domain {lean}`E` at the corner {lean}`y'`
adds the Lipshitz index $`e(D) + n_y(D) + n_{y'}(D)` of {lean}`D` to the Maslov index. -/
theorem IsBetaGammaDomainBetween.maslovIndex_add (χ : Region → ℤ)
    (hD : T.IsBetaGammaDomainBetween y y' D) (hE : T.IsTriangleDomain x y' w E) :
    T.maslovIndex χ x w (D + E) =
      T.eulerMeasure χ D + T.betaGammaGeneratorPointMeasure y D +
        T.betaGammaGeneratorPointMeasure y' D + T.maslovIndex χ x w E := by
  obtain ⟨hDα, -, -⟩ := isBetaGammaDomainBetween_iff.mp hD
  have hβ := hD.betaGammaGeneratorPointMeasure_sub D
  have hEβ := hE.alphaBetaGeneratorPointMeasure_sub D
  have hEγ := hE.betaGammaGeneratorPointMeasure_sub D
  -- `D` has no `α`-boundary, so its intersection numbers with `α`-parts vanish.
  have h₁ : ∀ X, T.alphaBetaIntersection D X = 0 := fun X => by
    rw [alphaBetaIntersection_apply_alpha, hDα]; simp
  have h₂ : T.gammaAlphaIntersection E D = 0 := by rw [gammaAlphaIntersection_apply, hDα]; simp
  simp only [maslovIndex_apply, map_add, AddMonoidHom.add_apply]
  rw [h₁] at hβ hEβ
  linarith

/-- Additivity at the corner {lean}`w`: juxtaposing a triangle domain {lean}`E` at the corner
{lean}`w` with a disk domain {lean}`D` from {lean}`w` to {lean}`w'` in $`(\Sigma, \alpha, \gamma)`
adds the Lipshitz index $`e(D) + n_w(D) + n_{w'}(D)` of {lean}`D` to the Maslov index. -/
theorem IsTriangleDomain.maslovIndex_add (χ : Region → ℤ) (hE : T.IsTriangleDomain x y w E)
    (hD : T.IsAlphaGammaDomainBetween w w' D) :
    T.maslovIndex χ x w' (E + D) =
      T.maslovIndex χ x w E + (T.eulerMeasure χ D + T.alphaGammaGeneratorPointMeasure w D +
        T.alphaGammaGeneratorPointMeasure w' D) := by
  obtain ⟨-, hDβ, -⟩ := isAlphaGammaDomainBetween_iff.mp hD
  have hγ := hD.alphaGammaGeneratorPointMeasure_sub E
  have hEα := hE.alphaGammaGeneratorPointMeasure_sub D
  -- `D` has no `β`-boundary, so its intersection numbers with `β`-parts vanish.
  have h₁ : T.alphaBetaIntersection E D = 0 := by rw [alphaBetaIntersection_apply, hDβ]; simp
  have h₂ : ∀ X, T.betaGammaIntersection D X = 0 := fun X => by
    rw [betaGammaIntersection_apply_beta, hDβ]; simp
  simp only [maslovIndex_apply, map_add, AddMonoidHom.add_apply, h₂]
  linarith

/-- Adding {lean}`k` copies of the whole surface to a triangle domain adds $`2k` to its Maslov
index, when the region Euler characteristics are those of a closed surface of genus {lean}`n`. -/
theorem IsTriangleDomain.maslovIndex_zsmul_one_add {χ : Region → ℤ}
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointAC =
      2 - 2 * (n : ℤ))
    (hE : T.IsTriangleDomain x y w E) (k : ℤ) :
    T.maslovIndex χ x w (k • 1 + E) = T.maslovIndex χ x w E + 2 * k := by
  have hD : T.IsAlphaBetaDomainBetween x x (k • 1) := by
    simp only [isAlphaBetaDomainBetween_iff, map_zsmul, alphaBoundary_one, betaBoundary_one,
      gammaBoundary_one, smul_zero, map_zero, sub_self, Sum.elim_zero_zero, and_self]
  have hχ' : ∑ r, (χ r : ℚ) - Fintype.card PointAB - Fintype.card PointBC -
      Fintype.card PointAC = 2 - 2 * n := by exact_mod_cast hχ
  rw [hD.maslovIndex_add χ hE, map_zsmul, map_zsmul, eulerMeasure_one,
    alphaBetaGeneratorPointMeasure_one, zsmul_eq_mul, zsmul_eq_mul]
  linear_combination (k : ℚ) * hχ'

/-- Adding the whole surface to a triangle domain adds two to its Maslov index, when the region
Euler characteristics are those of a closed surface of genus {lean}`n`, that is
$`\sum \chi(R) - \#(\alpha \cap \beta) - \#(\beta \cap \gamma) - \#(\alpha \cap \gamma) = 2 - 2n`.
-/
theorem IsTriangleDomain.maslovIndex_one_add {χ : Region → ℤ}
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointAC =
      2 - 2 * (n : ℤ))
    (hE : T.IsTriangleDomain x y w E) :
    T.maslovIndex χ x w (1 + E) = T.maslovIndex χ x w E + 2 := by
  simpa using hE.maslovIndex_zsmul_one_add hχ 1

end MaslovIndex

end HeegaardTripleRegionSystem

end TauCeti
