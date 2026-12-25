/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.Domain
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Maslov
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# The embedded index of domains with Reeb chords

The holomorphic curves counted by the bordered invariants of Lipshitz, Ozsváth and Thurston connect
a generator $`x` to a generator $`y` through a domain $`B` and leave the Heegaard surface at its
boundary along a sequence $`\rho = (\rho_1, \ldots, \rho_k)` of sets of Reeb chords, the chords of
each $`\rho_i` sitting at one height. Lipshitz, Ozsváth and Thurston show that the expected
dimension of the moduli space of such curves that are embedded is the _embedded index_

  $`\operatorname{ind}(B, \rho) = e(B) + n_x(B) + n_y(B) + k + \iota(\rho)`,
  $`\iota(\rho) = \sum_i \iota(\rho_i) + \sum_{i < j} L(\rho_i, \rho_j)`,

where $`e(B)` is the Euler measure of $`B`, $`n_x(B)` and $`n_y(B)` are its point measures at the
two generators, $`\iota(\rho_i) = -|\rho_i| / 2 - \sum |L(\rho_a, \rho_b)|` over the pairs of chords
of $`\rho_i`, and $`L` is the bilinear form of the grading group of the strands algebra. Here a set
of Reeb chords is recorded as a strand diagram of $`\{0, \ldots, n - 1\}`, a chord running up from
$`s` to $`t` being a strand from $`s` to $`t`; horizontal strands, which complete a set of chords to
a generator of the algebra, do not change $`\iota`. The pair $`(B, \rho)` is _compatible_ when the
part $`\partial^\partial B` of the boundary of $`B` along $`\partial\Sigma` is the sum of the
classes of the chords, that is when its border class
({name}`TauCeti.BorderedHeegaardRegionSystem.borderClass`) is the sum of the boundaries of the
$`\rho_i`.

This file defines $`\operatorname{ind}(B, \rho)`
({forward}`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex`), taking $`\iota(\rho)` to be the
Maslov component of $`gr(\rho_1) \cdots gr(\rho_k)`, and proves that this is the formula above
({forward}`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_ofFn`, with
{name}`TauCeti.StrandDiagram.grading_maslov_eq` for the terms $`\iota(\rho_i)`). It then proves the
three algebraic properties of the index that the analysis of the moduli spaces relies on.

* *Gradings.* For a compatible pair, the grading of the domain is
  $`g'(B) = \lambda^{k - \operatorname{ind}(B, \rho)} \operatorname{gr}(\rho_1) \cdots \operatorname{gr}(\rho_k)`
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.domainGrading_eq_lambda_zpow_mul_prod`). This is
  how the index of the curves counted by an operation of the bordered modules determines its degree.
* *Juxtaposition.* The index is additive when compatible pairs from $`x` to $`y` and from $`y` to
  $`w` are juxtaposed,
  $`\operatorname{ind}(B_1 + B_2, \rho ++ \sigma) = \operatorname{ind}(B_1, \rho) + \operatorname{ind}(B_2, \sigma)`
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.embeddedIndex_add`): the
  correction $`L(\partial^\partial B_1, \partial^\partial B_2)` in the point measures of a
  juxtaposition cancels the linking of the two chord sequences.
* *Collisions.* When the product of two consecutive sets $`\rho_i` and $`\rho_{i+1}` in the strands
  algebra is nonzero, replacing them by their product lowers the index by exactly one
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_append_trans_cons`), since their
  gradings multiply. Two levels of chords colliding is one of the ends of the one-dimensional moduli
  spaces, matched in the structure relations of the bordered modules with the multiplication of the
  algebra.

## Main definitions

* {forward}`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex`: the embedded index
  $`\operatorname{ind}(B, \rho)`.

## Main results

* {forward}`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_ofFn`: the explicit formula for the
  index.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.domainGrading_eq_mk_mul_prod`,
  {forward}`TauCeti.BorderedHeegaardRegionSystem.domainGrading_eq_lambda_zpow_mul_prod`: the grading
  of a domain through a compatible chord sequence.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.embeddedIndex_add`: additivity
  under juxtaposition.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_append_trans_cons`: collisions lower
  the index by one.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math. Soc.
  *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §5.7 (the embedded
  index $`\operatorname{ind}(B, \rho)` and the quantity $`\iota(\rho)`) and Chapter 10 (the gradings
  of the bordered modules, through the grading $`g'` of domains).
-/

public section

open Finset

namespace TauCeti

open StrandGradingGroup

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
  [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The *embedded index*
$`\operatorname{ind}(B, \rho) = e(B) + n_x(B) + n_y(B) + |\rho| + \iota(\rho)` of a domain {lean}`B`
from the generator {lean}`x` to the generator {lean}`y` with the sequence {lean}`ρ` of sets of Reeb
chords, each given as a strand diagram, for the Euler characteristics {lean}`χ` of the regions. Here
$`|\rho|` is the length of the sequence and $`\iota(\rho)` is the Maslov component of the product of
the gradings of its terms, which is $`\sum_i \iota(\rho_i) + \sum_{i < j} L(\rho_i, \rho_j)`
({forward}`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_ofFn`). -/
def embeddedIndex (χ : Region → ℤ) (x y : H.Generator) (B : Region → ℤ)
    (ρ : List (StrandDiagram (Fin n))) : ℚ :=
  H.eulerMeasure χ B + H.generatorPointMeasure x B + H.generatorPointMeasure y B + ρ.length +
    (ρ.map StrandDiagram.grading).prod.maslov

theorem embeddedIndex_def (χ : Region → ℤ) (x y : H.Generator) (B : Region → ℤ)
    (ρ : List (StrandDiagram (Fin n))) :
    H.embeddedIndex χ x y B ρ =
      H.eulerMeasure χ B + H.generatorPointMeasure x B + H.generatorPointMeasure y B + ρ.length +
        (ρ.map StrandDiagram.grading).prod.maslov :=
  (rfl)

/-- Without Reeb chords, the embedded index is $`e(B) + n_x(B) + n_y(B)`, the Maslov index of a
domain in a closed Heegaard diagram. -/
@[simp]
theorem embeddedIndex_nil (χ : Region → ℤ) (x y : H.Generator) (B : Region → ℤ) :
    H.embeddedIndex χ x y B [] =
      H.eulerMeasure χ B + H.generatorPointMeasure x B + H.generatorPointMeasure y B := by
  simp [embeddedIndex_def]

/-- *The embedded index of a sequence of chord sets.* For $`\rho = (\rho_0, \ldots, \rho_{k-1})`,
$`\operatorname{ind}(B, \rho) = e(B) + n_x(B) + n_y(B) + k + \sum_i \iota(\rho_i) + \sum_{i < j} L(\rho_i, \rho_j)`,
where $`\iota(\rho_i)` is the Maslov component of the grading of $`\rho_i`, computed by
{name}`TauCeti.StrandDiagram.grading_maslov_eq`. -/
theorem embeddedIndex_ofFn (χ : Region → ℤ) (x y : H.Generator) (B : Region → ℤ) {k : ℕ}
    (ρ : Fin k → StrandDiagram (Fin n)) :
    H.embeddedIndex χ x y B (List.ofFn ρ) =
      H.eulerMeasure χ B + H.generatorPointMeasure x B + H.generatorPointMeasure y B + k +
        (∑ i, (ρ i).grading.maslov +
          ∑ i, ∑ j with i < j, linking (ρ i).boundary (ρ j).boundary) := by
  rw [embeddedIndex_def, List.map_ofFn, maslov_prod_ofFn, List.length_ofFn]
  simp

variable {H}

/-- *The grading of a domain through a chord sequence.* If the border class of {lean}`B` is the sum
of the classes of the chord sets $`\rho_i` of $`\rho = (\rho_1, \ldots, \rho_m)`, then $`g'(B)` is
$`gr(\rho_1) \cdots gr(\rho_m)` with Maslov component shifted by $`m - \operatorname{ind}(B, \rho)`.
-/
theorem domainGrading_eq_mk_mul_prod (χ : Region → ℤ) (x y : H.Generator) {B : Region → ℤ}
    {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum) :
    H.domainGrading χ x y B =
      StrandGradingGroup.mk ((ρ.length : ℚ) - H.embeddedIndex χ x y B ρ) 0 *
        (ρ.map StrandDiagram.grading).prod := by
  refine StrandGradingGroup.ext ?_ ?_
  · simp only [domainGrading_maslov, mul_maslov, mk_maslov, mk_boundary, map_zero,
      AddMonoidHom.zero_apply, embeddedIndex_def]
    ring
  · simp only [domainGrading_boundary, mul_boundary, mk_boundary, zero_add, boundary_list_prod,
      List.map_map, Function.comp_def, StrandDiagram.grading_boundary, hρ]

/-- *The grading of a domain through a chord sequence, for an integral index.* If the border class
of {lean}`B` is the sum of the classes of the chord sets $`\rho_i` of
$`\rho = (\rho_1, \ldots, \rho_m)` and $`\operatorname{ind}(B, \rho) = k`, then
$`g'(B) = \lambda^{m - k} \operatorname{gr}(\rho_1) \cdots \operatorname{gr}(\rho_m)`. -/
theorem domainGrading_eq_lambda_zpow_mul_prod (χ : Region → ℤ) (x y : H.Generator)
    {B : Region → ℤ} {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum) {k : ℤ}
    (hk : H.embeddedIndex χ x y B ρ = k) :
    H.domainGrading χ x y B =
      lambda ^ ((ρ.length : ℤ) - k) * (ρ.map StrandDiagram.grading).prod := by
  rw [domainGrading_eq_mk_mul_prod χ x y hρ, hk, lambda_zpow, Int.cast_sub, Int.cast_natCast]

variable {x y w : H.Generator} {D E : Region → ℤ}

/-- *The embedded index is additive under juxtaposition.* If {lean}`D` connects {lean}`x` to
{lean}`y` and {lean}`E` connects {lean}`y` to {lean}`w`, with compatible chord sequences {lean}`ρ`
and {lean}`σ`, then
$`\operatorname{ind}(D + E, \rho ++ \sigma) = \operatorname{ind}(D, \rho) + \operatorname{ind}(E, \sigma)`.
-/
theorem IsDomainBetween.embeddedIndex_add (χ : Region → ℤ) (hD : H.IsDomainBetween x y D)
    (hE : H.IsDomainBetween y w E) {ρ σ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass D = (ρ.map StrandDiagram.boundary).sum)
    (hσ : H.borderClass E = (σ.map StrandDiagram.boundary).sum) :
    H.embeddedIndex χ x w (D + E) (ρ ++ σ) =
      H.embeddedIndex χ x y D ρ + H.embeddedIndex χ y w E σ := by
  have hn := hD.generatorPointMeasure_add_generatorPointMeasure hE
  have hprod : ((ρ ++ σ).map StrandDiagram.grading).prod.maslov =
      (ρ.map StrandDiagram.grading).prod.maslov + (σ.map StrandDiagram.grading).prod.maslov +
        linking (H.borderClass D) (H.borderClass E) := by
    rw [List.map_append, List.prod_append, mul_maslov, boundary_list_prod, boundary_list_prod,
      hρ, hσ]
    simp only [List.map_map, Function.comp_def, StrandDiagram.grading_boundary]
  simp only [embeddedIndex_def, map_add, hprod, List.length_append, Nat.cast_add]
  linarith

/-- *Collisions lower the embedded index by one.* If the product of the consecutive chord sets
{lean}`φ` and {lean}`ψ` in the strands algebra is nonzero, replacing them by their product
$`\varphi \psi` lowers the embedded index by one. The border class is unchanged, since the class of
$`\varphi \psi` is the sum of those of {lean}`φ` and {lean}`ψ`. -/
theorem embeddedIndex_append_trans_cons (χ : Region → ℤ) (x y : H.Generator) (B : Region → ℤ)
    (l₁ l₂ : List (StrandDiagram (Fin n))) {φ ψ : StrandDiagram (Fin n)} (h : φ.Composable ψ) :
    H.embeddedIndex χ x y B (l₁ ++ φ.trans ψ :: l₂) =
      H.embeddedIndex χ x y B (l₁ ++ φ :: ψ :: l₂) - 1 := by
  simp only [embeddedIndex_def, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    StrandDiagram.grading_trans h, mul_assoc, List.length_append, List.length_cons, Nat.cast_add,
    Nat.cast_one]
  ring

end BorderedHeegaardRegionSystem

end TauCeti
