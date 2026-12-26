/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Dimension
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Tableau
public import TauCeti.RepresentationTheory.ClassicalGroups.HookContent
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl dimension formula for the rational Weyl modules of $`\operatorname{GL} n`

Over a field $`k` of characteristic zero, the rational Weyl module
$`\operatorname{rationalWeylFDRep}(k, n, \lambda)` of a dominant weight $`\lambda` (irreducible by
{name}`TauCeti.isIrreducible_rationalWeylRep`) has dimension

$`\dim V_\lambda = \prod_{i < j} \frac{\lambda_i - \lambda_j + j - i}{j - i}` $`= `
{name}`TauCeti.weylDimension` of $`\lambda`.

The two sides were built independently. The dimension of a Weyl module $`\mathbb{S}^{\mu}(k^n)` is
the number of semistandard tableaux of shape $`\mu` in the alphabet $`\{0, \ldots, n - 1\}`, read
off its character ({name}`TauCeti.finrank_weylModuleOfShape`), and {name}`TauCeti.weylDimension` is
a product formula. They are matched through the Gelfand-Tsetlin patterns: the tableaux of shape
$`\mu` are in bijection with the patterns whose top row is the row-length sequence of $`\mu`
({name}`TauCeti.gtPatternEquivSSYT`), and those patterns are counted by the Weyl product
({name}`TauCeti.GTPattern.card_topRow_eq_weylDimension`). The determinant twist by
$`\det^{\lambda_n}` changes neither the dimension nor the Weyl product, so the polynomial case gives
every dominant weight. Identifying $`\operatorname{rationalWeylFDRep}(k, n, \lambda)` as the
irreducible representation of highest weight $`\lambda` belongs to the highest-weight classification
and is not claimed here.

For a Young diagram, the hook-content formula
{name}`TauCeti.weylDimension_weightOfShape_eq_prod_div` then expresses the same dimension as a
product over the cells of the diagram. That form needs no bound on the number of rows: when $`\mu`
has more than $`n` rows the Weyl module vanishes, and so does the factor $`n + 0 - n` of the cell
$`(n, 0)`.

## Main results

* {forward}`TauCeti.finrank_weylModuleOfShape_eq_weylDimension`: the Weyl module of a Young diagram
  with at most $`n` rows has dimension the Weyl dimension of the weight it determines.
* {forward}`TauCeti.finrank_rationalWeylFDRep`: *the Weyl dimension formula* — the rational Weyl
  module of a dominant weight $`\lambda` has dimension $`\operatorname{weylDimension}(\lambda)`.
* {forward}`TauCeti.finrank_weylModuleOfShape_eq_prod_div`: *the hook-content formula* for the
  dimension of the Weyl module of a Young diagram,
  $`\prod_{(i, j) \in \mu} \frac{n + j - i}{\operatorname{hookLength}(\mu, (i, j))}`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Theorem 6.3 and Exercise
  6.4 (the hook-content formula for $`\mathbb{S}_{\lambda}(\mathbb{C}^n)`), and §15.3
  (Gelfand-Tsetlin patterns and the Weyl dimension formula for $`\operatorname{GL} n`).
-/

public section

namespace TauCeti

universe u

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- *The dimension of a polynomial Weyl module is its Weyl dimension*: for a Young diagram {lean}`μ`
with at most {lean}`n` rows, the Weyl module $`\mathbb{S}^{\mu}(k^n)` has dimension
$`\prod_{i < j} (\mu_i - \mu_j + j - i) / (j - i)`, the Weyl dimension of the weight
$`(\mu_0, \ldots, \mu_{n-1})`. -/
theorem finrank_weylModuleOfShape_eq_weylDimension {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    Module.finrank k (weylModuleOfShape k n μ).toSubmodule =
      weylDimension (weightOfShape n μ) := by
  rw [finrank_weylModuleOfShape, ← card_gtPattern_topRow_eq_card_ssyt n μ hμ,
    ← GTPattern.card_topRow_eq_weylDimension]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun P => by
    simp only [funext_iff, weightOfShape_apply]

/-- *The Weyl dimension formula for $`\operatorname{GL} n`*: over a field of characteristic zero,
the rational Weyl module of a dominant weight $`\lambda` has dimension
$`\prod_{i < j} \frac{\lambda_i - \lambda_j + j - i}{j - i}`, the Weyl dimension of $`\lambda`. -/
theorem finrank_rationalWeylFDRep (l : DominantWeight n) :
    Module.finrank k (rationalWeylFDRep k n l) = weylDimension l := by
  rw [finrank_weylModuleOfShape_eq_weylDimension k n l.colLen_zero_detShiftShape_le,
    DominantWeight.weightOfShape_detShiftShape, weylDimension_shift]

/-- *The hook-content formula for the dimension of a Weyl module*: over a field of characteristic
zero, the Weyl module $`\mathbb{S}^{\mu}(k^n)` of a Young diagram {lean}`μ` has dimension
$`\prod_{(i, j) \in \mu} \frac{n + j - i}{\operatorname{hookLength}(\mu, (i, j))}`. No bound on the
number of rows is needed: when {lean}`μ` has more than {lean}`n` rows both sides vanish, the
right-hand side through the cell $`(n, 0)`. -/
theorem finrank_weylModuleOfShape_eq_prod_div (μ : YoungDiagram) :
    (Module.finrank k (weylModuleOfShape k n μ).toSubmodule : ℚ) =
      ∏ c ∈ μ.cells, (((n : ℚ) + c.2 - c.1) / μ.hookLength c) := by
  rcases le_or_gt (μ.colLen 0) n with hμ | hμ
  · rw [finrank_weylModuleOfShape_eq_weylDimension k n hμ,
      weylDimension_weightOfShape_eq_prod_div hμ]
  · have := BoundedSSYT.isEmpty_of_lt_colLen hμ
    rw [finrank_weylModuleOfShape, Nat.card_of_isEmpty, Nat.cast_zero, eq_comm]
    refine Finset.prod_eq_zero (i := (n, 0)) ?_ (by simp)
    exact (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hμ)

end TauCeti
