/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.BetaNumbers
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
import TauCeti.Algebra.BigOperators.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# The hook-content formula

{name}`TauCeti.weylDimension` is the value
$`\prod_{i < j} \frac{\lambda_i - \lambda_j + j - i}{j - i}` of the Weyl dimension formula for
$`\operatorname{GL} n`, a product over the pairs of _rows_. For a polynomial weight — a Young
diagram $`\mu` with at most $`n` rows, read as a weight by {name}`TauCeti.weightOfShape` — the same
number is a product over the _cells_ of $`\mu`,

$`\operatorname{weylDimension}(\operatorname{weightOfShape}(n, \mu)) = \prod_{(i, j) \in \mu} \frac{n + j - i}{\operatorname{hookLength}(\mu, (i, j))}`,

the *hook-content formula*: each cell contributes the quotient of $`n` plus its content $`j - i` by
its hook length. This file proves it, in the division-free form
{forward}`TauCeti.weylDimension_weightOfShape_mul_prod_hookLength` and in the quotient form
{forward}`TauCeti.weylDimension_weightOfShape_eq_prod_div`, and extends it to an arbitrary dominant
weight through the determinant twist
({forward}`TauCeti.weylDimension_eq_prod_detShiftShape_div_hookLength`).

## The route

Both sides are compared against the beta-numbers
$`\beta_i = \operatorname{rowLen}_\mu(i) + (n - 1 - i)` of
{module}`TauCeti.Combinatorics.Young.BetaNumbers`, which are the row lengths of $`\mu` shifted so as
to be strictly decreasing. Three identities meet.

* The hook lengths, by
  {name}`YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial`:
  $`\left(\prod_{c \in \mu} \operatorname{hookLength}(c)\right) \cdot \prod_{i < j < n} (\beta_i - \beta_j) = \prod_{i < n} \beta_i !`.
* The contents, proved here: row $`i` contributes the cells
  $`(i, 0), \ldots, (i, \operatorname{rowLen}_\mu(i) - 1)`, whose contents $`n + j - i` are the
  $`\operatorname{rowLen}_\mu(i)` consecutive integers starting at $`n - i`, so that row contributes
  $`\beta_i ! / (n - 1 - i)!` — and the missing factorials multiply to the superfactorial
  $`\operatorname{sf}(n - 1)`. This is
  $`\prod_{c \in \mu} (n + c_2 - c_1) \cdot \operatorname{sf}(n - 1) = \prod_{i < n} \beta_i !`.
* The Weyl dimension, by {name}`TauCeti.weylDimension_mul_superFactorial`:
  $`\operatorname{weylDimension} \cdot \operatorname{sf}(n - 1) = \prod_{i < j < n} (\beta_i - \beta_j)`,
  once the numerator of the Weyl dimension formula is recognized as the Vandermonde-style product of
  the beta-numbers. That recognition is the identity
  $`\beta_i - \beta_j = (\lambda_i - i) - (\lambda_j - j)`: the two shifts differ by the constant
  $`n - 1`.

Cancelling the (positive) superfactorial from
$`\left(\prod \text{contents}\right) \cdot \operatorname{sf} = \prod \beta_i ! = \left(\prod \text{hooks}\right) \cdot \prod (\beta_i - \beta_j) = \left(\prod \text{hooks}\right) \cdot \operatorname{weylDimension} \cdot \operatorname{sf}`
leaves the formula.

## Main results

* {forward}`TauCeti.weylDimension_weightOfShape_mul_prod_hookLength`: *the hook-content formula*, in
  division-free form over $`\mathbb{N}`.
* {forward}`TauCeti.weylDimension_weightOfShape_eq_prod_div`: its quotient form over $`\mathbb{Q}`.
* {forward}`TauCeti.weylDimension_eq_prod_detShiftShape_div_hookLength`: the quotient form for an
  arbitrary dominant weight, whose cells are those of its polynomial part
  {name}`TauCeti.DominantWeight.detShiftShape`. The Weyl dimension is unchanged by a determinant
  twist, and so is each factor, the content and the hook length being read off the same diagram.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Theorem 6.3 and
  Exercise 6.4, where the hook-content formula is stated for $`\operatorname{GL} n`.
* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 3, Example 4.
-/

public section

namespace TauCeti

-- `_root_.Nat` rather than `Nat`: inside `namespace TauCeti` the latter is ambiguous, `TauCeti.Nat`
-- being a namespace of this repository too.
open Finset _root_.Nat

variable {n i : ℕ} {μ : YoungDiagram}

/-! ### The product of the contents -/

/-- The factorials $`(n - 1 - i)!` left over by the content products of the rows are
$`0!, 1!, \ldots, (n-1)!`, whose product is the superfactorial. -/
private theorem prod_range_factorial_sub (n : ℕ) :
    ∏ i ∈ range n, (n - 1 - i)! = (n - 1).superFactorial := by
  rw [Finset.prod_range_reflect (fun i => i !) n]
  cases n with
  | zero => simp
  | succ m => exact Nat.prod_range_succ_factorial m

/-- *The content product.* For a Young diagram with at most {lean}`n` rows, the product of the
contents $`n + j - i` of its cells, times the superfactorial {lean}`sf (n - 1)`, is the product of
the factorials of its beta-numbers. -/
private theorem prod_cells_mul_superFactorial (hμ : μ.colLen 0 ≤ n) :
    (∏ c ∈ μ.cells, (n + c.2 - c.1)) * (n - 1).superFactorial
      = ∏ i ∈ range n, (μ.betaNumber n i)! := by
  have := YoungDiagram.prod_cells_apply_add_sub_mul_prod_range_eq_prod_range_betaNumber μ hμ id
  simp only [id, prod_range_add_one_eq_factorial] at this
  rwa [← prod_range_factorial_sub]

/-! ### The numerator of the Weyl dimension formula -/

/-- *The Weyl numerator in beta-numbers.* The differences of the beta-numbers of {lean}`μ` are the
differences of the shifted row lengths $`\lambda_i - i`, the two shifts differing by the constant
$`n - 1`, so the Vandermonde-style product of the former is the numerator of the Weyl dimension
formula at the weight {lean}`μ` determines. -/
private theorem prod_betaNumber_sub_eq_weylDimensionNumerator (n : ℕ) (μ : YoungDiagram) :
    (∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n,
        ((μ.betaNumber n i : ℤ) - (μ.betaNumber n j : ℤ)))
      = weylDimensionNumerator (weightOfShape n μ) := by
  rw [weylDimensionNumerator_eq_prod_prod, ← Fin.prod_prod_Ioi_eq_prod_range_prod_Ico n
    fun i j => (μ.betaNumber n i : ℤ) - (μ.betaNumber n j : ℤ)]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
  have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
  have _ : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti _ _ hij.le
  simp only [YoungDiagram.betaNumber_def, weightOfShape_apply]
  omega

/-! ### The hook-content formula -/

/-- *The hook-content formula*, in division-free form: for a Young diagram {lean}`μ` with at most
{lean}`n` rows, the Weyl dimension of the weight it determines, times the product of the hook
lengths of {lean}`μ`, is the product over the cells of {lean}`μ` of {lean}`n` plus the content
$`j - i`. -/
theorem weylDimension_weightOfShape_mul_prod_hookLength (hμ : μ.colLen 0 ≤ n) :
    weylDimension (weightOfShape n μ) * ∏ c ∈ μ.cells, μ.hookLength c
      = ∏ c ∈ μ.cells, (n + c.2 - c.1) := by
  have hnum : weylDimension (weightOfShape n μ) * (n - 1).superFactorial
      = ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n, (μ.betaNumber n i - μ.betaNumber n j) := by
    have := (weylDimension_mul_superFactorial (weightOfShape n μ)).trans
      ((YoungDiagram.cast_prod_betaNumber_sub μ n).trans
        (prod_betaNumber_sub_eq_weylDimensionNumerator n μ)).symm
    exact_mod_cast this
  have hsf : 0 < (n - 1).superFactorial := Nat.superFactorial_pos (n - 1)
  refine Nat.eq_of_mul_eq_mul_right hsf ?_
  calc weylDimension (weightOfShape n μ) * (∏ c ∈ μ.cells, μ.hookLength c)
        * (n - 1).superFactorial
      = (∏ c ∈ μ.cells, μ.hookLength c)
          * (weylDimension (weightOfShape n μ) * (n - 1).superFactorial) := by ring
    _ = (∏ c ∈ μ.cells, μ.hookLength c)
          * ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n, (μ.betaNumber n i - μ.betaNumber n j) := by
        rw [hnum]
    _ = ∏ i ∈ range n, (μ.betaNumber n i)! :=
        YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial μ hμ
    _ = (∏ c ∈ μ.cells, (n + c.2 - c.1)) * (n - 1).superFactorial :=
        (prod_cells_mul_superFactorial hμ).symm

/-- *The hook-content formula*, in its quotient form over $`\mathbb{Q}`: for a Young diagram
{lean}`μ` with at most {lean}`n` rows, the Weyl dimension of the weight it determines is the product
over the cells of {lean}`μ` of $`(n + j - i) / \operatorname{hookLength}(\mu, (i, j))`. -/
theorem weylDimension_weightOfShape_eq_prod_div (hμ : μ.colLen 0 ≤ n) :
    (weylDimension (weightOfShape n μ) : ℚ)
      = ∏ c ∈ μ.cells, (((n : ℚ) + c.2 - c.1) / μ.hookLength c) := by
  have hhook : (∏ c ∈ μ.cells, (μ.hookLength c : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ => by
      exact_mod_cast (μ.hookLength_pos c).ne'
  rw [Finset.prod_div_distrib, eq_div_iff hhook, ← Nat.cast_prod, ← Nat.cast_mul,
    weylDimension_weightOfShape_mul_prod_hookLength hμ, Nat.cast_prod]
  refine Finset.prod_congr rfl fun c hc => ?_
  have hc' : c.1 < n :=
    ((YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells c).mp hc)).trans_le
      ((μ.colLen_anti 0 c.2 c.2.zero_le).trans hμ))
  have : c.1 ≤ n + c.2 := by omega
  push_cast [Nat.cast_sub this]
  ring

/-- *The hook-content formula for an arbitrary dominant weight.* Every dominant weight of
$`\operatorname{GL} n` is a determinant twist of a polynomial one, whose Young diagram is
{name}`TauCeti.DominantWeight.detShiftShape`; the twist changes neither the Weyl dimension nor the
diagram, so the hook-content formula holds for every weight, read on that diagram. -/
theorem weylDimension_eq_prod_detShiftShape_div_hookLength (l : DominantWeight n) :
    (weylDimension l : ℚ)
      = ∏ c ∈ l.detShiftShape.cells,
          (((n : ℚ) + c.2 - c.1) / l.detShiftShape.hookLength c) := by
  rw [← weylDimension_weightOfShape_eq_prod_div l.colLen_zero_detShiftShape_le,
    DominantWeight.weightOfShape_detShiftShape, weylDimension_shift]

end TauCeti
