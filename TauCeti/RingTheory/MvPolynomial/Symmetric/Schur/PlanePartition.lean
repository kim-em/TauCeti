/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.Combinatorics.Young.Rect.PlanePartition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HookContent
import scripts.DocRoles

set_option doc.verso true

/-!
# The generating function of plane partitions in a box and MacMahon's formula

The plane partitions in the $`a \times b \times c` box correspond to the semistandard tableaux of
the rectangular shape {forward_lean}`YoungDiagram.rect a b` in the alphabet
$`\{0, \ldots, a + c - 1\}` ({name}`TauCeti.BoundedSSYT.planePartitionEquiv`), and the entries of
the tableau of $`\pi` add up to $`|\pi| + \sum_{(i, j) \in \operatorname{rect}(a, b)} i`. The Schur
polynomial of the rectangle evaluated at $`x_i = q^i` is the generating function of these tableaux
by the sum of their entries ({name}`TauCeti.aeval_pow_diagramSchurPoly`), so it is
$`q^{\sum_{(i, j)} i}` times the generating function $`\sum_\pi q^{|\pi|}` of the plane partitions
by size.

The hook-content formula ({name}`TauCeti.aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength`)
computes the same principal specialization in terms of the hook lengths and contents of the
rectangle. The cell $`(i, j)` of $`\operatorname{rect}(a, b)` has hook length
$`(a - 1 - i) + (b - 1 - j) + 1` and contributes $`[a + c + j - i]_q` on the content side. The half
turn $`i \mapsto a - 1 - i`, $`j \mapsto b - 1 - j` turns the hook-length side into a product of
$`[i + j + 1]_q` ({name}`YoungDiagram.prod_hookLength_rect`), and the row reflection
$`i \mapsto a - 1 - i` alone turns the content side into a product of $`[i + j + c + 1]_q`
({name}`YoungDiagram.prod_cells_rect_apply_add_sub`). Cancelling the power of $`q` common to both
descriptions, which is possible in the polynomial semiring $`\mathbb{N}[q]` where $`q^k` is a
regular element, gives *MacMahon's box formula*

$`\left(\sum_\pi q^{|\pi|}\right) \cdot \prod_{i < a} \prod_{j < b} [i + j + 1]_q = \prod_{i < a} \prod_{j < b} [i + j + c + 1]_q`,

and evaluating at $`q` transports it to every commutative semiring. At $`q = 1` it counts the plane
partitions in the box: for $`a = b = c = 2` there are
$`(3 \cdot 4 \cdot 4 \cdot 5) / (1 \cdot 2 \cdot 2 \cdot 3) = 20`.

## Main results

* {forward}`TauCeti.aeval_pow_diagramSchurPoly_rect`: for every element $`q` of a commutative
  $`R`-algebra,
  $`s_{\operatorname{rect}(a, b)}(1, q, \ldots, q^{a+c-1}) = q^{\sum_{(i, j) \in \operatorname{rect}(a, b)} i} \cdot \sum_\pi q^{|\pi|}`,
  the sum over the plane partitions in the $`a \times b \times c` box.
* {forward}`TauCeti.sum_planePartition_mul_prod`: MacMahon's box formula, with the denominators
  cleared, at every element $`q` of every commutative semiring.
* {forward}`TauCeti.card_planePartition_mul_prod`: its value at $`q = 1`, the number of plane
  partitions in the box times $`\prod_{i < a} \prod_{j < b} (i + j + 1)` is
  $`\prod_{i < a} \prod_{j < b} (i + j + c + 1)`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Examples.
* R. P. Stanley, _Enumerative Combinatorics_, Vol. 2, Sections 7.20 and 7.21.
-/

public section

open Finset MvPolynomial

namespace TauCeti

open QCrys

/-- *The principal specialization of the Schur polynomial of a rectangle is, up to a power of
{lean}`q`, the generating function of plane partitions in a box.* At $`x_i = q^i`, the Schur
polynomial of the rectangle {lean}`YoungDiagram.rect a b` in $`a + c` variables is
$`q^{\sum_{(i, j) \in \operatorname{rect}(a, b)} i}` times $`\sum_\pi q^{|\pi|}`, the sum over the
plane partitions $`\pi` in the $`a \times b \times c` box of {lean}`q` to the power of their size.
-/
theorem aeval_pow_diagramSchurPoly_rect {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (a b c : ℕ) (q : A) :
    aeval (fun i : Fin (a + c) => q ^ (i : ℕ)) (diagramSchurPoly (a + c) R (YoungDiagram.rect a b))
      = q ^ (∑ x ∈ (YoungDiagram.rect a b).cells, x.1) *
          ∑ π : PlanePartition a b c, q ^ ∑ p, (π.val p : ℕ) := by
  rw [aeval_pow_diagramSchurPoly, ← (BoundedSSYT.planePartitionEquiv a b c).sum_comp, mul_sum]
  exact sum_congr rfl fun π _ => by
    rw [BoundedSSYT.sum_planePartitionEquiv_entry, pow_add, mul_comm]

/-- *MacMahon's box formula in $`\mathbb{N}[q]`*, at the variable $`q = X`; the general statement
{forward}`TauCeti.sum_planePartition_mul_prod` is its image under evaluation. -/
private theorem sum_X_pow_planePartition_mul_prod (a b c : ℕ) :
    (∑ π : PlanePartition a b c, (Polynomial.X : Polynomial ℕ) ^ ∑ p, (π.val p : ℕ)) *
        ∏ i ∈ range a, ∏ j ∈ range b, qInteger Polynomial.X (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, qInteger (Polynomial.X : Polynomial ℕ) (i + j + c + 1) := by
  have h := aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength (R := ℕ) (a + c)
    (YoungDiagram.rect a b) (Polynomial.X : Polynomial ℕ)
  rw [aeval_pow_diagramSchurPoly_rect, YoungDiagram.prod_hookLength_rect,
    YoungDiagram.prod_cells_rect_apply_add_sub, mul_assoc] at h
  -- both sides carry the factor `X ^ (∑_((i, j) ∈ rect a b) i)`, a regular element of `ℕ[X]`
  exact (Polynomial.isRegular_X_pow _).left h

/-- *MacMahon's box formula.* The generating function $`\sum_\pi q^{|\pi|}` of the plane partitions
$`\pi` in the $`a \times b \times c` box by their size $`|\pi| = \sum_p \pi p` satisfies
$`\left(\sum_\pi q^{|\pi|}\right) \cdot \prod_{i < a} \prod_{j < b} [i + j + 1]_q = \prod_{i < a} \prod_{j < b} [i + j + c + 1]_q`,
where $`[m]_q = 1 + q + \cdots + q^{m - 1}` is the {lean}`q`-integer. This is MacMahon's product
$`\prod_{i < a} \prod_{j < b} [i + j + c + 1]_q / [i + j + 1]_q` with the denominators cleared, and
it holds at every element {lean}`q` of every commutative semiring. -/
theorem sum_planePartition_mul_prod {A : Type*} [CommSemiring A] (a b c : ℕ) (q : A) :
    (∑ π : PlanePartition a b c, q ^ ∑ p, (π.val p : ℕ)) *
        ∏ i ∈ range a, ∏ j ∈ range b, qInteger q (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, qInteger q (i + j + c + 1) := by
  simpa only [map_mul, map_sum, map_prod, map_pow, map_qInteger, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval q) (sum_X_pow_planePartition_mul_prod a b c)

/-- *The number of plane partitions in a box*, MacMahon's box formula at $`q = 1`: the number of
plane partitions in the $`a \times b \times c` box, times
$`\prod_{i < a} \prod_{j < b} (i + j + 1)`, is $`\prod_{i < a} \prod_{j < b} (i + j + c + 1)`. -/
theorem card_planePartition_mul_prod (a b c : ℕ) :
    Fintype.card (PlanePartition a b c) * ∏ i ∈ range a, ∏ j ∈ range b, (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, (i + j + c + 1) := by
  simpa using sum_planePartition_mul_prod a b c (1 : ℕ)

end TauCeti
