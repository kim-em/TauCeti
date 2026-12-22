/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.UpperRightBlock.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.DiagonalBlocks
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic raising operators from leading principal minors

Let $`a` and $`b` be finite linearly ordered index types and $`n = a \oplus b`. The upper right
block $`\mathfrak{p}^+ =` {name}`TauCeti.upperRightBlockSubalgebra` applied to $`R`, $`n`, $`n` of
$`gl (n \oplus n) R` is the holomorphic tangent space of the unitary group $`U(n, n)`; it is
abelian, so its enveloping algebra $`U(\mathfrak{p}^+)` is its symmetric algebra, the polynomial
algebra on the matrix units $`E_{ij}` of $`\mathfrak{p}^+ \cong \operatorname{Matrix}(n, n, R)`
({name}`TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv` for the basis
{name}`TauCeti.upperRightBlockBasis`). Under this identification a polynomial on $`n \times n`
matrices becomes an element of $`U(\mathfrak{p}^+)`: a holomorphic differential operator, acting by
right differentiation on functions on the group.

For partitions $`r_1 \ge \cdots \ge r_a` and $`s_1 \ge \cdots \ge s_b`, Eischen, Harris, Li and
Skinner apply the operator attached to the product of leading principal minors of the two diagonal
blocks of $`n \times n`,

$`p_{r,s} = \prod_i \Delta_i^{r_i - r_{i+1}} \prod_j {\Delta'_j}^{s_j - s_{j+1}}`

({name}`TauCeti.diagonalBlocksLeadingMinorProd` with exponents {name}`TauCeti.leadingMinorExponent`
applied to $`r` and {name}`TauCeti.leadingMinorExponent` applied to $`s`; the minors $`\Delta'_j`
are leading for the chosen order on $`b`, so the trailing minors of the lower right block are those
of the dual order), to the scalar holomorphic generator of a holomorphic discrete series of
$`U(n, n)`, to reach the highest weight vectors of its branching to $`U(a, b) \times U(b, a)`. This
file defines that operator, {forward_lean}`TauCeti.leadingMinorRaisingOperator R r s`, and proves
its algebraic properties: its symbol is $`p_{r,s}`, it is multiplicative in the partitions, and
it has PBW degree exactly $`\sum_i r_i + \sum_j s_j`. The symbol has integer coefficients
({name}`TauCeti.map_diagonalBlocksLeadingMinorProd`): it is the image of the polynomial over
$`\mathbb{Z}`, so the operator is defined uniformly over every commutative coefficient ring.

## Main definitions

* {forward}`TauCeti.leadingMinorRaisingOperator` applied to $`R`, $`r` and $`s`: the element of the
  enveloping algebra of the upper right block attached to the product of leading principal minors of
  the two diagonal blocks.

## Main results

* {forward}`TauCeti.mvPolynomialEquiv_symm_leadingMinorRaisingOperator`: its symbol is the product
  of leading principal minors $`p_{r,s}`, so the operator and its symbol determine each other.
* {forward}`TauCeti.leadingMinorRaisingOperator_zero` and
  {forward}`TauCeti.leadingMinorRaisingOperator_add`: it is $`1` for the zero partitions and
  multiplicative in the partitions.
* {forward}`TauCeti.leadingMinorRaisingOperator_mem_pbwFiltration` and
  {forward}`TauCeti.leadingMinorRaisingOperator_notMem_pbwFiltrationPrevious`: its PBW degree is
  exactly the sum of all the parts of $`r` and $`s`.
* {forward}`TauCeti.leadingMinorRaisingOperator_one_zero`: for the partition of $`a` with all parts
  $`1` and the zero partition of $`b` it is the determinant of the generators in the upper left
  block.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, _p-adic L-functions for unitary groups_,
  Forum Math. Pi 8 (2020), §§4.4.5–4.4.9, (98)–(100).
-/

public section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommRing R] {a b : Type*} [Fintype a] [LinearOrder a] [Fintype b]
  [LinearOrder b]

/-- The *algebraic raising operator* attached to partitions {lean}`r` of {lean}`a` and {lean}`s` of
{lean}`b`: the element of the enveloping algebra of the upper right block $`\mathfrak{p}^+ \cong`
{lean}`Matrix (a ⊕ b) (a ⊕ b) R` of $`gl ((a \oplus b) \oplus (a \oplus b)) R` whose symbol, under
the identification of $`U(\mathfrak{p}^+)` with polynomials in the matrix units, is the product of
leading principal minors of the two diagonal blocks
$`\prod_i \Delta_i^{r_i - r_{i+1}} \prod_j {\Delta'_j}^{s_j - s_{j+1}}`. -/
noncomputable def leadingMinorRaisingOperator (r : a → ℕ) (s : b → ℕ) :
    _root_.UniversalEnvelopingAlgebra R (upperRightBlockSubalgebra R (a ⊕ b) (a ⊕ b)) :=
  UniversalEnvelopingAlgebra.mvPolynomialEquiv R _ (upperRightBlockBasis R (a ⊕ b) (a ⊕ b))
    (diagonalBlocksLeadingMinorProd R (leadingMinorExponent r) (leadingMinorExponent s))

/-- The defining formula of {name}`TauCeti.leadingMinorRaisingOperator`. -/
theorem leadingMinorRaisingOperator_def (r : a → ℕ) (s : b → ℕ) :
    leadingMinorRaisingOperator R r s =
      UniversalEnvelopingAlgebra.mvPolynomialEquiv R _ (upperRightBlockBasis R (a ⊕ b) (a ⊕ b))
        (diagonalBlocksLeadingMinorProd R (leadingMinorExponent r) (leadingMinorExponent s)) :=
  (rfl)

variable {R}

/-- *The symbol of the raising operator is the product of leading principal minors* of the two
diagonal blocks: under the identification of the enveloping algebra of the upper right block with
polynomials in the matrix units, the operator for the partitions {lean}`r` and {lean}`s` corresponds
to $`\prod_i \Delta_i^{r_i - r_{i+1}} \prod_j {\Delta'_j}^{s_j - s_{j+1}}`. -/
@[simp]
theorem mvPolynomialEquiv_symm_leadingMinorRaisingOperator (r : a → ℕ) (s : b → ℕ) :
    (UniversalEnvelopingAlgebra.mvPolynomialEquiv R _
        (upperRightBlockBasis R (a ⊕ b) (a ⊕ b))).symm (leadingMinorRaisingOperator R r s) =
      diagonalBlocksLeadingMinorProd R (leadingMinorExponent r) (leadingMinorExponent s) := by
  rw [leadingMinorRaisingOperator_def, AlgEquiv.symm_apply_apply]

/-- For the zero partitions the raising operator is the identity. -/
@[simp]
theorem leadingMinorRaisingOperator_zero :
    leadingMinorRaisingOperator R (0 : a → ℕ) (0 : b → ℕ) = 1 := by
  rw [leadingMinorRaisingOperator_def, leadingMinorExponent_zero, leadingMinorExponent_zero,
    diagonalBlocksLeadingMinorProd_zero, map_one]

/-- *The raising operators are multiplicative in the partitions*: the operator for the sums
$`r + r'` and $`s + s'` of partitions is the product of the operators for $`r, s` and for $`r', s'`.
-/
theorem leadingMinorRaisingOperator_add {r r' : a → ℕ} {s s' : b → ℕ} (hr : Antitone r)
    (hr' : Antitone r') (hs : Antitone s) (hs' : Antitone s') :
    leadingMinorRaisingOperator R (r + r') (s + s') =
      leadingMinorRaisingOperator R r s * leadingMinorRaisingOperator R r' s' := by
  rw [leadingMinorRaisingOperator_def, leadingMinorExponent_add hr hr',
    leadingMinorExponent_add hs hs', diagonalBlocksLeadingMinorProd_add, map_mul,
    ← leadingMinorRaisingOperator_def, ← leadingMinorRaisingOperator_def]

/-- The raising operator for partitions {lean}`r` and {lean}`s` has PBW filtration degree at most
the sum of all their parts. -/
theorem leadingMinorRaisingOperator_mem_pbwFiltration {r : a → ℕ} {s : b → ℕ} (hr : Antitone r)
    (hs : Antitone s) :
    leadingMinorRaisingOperator R r s ∈
      UniversalEnvelopingAlgebra.pbwFiltration R (upperRightBlockSubalgebra R (a ⊕ b) (a ⊕ b))
        (∑ i, r i + ∑ j, s j) :=
  UniversalEnvelopingAlgebra.mvPolynomialEquiv_mem_pbwFiltration R _ _
    (isHomogeneous_diagonalBlocksLeadingMinorProd_leadingMinorExponent hr hs)

/-- *The raising operator for partitions {lean}`r` and {lean}`s` has PBW degree exactly the sum of
all their parts*: over a nontrivial ring it does not lie in the preceding step of the PBW
filtration. -/
theorem leadingMinorRaisingOperator_notMem_pbwFiltrationPrevious [Nontrivial R] {r : a → ℕ}
    {s : b → ℕ} (hr : Antitone r) (hs : Antitone s) :
    leadingMinorRaisingOperator R r s ∉
      UniversalEnvelopingAlgebra.pbwFiltrationPrevious R
        (upperRightBlockSubalgebra R (a ⊕ b) (a ⊕ b)) (∑ i, r i + ∑ j, s j) := by
  rw [leadingMinorRaisingOperator_def,
    UniversalEnvelopingAlgebra.mvPolynomialEquiv_mem_pbwFiltrationPrevious_iff R _ _
      (isHomogeneous_diagonalBlocksLeadingMinorProd_leadingMinorExponent hr hs)]
  exact diagonalBlocksLeadingMinorProd_ne_zero _ _

/-- For the partition of {lean}`a` with all parts $`1` and the zero partition of {lean}`b`, the
raising operator is the determinant of the canonical generators $`\iota E_{ij}`, for $`i, j : a`, of
the upper left $`a \times a` block of $`\mathfrak{p}^+`. -/
theorem leadingMinorRaisingOperator_one_zero :
    leadingMinorRaisingOperator R (1 : a → ℕ) (0 : b → ℕ) =
      (Matrix.of fun i j : a ↦ _root_.UniversalEnvelopingAlgebra.ι R
        (upperRightBlockBasis R (a ⊕ b) (a ⊕ b) (Sum.inl i, Sum.inl j))).det := by
  rw [leadingMinorRaisingOperator_def,
    diagonalBlocksLeadingMinorProd_leadingMinorExponent_one_zero, AlgHom.map_det,
    AlgEquiv.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

end TauCeti
