/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.MarginMatrix
public import TauCeti.Combinatorics.Young.Partitions
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices of natural numbers with partition margins

For partitions $`\mu` and $`\nu` of $`n`, the number $`N_{\mu\nu}` of matrices of natural numbers
with one row for each part of $`\mu` and one column for each part of $`\nu`, whose row sums are the
parts of $`\mu` and whose column sums are the parts of $`\nu`, both read in decreasing order, is
{forward_lean}`Nat.Partition.natMatrixCount μ ν`. It is the transition matrix from the products
$`h_{\mu}` of complete homogeneous symmetric functions to the monomial symmetric functions,
$`h_{\mu} = \sum_{\nu} N_{\mu\nu} m_{\nu}`
({name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial")}`TauCeti.hsymmPart_eq_sum_natMatrixCount_smul_msymm`),
the row of a matrix recording the monomial taken from each factor $`h_{\mu_i}`.

Transposing a matrix exchanges its margins, so $`N_{\mu\nu} = N_{\nu\mu}`, and $`N_{\mu\nu}` is
never zero: a matrix of natural numbers with prescribed row and column sums exists as soon as the
two totals agree ({name}`TauCeti.marginMatrices_nonempty_iff`).

## Main definitions

* {forward_lean}`Nat.Partition.natMatrixCount μ ν`: the number $`N_{\mu\nu}` of matrices of natural
  numbers with row sums the parts of $`\mu` and column sums the parts of $`\nu`.

## Main results

* {forward}`Nat.Partition.natMatrixCount_eq_card`: the count is the cardinality of the finite set
  {name}`TauCeti.marginMatrices` of matrices with these row and column sums.
* {forward}`Nat.Partition.natMatrixCount_comm`: $`N_{\mu\nu} = N_{\nu\mu}`.
* {forward}`Nat.Partition.natMatrixCount_pos`: $`0 < N_{\mu\nu}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 6: the transition matrix from the $`h_{\mu}` to the $`m_{\nu}` counts matrices of natural
  numbers with prescribed margins, and is symmetric.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Proposition 7.5.1.
-/

public section

open Finset TauCeti

namespace Nat.Partition

open YoungDiagram (ofPartition)

variable {n : ℕ}

/-- The number $`N_{\mu\nu}` of *matrices of natural numbers with margins {lean}`μ` and {lean}`ν`*:
matrices with one row for each part of {lean}`μ` and one column for each part of {lean}`ν`, whose
row sums are the parts of {lean}`μ` and whose column sums are the parts of {lean}`ν`, both in
decreasing order. It is the coefficient of the monomial symmetric polynomial $`m_{\nu}` in the
product $`h_{\mu}` of complete homogeneous symmetric polynomials. -/
noncomputable def natMatrixCount (μ ν : n.Partition) : ℕ :=
  Nat.card {A : Matrix (Fin μ.parts.card) (Fin ν.parts.card) ℕ //
    A.HasMarginals (fun i => (ofPartition μ).rowLen i) fun j => (ofPartition ν).rowLen j}

/-- $`N_{\mu\nu}` counts the matrices of natural numbers with row sums the parts of {lean}`μ` and
column sums the parts of {lean}`ν`. -/
theorem natMatrixCount_def (μ ν : n.Partition) :
    natMatrixCount μ ν = Nat.card {A : Matrix (Fin μ.parts.card) (Fin ν.parts.card) ℕ //
      A.HasMarginals (fun i => (ofPartition μ).rowLen i) fun j => (ofPartition ν).rowLen j} :=
  (rfl)

/-- *$`N_{\mu\nu}` as the cardinality of a finite set*, that of the matrices with row sums the parts
of {lean}`μ` and column sums the parts of {lean}`ν`. -/
theorem natMatrixCount_eq_card (μ ν : n.Partition) :
    natMatrixCount μ ν = #(marginMatrices (fun i : Fin μ.parts.card => (ofPartition μ).rowLen i)
      fun j : Fin ν.parts.card => (ofPartition ν).rowLen j) := by
  rw [natMatrixCount_def, card_marginMatrices]

/-- *$`N_{\mu\nu}` is symmetric*: transposing a matrix exchanges its row and column sums. -/
theorem natMatrixCount_comm (μ ν : n.Partition) : natMatrixCount μ ν = natMatrixCount ν μ := by
  rw [natMatrixCount_eq_card, natMatrixCount_eq_card, card_marginMatrices_comm]

/-- *$`N_{\mu\nu}` is positive*: a matrix of natural numbers with row sums the parts of {lean}`μ`
and column sums the parts of {lean}`ν` exists, since both margins sum to {lean}`n`. -/
theorem natMatrixCount_pos (μ ν : n.Partition) : 0 < natMatrixCount μ ν := by
  rw [natMatrixCount_eq_card, Finset.card_pos, marginMatrices_nonempty_iff,
    YoungDiagram.sum_fin_rowLen_ofPartition, YoungDiagram.sum_fin_rowLen_ofPartition]

end Nat.Partition
