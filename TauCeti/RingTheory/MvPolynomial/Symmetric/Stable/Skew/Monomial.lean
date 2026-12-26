/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
import scripts.DocRoles

set_option doc.verso true

/-!
# The monomial expansion of skew Schur functions

The coordinate of the skew Schur function $`s_{\lambda/\mu}` at the monomial symmetric function
$`m_{\nu}` is the skew Kostka number $`K_{\lambda/\mu, \nu}`, the number of semistandard tableaux of
shape $`\lambda/\mu` and content $`\nu` ({name}`TauCeti.skewKostkaNumber`), so that
$`s_{\lambda/\mu} = \sum_{\nu} K_{\lambda/\mu, \nu} m_{\nu}` over the partitions $`\nu` of
$`|\lambda| - |\mu|`. On straight shapes this is the expansion of the Schur functions in the Kostka
numbers, {name}`TauCeti.stableSchur_eq_sum_kostkaNumber_smul_stableMsymm`. In particular the
monomial coordinates of a skew Schur function are natural numbers.

The monomial coordinate of a symmetric function at $`\nu` is the coefficient of
$`x_0^{\nu_0} x_1^{\nu_1} \cdots` in its specialization to as many variables as $`\nu` has parts
({name}`TauCeti.SymmetricFunction.monomialBasis_repr_eq_coeff_specialization`), the specialization
of $`s_{\lambda/\mu}` is the skew Schur polynomial
({name}`TauCeti.SymmetricFunction.specialization_skewSchur`), and the coefficients of the skew Schur
polynomial are skew Kostka numbers ({name}`TauCeti.coeff_skewSchurPoly_eq_skewKostkaNumber`).

## Main results

* {forward}`TauCeti.SymmetricFunction.monomialBasis_repr_skewSchur`: the coordinate of
  $`s_{\lambda/\mu}` at $`m_{\nu}` is $`K_{\lambda/\mu, \nu}`, for partitions $`\nu` of every
  degree.
* {forward}`TauCeti.SymmetricFunction.stableMsymmBasis_repr_skewSchur_apply`: the same for the
  homogeneous components of $`s_{\lambda/\mu}`.
* {forward}`TauCeti.SymmetricFunction.skewSchur_eq_sum_skewKostkaNumber_smul_stableMsymm`: for
  $`n + |\mu| = |\lambda|`, $`s_{\lambda/\mu} = \sum_{\nu} K_{\lambda/\mu, \nu} m_{\nu}` over the
  partitions $`\nu` of $`n`.

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, second edition, Chapter I, Section 5,
  (5.12): $`s_{\lambda/\mu}` as the sum of the monomials of the tableaux of shape $`\lambda/\mu`.
* R. P. Stanley, _Enumerative Combinatorics, Volume 2_, Cambridge University Press (1999),
  Section 7.10: the skew Kostka numbers as the monomial coordinates of $`s_{\lambda/\mu}`.
-/

public section

open DirectSum YoungDiagram

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- *The monomial coordinates of a skew Schur function are skew Kostka numbers*: the coordinate of
$`s_{\lambda/\mu}` at the monomial symmetric function $`m_{\nu}` is the number of semistandard
tableaux of shape $`\lambda/\mu` and content {lean}`ν`. This holds for partitions {lean}`ν` of every
degree: both sides vanish unless the degree of {lean}`ν` is $`|\lambda| - |\mu|`.

Not a {tactic}`simp` lemma: {tactic}`simp` rewrites the left side by
{name}`TauCeti.SymmetricFunction.monomialBasis_repr_apply` and closes the goal with
{forward}`TauCeti.SymmetricFunction.stableMsymmBasis_repr_skewSchur_apply`. -/
theorem monomialBasis_repr_skewSchur (inner outer : YoungDiagram) (ν : Σ n : ℕ, n.Partition) :
    (monomialBasis R).repr (skewSchur R inner outer) ν =
      (skewKostkaNumber inner outer (ofPartition ν.2).rowLen : R) := by
  rw [monomialBasis_repr_eq_coeff_specialization _ ν le_rfl, specialization_skewSchur,
    coeff_skewSchurPoly_eq_skewKostkaNumber,
    mapDomain_rowLenWeight (colLen_zero_ofPartition ν.2).le]

/-- *The monomial coordinates of a homogeneous component of a skew Schur function*: the coordinate
of the degree-{lean}`n` component of $`s_{\lambda/\mu}` at $`m_{\nu}`, for a partition {lean}`ν` of
{lean}`n`, is the number of semistandard tableaux of shape $`\lambda/\mu` and content {lean}`ν`. -/
@[simp]
theorem stableMsymmBasis_repr_skewSchur_apply (inner outer : YoungDiagram) {n : ℕ}
    (ν : n.Partition) :
    (stableMsymmBasis R n).repr (skewSchur R inner outer n) ν =
      (skewKostkaNumber inner outer (ofPartition ν).rowLen : R) := by
  rw [← monomialBasis_repr_skewSchur inner outer ⟨n, ν⟩, monomialBasis_repr_apply]

/-- *The monomial expansion of a skew Schur function*: if $`n + |\mu| = |\lambda|`, then
$`s_{\lambda/\mu} = \sum_{\nu} K_{\lambda/\mu, \nu} m_{\nu}`, the sum running over the partitions
$`\nu` of {lean}`n`, with the skew Kostka numbers $`K_{\lambda/\mu, \nu}` counting the semistandard
tableaux of shape $`\lambda/\mu` and content $`\nu`. -/
theorem skewSchur_eq_sum_skewKostkaNumber_smul_stableMsymm {inner outer : YoungDiagram} {n : ℕ}
    (h : n + inner.card = outer.card) :
    skewSchur R inner outer =
      ∑ ν : n.Partition, (skewKostkaNumber inner outer (ofPartition ν).rowLen : R) •
        of _ n (stableMsymm R ν) := by
  rw [← of_skewSchur_apply h, ← (stableMsymmBasis R n).sum_repr (skewSchur R inner outer n)]
  simp only [← lof_eq_of R, map_sum, map_smul, stableMsymmBasis_repr_skewSchur_apply,
    stableMsymmBasis_apply]

end TauCeti.SymmetricFunction
