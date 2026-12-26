/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.MergeCount
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.Combinatorics.Young.Partitions
import scripts.DocRoles

set_option doc.verso true

/-!
# The monomial expansion of the power sums

Expanding a product of power sums $`\prod_i p_{a_i} = \prod_i \left(\sum_k x_k^{a_i}\right)` chooses
a letter $`\varphi i` of the alphabet for each factor, so the coefficient of $`x^d` counts the maps
$`\varphi` whose fibre over each letter $`k` has total weight $`d(k)`
({forward}`TauCeti.coeff_prod_psum`). For the power-sum product
$`p_{\mu} = p_{\mu_0} p_{\mu_1} \cdots` of a partition, and the sorted monomial
$`x_0^{\nu_0} x_1^{\nu_1} \cdots` of a second partition $`\nu`, these maps are the ways of merging
the parts of $`\mu` into the parts of $`\nu`, counted by
{forward_lean}`Nat.Partition.mergeCount μ ν`. Hence

$`p_{\mu} = \sum_{\nu} \operatorname{mergeCount}(\mu, \nu) \cdot m_{\nu}`

in every finite alphabet ({forward}`TauCeti.psumPart_eq_sum_mergeCount_smul_msymm`): this is the
transition matrix $`L(p, m)` from the power sums to the monomial symmetric polynomials. It is
triangular for dominance ({name}`Nat.Partition.dominates_of_mergeCount_ne_zero`), with diagonal
entries $`\prod_j m_j(\mu)!` ({name}`Nat.Partition.mergeCount_self`).

## Main results

* {forward}`TauCeti.coeff_prod_psum`: the coefficients of a product of power sums count maps with
  prescribed fibre weights.
* {forward}`TauCeti.coeff_psumPart_eq_mergeCount`: the coefficient of $`p_{\mu}` at a monomial of
  degree $`n` is the number of merges of $`\mu` into the partition of the exponents of that
  monomial.
* {forward}`TauCeti.psumPart_eq_sum_mergeCount_smul_msymm`:
  *$`p_{\mu} = \sum_{\nu} \operatorname{mergeCount}(\mu, \nu) \cdot m_{\nu}`*.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 6, the matrix $`L(p, m)`.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Proposition 7.7.1.
-/

public section

open Finset MvPolynomial YoungDiagram Nat.Partition

namespace TauCeti

variable {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R] {n : ℕ}

/-- *Expanding a product of power sums*:
$`\prod_i p_{a_i} = \sum_{\varphi} \prod_i x_{\varphi i}^{a_i}`, one letter $`\varphi i` of the
alphabet being chosen for each factor. -/
theorem prod_psum_eq_sum_monomial {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) :
    ∏ i, psum σ R (a i) = ∑ φ : ι → σ, monomial (∑ i, Finsupp.single (φ i) (a i)) 1 := by
  simp only [psum, X_pow_eq_monomial, Fintype.prod_sum, monomial_sum_one]

/-- *The coefficients of a product of power sums*: the coefficient of $`x^d` in $`\prod_i p_{a_i}`
is the number of maps $`\varphi` from the factors to the alphabet such that, over each letter $`k`,
the factors $`i` with $`\varphi i = k` have total weight $`\sum a_i = d(k)`. -/
theorem coeff_prod_psum [DecidableEq σ] {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (d : σ →₀ ℕ) :
    (∏ i, psum σ R (a i)).coeff d = #{φ : ι → σ | ∀ k, ∑ i with φ i = k, a i = d k} := by
  rw [prod_psum_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial]
  rw [sum_boole]
  -- The exponent vector of the monomial chosen by `φ` records the fibre weights of `φ`.
  congr 3
  ext φ
  simp only [Finsupp.ext_iff, sum_apply, Finsupp.single_apply, ← sum_filter, eq_comm]

/-- *The power-sum product of a partition, factor by factor*: $`p_{\mu} = \prod_i p_{\mu_i}`, the
parts $`\mu_0 \ge \mu_1 \ge \cdots` being numbered by the rows of the Young diagram of {lean}`μ`. -/
theorem psumPart_eq_prod_psum_rowLen (μ : n.Partition) :
    psumPart σ R μ = ∏ i : Fin μ.parts.card, psum σ R ((ofPartition μ).rowLen i) := by
  rw [psumPart, prod_rowLen_ofPartition]

/-- *The coefficients of a power-sum product*: the coefficient of $`x^d` in $`p_{\mu}` is the number
of maps $`\varphi` from the parts of {lean}`μ` to the alphabet such that the parts sent to each
letter $`k` add up to $`d(k)`. -/
theorem coeff_psumPart [DecidableEq σ] (μ : n.Partition) (d : σ →₀ ℕ) :
    (psumPart σ R μ).coeff d =
      #{φ : Fin μ.parts.card → σ | ∀ k, ∑ i with φ i = k, (ofPartition μ).rowLen i = d k} := by
  rw [psumPart_eq_prod_psum_rowLen, coeff_prod_psum]

/-- *The coefficient of $`p_{\mu}` at the sorted monomial of {lean}`ν` is the merge count*: in an
alphabet with at least as many letters as {lean}`ν` has parts, the coefficient of
$`x_0^{\nu_0} x_1^{\nu_1} \cdots` in $`p_{\mu}` is the number of ways of merging the parts of
{lean}`μ` into those of {lean}`ν`. -/
theorem coeff_partWeight_psumPart (μ ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card σ) :
    (psumPart σ R μ).coeff (partWeight σ ν) = mergeCount μ ν := by
  classical
  set e := Fintype.equivFin σ
  rw [coeff_psumPart, mergeCount_eq_card μ ν (g := e.symm ∘ Fin.castLE hν)
    (e.symm.injective.comp (Fin.castLE_injective hν)) (w := partWeight σ ν)
    (fun j => by simp [e]) fun _ => partWeight_eq_zero_of_notMem_range hν]

/-- *The coefficients of $`p_{\mu}` are merge counts*: at a monomial of total degree {lean}`n`, the
coefficient of $`p_{\mu}` is the number of ways of merging the parts of {lean}`μ` into those of the
partition of the exponents of the monomial. -/
theorem coeff_psumPart_eq_mergeCount [DecidableEq σ] (μ : n.Partition) {d : σ →₀ ℕ}
    (hd : d.degree = n) :
    (psumPart σ R μ).coeff d = mergeCount μ (weightPartition d hd) := by
  rw [coeff_eq_coeff_partWeight (psumPart_isSymmetric R μ) hd,
    coeff_partWeight_psumPart R μ _ (card_parts_weightPartition_le d hd)]

/-- *The monomial expansion of a power-sum product*:
$`p_{\mu} = \sum_{\nu} \operatorname{mergeCount}(\mu, \nu) \cdot m_{\nu}`, where
{forward_lean}`mergeCount μ ν` is the number of ways of merging the parts of {lean}`μ` into those of
$`\nu`. The sum runs over every partition of {lean}`n`: those with more parts than the alphabet has
letters contribute nothing, their monomial symmetric polynomial vanishing there. -/
theorem psumPart_eq_sum_mergeCount_smul_msymm [DecidableEq σ] (μ : n.Partition) :
    psumPart σ R μ = ∑ ν : n.Partition, (mergeCount μ ν : R) • msymm σ R ν := by
  ext d
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hd : d.degree = n
  · rw [coeff_psumPart_eq_mergeCount R μ hd, sum_eq_single (weightPartition d hd)]
    · rw [coeff_msymm R _ hd, ite_eq_left rfl, mul_one]
    · exact fun ν _ hne => by rw [coeff_msymm R ν hd, ite_eq_right fun hw => hne hw.symm, mul_zero]
    · exact fun hmem => absurd (mem_univ _) hmem
  · rw [(isHomogeneous_psumPart R μ).coeff_eq_zero hd]
    exact (sum_eq_zero fun ν _ => by rw [coeff_msymm_eq_zero_of_degree_ne R ν hd, mul_zero]).symm

end TauCeti
