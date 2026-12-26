/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The product rule for the monomial symmetric polynomials

The product of two monomial symmetric polynomials is again symmetric, so it is a combination of
monomial symmetric polynomials,

$`m_{\mu} m_{\nu} = \sum_{\kappa} a^{\kappa}_{\mu\nu} m_{\kappa}`,

and the coefficients are counts. A monomial $`x^e` of $`m_{\mu} m_{\nu}` arises once for each way of
writing $`e = \alpha + \beta` with $`x^{\alpha}` a monomial of $`m_{\mu}` and $`x^{\beta}` a
monomial of $`m_{\nu}`, that is with the nonzero exponents of $`\alpha` the parts of $`\mu` and
those of $`\beta` the parts of $`\nu` ({forward}`TauCeti.coeff_msymm_mul_msymm`). This count depends
only on the partition of the exponents of $`e`: renaming the letters injectively, in particular
sorting the exponents, does not change it. For a partition $`\kappa` it is the structure constant
{forward_lean}`Nat.Partition.msymmMulCoeff μ ν κ`, the number of pairs $`(\alpha, \beta)` of
exponent vectors with $`\alpha + \beta = (\kappa_0, \kappa_1, \ldots)`, $`\alpha` of shape $`\mu`
and $`\beta` of shape $`\nu`. Since the shape determines the degree, it vanishes unless $`\kappa` is
a partition of $`m + n` ({forward}`Nat.Partition.msymmMulCoeff_eq_zero_of_ne`).

The expansion {forward}`TauCeti.msymm_mul_msymm` holds in every alphabet over every commutative
semiring, the sum running over all partitions of $`m + n`; the partitions with more parts than the
alphabet has letters contribute nothing there. It is the finite form of the product rule for the
monomial symmetric functions,
{name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial")}`TauCeti.stableSymmetricMul_stableMsymm_stableMsymm`.

## Main definitions

* {forward_lean}`Nat.Partition.msymmMulCoeff μ ν κ`: the structure constant $`a^{\kappa}_{\mu\nu}`
  of the monomial symmetric functions.

## Main results

* {forward}`Nat.Partition.msymmMulCoeff_eq_card_of_coe_eq`: $`a^{\kappa}_{\mu\nu}` counts the pairs
  $`(\alpha, \beta)` of finitely supported functions $`\mathbb{N} \to \mathbb{N}` with
  $`\alpha + \beta = (i \mapsto \kappa_i)`, $`\alpha` of shape $`\mu` and $`\beta` of shape $`\nu`.
* {forward}`Nat.Partition.msymmMulCoeff_eq_card`: the same count at any exponent vector, in any
  finite alphabet, whose exponents form the partition $`\kappa`.
* {forward}`Nat.Partition.msymmMulCoeff_comm`: $`a^{\kappa}_{\mu\nu} = a^{\kappa}_{\nu\mu}`.
* {forward}`TauCeti.coeff_msymm_mul_msymm`: the coefficient of $`m_{\mu} m_{\nu}` at a monomial of
  degree $`m + n` is the structure constant at the partition of its exponents.
* {forward}`TauCeti.msymm_mul_msymm`: *the product rule*
  $`m_{\mu} m_{\nu} = \sum_{\kappa} a^{\kappa}_{\mu\nu} m_{\kappa}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2: the monomial symmetric functions and their products.
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.3.
-/

public section

open Finset

namespace Nat.Partition

variable {m n k : ℕ}

/-- *The structure constants of the monomial symmetric functions*: for partitions {lean}`μ` of
{lean}`m`, {lean}`ν` of {lean}`n` and {lean}`κ` of {lean}`k`, the number $`a^{\kappa}_{\mu\nu}` of
pairs $`(\alpha, \beta)` of exponent vectors with $`\alpha + \beta = (\kappa_0, \kappa_1, \ldots)`,
the nonzero exponents of $`\alpha` being the parts of {lean}`μ` and those of $`\beta` the parts of
{lean}`ν`, as multisets. It is the coefficient of $`m_{\kappa}` in $`m_{\mu} m_{\nu}`
({forward}`TauCeti.msymm_mul_msymm`). The exponent vectors are read in the alphabet
$`\operatorname{Fin} \ell(\kappa)`; {forward}`Nat.Partition.msymmMulCoeff_eq_card_of_coe_eq` reads
them on $`\mathbb{N}` and {forward}`Nat.Partition.msymmMulCoeff_eq_card` in any finite alphabet. -/
noncomputable def msymmMulCoeff (μ : m.Partition) (ν : n.Partition) (κ : k.Partition) : ℕ :=
  #{p ∈ antidiagonal (TauCeti.rowLenWeight κ.parts.card (YoungDiagram.ofPartition κ)) |
    p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts}

/-- *Counting the splittings of an exponent vector by shape is invariant under injective
renaming of the letters.* -/
private theorem card_filter_antidiagonal_embDomain {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ ↪ τ) (μ : m.Partition) (ν : n.Partition) (e : σ →₀ ℕ) :
    #{p ∈ antidiagonal (e.embDomain f) |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} =
      #{p ∈ antidiagonal e |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} := by
  have hshape (α : σ →₀ ℕ) :
      (α.embDomain f).support.val.map (α.embDomain f) = α.support.val.map α := by
    rw [Finsupp.embDomain_eq_mapDomain]
    simpa only [TauCeti.weightPartition_parts] using
      congrArg Nat.Partition.parts (TauCeti.weightPartition_mapDomain f.injective α rfl)
  rw [← Finsupp.image_prodMap_embDomain_antidiagonal, Finset.filter_image,
    Finset.card_image_of_injective _
      ((Finsupp.embDomain_injective f).prodMap (Finsupp.embDomain_injective f))]
  simp only [Prod.map_fst, Prod.map_snd, hshape]

/-- Extending the row lengths $`x_0^{\kappa_0} x_1^{\kappa_1} \cdots` of {lean}`κ`, in any alphabet
{lean}`Fin N` with at least as many letters as {lean}`κ` has parts, by zero to $`\mathbb{N}` gives
the function $`i \mapsto \kappa_i`. -/
private theorem coe_embDomain_rowLenWeight (κ : k.Partition) {N : ℕ} (hN : κ.parts.card ≤ N) :
    ⇑((TauCeti.rowLenWeight N (YoungDiagram.ofPartition κ)).embDomain Fin.valEmbedding) =
      (YoungDiagram.ofPartition κ).rowLen := by
  rw [Finsupp.embDomain_eq_mapDomain, Fin.valEmbedding_apply]
  exact TauCeti.mapDomain_rowLenWeight (by rwa [YoungDiagram.colLen_zero_ofPartition])

/-- *The structure constant $`a^{\kappa}_{\mu\nu}` counts pairs of finitely supported functions on
$`\mathbb{N}`*: for any {lean}`e : ℕ →₀ ℕ` with $`e i = \kappa_i` for every $`i`, it is the number
of pairs $`(\alpha, \beta)` with $`\alpha + \beta = e`, the nonzero values of $`\alpha` being the
parts of {lean}`μ` and those of $`\beta` the parts of {lean}`ν`, as multisets. -/
theorem msymmMulCoeff_eq_card_of_coe_eq (μ : m.Partition) (ν : n.Partition) (κ : k.Partition)
    {e : ℕ →₀ ℕ} (he : ⇑e = (YoungDiagram.ofPartition κ).rowLen) :
    msymmMulCoeff μ ν κ =
      #{p ∈ antidiagonal e |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} := by
  rw [DFunLike.coe_injective (he.trans (coe_embDomain_rowLenWeight κ le_rfl).symm),
    card_filter_antidiagonal_embDomain, msymmMulCoeff]

/-- Counting the splittings by shape at the row lengths $`x_0^{\kappa_0} x_1^{\kappa_1} \cdots` of
{lean}`κ`, in any alphabet {lean}`Fin N` with at least as many letters as {lean}`κ` has parts, gives
$`a^{\kappa}_{\mu\nu}`. -/
private theorem card_filter_antidiagonal_rowLenWeight (μ : m.Partition) (ν : n.Partition)
    (κ : k.Partition) {N : ℕ} (hN : κ.parts.card ≤ N) :
    #{p ∈ antidiagonal (TauCeti.rowLenWeight N (YoungDiagram.ofPartition κ)) |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} =
      msymmMulCoeff μ ν κ := by
  rw [← card_filter_antidiagonal_embDomain Fin.valEmbedding,
    msymmMulCoeff_eq_card_of_coe_eq μ ν κ (coe_embDomain_rowLenWeight κ hN)]

/-- *The structure constant $`a^{\kappa}_{\mu\nu}` counts the splittings of any exponent vector of
shape $`\kappa`*: in any finite alphabet, for an exponent vector {lean}`e` whose nonzero exponents
form the partition $`\kappa`, it is the number of ways of writing $`e = \alpha + \beta` with the
nonzero exponents of $`\alpha` the parts of {lean}`μ` and those of $`\beta` the parts of {lean}`ν`.
-/
theorem msymmMulCoeff_eq_card {σ : Type*} [Finite σ] [DecidableEq σ] (μ : m.Partition)
    (ν : n.Partition) (e : σ →₀ ℕ) (h : e.degree = k) :
    msymmMulCoeff μ ν (TauCeti.weightPartition e h) =
      #{p ∈ antidiagonal e |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} := by
  have := Fintype.ofFinite σ
  obtain ⟨π, hπ⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight e h
  have hperm : e.embDomain (π : σ ≃ σ).toEmbedding =
      (TauCeti.rowLenWeight (Fintype.card σ)
        (YoungDiagram.ofPartition (TauCeti.weightPartition e h))).embDomain
          (Fintype.equivFin σ).symm.toEmbedding := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding,
      Equiv.coe_toEmbedding, hπ, TauCeti.partWeight_eq_mapDomain]
  rw [← card_filter_antidiagonal_embDomain (π : σ ≃ σ).toEmbedding, hperm,
    card_filter_antidiagonal_embDomain, card_filter_antidiagonal_rowLenWeight]
  exact TauCeti.card_parts_weightPartition_le e h

/-- *The structure constants are symmetric*: $`a^{\kappa}_{\mu\nu} = a^{\kappa}_{\nu\mu}`, by
exchanging the two factors of each splitting. -/
theorem msymmMulCoeff_comm (μ : m.Partition) (ν : n.Partition) (κ : k.Partition) :
    msymmMulCoeff μ ν κ = msymmMulCoeff ν μ κ := by
  rw [msymmMulCoeff, msymmMulCoeff, card_filter, card_filter,
    Finsupp.sum_antidiagonal_swap _ fun α β =>
      if α.support.val.map α = μ.parts ∧ β.support.val.map β = ν.parts then 1 else 0]
  simp only [and_comm]

/-- *The structure constant $`a^{\kappa}_{\mu\nu}` vanishes unless {lean}`κ` is a partition of
$`m + n`*: the shapes of the two factors determine their degrees. -/
theorem msymmMulCoeff_eq_zero_of_ne (μ : m.Partition) (ν : n.Partition) (κ : k.Partition)
    (h : k ≠ m + n) : msymmMulCoeff μ ν κ = 0 := by
  rw [msymmMulCoeff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p hp ⟨hμ, hν⟩
  refine h ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← TauCeti.degree_rowLenWeight_ofPartition κ le_rfl, ← hp, map_add,
    TauCeti.degree_eq_of_map_support_eq μ hμ, TauCeti.degree_eq_of_map_support_eq ν hν]

end Nat.Partition

namespace TauCeti

open MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R] {m n : ℕ}

/-- *The coefficients of a product of two monomial symmetric polynomials are structure constants*:
the coefficient of $`m_{\mu} m_{\nu}` at a monomial $`x^e` of degree $`m + n` is
$`a^{\kappa}_{\mu\nu}`, for $`\kappa` the partition of the exponents of {lean}`e`. -/
theorem coeff_msymm_mul_msymm [DecidableEq σ] (μ : m.Partition) (ν : n.Partition)
    {e : σ →₀ ℕ} (h : e.degree = m + n) :
    (msymm σ R μ * msymm σ R ν).coeff e =
      (μ.msymmMulCoeff ν (TauCeti.weightPartition e h) : R) := by
  rw [Nat.Partition.msymmMulCoeff_eq_card, coeff_mul, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_msymm_eq_ite R, coeff_msymm_eq_ite R, ite_zero_mul_ite_zero, mul_one, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- *The product rule for the monomial symmetric polynomials*:
$`m_{\mu} m_{\nu} = \sum_{\kappa} a^{\kappa}_{\mu\nu} m_{\kappa}`, the sum running over all
partitions $`\kappa` of $`m + n`, with the structure constants {name}`Nat.Partition.msymmMulCoeff`.
Those $`\kappa` with more parts than the alphabet has letters contribute nothing, their monomial
symmetric polynomial vanishing there. -/
theorem msymm_mul_msymm [DecidableEq σ] (μ : m.Partition) (ν : n.Partition) :
    msymm σ R μ * msymm σ R ν =
      ∑ κ : (m + n).Partition, (μ.msymmMulCoeff ν κ : R) • msymm σ R κ :=
  eq_sum_smul_msymm_of_coeff ((isHomogeneous_msymm R μ).mul (isHomogeneous_msymm R ν)) _
    fun _ he => coeff_msymm_mul_msymm μ ν he

end TauCeti
