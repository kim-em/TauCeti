/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial
import TauCeti.Combinatorics.Enumerative.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric polynomials in the monomial quasisymmetric polynomials

Symmetric polynomials are quasisymmetric ({name}`MvPolynomial.IsSymmetric.isQuasisymmetric`), so in
a finite linearly ordered alphabet they expand in the monomial quasisymmetric polynomials
$`M_{\alpha}`. This file computes that expansion for the monomial symmetric polynomials: for a
partition $`\mu` of $`n`,

$`m_{\mu} = \sum_{\alpha} M_{\alpha}`,

the sum over the compositions $`\alpha` of $`n` whose parts, rearranged, are the parts of $`\mu`
({forward}`TauCeti.msymm_eq_sum_monomialQuasisymmetric`). A monomial of $`m_{\mu}` is
$`\prod_i x_{\varphi(i)}^{a_i}` for a strictly increasing $`\varphi` and a composition
$`\alpha = (a_0, \ldots, a_{k-1})` rearranging $`\mu`, and that composition is determined by the
monomial, so each monomial of $`m_{\mu}` occurs in exactly one $`M_{\alpha}`.

Summing over all partitions of $`n`, the complete homogeneous symmetric polynomial is the sum of all
the $`M_{\alpha}` with $`\alpha` a composition of $`n`
({forward}`TauCeti.hsymm_eq_sum_monomialQuasisymmetric`).

These are the identities, in each finite alphabet, that describe the images $`\iota(m_{\mu})` and
$`\iota(h_n)` of the monomial and complete homogeneous symmetric functions under the inclusion
$`\iota` of the symmetric functions into the quasisymmetric functions. For example,
$`m_{(2,1)} = M_{(2,1)} + M_{(1,2)}` and $`h_2 = M_{(2)} + M_{(1,1)}`.

## Main results

* {forward}`TauCeti.msymm_eq_sum_monomialQuasisymmetric`: $`m_{\mu} = \sum_{\alpha} M_{\alpha}` over
  the compositions $`\alpha` whose multiset of parts is that of $`\mu`.
* {forward}`TauCeti.hsymm_eq_sum_monomialQuasisymmetric`: $`h_n = \sum_{\alpha} M_{\alpha}` over all
  compositions $`\alpha` of $`n`.

## References

* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.1.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial

variable (σ R : Type*) [Fintype σ] [LinearOrder σ] [CommSemiring R] {n : ℕ}

/-- *The monomial symmetric polynomial in the monomial quasisymmetric polynomials*:
$`m_{\mu} = \sum_{\alpha} M_{\alpha}`, the sum over the compositions $`\alpha` of {lean}`n` whose
parts, rearranged, form the partition {lean}`μ`. -/
theorem msymm_eq_sum_monomialQuasisymmetric (μ : n.Partition) :
    msymm σ R μ =
      ∑ α : Composition n with Nat.Partition.ofComposition n α = μ,
        monomialQuasisymmetric σ R α := by
  classical
  ext t
  rw [coeff_msymm_eq_ite, coeff_sum]
  by_cases ht : t.degree = n
  · -- The only `M_α` with a monomial at `t` is that of the composition of `t`.
    simp only [coeff_monomialQuasisymmetric_eq_ite_ofFinsupp _ t ht, Finset.sum_ite_eq',
      Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.ext_iff,
      Nat.Partition.ofComposition_parts, Composition.coe_ofFinsupp_blocks]
  · rw [ite_eq_right_iff.mpr fun h => absurd (degree_eq_of_map_support_eq μ h) ht]
    exact (Finset.sum_eq_zero fun α _ =>
      (isHomogeneous_monomialQuasisymmetric α).coeff_eq_zero ht).symm

/-- *The complete homogeneous symmetric polynomial in the monomial quasisymmetric polynomials*:
$`h_n = \sum_{\alpha} M_{\alpha}`, the sum over all compositions $`\alpha` of {lean}`n`. -/
theorem hsymm_eq_sum_monomialQuasisymmetric (n : ℕ) :
    hsymm σ R n = ∑ α : Composition n, monomialQuasisymmetric σ R α := by
  classical
  -- Group the compositions of `n` by the partition formed by their parts.
  rw [hsymm_eq_sum_msymm, ← Finset.sum_fiberwise Finset.univ (Nat.Partition.ofComposition n)]
  simp only [msymm_eq_sum_monomialQuasisymmetric]

end TauCeti
