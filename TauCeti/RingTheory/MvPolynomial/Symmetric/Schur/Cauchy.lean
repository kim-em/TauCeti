/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy identities for Schur polynomials

For two finite alphabets $`x = (x_i)_{i \in \sigma}` and $`y = (y_j)_{j \in \tau}`, the *Cauchy
identity*

$`\prod_{i,j} (1 - x_i y_j t)^{-1} = \sum_{\lambda} s_{\lambda}(x) s_{\lambda}(y) t^{|\lambda|}`

expands the product of the geometric series over all pairs of letters in the products of the Schur
polynomials of the two alphabets, the sum running over all partitions $`\lambda`. Its coefficient of
$`t^n` says that the complete homogeneous symmetric polynomial $`h_n` in the products $`x_i y_j` is
$`\sum_{\lambda \vdash n} s_{\lambda}(x) s_{\lambda}(y)`.

Both forms are stated for the values of the Schur polynomials at arbitrary families
$`f : \sigma \to S` and $`g : \tau \to S` in a commutative $`R`-algebra $`S`. Taking for $`S` the
polynomial ring $`\operatorname{MvPolynomial}(\sigma \oplus \tau, R)`, with
{forward_lean}`f = X ∘ Sum.inl` and {forward_lean}`g = X ∘ Sum.inr`, gives the identity of
polynomials in the two alphabets.

## The argument

Grouping the pairs $`(i, j)` by their first letter,
$`h_n(xy) = \sum_l \prod_i x_i^{l_i} h_{l_i}(y)`, the sum running over the exponent vectors $`l` on
$`\sigma` of total degree $`n` ({name}`TauCeti.aeval_hsymm_prod_eq_sum_finsuppAntidiag`). The
product $`\prod_i h_{l_i}(y)` expands in the Schur polynomials as
$`\sum_{\lambda} K_{\lambda l} s_{\lambda}(y)`, and the Kostka number $`K_{\lambda l}` is the
coefficient of $`x^l` in $`s_{\lambda}(x)`
({name}`TauCeti.prod_hsymm_eq_sum_coeff_schurPoly_smul_schurPoly`). Exchanging the two sums leaves
$`\sum_l K_{\lambda l} x^l` as the cofactor of $`s_{\lambda}(y)`, and that is $`s_{\lambda}(x)`,
$`s_{\lambda}` being homogeneous of degree $`n`
({name}`MvPolynomial.IsHomogeneous.aeval_eq_sum_finsuppAntidiag`). Bijectively, the identity is the
Robinson--Schensted--Knuth correspondence between matrices of natural numbers and pairs of
semistandard tableaux of the same shape.

Expanding $`h_{\mu} = \sum_{\lambda} K_{\lambda\mu} s_{\lambda}` and
$`s_{\lambda} = \sum_{\mu} K_{\lambda\mu} m_{\mu}` turns the identity into its $`h \otimes m` form
$`\sum_{\mu \vdash n} h_{\mu}(x) m_{\mu}(y) = h_n(x_i y_j)`, for the products $`h_{\mu}` of complete
homogeneous symmetric polynomials and the monomial symmetric polynomials $`m_{\mu}`.

The *dual Cauchy identity*
$`\prod_{i,j} (1 + x_i y_j t) = \sum_{\lambda} e_{\lambda}(x) m_{\lambda}(y) t^{|\lambda|}` is
proved here in its $`e \otimes m` form, $`\sum_{\mu \vdash n} e_{\mu}(x) m_{\mu}(y) = e_n(x_i y_j)`.
Grouping the pairs $`(i, j)` by their second letter,
$`e_n(xy) = \sum_l \prod_j y_j^{l_j} e_{l_j}(x)` over the exponent vectors $`l` on $`\tau` of total
degree $`n` ({name}`TauCeti.aeval_esymm_prod_eq_sum_finsuppAntidiag`). The product
$`\prod_j e_{l_j}` is the elementary product $`e_{\mu}` of the partition $`\mu` of the exponents of
$`l`, and collecting the $`l` of each shape $`\mu` gives $`m_{\mu}(y)`.

## Main results

* {forward}`TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly`: *the Cauchy identity in degree $`n`*,
  $`\sum_{\lambda \vdash n} s_{\lambda}(x) s_{\lambda}(y) = h_n(x_i y_j)`.
* {forward}`TauCeti.sum_aeval_hsymmPart_mul_aeval_msymm`: *the $`h \otimes m` form of the Cauchy
  identity*, $`\sum_{\mu \vdash n} h_{\mu}(x) m_{\mu}(y) = h_n(x_i y_j)`.
* {forward}`TauCeti.sum_aeval_esymmPart_mul_aeval_msymm`: *the dual Cauchy identity in degree $`n`*,
  $`\sum_{\mu \vdash n} e_{\mu}(x) m_{\mu}(y) = e_n(x_i y_j)`.
* {forward}`TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly`: *the Cauchy identity* as an
  identity of power series,
  $`\sum_{\lambda} s_{\lambda}(x) s_{\lambda}(y) t^{|\lambda|} = \prod_{i,j} \sum_m (x_i y_j)^m t^m`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 4, (4.2), (4.2′) and (4.3).
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Theorem 7.12.1.
-/

public section

namespace TauCeti

open MvPolynomial Finset

variable {σ τ R S : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- *The Cauchy identity in degree {lean}`n`*: for families $`f : \sigma \to S` and
$`g : \tau \to S`,

$`\sum_{\lambda \vdash n} s_{\lambda}(f) s_{\lambda}(g) = h_n(f_i g_j)`,

the complete homogeneous symmetric polynomial $`h_n` in the alphabet $`\sigma \times \tau` being
evaluated at the products $`f_i g_j`. This is the coefficient of $`t^n` in
$`\prod_{i,j} (1 - f_i g_j t)^{-1}`. -/
theorem sum_aeval_schurPoly_mul_aeval_schurPoly (f : σ → S) (g : τ → S) (n : ℕ) :
    ∑ μ : n.Partition, aeval f (schurPoly σ R μ) * aeval g (schurPoly τ R μ) =
      aeval (fun p : σ × τ => f p.1 * g p.2) (hsymm (σ × τ) R n) := by
  rw [aeval_hsymm_prod_eq_sum_finsuppAntidiag]
  have h (l : σ →₀ ℕ) (hl : l ∈ finsuppAntidiag univ n) :
      ∏ i, f i ^ l i * aeval g (hsymm τ R (l i)) = ∑ μ : n.Partition,
        algebraMap R S ((schurPoly σ R μ).coeff l) * (∏ i, f i ^ l i) *
          aeval g (schurPoly τ R μ) := by
    rw [prod_mul_distrib, ← map_prod, prod_hsymm_eq_sum_coeff_schurPoly_smul_schurPoly τ
      (by rw [Finsupp.degree_eq_sum, (mem_finsuppAntidiag.mp hl).1]),
      map_sum, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [map_smul, Algebra.smul_def]
    ring
  simp only [sum_congr rfl h, (isHomogeneous_schurPoly _).aeval_eq_sum_finsuppAntidiag, sum_mul]
  exact sum_comm

/-- *The Cauchy identity in degree {lean}`n`, $`h \otimes m` form*: for families $`f : \sigma \to S`
and $`g : \tau \to S`,

$`\sum_{\mu \vdash n} h_{\mu}(f) m_{\mu}(g) = h_n(f_i g_j)`,

where $`h_\mu`, the value of {lean}`MvPolynomial.hsymmPart σ R` at $`\mu`, is the product of the
complete homogeneous symmetric polynomials of the parts of $`\mu` and $`m_\mu`, the value of
{lean}`MvPolynomial.msymm τ R` at $`\mu`, is the monomial symmetric polynomial of $`\mu`. -/
theorem sum_aeval_hsymmPart_mul_aeval_msymm (f : σ → S) (g : τ → S) (n : ℕ) :
    ∑ μ : n.Partition, aeval f (hsymmPart σ R μ) * aeval g (msymm τ R μ) =
      aeval (fun p : σ × τ => f p.1 * g p.2) (hsymm (σ × τ) R n) := by
  -- Expand `h_μ = ∑_λ K_(λμ) s_λ` and `s_λ = ∑_μ K_(λμ) m_μ`, and compare with the Schur form.
  have h (μ : n.Partition) : aeval g (schurPoly τ R μ) =
      ∑ ν : n.Partition, (kostkaNumber μ ν : R) • aeval g (msymm τ R ν) := by
    rw [schurPoly_eq_sum_kostkaNumber_smul_msymm, map_sum]
    simp only [map_smul]
  simp only [← sum_aeval_schurPoly_mul_aeval_schurPoly, h,
    hsymmPart_eq_sum_kostkaNumber_smul_schurPoly, map_sum, map_smul, sum_mul, mul_sum,
    smul_mul_assoc, mul_smul_comm]
  exact sum_comm

omit [DecidableEq σ] in
/-- *The dual Cauchy identity in degree {lean}`n`, $`e \otimes m` form*: for families
$`f : \sigma \to S` and $`g : \tau \to S`,

$`\sum_{\mu \vdash n} e_{\mu}(f) m_{\mu}(g) = e_n(f_i g_j)`,

where $`e_\mu`, the value of {lean}`MvPolynomial.esymmPart σ R` at $`\mu`, is the product of the
elementary symmetric polynomials of the parts of $`\mu` and $`m_\mu`, the value of
{lean}`MvPolynomial.msymm τ R` at $`\mu`, is the monomial symmetric polynomial of $`\mu`.
This is the coefficient of $`t^n` in $`\prod_{i,j} (1 + f_i g_j t)`. -/
theorem sum_aeval_esymmPart_mul_aeval_msymm (f : σ → S) (g : τ → S) (n : ℕ) :
    ∑ μ : n.Partition, aeval f (esymmPart σ R μ) * aeval g (msymm τ R μ) =
      aeval (fun p : σ × τ => f p.1 * g p.2) (esymm (σ × τ) R n) := by
  -- Expand `m_μ(g) = ∑_l [l has shape μ] gˡ` and collect the terms of each exponent vector `l`.
  simp only [(isHomogeneous_msymm R _).aeval_eq_sum_finsuppAntidiag, mul_sum,
    aeval_esymm_prod_eq_sum_finsuppAntidiag]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have hd : l.degree = n := by rw [Finsupp.degree_eq_sum, (mem_finsuppAntidiag.mp hl).1]
  -- Only the shape `μ` of `l` contributes, and `e_μ` is the product of the `e_{lⱼ}`.
  have he : aeval f (esymmPart σ R (weightPartition l hd)) = ∏ j, aeval f (esymm σ R (l j)) := by
    rw [esymmPart, prod_map_weightPartition_parts (esymm_zero σ R), map_prod]
  rw [sum_eq_single (weightPartition l hd) (fun μ _ hμ => by
      rw [coeff_msymm R μ hd, ite_eq_right (Ne.symm hμ), map_zero, zero_mul, mul_zero])
    (by simp), coeff_msymm R _ hd, ite_eq_left rfl, map_one, one_mul]
  rw [he, prod_mul_distrib, mul_comm]

omit [DecidableEq σ] [DecidableEq τ] in
/-- *The Cauchy identity*: for families $`f : \sigma \to S` and $`g : \tau \to S`,

$`\sum_{\lambda} s_{\lambda}(f) s_{\lambda}(g) t^{|\lambda|} = \prod_{i,j} (1 - f_i g_j t)^{-1}`,

as power series over {lean}`S`, the coefficient of $`t^n` on the left summing over the partitions
$`\lambda` of $`n`, and the factor $`(1 - f_i g_j t)^{-1}` on the right written as the geometric
series $`\sum_m (f_i g_j)^m t^m`. -/
theorem mk_sum_aeval_schurPoly_mul_aeval_schurPoly (f : σ → S) (g : τ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition,
        aeval f (schurPoly σ R μ) * aeval g (schurPoly τ R μ)) =
      ∏ i, ∏ j, PowerSeries.mk fun m => (f i * g j) ^ m := by
  classical
  simp only [sum_aeval_schurPoly_mul_aeval_schurPoly, mk_aeval_hsymm_eq_prod_mk_pow,
    Fintype.prod_prod_type]

end TauCeti
