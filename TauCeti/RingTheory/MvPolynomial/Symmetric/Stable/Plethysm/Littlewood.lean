/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Littlewood
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Specialization
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Littlewood's identities as plethysms

Littlewood's identities express sums of Schur functions by the plethysms $`h_n[e_2]` and
$`h_n[h_2]`:

* $`h_n[e_2] = \Sigma_{\mu} s_{\mu}`, the sum over the partitions $`\mu` of $`2n` whose diagram has
  all its columns of even length;
* $`h_n[h_2] = \Sigma_{\mu} s_{\mu}`, the sum over the partitions $`\mu` of $`2n` all of whose parts
  are even;
* $`\Sigma_{\lambda \vdash n} s_{\lambda} = \Sigma_{2k \le n} h_{n-2k} \cdot h_k[e_2] = \Sigma_{2k \le n} e_{n-2k} \cdot h_k[h_2]`,
  the sum over all partitions of $`n`.

With $`\Omega = \Sigma_n h_n` and $`\Omega[g] = \Sigma_n h_n[g]`, these are the homogeneous parts of
$`\Sigma_{\mu,\ \text{columns even}} s_{\mu} = \Omega[e_2]`,
$`\Sigma_{\mu,\ \text{rows even}} s_{\mu} = \Omega[h_2]` and
$`\Sigma_{\lambda} s_{\lambda} = \Omega \cdot \Omega[e_2] = (\Sigma_n e_n) \cdot \Omega[h_2]`, where
$`\Omega \cdot \Omega[e_2] = \Omega[h_1 + e_2]`.

The plethysm is taken for the λ-operations {name}`TauCeti.PreLambdaStructure.symmetricFunction` on
the symmetric functions over any commutative ring $`A` with a pre-λ structure in which $`1` is a
line element, for instance over $`\mathbb{Z}` with its binomial structure. In $`d` variables $`e_2`
and $`h_2` are then the sums of the line elements $`x_i x_j` over the pairs $`i < j` and $`i \le j`,
so that $`\Sigma_n h_n[e_2] t^{2n}` and $`\Sigma_n h_n[h_2] t^{2n}` are the inverses of
$`\prod_{i<j} (1 - x_i x_j t^2)` and $`\prod_{i\le j} (1 - x_i x_j t^2)`, the products in
Littlewood's identities for finite alphabets.

## Main results

* {forward}`TauCeti.SymmetricFunction.sum_forall_even_colLen_of_stableSchur_eq_ite`,
  {forward}`TauCeti.SymmetricFunction.sum_forall_even_rowLen_of_stableSchur_eq_ite`: in every degree
  $`m`, the sum of the Schur functions of the diagrams with even columns, or with even rows, is
  $`h_{m/2}[e_2]`, or $`h_{m/2}[h_2]`, for even $`m` and zero for odd $`m`.
* {forward}`TauCeti.SymmetricFunction.plethysm_stableEsymm_two_of_stableHsymm`: $`h_n[e_2]` is the
  sum of the Schur functions of the diagrams of size $`2n` with even columns.
* {forward}`TauCeti.SymmetricFunction.plethysm_stableHsymm_two_of_stableHsymm`: $`h_n[h_2]` is the
  sum of the Schur functions of the diagrams of size $`2n` with even rows.
* {forward}`TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_plethysm`,
  {forward}`TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_plethysm`: the
  sum of all Schur functions of degree $`n` is $`\Sigma_{2k \le n} h_{n-2k} \cdot h_k[e_2]` and
  $`\Sigma_{2k \le n} e_{n-2k} \cdot h_k[h_2]`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Examples 4 and 5, and Section 8.
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- *From Littlewood's identities in finite alphabets to plethysm.* Suppose that $`1` is a line
element of the coefficients. Let {lean}`g` be a symmetric function that in $`d` variables is the sum
of the products $`x_i x_j` over the pairs with $`\operatorname{rel}(d, i, j)`, and suppose that in
$`d` variables the series $`\Sigma_{\mu} s_{\mu} t^{|\mu|}`, over the diagrams $`\mu` with $`P \mu`,
is the inverse of the product of the $`1 - x_i x_j t^2` over the same pairs. Then the sum of the
$`s_{\mu}` with $`P \mu` in degree {lean}`m` is $`h_{m/2}[g]` for even {lean}`m` and zero for odd
{lean}`m`. -/
private theorem sum_of_stableSchur_eq_ite_plethysm (h1 : Λ.IsLine 1) (P : YoungDiagram → Prop)
    [DecidablePred P] {g : SymmetricFunction A} (rel : ∀ d, Fin d → Fin d → Prop)
    [∀ d, DecidableRel (rel d)]
    (hg : ∀ d, specialization A d g = ∑ p : Fin d × Fin d with rel d p.1 p.2, X p.1 * X p.2)
    (hP : ∀ d, PowerSeries.mk (fun n => ∑ μ : n.Partition with P (ofPartition μ),
        aeval (X : Fin d → MvPolynomial (Fin d) A) (schurPoly (Fin d) A μ)) *
      ∏ p : Fin d × Fin d with rel d p.1 p.2,
        (1 - PowerSeries.C (X p.1 * X p.2) * PowerSeries.X ^ 2) = 1) (m : ℕ) :
    ∑ μ : m.Partition with P (ofPartition μ), DirectSum.of _ m (stableSchur A μ) =
      if 2 ∣ m then plethysm A (symmetricFunction Λ) g
        (DirectSum.of _ (m / 2) (stableHsymm A (m / 2))) else 0 := by
  refine ext_specialization fun d => ?_
  let f (p : {p : Fin d × Fin d // rel d p.1 p.2}) : MvPolynomial (Fin d) A := X p.val.1 * X p.val.2
  have hf (p) : (mvPolynomial Λ (Fin d)).IsLine (f p) := by
    simpa [f, X, monomial_mul_monomial] using isLine_mvPolynomial_monomial_one h1
      (Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1)
  have hgf : specialization A d g = ∑ p, f p := by
    rw [hg, ← sum_subtype_eq_sum_filter, subtype_univ]
  -- The series of the `hₙ` at the products `xᵢ xⱼ`, in `t²`, has the same inverse.
  have hh := congrArg (PowerSeries.expand 2 two_ne_zero)
    (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := A) f)
  simp only [map_mul, map_prod, map_sub, map_one, PowerSeries.expand_C, PowerSeries.expand_X]
    at hh
  have hprod : ∏ p, (1 - PowerSeries.C (f p) * PowerSeries.X ^ 2) =
      ∏ p : Fin d × Fin d with rel d p.1 p.2,
        (1 - PowerSeries.C (X p.1 * X p.2) * PowerSeries.X ^ 2) := by
    rw [← prod_subtype_eq_prod_filter, subtype_univ]
  rw [hprod, mul_comm] at hh
  have key := congrArg (PowerSeries.coeff m) (left_inv_eq_right_inv (hP d) hh)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand] at key
  simp only [apply_ite (specialization A d), map_sum, map_zero, specialization_plethysm, hgf,
    plethysm_sum_of_stableHsymm_of_isLine f hf, specialization_of,
    coe_stableSymmetricProj_stableSchur]
  simpa only [aeval_X_left_apply, PowerSeries.coeff_mk] using key

open scoped Classical in
/-- *The Schur functions of the diagrams with even columns, in every degree*: if $`1` is a line
element of the coefficients, the sum of the $`s_{\mu}` over the partitions $`\mu` of {lean}`m` whose
diagram has all its columns of even length is $`h_{m/2}[e_2]` for even {lean}`m` and zero for odd
{lean}`m`. This is the part of degree {lean}`m` of $`\Sigma_{\mu} s_{\mu} = \Omega[e_2]`. -/
theorem sum_forall_even_colLen_of_stableSchur_eq_ite (h1 : Λ.IsLine 1) (m : ℕ) :
    ∑ μ : m.Partition with ∀ j, Even ((ofPartition μ).colLen j),
        DirectSum.of _ m (stableSchur A μ) =
      if 2 ∣ m then plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableEsymm A 2))
        (DirectSum.of _ (m / 2) (stableHsymm A (m / 2))) else 0 := by
  refine sum_of_stableSchur_eq_ite_plethysm h1 (fun μ => ∀ j, Even (μ.colLen j))
    (fun _ i j => i < j) (fun d => ?_)
    (fun d => mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub (R := A) X) m
  rw [specialization_of, coe_stableSymmetricProj_stableEsymm, esymm_eq_sum_strictMono]
  exact sum_equiv (finTwoArrowEquiv _) (by simp [Fin.strictMono_iff_lt_succ])
    (by simp [Fin.prod_univ_two])

open scoped Classical in
/-- *The Schur functions of the diagrams with even rows, in every degree*: if $`1` is a line element
of the coefficients, the sum of the $`s_{\mu}` over the partitions $`\mu` of {lean}`m` whose diagram
has all its rows of even length, that is, whose parts are all even, is $`h_{m/2}[h_2]` for even
{lean}`m` and zero for odd {lean}`m`. This is the part of degree {lean}`m` of
$`\Sigma_{\mu} s_{\mu} = \Omega[h_2]`. -/
theorem sum_forall_even_rowLen_of_stableSchur_eq_ite (h1 : Λ.IsLine 1) (m : ℕ) :
    ∑ μ : m.Partition with ∀ i, Even ((ofPartition μ).rowLen i),
        DirectSum.of _ m (stableSchur A μ) =
      if 2 ∣ m then plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableHsymm A 2))
        (DirectSum.of _ (m / 2) (stableHsymm A (m / 2))) else 0 := by
  refine sum_of_stableSchur_eq_ite_plethysm h1 (fun μ => ∀ i, Even (μ.rowLen i))
    (fun _ i j => i ≤ j) (fun d => ?_)
    (fun d => mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub (R := A) X) m
  rw [specialization_of, coe_stableSymmetricProj_stableHsymm, hsymm_eq_sum_monotone]
  exact sum_equiv (finTwoArrowEquiv _) (by simp [Fin.monotone_iff_le_succ])
    (by simp [Fin.prod_univ_two])

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even columns, as a plethysm*: if $`1` is a line
element of the coefficients, $`h_n[e_2] = \Sigma_{\mu} s_{\mu}`, the sum over the partitions $`\mu`
of $`2n` whose diagram has all its columns of even length. -/
theorem plethysm_stableEsymm_two_of_stableHsymm (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableEsymm A 2))
        (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : (2 * n).Partition with ∀ j, Even ((ofPartition μ).colLen j),
        DirectSum.of _ (2 * n) (stableSchur A μ) := by
  rw [sum_forall_even_colLen_of_stableSchur_eq_ite h1, ite_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n two_pos]

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even rows, as a plethysm*: if $`1` is a line
element of the coefficients, $`h_n[h_2] = \Sigma_{\mu} s_{\mu}`, the sum over the partitions $`\mu`
of $`2n` whose diagram has all its rows of even length, that is, whose parts are all even. -/
theorem plethysm_stableHsymm_two_of_stableHsymm (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableHsymm A 2))
        (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : (2 * n).Partition with ∀ i, Even ((ofPartition μ).rowLen i),
        DirectSum.of _ (2 * n) (stableSchur A μ) := by
  rw [sum_forall_even_rowLen_of_stableSchur_eq_ite h1, ite_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n two_pos]

/-- *Littlewood's identity for the sum of all Schur functions, as a plethysm*: if $`1` is a line
element of the coefficients,
$`\Sigma_{\lambda \vdash n} s_{\lambda} = \Sigma_{2k \le n} h_{n-2k} \cdot h_k[e_2]`. This is the
part of degree {lean}`n` of $`\Sigma_{\lambda} s_{\lambda} = \Omega \cdot \Omega[e_2]`. -/
theorem sum_of_stableSchur_eq_sum_of_stableHsymm_mul_plethysm (h1 : Λ.IsLine 1) (n : ℕ) :
    ∑ μ : n.Partition, DirectSum.of _ n (stableSchur A μ) =
      ∑ k ∈ range (n / 2 + 1), DirectSum.of _ (n - 2 * k) (stableHsymm A (n - 2 * k)) *
        plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableEsymm A 2))
          (DirectSum.of _ k (stableHsymm A k)) := by
  classical
  rw [sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen,
    Nat.sum_antidiagonal_eq_sum_range_two_mul n fun p _ hp => by
      rw [sum_forall_even_colLen_of_stableSchur_eq_ite h1, ite_eq_right hp, mul_zero]]
  exact sum_congr rfl fun k _ => by rw [plethysm_stableEsymm_two_of_stableHsymm h1]

/-- *Littlewood's identity for the sum of all Schur functions, through the diagrams with even rows*:
if $`1` is a line element of the coefficients,
$`\Sigma_{\lambda \vdash n} s_{\lambda} = \Sigma_{2k \le n} e_{n-2k} \cdot h_k[h_2]`. This is the
part of degree {lean}`n` of $`\Sigma_{\lambda} s_{\lambda} = (\Sigma_n e_n) \cdot \Omega[h_2]`. -/
theorem sum_of_stableSchur_eq_sum_of_stableEsymm_mul_plethysm (h1 : Λ.IsLine 1) (n : ℕ) :
    ∑ μ : n.Partition, DirectSum.of _ n (stableSchur A μ) =
      ∑ k ∈ range (n / 2 + 1), DirectSum.of _ (n - 2 * k) (stableEsymm A (n - 2 * k)) *
        plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableHsymm A 2))
          (DirectSum.of _ k (stableHsymm A k)) := by
  classical
  rw [sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen,
    Nat.sum_antidiagonal_eq_sum_range_two_mul n fun p _ hp => by
      rw [sum_forall_even_rowLen_of_stableSchur_eq_ite h1, ite_eq_right hp, mul_zero]]
  exact sum_congr rfl fun k _ => by rw [plethysm_stableHsymm_two_of_stableHsymm h1]

end SymmetricFunction

end TauCeti
