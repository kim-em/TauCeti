/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Plethysm
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Littlewood
import scripts.DocRoles

set_option doc.verso true

/-!
# Littlewood's identities as plethystic exponentials

Let $`A` be a commutative ring with a pre-λ structure in which $`1` is a line element, for instance
$`\mathbb{Z}` with its binomial structure. For an element $`g` of the completion $`\hat{\Lambda}_A`
without term of degree $`0`, let $`\Omega[g] = \Sigma_n h_n[g]` be its plethystic exponential
({name}`TauCeti.CompletedSymmetricFunction.plethysticExp`). In $`\hat{\Lambda}_A`, Littlewood's
identities read:

* $`\Omega[e_2] = \Sigma_{\mu} s_{\mu}`, the sum over the partitions $`\mu` whose diagram has all
  its columns of even length;
* $`\Omega[h_2] = \Sigma_{\mu} s_{\mu}`, the sum over the partitions $`\mu` all of whose parts are
  even;
* $`\Sigma_{\lambda} s_{\lambda} = \Omega \cdot \Omega[e_2] = (\Sigma_n e_n) \cdot \Omega[h_2]`, the
  sum over all partitions $`\lambda`;
* $`\Sigma_{\lambda} s_{\lambda} = \Omega[h_1 + e_2]`, the sum over all partitions $`\lambda`.

As $`e_2` and $`h_2` are homogeneous of degree $`2`, the term of degree $`m` of $`\Omega[e_2]` is
$`h_{m/2}[e_2]` for even $`m` and vanishes for odd $`m`
({name}`TauCeti.CompletedSymmetricFunction.coeff_plethysticExp_toGradedCompletion_of_mem`), and
likewise for $`h_2`. The first two identities are therefore their parts of each degree,
{name}`TauCeti.SymmetricFunction.sum_forall_even_colLen_of_stableSchur_eq_ite` and
{name}`TauCeti.SymmetricFunction.sum_forall_even_rowLen_of_stableSchur_eq_ite`. The third follows
from the first two and the Pieri rule, in the form
{name}`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen`
and
{name}`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen`.
The fourth is the third rewritten by $`\Omega = \Omega[h_1]` and
$`\Omega[h_1] \Omega[e_2] = \Omega[h_1 + e_2]`. In $`d` variables, $`\Omega[e_2]`, $`\Omega[h_2]`
and $`\Omega[h_1 + e_2]` are the inverses of $`\prod_{i<j} (1 - x_i x_j)`,
$`\prod_{i\le j} (1 - x_i x_j)` and $`\prod_i (1 - x_i) \prod_{i<j} (1 - x_i x_j)`.

## Main results

* {forward}`TauCeti.CompletedSymmetricFunction.plethysticExp_stableEsymm_two`: $`\Omega[e_2]` is the
  sum of the Schur functions of the diagrams with all columns of even length.
* {forward}`TauCeti.CompletedSymmetricFunction.plethysticExp_stableHsymm_two`: $`\Omega[h_2]` is the
  sum of the Schur functions of the diagrams with all rows of even length.
* {forward}`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_hsymmSum_mul_plethysticExp`,
  {forward}`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_esymmSum_mul_plethysticExp`:
  the sum of all Schur functions is $`\Omega \cdot \Omega[e_2]` and
  $`(\Sigma_n e_n) \cdot \Omega[h_2]`.
* {forward}`TauCeti.CompletedSymmetricFunction.plethysticExp_stableHsymm_one_add_stableEsymm_two`:
  the sum of all Schur functions is $`\Omega[h_1 + e_2]`.
* In $`d` variables, $`\Omega[e_2]` and $`\Omega[h_2]` are the inverses of
  $`\prod_{i<j} (1 - x_i x_j)` and $`\prod_{i\le j} (1 - x_i x_j)`:
  {forward}`TauCeti.CompletedSymmetricFunction.specialization_plethysticExp_stableEsymm_two_mul_prod_one_sub`
  and
  {forward}`TauCeti.CompletedSymmetricFunction.specialization_plethysticExp_stableHsymm_two_mul_prod_one_sub`
* In $`d` variables, $`\Omega[h_1 + e_2]` is the inverse of
  $`\prod_i (1 - x_i) \prod_{i<j} (1 - x_i x_j)`:
  {forward (full := TauCeti.CompletedSymmetricFunction.specialization_plethysticExp_stableHsymm_one_add_stableEsymm_two_mul_prod_one_sub)}`specialization_plethysticExp_stableHsymm_one_add_stableEsymm_two_mul_prod_one_sub`,
  in the namespace {name}`TauCeti.CompletedSymmetricFunction`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Examples 4 and 5, and Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011), Section 2: the plethystic exponential.
-/

public section

open _root_.DirectSum YoungDiagram

namespace TauCeti

open PreLambdaStructure

namespace CompletedSymmetricFunction

section CoeffZero

variable {A : Type*} [CommSemiring A]

/-- The image of $`h_1 + e_2` in the completion has no term of degree $`0`. -/
theorem coeff_zero_toGradedCompletion_stableHsymm_one_add_stableEsymm_two :
    PowerSeries.coeff 0
      ((toGradedCompletion _ (of _ 1 (stableHsymm A 1) + of _ 2 (stableEsymm A 2)) :
        CompletedSymmetricFunction A) : PowerSeries (SymmetricFunction A)) = 0 := by
  rw [map_add, Subalgebra.coe_add, map_add,
    coeff_toGradedCompletion_of_mem_ne (of_mem_summand 1 _) one_ne_zero,
    coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero, add_zero]

end CoeffZero

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even columns, as a plethystic exponential*: if $`1`
is a line element of the coefficients, $`\Omega[e_2] = \Sigma_{\mu} s_{\mu}` in the completion, the
sum over the partitions $`\mu` whose diagram has all its columns of even length. -/
theorem plethysticExp_stableEsymm_two (h1 : Λ.IsLine 1) :
    plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableEsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) =
      mk fun n => ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j), stableSchur A μ :=
  ext fun m => by
    rw [coeff_plethysticExp_toGradedCompletion_of_mem _ (of_mem_summand 2 _), coeff_mk, map_sum,
      SymmetricFunction.sum_forall_even_colLen_of_stableSchur_eq_ite h1]

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even rows, as a plethystic exponential*: if $`1` is
a line element of the coefficients, $`\Omega[h_2] = \Sigma_{\mu} s_{\mu}` in the completion, the sum
over the partitions $`\mu` whose diagram has all its rows of even length, that is, whose parts are
all even. -/
theorem plethysticExp_stableHsymm_two (h1 : Λ.IsLine 1) :
    plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) =
      mk fun n => ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i), stableSchur A μ :=
  ext fun m => by
    rw [coeff_plethysticExp_toGradedCompletion_of_mem _ (of_mem_summand 2 _), coeff_mk, map_sum,
      SymmetricFunction.sum_forall_even_rowLen_of_stableSchur_eq_ite h1]

/-- *Littlewood's identity for the sum of all Schur functions*: if $`1` is a line element of the
coefficients, $`\Sigma_{\lambda} s_{\lambda} = \Omega \cdot \Omega[e_2]` in the completion, the sum
over all partitions $`\lambda`. -/
theorem mk_sum_stableSchur_eq_hsymmSum_mul_plethysticExp (h1 : Λ.IsLine 1) :
    mk (fun n => ∑ μ : n.Partition, stableSchur A μ) =
      hsymmSum A * plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableEsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) := by
  rw [plethysticExp_stableEsymm_two h1]
  exact mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen

/-- *Littlewood's identity for the sum of all Schur functions, through the diagrams with even rows*:
if $`1` is a line element of the coefficients,
$`\Sigma_{\lambda} s_{\lambda} = (\Sigma_n e_n) \cdot \Omega[h_2]` in the completion, the sum over
all partitions $`\lambda`. -/
theorem mk_sum_stableSchur_eq_esymmSum_mul_plethysticExp (h1 : Λ.IsLine 1) :
    mk (fun n => ∑ μ : n.Partition, stableSchur A μ) =
      esymmSum A * plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) := by
  rw [plethysticExp_stableHsymm_two h1]
  exact mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen

/-- *Littlewood's identity for the sum of all Schur functions, as a plethystic exponential*: if $`1`
is a line element of the coefficients, $`\Sigma_{\lambda} s_{\lambda} = \Omega[h_1 + e_2]` in the
completion, the sum over all partitions $`\lambda`. -/
theorem plethysticExp_stableHsymm_one_add_stableEsymm_two (h1 : Λ.IsLine 1) :
    plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 1 (stableHsymm A 1) + of _ 2 (stableEsymm A 2)))
        coeff_zero_toGradedCompletion_stableHsymm_one_add_stableEsymm_two =
      mk fun n => ∑ μ : n.Partition, stableSchur A μ := by
  rw [mk_sum_stableSchur_eq_hsymmSum_mul_plethysticExp h1, ← plethysticExp_stablePsum_one h1,
    ← plethysticExp_add]
  simp only [map_add, stablePsum_one]

/-- *$`\Omega[e_2]` in {lean}`d` variables*: if $`1` is a line element of the coefficients, the
specialization of $`\Omega[e_2]` to {lean}`d` variables is the inverse of
$`\prod_{i<j} (1 - x_i x_j)`. -/
theorem specialization_plethysticExp_stableEsymm_two_mul_prod_one_sub (h1 : Λ.IsLine 1) (d : ℕ) :
    specialization A d (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableEsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero)) *
      ∏ p : Fin d × Fin d with p.1 < p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  rw [plethysticExp_stableEsymm_two h1]
  exact specialization_mk_sum_forall_even_colLen_mul_prod_one_sub d

/-- *$`\Omega[h_2]` in {lean}`d` variables*: if $`1` is a line element of the coefficients, the
specialization of $`\Omega[h_2]` to {lean}`d` variables is the inverse of
$`\prod_{i\le j} (1 - x_i x_j)`. -/
theorem specialization_plethysticExp_stableHsymm_two_mul_prod_one_sub (h1 : Λ.IsLine 1) (d : ℕ) :
    specialization A d (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero)) *
      ∏ p : Fin d × Fin d with p.1 ≤ p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  rw [plethysticExp_stableHsymm_two h1]
  exact specialization_mk_sum_forall_even_rowLen_mul_prod_one_sub d

/-- *$`\Omega[h_1 + e_2]` in {lean}`d` variables*: if $`1` is a line element of the coefficients,
the specialization of $`\Omega[h_1 + e_2]` to {lean}`d` variables is the inverse of
$`\prod_i (1 - x_i) \prod_{i<j} (1 - x_i x_j)`. -/
theorem specialization_plethysticExp_stableHsymm_one_add_stableEsymm_two_mul_prod_one_sub
    (h1 : Λ.IsLine 1) (d : ℕ) :
    specialization A d (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 1 (stableHsymm A 1) + of _ 2 (stableEsymm A 2)))
        coeff_zero_toGradedCompletion_stableHsymm_one_add_stableEsymm_two) *
      ((∏ i : Fin d, (1 - MvPowerSeries.X i)) *
        ∏ p : Fin d × Fin d with p.1 < p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)) =
      1 := by
  rw [plethysticExp_stableHsymm_one_add_stableEsymm_two h1]
  exact specialization_mk_sum_stableSchur_mul_prod_one_sub d

end CompletedSymmetricFunction

end TauCeti
