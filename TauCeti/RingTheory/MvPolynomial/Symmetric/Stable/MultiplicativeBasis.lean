/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative bases and the forgotten basis of the symmetric functions

For a partition $`\mu` the products $`e_{\mu} = \prod_i e_{\mu_i}`, $`h_{\mu} = \prod_i h_{\mu_i}`
and $`p_{\mu} = \prod_i p_{\mu_i}` of the elementary, complete homogeneous and power-sum symmetric
functions over the parts of $`\mu` are symmetric functions of degree $`|\mu|`. This file defines
$`e_{\mu}` and $`h_{\mu}` ($`p_{\mu}` is {name}`TauCeti.stablePsumPart`) and proves that each
family, over all partitions of all degrees, is a basis of the ring $`\Lambda_R` of symmetric
functions: the $`e_{\mu}` and the $`h_{\mu}` over every commutative ring, the $`p_{\mu}` over a
$`\mathbb{Q}`-algebra.

The proofs read the free generation of $`\Lambda_R` by the $`e_r`, by the $`h_r` and, over a
$`\mathbb{Q}`-algebra, by the $`p_r` ({name}`TauCeti.SymmetricFunction.esymmAlgEquiv`,
{name}`TauCeti.SymmetricFunction.hsymmAlgEquiv`, {name}`TauCeti.SymmetricFunction.psumAlgEquiv`)
through the monomial basis of the polynomial ring $`R[X_0, X_1, \ldots]`. The variable $`X_r` stands
for a generator of degree $`r + 1`, so the monomial $`\prod_r X_r^{s(r)}` is sent to the product
over the partition with $`s(r)` parts equal to $`r + 1`, the correspondence
{name}`TauCeti.sigmaPartitionEquivFinsupp`.

In the monomial basis, $`e_{\mu} = \sum_{\nu} M_{\mu\nu} m_{\nu}` and
$`h_{\mu} = \sum_{\nu} N_{\mu\nu} m_{\nu}`, where $`M_{\mu\nu}`
({name}`Nat.Partition.zeroOneMatrixCount`) and $`N_{\mu\nu}` ({name}`Nat.Partition.natMatrixCount`)
count the $`0`-$`1` matrices and the matrices of natural numbers with row sums the parts of $`\mu`
and column sums the parts of $`\nu`; both hold in every finite alphabet
({name}`TauCeti.esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm`,
{name}`TauCeti.hsymmPart_eq_sum_natMatrixCount_smul_msymm`).

The involution $`\omega` sends the bases to each other or to themselves:
$`\omega(e_{\mu}) = h_{\mu}` and $`\omega(p_{\mu}) = \varepsilon_{\mu} p_{\mu}` with the sign
$`\varepsilon_{\mu} = (-1)^{|\mu| - \mathcal{l}(\mu)}`
({name}`TauCeti.SymmetricFunction.omega_of_stablePsumPart`,
{name}`TauCeti.stableOmega_stablePsumPart`). The image of the monomial basis is the *forgotten
basis* $`f_{\mu} = \omega(m_{\mu})`. Finally $`\omega` permutes the Schur basis, which is
orthonormal for the Hall inner product, so $`\omega` is an isometry of the Hall inner product.

The $`h_{\mu}` and the $`e_{\mu}` expand in the Schur functions with Kostka numbers as coefficients:
$`h_{\mu} = \sum_{\lambda} K_{\lambda\mu} s_{\lambda}`, read off in every finite alphabet from
{name}`TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly`, and
$`e_{\mu} = \sum_{\lambda} K_{\lambda^t\mu} s_{\lambda}`, its image under $`\omega`. Both hold over
every commutative semiring; over a commutative ring they say that the Schur coordinates of
$`h_{\mu}` and $`e_{\mu}` are these Kostka numbers.

For partitions of the same $`n`, the $`h_{\mu}` and the monomial symmetric functions $`m_{\nu}` are
dual for the Hall inner product, $`\langle h_{\mu}, m_{\nu}\rangle = \delta_{\mu\nu}`: projection to
$`n` variables is an isometry, and there this is {name}`TauCeti.hallInner_hsymmPart_msymm`. Applying
the isometry $`\omega` gives $`\langle e_{\mu}, f_{\nu}\rangle = \delta_{\mu\nu}`.

More generally, pairing with $`h_{\mu}` reads off the coordinate at $`m_{\mu}`, and for any exponent
vector $`a` on an alphabet {forward_lean}`Fin d`, pairing with $`\prod_i h_{a_i}` reads off the
coefficient of $`x^a` in the specialization to {forward_lean}`Fin d`. In particular
$`\langle \prod_i h_{a_i}, \prod_j h_{b_j}\rangle` is the number, cast to the coefficient ring $`R`,
of matrices of natural numbers with row sums $`a` and column sums $`b`.

The $`\mathbb{Q}`-algebra hypothesis for the $`p_{\mu}` is needed: over $`\mathbb{Z}`,
$`p_1^2 - p_2 = 2 e_2`, while $`e_2` is not an integral combination of the $`p_{\mu}`.

## Main definitions

* {forward}`TauCeti.stableEsymmPart` of R and μ, {forward}`TauCeti.stableHsymmPart` of R and μ: the
  symmetric functions $`e_{\mu}` and $`h_{\mu}` of degree $`n` of a partition $`\mu` of $`n`.
* {forward}`TauCeti.stableForgotten` of R and μ: the forgotten symmetric function
  $`f_{\mu} = \omega(m_{\mu})`.
* {forward}`TauCeti.SymmetricFunction.esymmPartBasis` over R,
  {forward}`TauCeti.SymmetricFunction.hsymmPartBasis` over R: the bases $`(e_{\mu})` and
  $`(h_{\mu})` of $`\Lambda_R`, indexed by {lean}`Σ n : ℕ, n.Partition`.
* {forward}`TauCeti.SymmetricFunction.psumPartBasis` over R: over a $`\mathbb{Q}`-algebra, the
  basis $`(p_{\mu})` of $`\Lambda_R`.
* {forward}`TauCeti.stableForgottenBasis` of R and n,
  {forward}`TauCeti.SymmetricFunction.forgottenBasis` over R: the forgotten bases of the symmetric
  functions of degree $`n` and of $`\Lambda_R`.

## Main results

* {forward}`TauCeti.SymmetricFunction.of_stableEsymmPart`,
  {forward}`TauCeti.SymmetricFunction.of_stableHsymmPart`: $`e_{\mu} = \prod_i e_{\mu_i}` and
  $`h_{\mu} = \prod_i h_{\mu_i}` in $`\Lambda_R`.
* {forward}`TauCeti.stableEsymmPart_eq_sum_zeroOneMatrixCount_smul_stableMsymm`,
  {forward}`TauCeti.stableMsymmBasis_repr_stableEsymmPart`:
  *$`e_{\mu} = \sum_{\nu} M_{\mu\nu} m_{\nu}`*, so the monomial coordinates of $`e_{\mu}` are the
  numbers of $`0`-$`1` matrices with margins $`\mu` and $`\nu`.
* {forward}`TauCeti.stableHsymmPart_eq_sum_natMatrixCount_smul_stableMsymm`,
  {forward}`TauCeti.stableMsymmBasis_repr_stableHsymmPart`:
  *$`h_{\mu} = \sum_{\nu} N_{\mu\nu} m_{\nu}`*, so the monomial coordinates of $`h_{\mu}` are the
  numbers of matrices of natural numbers with margins $`\mu` and $`\nu`.
* {forward}`TauCeti.stableHsymm_eq_sum_stableMsymm`: $`h_n = \sum_{\nu} m_{\nu}`.
* {forward}`TauCeti.aeval_monomial_sigmaPartitionEquivFinsupp`: sending $`X_r` to $`g(r + 1)`
  evaluates the monomial of the multiplicity vector of $`\mu` to the product of $`g` over the parts
  of $`\mu`.
* {forward}`TauCeti.SymmetricFunction.esymmAlgHom_monomial_sigmaPartitionEquivFinsupp`,
  {forward}`TauCeti.SymmetricFunction.hsymmAlgHom_monomial_sigmaPartitionEquivFinsupp`,
  {forward}`TauCeti.SymmetricFunction.psumAlgHom_monomial_sigmaPartitionEquivFinsupp`: the free
  generations send the monomial of the multiplicity vector of $`\mu` to $`e_{\mu}`, $`h_{\mu}` and
  $`p_{\mu}`.
* {forward}`TauCeti.SymmetricFunction.esymmPartBasis_apply`,
  {forward}`TauCeti.SymmetricFunction.hsymmPartBasis_apply`,
  {forward}`TauCeti.SymmetricFunction.psumPartBasis_apply`: the vectors of the multiplicative bases;
  {forward}`TauCeti.SymmetricFunction.hsymmPartBasis_eq_prod`: $`h_{\mu} = \prod_i h_{a_i}` for the
  exponent vector $`a` of the row lengths of $`\mu`.
* {forward}`TauCeti.SymmetricFunction.omega_of_stableEsymmPart`,
  {forward}`TauCeti.SymmetricFunction.omega_of_stableHsymmPart`,
  {forward}`TauCeti.stableOmega_stableEsymmPart`, {forward}`TauCeti.stableOmega_stableHsymmPart`:
  $`\omega(e_{\mu}) = h_{\mu}` and $`\omega(h_{\mu}) = e_{\mu}`, in $`\Lambda_R` and in degree $`n`;
  {forward}`TauCeti.SymmetricFunction.esymmPartBasis_map_omega`: $`\omega` carries the basis
  $`(e_{\mu})` to the basis $`(h_{\mu})`.
* {forward}`TauCeti.SymmetricFunction.hallInner_omega_omega`,
  {forward}`TauCeti.stableHallInner_stableOmega`: $`\omega` is an isometry of the Hall inner
  product.
* {forward}`TauCeti.SymmetricFunction.hallInner_omega_left`:
  $`\langle\omega f, g\rangle = \langle f, \omega g\rangle`.
* {forward}`TauCeti.SymmetricFunction.hallInner_map`: changing the coefficients commutes with the
  Hall inner product.
* {forward}`TauCeti.stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur`,
  {forward}`TauCeti.stableEsymmPart_eq_sum_kostkaNumber_conjugate_smul_stableSchur`:
  $`h_{\mu} = \sum_{\lambda} K_{\lambda\mu} s_{\lambda}` and
  $`e_{\mu} = \sum_{\lambda} K_{\lambda^t\mu} s_{\lambda}`;
  {forward}`TauCeti.stableSchurBasis_repr_stableHsymmPart`,
  {forward}`TauCeti.stableSchurBasis_repr_stableEsymmPart`: the same as Schur coordinates.
* {forward}`TauCeti.stableSymmetricMap_stableEsymmPart`,
  {forward}`TauCeti.stableSymmetricMap_stableHsymmPart`: changing the coefficients fixes $`e_{\mu}`
  and $`h_{\mu}`.
* {forward}`TauCeti.stableHallInner_stableHsymmPart_stableMsymm`,
  {forward}`TauCeti.stableHallInner_stableEsymmPart_stableForgotten`:
  $`\langle h_{\mu}, m_{\nu}\rangle = \delta_{\mu\nu}` and
  $`\langle e_{\mu}, f_{\nu}\rangle = \delta_{\mu\nu}`.
* {forward}`TauCeti.stableHallInner_stableHsymmPart_left`: $`\langle h_{\mu}, f\rangle` is the
  coordinate of $`f` at the monomial symmetric function $`m_{\mu}`.
* {forward}`TauCeti.SymmetricFunction.hallInner_of_stableMsymm_prod_map_of_stableHsymm`:
  $`\langle m_{\mu}, \prod_{i \in s} h_i\rangle` is $`1` when the parts of $`\mu` are $`s`, and $`0`
  otherwise, also across degrees.
* {forward}`TauCeti.SymmetricFunction.hallInner_of_stableHsymm_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.hallInner_of_stableEsymm_of_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.hallInner_of_stableEsymm_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.hallInner_of_stableHsymm_of_stableEsymm`:
  $`\langle h_m, h_n\rangle = \langle e_m, e_n\rangle = \delta_{mn}`, and
  $`\langle e_m, h_n\rangle = \langle h_m, e_n\rangle` is $`1` for $`m = n \le 1` and $`0`
  otherwise.
* {forward}`TauCeti.SymmetricFunction.prod_of_stableHsymm`: for an exponent vector $`a` on
  {forward_lean}`Fin d`, $`\prod_i h_{a_i} = h_{\mu}` with $`\mu` the partition of the exponents of
  $`a`.
* {forward}`TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm`:
  $`\langle \prod_i h_{a_i}, x\rangle` is the coefficient of $`x^a` in the specialization of $`x` to
  {forward_lean}`Fin d`.
* {forward}`TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm_prod_of_stableHsymm`:
  $`\langle \prod_i h_{a_i}, \prod_j h_{b_j}\rangle` is the number, cast to $`R`, of matrices of
  natural numbers with row sums $`a` and column sums $`b`, for any finite types of rows and columns.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2: the bases $`(e_{\lambda})`, $`(h_{\lambda})` and, over $`\mathbb{Q}`, $`(p_{\lambda})`,
  the action of $`\omega` on them and the forgotten symmetric functions; Section 4: the duality
  (4.5) of the $`h_{\lambda}` and the $`m_{\lambda}`, and $`\omega` is an isometry of the Hall inner
  product; Section 6: the transition matrices $`M(e, m)` and $`M(h, m)` count matrices with
  prescribed margins, $`h_{\mu} = \sum_{\lambda} K_{\lambda\mu} s_{\lambda}` and
  $`e_{\mu} = \sum_{\lambda} K_{\lambda^t\mu} s_{\lambda}`.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum

section CommSemiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- *The elementary product symmetric function* $`e_{\mu} = e_{\mu_1} e_{\mu_2} \cdots` of a
partition {lean}`μ` of {lean}`n`: the compatible family of the products
{name}`MvPolynomial.esymmPart` of elementary symmetric polynomials. -/
noncomputable def stableEsymmPart (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨esymmPart (Fin d) R μ, esymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => by
      simp only [esymmPart, map_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun i _ => aeval_snoc_zero_esymm R d i)⟩

/-- The elementary product symmetric function $`e_{\mu}`, read in {lean}`d` variables, is the
product of the elementary symmetric polynomials of the parts of {lean}`μ`. -/
@[simp]
theorem coe_stableSymmetricProj_stableEsymmPart (μ : n.Partition) (d : ℕ) :
    (stableSymmetricProj R n d (stableEsymmPart R μ) : MvPolynomial (Fin d) R) =
      esymmPart (Fin d) R μ := by
  rw [stableEsymmPart, stableSymmetricProj_mk]

/-- The elementary product of the one-row partition $`(n)` is the elementary symmetric function
$`e_n`. -/
@[simp]
theorem stableEsymmPart_indiscrete (n : ℕ) :
    stableEsymmPart R (Nat.Partition.indiscrete n) = stableEsymm R n :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- *The complete homogeneous product symmetric function* $`h_{\mu} = h_{\mu_1} h_{\mu_2} \cdots` of
a partition {lean}`μ` of {lean}`n`: the compatible family of the products
{name}`MvPolynomial.hsymmPart` of complete homogeneous symmetric polynomials. -/
noncomputable def stableHsymmPart (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨hsymmPart (Fin d) R μ, hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => by
      simp only [hsymmPart, map_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun i _ => aeval_snoc_zero_hsymm d i)⟩

/-- The complete homogeneous product symmetric function $`h_{\mu}`, read in {lean}`d` variables, is
the product of the complete homogeneous symmetric polynomials of the parts of {lean}`μ`. -/
@[simp]
theorem coe_stableSymmetricProj_stableHsymmPart (μ : n.Partition) (d : ℕ) :
    (stableSymmetricProj R n d (stableHsymmPart R μ) : MvPolynomial (Fin d) R) =
      hsymmPart (Fin d) R μ := by
  rw [stableHsymmPart, stableSymmetricProj_mk]

/-- The complete homogeneous product of the one-row partition $`(n)` is the complete homogeneous
symmetric function $`h_n`. -/
@[simp]
theorem stableHsymmPart_indiscrete (n : ℕ) :
    stableHsymmPart R (Nat.Partition.indiscrete n) = stableHsymm R n :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- *Changing the coefficients fixes the elementary product symmetric functions.* -/
@[simp]
theorem stableSymmetricMap_stableEsymmPart {S : Type*} [CommSemiring S] (f : R →+* S)
    (μ : n.Partition) : stableSymmetricMap f n (stableEsymmPart R μ) = stableEsymmPart S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [esymmPart, map_multiset_prod, Multiset.map_map, map_esymm]

/-- *Changing the coefficients fixes the complete homogeneous product symmetric functions.* -/
@[simp]
theorem stableSymmetricMap_stableHsymmPart {S : Type*} [CommSemiring S] (f : R →+* S)
    (μ : n.Partition) : stableSymmetricMap f n (stableHsymmPart R μ) = stableHsymmPart S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [hsymmPart, map_multiset_prod, Multiset.map_map, map_hsymm]

/-- *Evaluating the monomial of a multiplicity vector*: sending each variable $`X_r` to $`g(r + 1)`,
the monomial $`\prod_r X_r^{s(r)}` of the multiplicity vector $`s` of a partition {lean}`μ`
evaluates to the product of the values of {lean}`g` at the parts of {lean}`μ`. -/
theorem aeval_monomial_sigmaPartitionEquivFinsupp {A : Type*} [CommSemiring A] [Algebra R A]
    (g : ℕ → A) (μ : Σ n : ℕ, n.Partition) :
    aeval (fun r => g (r + 1)) (monomial (sigmaPartitionEquivFinsupp μ) (1 : R)) =
      (μ.2.parts.map g).prod := by
  rw [aeval_monomial, map_one, one_mul, prod_sigmaPartitionEquivFinsupp]

/-- *The monomial expansion of $`e_{\mu}`*: $`e_{\mu} = \sum_{\nu} M_{\mu\nu} m_{\nu}` among the
symmetric functions of degree {lean}`n`, the coefficients being the numbers of $`0`-$`1` matrices
with row sums the parts of {lean}`μ` and column sums the parts of $`\nu`. -/
theorem stableEsymmPart_eq_sum_zeroOneMatrixCount_smul_stableMsymm (μ : n.Partition) :
    stableEsymmPart R μ = ∑ ν : n.Partition, (μ.zeroOneMatrixCount ν : R) • stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm (Fin d) R μ]

/-- *The monomial expansion of $`h_{\mu}`*: $`h_{\mu} = \sum_{\nu} N_{\mu\nu} m_{\nu}` among the
symmetric functions of degree {lean}`n`, the coefficients being the numbers of matrices of natural
numbers with row sums the parts of {lean}`μ` and column sums the parts of $`\nu`. -/
theorem stableHsymmPart_eq_sum_natMatrixCount_smul_stableMsymm (μ : n.Partition) :
    stableHsymmPart R μ = ∑ ν : n.Partition, (μ.natMatrixCount ν : R) • stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [hsymmPart_eq_sum_natMatrixCount_smul_msymm (Fin d) R μ]

variable (n) in
/-- *The complete homogeneous symmetric function is the sum of the monomial symmetric
functions*: $`h_n = \sum_{\nu \vdash n} m_{\nu}`. -/
theorem stableHsymm_eq_sum_stableMsymm : stableHsymm R n = ∑ ν : n.Partition, stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [hsymm_eq_sum_msymm]

namespace SymmetricFunction

/-- *The elementary product symmetric function is the product of the elementary symmetric functions
of its parts*: $`e_{\mu} = e_{\mu_1} e_{\mu_2} \cdots` in the ring of symmetric functions. -/
theorem of_stableEsymmPart (μ : n.Partition) :
    of _ n (stableEsymmPart R μ) = (μ.parts.map fun i => of _ i (stableEsymm R i)).prod := by
  refine ext_specialization fun d => ?_
  simp [map_multiset_prod, Multiset.map_map, esymmPart]

/-- *The complete homogeneous product symmetric function is the product of the complete homogeneous
symmetric functions of its parts*: $`h_{\mu} = h_{\mu_1} h_{\mu_2} \cdots` in the ring of symmetric
functions. -/
theorem of_stableHsymmPart (μ : n.Partition) :
    of _ n (stableHsymmPart R μ) = (μ.parts.map fun i => of _ i (stableHsymm R i)).prod := by
  refine ext_specialization fun d => ?_
  simp [map_multiset_prod, Multiset.map_map, hsymmPart]

/-- *A product of complete homogeneous symmetric functions over an exponent vector is $`h_{\mu}`*:
for {lean}`a` on the alphabet {lean}`Fin d` of degree {lean}`n`, $`\prod_i h_{a_i} = h_{\mu}` for
the partition $`\mu` of the exponents of {lean}`a`, since $`h_0 = 1`. -/
theorem prod_of_stableHsymm {d : ℕ} (a : Fin d →₀ ℕ) (ha : a.degree = n) :
    ∏ i, of _ (a i) (stableHsymm R (a i)) =
      (of _ n (stableHsymmPart R (weightPartition a ha)) : SymmetricFunction R) := by
  rw [of_stableHsymmPart, prod_map_weightPartition_parts
    (φ := fun k => of _ k (stableHsymm R k)) (by rw [stableHsymm_zero, of_stableSymmetricOne])]

/-- *The monomials in the elementary symmetric functions are the elementary products*: the monomial
$`\prod_r X_r^{s(r)}` is sent to $`e_{\mu}` for the partition {lean}`μ` with $`s(r)` parts equal to
$`r + 1`. -/
theorem esymmAlgHom_monomial_sigmaPartitionEquivFinsupp (μ : Σ n : ℕ, n.Partition) :
    esymmAlgHom R (monomial (sigmaPartitionEquivFinsupp μ) 1) =
      of _ μ.1 (stableEsymmPart R μ.2) := by
  refine ext_specialization fun d => ?_
  rw [specialization_esymmAlgHom, specialization_of, coe_stableSymmetricProj_stableEsymmPart]
  exact aeval_monomial_sigmaPartitionEquivFinsupp R (esymm (Fin d) R) μ

/-- *The monomials in the complete homogeneous symmetric functions are the complete homogeneous
products*: the monomial $`\prod_r X_r^{s(r)}` is sent to $`h_{\mu}` for the partition {lean}`μ` with
$`s(r)` parts equal to $`r + 1`. -/
theorem hsymmAlgHom_monomial_sigmaPartitionEquivFinsupp (μ : Σ n : ℕ, n.Partition) :
    hsymmAlgHom R (monomial (sigmaPartitionEquivFinsupp μ) 1) =
      of _ μ.1 (stableHsymmPart R μ.2) := by
  refine ext_specialization fun d => ?_
  rw [specialization_hsymmAlgHom, specialization_of, coe_stableSymmetricProj_stableHsymmPart]
  exact aeval_monomial_sigmaPartitionEquivFinsupp R (hsymm (Fin d) R) μ

/-- *The monomials in the power sums are the power-sum products*: the monomial $`\prod_r X_r^{s(r)}`
is sent to $`p_{\mu}` for the partition {lean}`μ` with $`s(r)` parts equal to $`r + 1`. -/
theorem psumAlgHom_monomial_sigmaPartitionEquivFinsupp (μ : Σ n : ℕ, n.Partition) :
    psumAlgHom R (monomial (sigmaPartitionEquivFinsupp μ) 1) =
      of _ μ.1 (stablePsumPart R μ.2) := by
  refine ext_specialization fun d => ?_
  rw [specialization_psumAlgHom, specialization_of, coe_stableSymmetricProj_stablePsumPart]
  exact aeval_monomial_sigmaPartitionEquivFinsupp R (psum (Fin d) R) μ

end SymmetricFunction

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R] {n : ℕ}

variable {R} in
/-- *Pairing with $`h_{\mu}` reads off the monomial coordinate at {lean}`μ`*:
$`\langle h_{\mu}, f\rangle` is the coordinate of {lean}`f` at the monomial symmetric function
$`m_{\mu}`. This is the stable form of {name}`TauCeti.hallInner_hsymmPart_left`, read in the
alphabet {lean}`Fin n`. -/
theorem stableHallInner_stableHsymmPart_left (μ : n.Partition) (f : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableHsymmPart R μ) f = (stableMsymmBasis R n).repr f μ := by
  have hμ : μ.parts.card ≤ Fintype.card (Fin n) := by simpa using μ.card_parts_le
  have h : stableSymmetricProj R n n (stableHsymmPart R μ) =
      ⟨hsymmPart (Fin n) R μ, hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stableHsymmPart R μ n)
  rw [← hallInner_stableSymmetricProj le_rfl, h, hallInner_hsymmPart_left μ hμ,
    coeff_stableSymmetricProj f _ (degree_partWeight μ hμ), weightPartition_partWeight]

/-- *The monomial coordinates of $`e_{\mu}` are the numbers $`M_{\mu\nu}`*: the coordinate of
$`e_{\mu}` at $`m_{\nu}` is the number of $`0`-$`1` matrices with row sums the parts of {lean}`μ`
and column sums the parts of {lean}`ν`. -/
@[simp]
theorem stableMsymmBasis_repr_stableEsymmPart (μ ν : n.Partition) :
    (stableMsymmBasis R n).repr (stableEsymmPart R μ) ν = μ.zeroOneMatrixCount ν := by
  simp [stableEsymmPart_eq_sum_zeroOneMatrixCount_smul_stableMsymm, Finsupp.single_apply]

/-- *The monomial coordinates of $`h_{\mu}` are the numbers $`N_{\mu\nu}`*: the coordinate of
$`h_{\mu}` at $`m_{\nu}` is the number of matrices of natural numbers with row sums the parts of
{lean}`μ` and column sums the parts of {lean}`ν`. -/
@[simp]
theorem stableMsymmBasis_repr_stableHsymmPart (μ ν : n.Partition) :
    (stableMsymmBasis R n).repr (stableHsymmPart R μ) ν = μ.natMatrixCount ν := by
  simp [stableHsymmPart_eq_sum_natMatrixCount_smul_stableMsymm, Finsupp.single_apply]

namespace SymmetricFunction

/-- *The elementary basis of the ring of symmetric functions*: the elementary products $`e_{\mu}`,
over all partitions $`\mu` of all degrees, form an {lean}`R`-basis of $`\Lambda_R` over every
commutative ring. It is the monomial basis of $`R[X_0, X_1, \ldots]` carried along the free
generation by the $`e_r`; its vectors are read off by
{forward}`TauCeti.SymmetricFunction.esymmPartBasis_apply`. -/
noncomputable def esymmPartBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  ((basisMonomials ℕ R).map (esymmAlgEquiv R).toLinearEquiv).reindex
    sigmaPartitionEquivFinsupp.symm

/-- *The vectors of the elementary basis of $`\Lambda_R` are the elementary products.* -/
@[simp]
theorem esymmPartBasis_apply (μ : Σ n : ℕ, n.Partition) :
    esymmPartBasis R μ = of _ μ.1 (stableEsymmPart R μ.2) := by
  simp [esymmPartBasis, esymmAlgHom_monomial_sigmaPartitionEquivFinsupp]

/-- *The complete homogeneous basis of the ring of symmetric functions*: the complete homogeneous
products $`h_{\mu}`, over all partitions $`\mu` of all degrees, form an {lean}`R`-basis of
$`\Lambda_R` over every commutative ring. It is the monomial basis of $`R[X_0, X_1, \ldots]` carried
along the free generation by the $`h_r`; its vectors are read off by
{forward}`TauCeti.SymmetricFunction.hsymmPartBasis_apply`. -/
noncomputable def hsymmPartBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  ((basisMonomials ℕ R).map (hsymmAlgEquiv R).toLinearEquiv).reindex
    sigmaPartitionEquivFinsupp.symm

/-- *The vectors of the complete homogeneous basis of $`\Lambda_R` are the complete homogeneous
products.* -/
@[simp]
theorem hsymmPartBasis_apply (μ : Σ n : ℕ, n.Partition) :
    hsymmPartBasis R μ = of _ μ.1 (stableHsymmPart R μ.2) := by
  simp [hsymmPartBasis, hsymmAlgHom_monomial_sigmaPartitionEquivFinsupp]

/-- *The complete homogeneous basis vector $`h_{\mu}` is a product of complete homogeneous symmetric
functions*: $`h_{\mu} = \prod_i h_{a_i}` for the exponent vector $`a` of the row lengths of
{lean}`μ`. -/
theorem hsymmPartBasis_eq_prod (μ : Σ n : ℕ, n.Partition) :
    hsymmPartBasis R μ = ∏ i, of _ (rowLenWeight μ.1 (YoungDiagram.ofPartition μ.2) i)
      (stableHsymm R (rowLenWeight μ.1 (YoungDiagram.ofPartition μ.2) i)) := by
  rw [hsymmPartBasis_apply,
    prod_of_stableHsymm R _ (degree_rowLenWeight_ofPartition μ.2 μ.2.card_parts_le),
    weightPartition_rowLenWeight μ.2 μ.2.card_parts_le]

variable {R}

/-- *Pairing with $`\prod_i h_{a_i}` reads off a coefficient*: for an exponent vector {lean}`a` on
the alphabet {lean}`Fin d`, $`\langle \prod_i h_{a_i}, x\rangle` is the coefficient of $`x^a` in the
specialization of {lean}`x` to {lean}`Fin d`. -/
theorem hallInner_prod_of_stableHsymm {d : ℕ} (a : Fin d →₀ ℕ) (x : SymmetricFunction R) :
    hallInner R (∏ i, (of _ (a i) (stableHsymm R (a i)) : SymmetricFunction R)) x =
      (specialization R d x).coeff a := by
  rw [prod_of_stableHsymm R a rfl, hallInner_of_left, stableHallInner_stableHsymmPart_left,
    coeff_specialization, monomialBasis_repr_apply]

/-- *The Hall inner product of two products of complete homogeneous symmetric functions counts
matrices*: $`\langle \prod_i h_{a_i}, \prod_j h_{b_j}\rangle` is the number, cast to the coefficient
ring {lean}`R`, of matrices of natural numbers whose $`i`-th row sums to $`a_i` and whose $`j`-th
column sums to $`b_j`. It is $`0` when the totals of {lean}`a` and {lean}`b` differ. -/
theorem hallInner_prod_of_stableHsymm_prod_of_stableHsymm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : ι → ℕ) (b : κ → ℕ) :
    hallInner R (∏ i, (of _ (a i) (stableHsymm R (a i)) : SymmetricFunction R))
        (∏ j, (of _ (b j) (stableHsymm R (b j)) : SymmetricFunction R)) =
      ((marginMatrices a b).card : R) := by
  -- Label the columns by `Fin e`, and read `b` as an exponent vector `t` on that alphabet.
  let e := (Fintype.equivFin κ).symm
  obtain ⟨t, ht⟩ : ∃ t : Fin (Fintype.card κ) →₀ ℕ, ⇑t = b ∘ e :=
    ⟨Finsupp.equivFunOnFinite.symm _, Finsupp.coe_equivFunOnFinite_symm _⟩
  have hb : ∏ j, (of _ (b j) (stableHsymm R (b j)) : SymmetricFunction R) =
      ∏ k, of _ (t k) (stableHsymm R (t k)) := by
    rw [← Equiv.prod_comp e, ht]
    simp only [Function.comp_apply]
  rw [hb, hallInner_comm, hallInner_prod_of_stableHsymm, map_prod]
  simp only [specialization_of, coe_stableSymmetricProj_stableHsymm]
  rw [coeff_prod_hsymm, ht, ← card_marginMatrices_comp_equiv (Equiv.refl ι) e, Equiv.coe_refl,
    Function.comp_id]

/-- *$`\omega(e_{\mu}) = h_{\mu}`.* -/
@[simp]
theorem omega_of_stableEsymmPart (μ : n.Partition) :
    omega R (of _ n (stableEsymmPart R μ)) = of _ n (stableHsymmPart R μ) := by
  rw [of_stableEsymmPart, of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
  simp

/-- *$`\omega(h_{\mu}) = e_{\mu}`.* -/
@[simp]
theorem omega_of_stableHsymmPart (μ : n.Partition) :
    omega R (of _ n (stableHsymmPart R μ)) = of _ n (stableEsymmPart R μ) := by
  rw [← omega_of_stableEsymmPart, omega_omega]

/-- *$`\omega` carries the elementary basis to the complete homogeneous basis.* -/
theorem esymmPartBasis_map_omega :
    (esymmPartBasis R).map (omega R).toLinearEquiv = hsymmPartBasis R :=
  Module.Basis.eq_of_apply_eq fun μ => by simp

/-- *$`\omega` is an isometry of the Hall inner product.* It permutes the Schur basis, which is
orthonormal, by partition conjugation. -/
@[simp]
theorem hallInner_omega_omega (x y : SymmetricFunction R) :
    hallInner R (omega R x) (omega R y) = hallInner R x y := by
  have h : (hallInner R).compl₁₂ (omega R).toLinearMap (omega R).toLinearMap = hallInner R := by
    have hω (μ : Σ n : ℕ, n.Partition) :
        omega R (schurBasis R μ) = schurBasis R ⟨μ.1, μ.2.conjugate⟩ := by
      rw [schurBasis_apply, schurBasis_apply, omega_of_stableSchur]
    have hinj : Function.Injective fun μ : Σ n : ℕ, n.Partition =>
        (⟨μ.1, μ.2.conjugate⟩ : Σ n : ℕ, n.Partition) :=
      Function.LeftInverse.injective (g := fun μ => ⟨μ.1, μ.2.conjugate⟩) fun μ => by
        simp [_root_.Nat.Partition.conjugate_conjugate]
    refine (schurBasis R).ext fun μ => (schurBasis R).ext fun ν => ?_
    simp only [LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply, hω, hallInner_schurBasis,
      hinj.eq_iff]
  exact LinearMap.congr_fun₂ h x y

/-- *$`\omega` is self-adjoint for the Hall inner product*:
$`\langle\omega x, y\rangle = \langle x, \omega y\rangle`, since $`\omega` is an isometric
involution. -/
theorem hallInner_omega_left (x y : SymmetricFunction R) :
    hallInner R (omega R x) y = hallInner R x (omega R y) := by
  rw [← hallInner_omega_omega, omega_omega]

/-- *Changing the coefficients commutes with the Hall inner product*:
$`\langle f_* x, f_* y\rangle = f(\langle x, y\rangle)` for a ring homomorphism {lean}`f : R →+* S`.
-/
@[simp]
theorem hallInner_map {S : Type*} [CommRing S] (f : R →+* S) (x y : SymmetricFunction R) :
    hallInner S (map f x) (map f y) = f (hallInner R x y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n g => simp [hallInner_of_left, stableHallInner_apply, map_sum]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

end SymmetricFunction

/-- *$`\omega(e_{\mu}) = h_{\mu}`* among the symmetric functions of degree {lean}`n`. -/
@[simp]
theorem stableOmega_stableEsymmPart (μ : n.Partition) :
    stableOmega R n (stableEsymmPart R μ) = stableHsymmPart R μ := by
  have h := SymmetricFunction.omega_of_stableEsymmPart (R := R) μ
  rw [SymmetricFunction.omega_of] at h
  exact DirectSum.of_injective n h

/-- *$`\omega(h_{\mu}) = e_{\mu}`* among the symmetric functions of degree {lean}`n`. -/
@[simp]
theorem stableOmega_stableHsymmPart (μ : n.Partition) :
    stableOmega R n (stableHsymmPart R μ) = stableEsymmPart R μ := by
  rw [← stableOmega_stableEsymmPart, stableOmega_stableOmega]

/-- *The involution $`\omega` in degree {lean}`n` is an isometry of the Hall inner product.* -/
@[simp]
theorem stableHallInner_stableOmega (f g : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableOmega R n f) (stableOmega R n g) = stableHallInner R n f g := by
  rw [← SymmetricFunction.hallInner_of_of, ← SymmetricFunction.omega_of,
    ← SymmetricFunction.omega_of, SymmetricFunction.hallInner_omega_omega,
    SymmetricFunction.hallInner_of_of]

/-- *The forgotten symmetric function* $`f_{\mu} = \omega(m_{\mu})` of a partition {lean}`μ` of
{lean}`n`, the image of the monomial symmetric function under the involution $`\omega`. -/
noncomputable def stableForgotten (μ : n.Partition) : stableSymmetricSubmodule R n :=
  stableOmega R n (stableMsymm R μ)

/-- $`\omega` sends the monomial symmetric function $`m_{\mu}` to the forgotten symmetric function
$`f_{\mu}`. -/
@[simp]
theorem stableOmega_stableMsymm (μ : n.Partition) :
    stableOmega R n (stableMsymm R μ) = stableForgotten R μ :=
  (rfl)

/-- $`\omega` sends the forgotten symmetric function $`f_{\mu}` back to the monomial symmetric
function $`m_{\mu}`. -/
@[simp]
theorem stableOmega_stableForgotten (μ : n.Partition) :
    stableOmega R n (stableForgotten R μ) = stableMsymm R μ := by
  rw [← stableOmega_stableMsymm, stableOmega_stableOmega]

variable (n) in
/-- *The forgotten basis of the symmetric functions of degree {lean}`n`*: the forgotten symmetric
functions $`f_{\mu}` of the partitions $`\mu` of {lean}`n`, the image of the monomial basis under
$`\omega`. -/
noncomputable def stableForgottenBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableMsymmBasis R n).map (stableOmega R n)

/-- *The vectors of the forgotten basis are the forgotten symmetric functions.* -/
@[simp]
theorem stableForgottenBasis_apply (μ : n.Partition) :
    stableForgottenBasis R n μ = stableForgotten R μ := by
  rw [stableForgottenBasis, Module.Basis.map_apply, stableMsymmBasis_apply, stableForgotten]

/-- *The complete homogeneous products and the monomial symmetric functions are dual for the Hall
inner product*: $`\langle h_{\mu}, m_{\nu}\rangle = \delta_{\mu\nu}` for partitions {lean}`μ` and
{lean}`ν` of {lean}`n`. -/
@[simp]
theorem stableHallInner_stableHsymmPart_stableMsymm (μ ν : n.Partition) :
    stableHallInner R n (stableHsymmPart R μ) (stableMsymm R ν) = if μ = ν then 1 else 0 := by
  rw [stableHallInner_stableHsymmPart_left, ← stableMsymmBasis_apply, Module.Basis.repr_self,
    Finsupp.coe_single, Pi.single_apply]

/-- *The elementary products and the forgotten symmetric functions are dual for the Hall inner
product*: $`\langle e_{\mu}, f_{\nu}\rangle = \delta_{\mu\nu}` for partitions {lean}`μ` and
{lean}`ν` of {lean}`n`, the image under the isometry $`\omega` of
$`\langle h_{\mu}, m_{\nu}\rangle = \delta_{\mu\nu}`. -/
@[simp]
theorem stableHallInner_stableEsymmPart_stableForgotten (μ ν : n.Partition) :
    stableHallInner R n (stableEsymmPart R μ) (stableForgotten R ν) = if μ = ν then 1 else 0 := by
  rw [← stableOmega_stableHsymmPart, ← stableOmega_stableMsymm, stableHallInner_stableOmega,
    stableHallInner_stableHsymmPart_stableMsymm]

namespace SymmetricFunction

/-- *The forgotten basis of the ring of symmetric functions*: the forgotten symmetric functions
$`f_{\mu} = \omega(m_{\mu})`, over all partitions $`\mu` of all degrees, the image of the monomial
basis under $`\omega`; its vectors are read off by
{forward}`TauCeti.SymmetricFunction.forgottenBasis_apply`. -/
noncomputable def forgottenBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  (monomialBasis R).map (omega R).toLinearEquiv

variable {R}

/-- $`\omega(m_{\mu}) = f_{\mu}` in $`\Lambda_R`. -/
@[simp]
theorem omega_of_stableMsymm (μ : n.Partition) :
    omega R (of _ n (stableMsymm R μ)) = of _ n (stableForgotten R μ) := by
  rw [omega_of, stableOmega_stableMsymm]

/-- $`\omega(f_{\mu}) = m_{\mu}` in $`\Lambda_R`. -/
@[simp]
theorem omega_of_stableForgotten (μ : n.Partition) :
    omega R (of _ n (stableForgotten R μ)) = of _ n (stableMsymm R μ) := by
  rw [omega_of, stableOmega_stableForgotten]

/-- *The vectors of the forgotten basis of $`\Lambda_R` are the forgotten symmetric functions.* -/
@[simp]
theorem forgottenBasis_apply (μ : Σ n : ℕ, n.Partition) :
    forgottenBasis R μ = of _ μ.1 (stableForgotten R μ.2) := by
  rw [forgottenBasis, Module.Basis.map_apply, monomialBasis_apply]
  exact omega_of_stableMsymm _

/-- *Pairing a monomial symmetric function with a product of complete homogeneous ones*: for a
partition {lean}`μ` and a multiset {lean}`s` of positive integers,
$`\langle m_{\mu}, \prod_{i \in s} h_i\rangle` is $`1` when the parts of {lean}`μ` are {lean}`s`,
and $`0` otherwise. This is the duality $`\langle h_{\rho}, m_{\mu}\rangle = \delta_{\rho\mu}` with
$`\rho` the partition with parts {lean}`s`, which may partition a different number than {lean}`μ`.
-/
theorem hallInner_of_stableMsymm_prod_map_of_stableHsymm (μ : n.Partition) {s : Multiset ℕ}
    (hs : ∀ i ∈ s, 0 < i) :
    hallInner R (of _ n (stableMsymm R μ)) (s.map fun i => of _ i (stableHsymm R i)).prod =
      if μ.parts = s then 1 else 0 := by
  obtain ⟨d, ρ, rfl⟩ : ∃ (d : ℕ) (ρ : d.Partition), ρ.parts = s := ⟨_, ⟨s, hs _, rfl⟩, rfl⟩
  rw [← of_stableHsymmPart]
  by_cases hn : n = d
  · subst hn
    rw [hallInner_of_of, stableHallInner_comm, stableHallInner_stableHsymmPart_stableMsymm]
    exact if_congr ⟨fun h => h ▸ rfl, fun h => Nat.Partition.ext h.symm⟩ rfl rfl
  · rw [hallInner_of_of_of_ne hn,
      ite_eq_right fun h => absurd (by rw [← μ.parts_sum, h, ρ.parts_sum]) hn]

/-- *The complete homogeneous symmetric functions are orthonormal*:
$`\langle h_m, h_n\rangle = \delta_{mn}`, since $`h_n` is the Schur function $`s_n`. -/
@[simp]
theorem hallInner_of_stableHsymm_of_stableHsymm (m n : ℕ) :
    hallInner R (of _ m (stableHsymm R m)) (of _ n (stableHsymm R n)) =
      if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [← stableSchur_indiscrete]
  · exact hallInner_of_of_of_ne h _ _

/-- *The elementary symmetric functions are orthonormal*: $`\langle e_m, e_n\rangle = \delta_{mn}`,
since $`e_n` is the Schur function $`s_{1^n}`. -/
@[simp]
theorem hallInner_of_stableEsymm_of_stableEsymm (m n : ℕ) :
    hallInner R (of _ m (stableEsymm R m)) (of _ n (stableEsymm R n)) =
      if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [← stableSchur_ones]
  · exact hallInner_of_of_of_ne h _ _

/-- *Pairing elementary with complete homogeneous symmetric functions*: $`\langle e_m, h_n\rangle`
is $`1` when $`m = n \le 1`, and $`0` otherwise, since $`s_{1^n} = s_n` exactly when $`n \le 1`. -/
@[simp]
theorem hallInner_of_stableEsymm_of_stableHsymm (m n : ℕ) :
    hallInner R (of _ m (stableEsymm R m)) (of _ n (stableHsymm R n)) =
      if m = n ∧ m ≤ 1 then 1 else 0 := by
  by_cases h : m = n
  · subst h
    rw [hallInner_of_of, ← stableSchur_ones, ← stableSchur_indiscrete, stableHallInner_stableSchur]
    refine if_congr ?_ rfl rfl
    rw [← Nat.Partition.card_parts_le_one_iff, Nat.Partition.ones_parts, Multiset.card_replicate,
      and_iff_right rfl]
  · rw [hallInner_of_of_of_ne h, ite_eq_right fun h' => absurd h'.1 h]

/-- *Pairing complete homogeneous with elementary symmetric functions*: $`\langle h_m, e_n\rangle`
is $`1` when $`m = n \le 1`, and $`0` otherwise. -/
@[simp]
theorem hallInner_of_stableHsymm_of_stableEsymm (m n : ℕ) :
    hallInner R (of _ m (stableHsymm R m)) (of _ n (stableEsymm R n)) =
      if m = n ∧ m ≤ 1 then 1 else 0 := by
  rw [hallInner_comm, hallInner_of_stableEsymm_of_stableHsymm]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩ rfl rfl

end SymmetricFunction

end CommRing

/-! ### The Schur expansions of $`h_{\mu}` and $`e_{\mu}` -/

section Kostka

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- *$`h_{\mu} = \sum_{\lambda} K_{\lambda\mu} s_{\lambda}`*: the complete homogeneous product
symmetric function of a partition {lean}`μ` of {lean}`n` expands in the Schur functions of degree
{lean}`n`, with the Kostka numbers $`K_{\lambda\mu}` as coefficients. -/
theorem stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur (μ : n.Partition) :
    stableHsymmPart R μ = ∑ ν : n.Partition, (kostkaNumber ν μ : R) • stableSchur R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [hsymmPart_eq_sum_kostkaNumber_smul_schurPoly]

/-- *$`e_{\mu} = \sum_{\lambda} K_{\lambda^t\mu} s_{\lambda}`*: the elementary product symmetric
function of a partition {lean}`μ` of {lean}`n` expands in the Schur functions of degree {lean}`n`,
the coefficient of $`s_{\lambda}` being the Kostka number $`K_{\lambda^t\mu}` of the conjugate
partition $`\lambda^t`. -/
theorem stableEsymmPart_eq_sum_kostkaNumber_conjugate_smul_stableSchur (μ : n.Partition) :
    stableEsymmPart R μ =
      ∑ ν : n.Partition, (kostkaNumber ν.conjugate μ : R) • stableSchur R ν := by
  -- Over `ℤ`, apply `ω` to `h_μ = ∑_λ K_{λμ} s_λ` and reindex the sum by conjugation.
  have hℤ : stableEsymmPart ℤ μ =
      ∑ ν : n.Partition, (kostkaNumber ν.conjugate μ : ℤ) • stableSchur ℤ ν := by
    rw [← stableOmega_stableHsymmPart, stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur,
      map_sum]
    exact Fintype.sum_bijective _ (Function.Involutive.bijective
      _root_.Nat.Partition.conjugate_conjugate) _ _ fun ν => by
        simp [_root_.Nat.Partition.conjugate_conjugate]
  -- The coefficients are natural numbers, so the identity descends to `ℕ`, where it is
  -- transported to `R` by the change of coefficients.
  have hℕ : stableEsymmPart ℕ μ =
      ∑ ν : n.Partition, kostkaNumber ν.conjugate μ • stableSchur ℕ ν :=
    stableSymmetricMap_injective (Nat.castRingHom ℤ) Nat.cast_injective (by simpa using hℤ)
  simpa using congrArg (stableSymmetricMap (Nat.castRingHom R) n) hℕ

end Kostka

section KostkaCommRing

variable (R : Type*) [CommRing R] {n : ℕ}

/-- *The Schur coordinates of $`h_{\mu}` are the Kostka numbers*: the coordinate of $`h_{\mu}` at
$`s_{\lambda}` is $`K_{\lambda\mu}`. -/
@[simp]
theorem stableSchurBasis_repr_stableHsymmPart (μ ν : n.Partition) :
    (stableSchurBasis R n).repr (stableHsymmPart R μ) ν = kostkaNumber ν μ := by
  simp [stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur, Finsupp.single_apply]

/-- *The Schur coordinates of $`e_{\mu}` are Kostka numbers*: the coordinate of $`e_{\mu}` at
$`s_{\lambda}` is $`K_{\lambda^t\mu}`. -/
@[simp]
theorem stableSchurBasis_repr_stableEsymmPart (μ ν : n.Partition) :
    (stableSchurBasis R n).repr (stableEsymmPart R μ) ν = kostkaNumber ν.conjugate μ := by
  simp [stableEsymmPart_eq_sum_kostkaNumber_conjugate_smul_stableSchur, Finsupp.single_apply]

end KostkaCommRing

section Rat

variable (R : Type*) [CommRing R] [Algebra ℚ R]

namespace SymmetricFunction

/-- *The power-sum basis of the ring of symmetric functions over a $`\mathbb{Q}`-algebra*: the
power-sum products $`p_{\mu}`, over all partitions $`\mu` of all degrees, form an {lean}`R`-basis of
$`\Lambda_R`. It is the monomial basis of $`R[X_0, X_1, \ldots]` carried along the power-sum
presentation; its vectors are read off by {forward}`TauCeti.SymmetricFunction.psumPartBasis_apply`.
-/
noncomputable def psumPartBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  ((basisMonomials ℕ R).map (psumAlgEquiv R).toLinearEquiv).reindex
    sigmaPartitionEquivFinsupp.symm

/-- *The vectors of the power-sum basis of $`\Lambda_R` are the power-sum products.* -/
@[simp]
theorem psumPartBasis_apply (μ : Σ n : ℕ, n.Partition) :
    psumPartBasis R μ = of _ μ.1 (stablePsumPart R μ.2) := by
  simp [psumPartBasis, psumAlgHom_monomial_sigmaPartitionEquivFinsupp]

end SymmetricFunction

end Rat

end TauCeti
