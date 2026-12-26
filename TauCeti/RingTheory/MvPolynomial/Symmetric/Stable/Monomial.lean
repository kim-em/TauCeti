/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MonomialProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The monomial symmetric functions and the monomial basis

The monomial symmetric polynomials $`m_{\mu} =` {forward_lean}`MvPolynomial.msymm (Fin d) R μ` are
stable under setting the last variable to zero ({name}`TauCeti.aeval_snoc_zero_msymm`), so each
partition $`\mu` of $`n` gives a symmetric function of degree $`n`, the *monomial symmetric
function* {forward}`TauCeti.stableMsymm` R μ. Over a commutative ring these form a basis of the
symmetric functions of degree $`n`, and over all $`n` a basis of the ring $`\Lambda_R` of symmetric
functions.

The coordinates in this basis are coefficients. A symmetric function $`f` of degree $`n` specializes
in $`d` variables to $`\sum_{\mu} c_{\mu} m_{\mu}`, and $`m_{\mu}` is the sum of the monomials whose
nonzero exponents are the parts of $`\mu`; so the coefficient of the monomial $`x^e` in that
specialization is the coordinate of $`f` at the partition of the exponents of $`e`
({forward}`TauCeti.coeff_stableSymmetricProj`). In particular the coordinate at $`\mu` is the
coefficient of $`x_0^{\mu_0} x_1^{\mu_1} \cdots` in any alphabet with at least as many letters as
$`\mu` has parts ({forward}`TauCeti.stableMsymmBasis_repr_apply`). Unlike the Schur coordinates, no
bound by the degree is needed. So for any order on $`R` the monomial coordinates are nonnegative
exactly when all coefficients of all specializations are.

In fewer variables than parts $`m_{\mu}` specializes to zero, and over a nontrivial ring only then
({forward}`TauCeti.stableSymmetricProj_stableMsymm_eq_zero_iff`). The monomial symmetric functions
are fixed by every change of coefficients, which therefore acts on the monomial coordinates by the
ring homomorphism itself.

The power-sum products expand in the monomial symmetric functions with natural-number coefficients:
$`p_{\mu} = \sum_{\nu} \operatorname{mergeCount}(\mu, \nu) \cdot m_{\nu}`, where
{forward_lean}`Nat.Partition.mergeCount μ ν` counts the ways of merging the parts of $`\mu` into
those of $`\nu` ({forward}`TauCeti.stablePsumPart_eq_sum_mergeCount_smul_stableMsymm`). These counts
are the monomial coordinates of $`p_{\mu}`
({forward}`TauCeti.stableMsymmBasis_repr_stablePsumPart`), the transition matrix from the power sums
to the monomial symmetric functions.

The Schur functions expand in the monomial basis with the Kostka numbers as coefficients,
$`s_{\mu} = \sum_{\nu} K_{\mu\nu} m_{\nu}`, since the Schur polynomials do so in every finite
alphabet ({name}`TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm`).

The product of two monomial symmetric functions is
$`m_{\mu} m_{\nu} = \sum_{\kappa} a^{\kappa}_{\mu\nu} m_{\kappa}`, with the structure constants
{forward_lean}`Nat.Partition.msymmMulCoeff μ ν κ` counting the ways of splitting the exponents
$`(\kappa_0, \kappa_1, \ldots)` into an exponent vector of shape $`\mu` and one of shape $`\nu`. It
is the product rule {name}`TauCeti.msymm_mul_msymm` in every finite alphabet at once
({forward}`TauCeti.stableSymmetricMul_stableMsymm_stableMsymm`); so the structure constants are the
monomial coordinates of $`m_{\mu} m_{\nu}`.

## Main definitions

* {forward}`TauCeti.stableMsymm` R μ: the monomial symmetric function $`m_{\mu}` of a partition
  $`\mu`.
* {forward}`TauCeti.stableMsymmBasis` R n: over a commutative ring, the monomial basis of the
  symmetric functions of degree $`n`.
* {forward}`TauCeti.SymmetricFunction.monomialBasis` R: over a commutative ring, the monomial basis
  of $`\Lambda_R`, indexed by $`\Sigma_{n} \operatorname{Partition}(n)`.

## Main results

* {forward}`TauCeti.stableSymmetricProj_stableMsymm_eq_zero_iff`: $`m_{\mu}` vanishes in $`d`
  variables exactly when $`\mu` has more than $`d` parts.
* {forward}`TauCeti.coeff_stableSymmetricProj`, {forward}`TauCeti.stableMsymmBasis_repr_apply`: the
  monomial coordinates are the coefficients of the specializations.
* {forward}`TauCeti.SymmetricFunction.coeff_specialization`,
  {forward}`TauCeti.SymmetricFunction.monomialBasis_repr_eq_coeff_specialization`: the same in
  $`\Lambda_R`.
* {forward}`TauCeti.SymmetricFunction.forall_monomialBasis_repr_nonneg_iff`: the monomial
  coordinates are nonnegative exactly when the coefficients of all specializations are.
* {forward}`TauCeti.stableMsymmBasis_repr_stableSymmetricMap`: the monomial coordinates are natural
  in the coefficient ring; with {name}`TauCeti.SymmetricFunction.map_apply` the same holds in
  $`\Lambda_R`.
* {forward}`TauCeti.stablePsumPart_eq_sum_mergeCount_smul_stableMsymm`,
  {forward}`TauCeti.stableMsymmBasis_repr_stablePsumPart`:
  *$`p_{\mu} = \sum_{\nu} \operatorname{mergeCount}(\mu, \nu) \cdot m_{\nu}`*.
* {forward}`TauCeti.stableSchur_eq_sum_kostkaNumber_smul_stableMsymm`,
  {forward}`TauCeti.stableMsymmBasis_repr_stableSchur`: $`s_{\mu} = \sum_{\nu} K_{\mu\nu} m_{\nu}`,
  so the monomial coordinates of a Schur function are the Kostka numbers.
* {forward}`TauCeti.stableSymmetricMul_stableMsymm_stableMsymm`,
  {forward}`TauCeti.SymmetricFunction.of_stableMsymm_mul_of_stableMsymm`: *the product rule*
  $`m_{\mu} m_{\nu} = \sum_{\kappa} a^{\kappa}_{\mu\nu} m_{\kappa}`, in degree $`m + n` and in
  $`\Lambda_R`.
* {forward}`TauCeti.stableMsymmBasis_repr_stableSymmetricMul_stableMsymm_stableMsymm`,
  {forward}`TauCeti.SymmetricFunction.monomialBasis_repr_of_stableMsymm_mul_of_stableMsymm`: the
  monomial coordinates of $`m_{\mu} m_{\nu}` are the structure constants $`a^{\kappa}_{\mu\nu}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2: the monomial symmetric functions $`m_{\lambda}` and the fact that they form a
  $`\mathbb{Z}`-basis of $`\Lambda^n` and of $`\Lambda`, (2.1)–(2.2); Section 6, the transition
  matrix $`L(p, m)`.
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.3, for the product of two monomial
  symmetric functions.
-/

public section

namespace TauCeti

open MvPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R] {m n : ℕ}

variable (R) in
/-- *The monomial symmetric function* $`m_{\mu}` of a partition {lean}`μ` of {lean}`n`: the
compatible family of the monomial symmetric polynomials of {lean}`μ` in all finite alphabets. -/
noncomputable def stableMsymm (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨msymm (Fin d) R μ, msymm_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => aeval_snoc_zero_msymm R d μ⟩

/-- The projection of a monomial symmetric function to {lean}`d` variables is the monomial symmetric
polynomial in {lean}`d` variables. -/
@[simp]
theorem coe_stableSymmetricProj_stableMsymm (d : ℕ) (μ : n.Partition) :
    (stableSymmetricProj R n d (stableMsymm R μ) : MvPolynomial (Fin d) R) =
      msymm (Fin d) R μ := by
  rw [stableMsymm, stableSymmetricProj_mk]

/-- *A monomial symmetric function vanishes in {lean}`d` variables exactly when its partition has
more than {lean}`d` parts*, over a nontrivial coefficient semiring. -/
@[simp]
theorem stableSymmetricProj_stableMsymm_eq_zero_iff [Nontrivial R] (d : ℕ) (μ : n.Partition) :
    stableSymmetricProj R n d (stableMsymm R μ) = 0 ↔ d < μ.parts.card := by
  rw [← Submodule.coe_eq_zero, coe_stableSymmetricProj_stableMsymm, msymm_eq_zero_iff,
    Fintype.card_fin]

/-- *The unit of the symmetric functions is the monomial symmetric function of the empty
partition.* -/
@[simp]
theorem stableMsymm_indiscrete_zero :
    stableMsymm R (Nat.Partition.indiscrete 0) = stableSymmetricOne R :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- *Changing the coefficients fixes the monomial symmetric functions.* -/
@[simp]
theorem stableSymmetricMap_stableMsymm {S : Type*} [CommSemiring S] (f : R →+* S)
    (μ : n.Partition) : stableSymmetricMap f n (stableMsymm R μ) = stableMsymm S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- *The monomial expansion of a power-sum product symmetric function*:
$`p_{\mu} = \sum_{\nu} \operatorname{mergeCount}(\mu, \nu) \cdot m_{\nu}`, where
{forward_lean}`Nat.Partition.mergeCount μ ν` is the number of ways of merging the parts of {lean}`μ`
into those of $`\nu`. -/
theorem stablePsumPart_eq_sum_mergeCount_smul_stableMsymm (μ : n.Partition) :
    stablePsumPart R μ = ∑ ν : n.Partition, (Nat.Partition.mergeCount μ ν : R) • stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [psumPart_eq_sum_mergeCount_smul_msymm]

/-- *The monomial expansion of a Schur function*: $`s_{\mu} = \sum_{\nu} K_{\mu\nu} m_{\nu}` among
the symmetric functions of degree {lean}`n`, the coefficients being the Kostka numbers. -/
theorem stableSchur_eq_sum_kostkaNumber_smul_stableMsymm (μ : n.Partition) :
    stableSchur R μ = ∑ ν : n.Partition, (kostkaNumber μ ν : R) • stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [schurPoly_eq_sum_kostkaNumber_smul_msymm R μ]

/-- *The product rule for the monomial symmetric functions* in degree $`m + n`:
$`m_{\mu} m_{\nu} = \sum_{\kappa} a^{\kappa}_{\mu\nu} m_{\kappa}`, the sum running over the
partitions $`\kappa` of $`m + n`, with the structure constants {name}`Nat.Partition.msymmMulCoeff`.
-/
theorem stableSymmetricMul_stableMsymm_stableMsymm (μ : m.Partition) (ν : n.Partition) :
    stableSymmetricMul R m n (stableMsymm R μ) (stableMsymm R ν) =
      ∑ κ : (m + n).Partition, (μ.msymmMulCoeff ν κ : R) • stableMsymm R κ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableMsymm,
    coe_stableSymmetricProj_stableMsymm, msymm_mul_msymm, map_sum, Submodule.coe_sum]
  simp only [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableMsymm]

namespace SymmetricFunction

/-- *The product rule for the monomial symmetric functions* in $`\Lambda_R`:
$`m_{\mu} m_{\nu} = \sum_{\kappa} a^{\kappa}_{\mu\nu} m_{\kappa}`, the sum running over the
partitions $`\kappa` of $`m + n`, with the structure constants {name}`Nat.Partition.msymmMulCoeff`.
-/
theorem of_stableMsymm_mul_of_stableMsymm (μ : m.Partition) (ν : n.Partition) :
    (DirectSum.of _ m (stableMsymm R μ) * DirectSum.of _ n (stableMsymm R ν) :
        SymmetricFunction R) =
      ∑ κ : (m + n).Partition,
        (μ.msymmMulCoeff ν κ : R) • DirectSum.of _ (m + n) (stableMsymm R κ) := by
  rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableSymmetricMul_stableMsymm_stableMsymm]
  simp_rw [← DirectSum.lof_eq_of R]
  rw [map_sum]
  simp only [map_smul]

end SymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R n) in
/-- *The monomial basis of the symmetric functions of degree {lean}`n`*: the monomial symmetric
functions $`m_{\mu}`, for all partitions $`\mu` of {lean}`n`, are an {lean}`R`-basis. The basis
vectors are read off by {forward}`TauCeti.stableMsymmBasis_apply`, and the coordinates by
{forward}`TauCeti.stableMsymmBasis_repr_apply`. -/
noncomputable def stableMsymmBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  ((msymmBasis (Fin n) R n).reindex
      (partitionEquivSchurIndex (Fin n) n (by simp)).symm).map
    (stableSymmetricProjEquiv R le_rfl).symm

/-- *The vectors of the monomial basis are the monomial symmetric functions.* -/
@[simp]
theorem stableMsymmBasis_apply (μ : n.Partition) : stableMsymmBasis R n μ = stableMsymm R μ := by
  refine (stableSymmetricProjEquiv R le_rfl).injective (Subtype.ext ?_)
  simp [stableMsymmBasis]

/-- *The monomial coordinates of a monomial symmetric function*: $`m_{\mu}` is the basis vector of
index {lean}`μ`. -/
@[simp]
theorem stableMsymmBasis_repr_stableMsymm (μ : n.Partition) :
    (stableMsymmBasis R n).repr (stableMsymm R μ) = Finsupp.single μ 1 := by
  rw [← stableMsymmBasis_apply, Module.Basis.repr_self]

/-- *The monomial coordinates of a Schur function are the Kostka numbers*: the coordinate of
$`s_{\mu}` at $`m_{\nu}` is $`K_{\mu\nu}`. -/
@[simp]
theorem stableMsymmBasis_repr_stableSchur (μ ν : n.Partition) :
    (stableMsymmBasis R n).repr (stableSchur R μ) ν = kostkaNumber μ ν := by
  simp [stableSchur_eq_sum_kostkaNumber_smul_stableMsymm, Finsupp.single_apply]

/-- The monomial coordinates of the unit of the symmetric functions: $`1 = m_{\emptyset}` is the
basis vector of the empty partition. -/
@[simp]
theorem stableMsymmBasis_repr_stableSymmetricOne :
    (stableMsymmBasis R 0).repr (stableSymmetricOne R) =
      Finsupp.single (Nat.Partition.indiscrete 0) 1 := by
  rw [← stableMsymm_indiscrete_zero, stableMsymmBasis_repr_stableMsymm]

/-- *The coefficients of a specialization are monomial coordinates*: in any alphabet {lean}`Fin d`,
the coefficient of $`x^e` in the specialization of a symmetric function of degree {lean}`n` is its
coordinate in the monomial basis at the partition of the exponents of {lean}`e`. -/
theorem coeff_stableSymmetricProj {d : ℕ} (f : stableSymmetricSubmodule R n) (e : Fin d →₀ ℕ)
    (he : e.degree = n) :
    (stableSymmetricProj R n d f : MvPolynomial (Fin d) R).coeff e =
      (stableMsymmBasis R n).repr f (weightPartition e he) := by
  conv_lhs => rw [← (stableMsymmBasis R n).sum_repr f]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, stableMsymmBasis_apply,
    coe_stableSymmetricProj_stableMsymm, coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
    coeff_msymm R _ he, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- *The monomial coordinates are coefficients*: the coordinate at {lean}`μ` of a symmetric function
of degree {lean}`n` is the coefficient of $`x_0^{\mu_0} x_1^{\mu_1} \cdots` in its specialization to
any alphabet with at least as many letters as {lean}`μ` has parts. -/
theorem stableMsymmBasis_repr_apply {d : ℕ} (f : stableSymmetricSubmodule R n) (μ : n.Partition)
    (hd : μ.parts.card ≤ d) :
    (stableMsymmBasis R n).repr f μ =
      (stableSymmetricProj R n d f : MvPolynomial (Fin d) R).coeff
        (rowLenWeight d (YoungDiagram.ofPartition μ)) := by
  rw [coeff_stableSymmetricProj f _ (degree_rowLenWeight_ofPartition μ hd),
    weightPartition_rowLenWeight μ hd]

/-- *Changing the coefficients acts on the monomial coordinates by the ring homomorphism.* -/
@[simp]
theorem stableMsymmBasis_repr_stableSymmetricMap {S : Type*} [CommRing S] (f : R →+* S)
    (x : stableSymmetricSubmodule R n) (μ : n.Partition) :
    (stableMsymmBasis S n).repr (stableSymmetricMap f n x) μ =
      f ((stableMsymmBasis R n).repr x μ) := by
  rw [stableMsymmBasis_repr_apply _ μ μ.card_parts_le,
    stableMsymmBasis_repr_apply _ μ μ.card_parts_le, coe_stableSymmetricProj_stableSymmetricMap,
    coeff_map]

/-- *The monomial coordinates of a power-sum product are merge counts*: the coordinate of $`p_{\mu}`
at $`m_{\nu}` is the number of ways of merging the parts of {lean}`μ` into those of {lean}`ν`. -/
@[simp]
theorem stableMsymmBasis_repr_stablePsumPart (μ ν : n.Partition) :
    (stableMsymmBasis R n).repr (stablePsumPart R μ) ν = Nat.Partition.mergeCount μ ν := by
  simp [stablePsumPart_eq_sum_mergeCount_smul_stableMsymm, sum_apply,
    Finsupp.single_apply]

/-- *The monomial coordinates of a product of two monomial symmetric functions are the structure
constants*: the coordinate of $`m_{\mu} m_{\nu}` at a partition {lean}`κ` of $`m + n` is
$`a^{\kappa}_{\mu\nu}`.
-/
@[simp]
theorem stableMsymmBasis_repr_stableSymmetricMul_stableMsymm_stableMsymm {m : ℕ}
    (μ : m.Partition) (ν : n.Partition) (κ : (m + n).Partition) :
    (stableMsymmBasis R (m + n)).repr
        (stableSymmetricMul R m n (stableMsymm R μ) (stableMsymm R ν)) κ =
      μ.msymmMulCoeff ν κ := by
  rw [stableSymmetricMul_stableMsymm_stableMsymm]
  simp_rw [← stableMsymmBasis_apply]
  rw [Module.Basis.repr_sum_self]

namespace SymmetricFunction

variable (R) in
/-- *The monomial basis of the ring of symmetric functions*: the monomial symmetric functions
$`m_{\mu}`, over all partitions $`\mu` of all degrees $`n`, indexed by
$`\Sigma_{n} \operatorname{Partition}(n)`. It collects the monomial bases
{forward}`TauCeti.stableMsymmBasis` R n of the homogeneous components; its vectors are read off by
{forward}`TauCeti.SymmetricFunction.monomialBasis_apply`. -/
noncomputable def monomialBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  DFinsupp.basis fun n => stableMsymmBasis R n

/-- *The vectors of the monomial basis of $`\Lambda_R` are the monomial symmetric functions.* -/
@[simp]
theorem monomialBasis_apply (μ : Σ n : ℕ, n.Partition) :
    monomialBasis R μ = DirectSum.of _ μ.1 (stableMsymm R μ.2) := by
  rw [monomialBasis, DFinsupp.basis_apply, stableMsymmBasis_apply]
  -- `DirectSum.of` is `DFinsupp.single`, bundled as an additive monoid homomorphism.
  rfl

/-- *The monomial coordinates of a symmetric function are the monomial coordinates of its
homogeneous components.* -/
@[simp]
theorem monomialBasis_repr_apply (x : SymmetricFunction R) (μ : Σ n : ℕ, n.Partition) :
    (monomialBasis R).repr x μ = (stableMsymmBasis R μ.1).repr (x μ.1) μ.2 :=
  DFinsupp.basis_repr _ x μ

/-- *The coefficients of a specialization of a symmetric function are monomial coordinates*: the
coefficient of $`x^e` in its specialization to {lean}`Fin d` is its coordinate at the partition of
the exponents of {lean}`e`, in the degree of {lean}`e`. -/
theorem coeff_specialization {d : ℕ} (x : SymmetricFunction R) (e : Fin d →₀ ℕ) :
    (specialization R d x).coeff e =
      (monomialBasis R).repr x ⟨e.degree, weightPartition e rfl⟩ := by
  have h := coeff_homogeneousComponent (n := e.degree) (φ := specialization R d x) e
  rw [ite_eq_left rfl] at h
  rw [← h, homogeneousComponent_specialization, coeff_stableSymmetricProj _ e rfl,
    monomialBasis_repr_apply]

/-- *The monomial coordinates of a symmetric function are coefficients*: the coordinate at a
partition {lean}`μ` of $`n` is the coefficient of $`x_0^{\mu_0} x_1^{\mu_1} \cdots` in its
specialization to any alphabet with at least as many letters as {lean}`μ` has parts. -/
theorem monomialBasis_repr_eq_coeff_specialization {d : ℕ} (x : SymmetricFunction R)
    (μ : Σ n : ℕ, n.Partition) (hd : μ.2.parts.card ≤ d) :
    (monomialBasis R).repr x μ =
      (specialization R d x).coeff (rowLenWeight d (YoungDiagram.ofPartition μ.2)) := by
  rw [monomialBasis_repr_apply, stableMsymmBasis_repr_apply _ _ hd,
    ← homogeneousComponent_specialization, coeff_homogeneousComponent,
    ite_eq_left (degree_rowLenWeight_ofPartition μ.2 hd)]

/-- *A symmetric function has nonnegative monomial coordinates exactly when every specialization
of it to finitely many variables has nonnegative coefficients.* -/
theorem forall_monomialBasis_repr_nonneg_iff [LE R] {x : SymmetricFunction R} :
    (∀ μ, 0 ≤ (monomialBasis R).repr x μ) ↔ ∀ d e, 0 ≤ (specialization R d x).coeff e := by
  refine ⟨fun h d e => ?_, fun h μ => ?_⟩
  · rw [coeff_specialization]
    exact h _
  · rw [monomialBasis_repr_eq_coeff_specialization x μ le_rfl]
    exact h _ _

/-- *The monomial coordinates of a product of two monomial symmetric functions in $`\Lambda_R` are
the structure constants*: the coordinate of $`m_{\mu} m_{\nu}` at a partition {lean}`κ` of any
degree is $`a^{\kappa}_{\mu\nu}`, which vanishes unless that degree is $`m + n`. -/
theorem monomialBasis_repr_of_stableMsymm_mul_of_stableMsymm {m : ℕ} (μ : m.Partition)
    (ν : n.Partition) (κ : Σ k : ℕ, k.Partition) :
    (monomialBasis R).repr
        (DirectSum.of _ m (stableMsymm R μ) * DirectSum.of _ n (stableMsymm R ν)) κ =
      μ.msymmMulCoeff ν κ.2 := by
  obtain ⟨k, κ⟩ := κ
  rw [DirectSum.of_mul_of, monomialBasis_repr_apply]
  dsimp only
  by_cases hk : m + n = k
  · subst hk
    rw [DirectSum.of_eq_same, gMul_mul_stableSymmetricSubmodule,
      stableMsymmBasis_repr_stableSymmetricMul_stableMsymm_stableMsymm]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk), map_zero, zero_apply,
      Nat.Partition.msymmMulCoeff_eq_zero_of_ne μ ν κ (Ne.symm hk), Nat.cast_zero]

end SymmetricFunction

end CommRing

end TauCeti
