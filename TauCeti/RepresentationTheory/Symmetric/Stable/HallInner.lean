/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import scripts.DocRoles

set_option doc.verso true

/-!
# The power sums and the Hall inner product on the symmetric functions

The power-sum products $`p_{\mu}` of the partitions $`\mu` of $`n` are orthogonal for the Hall inner
product {name}`TauCeti.stableHallInner` (for $`R` and $`n`) on the symmetric functions of degree
$`n`: $`\langle p_{\mu}, p_{\nu}\rangle = z_{\mu} \delta_{\mu\nu}`, where $`z_{\mu}` is the order of
the centralizer of a permutation of cycle type $`\mu` ({name}`TauCeti.zPart`). In $`n` variables
this is {name}`TauCeti.hallInner_psumPart`, which rests on the character table of the symmetric
group; it passes to the symmetric functions because projection to an alphabet of $`n` letters is an
isometry ({name}`TauCeti.hallInner_stableSymmetricProj`).

Over a $`\mathbb{Q}`-algebra the families $`z_{\mu}^{-1} p_{\mu}` and $`p_{\mu}` are therefore dual
for the Hall inner product, and the dual-basis criterion
({name}`TauCeti.sum_tmul_eq_stableCauchy_iff_stableHallInner`) expands the Cauchy element in the
power sums: $`C_n = \sum_{\mu} z_{\mu}^{-1} p_{\mu} \otimes p_{\mu}`. Its reproducing property then
expands every symmetric function in the power sums,
$`f = \sum_{\mu} z_{\mu}^{-1} \langle f, p_{\mu}\rangle p_{\mu}`. Applying $`id \otimes \omega`,
with $`\omega(p_{\mu}) = \varepsilon_{\mu} p_{\mu}` for
$`\varepsilon_{\mu} = (-1)^{n - \mathcal{l}(\mu)}`, expands the dual Cauchy element:
$`C'_n = \sum_{\mu} \varepsilon_{\mu} z_{\mu}^{-1} p_{\mu} \otimes p_{\mu}`.

For single power sums the orthogonality reads $`\langle p_m, p_n\rangle = n \delta_{mn}`. The power
sums are primitive, so the commutator of the skewing operator $`p_m^{\perp}`
({name}`TauCeti.SymmetricFunction.skew`) with multiplication by $`p_n` is multiplication by
$`n \delta_{mn}`, over every commutative ring. Being primitive, $`p_n` also makes $`p_n^{\perp}` a
derivation, which sends $`p_m` to $`n \delta_{mn}`. Hence, for a polynomial $`q` in variables
$`X(r)` standing for $`p_{r + 1}`,
$`p_n^{\perp} q(p_1, p_2, \ldots) = n \left(\partial q/\partial X_{n - 1}\right)(p_1, p_2, \ldots)`,
over every commutative ring. Over a $`\mathbb{Q}`-algebra, where the power sums are free generators
({name}`TauCeti.SymmetricFunction.psumAlgEquiv`), this says that $`p_n^{\perp}` is
$`n \partial/\partial X_{n - 1}`.

The pairing of a power sum with a Schur function is a character value,
$`\langle p_{\rho}, s_{\mu}\rangle = \chi^{\mu}(\rho)` (Frobenius's formula). Since $`h_n = s_{(n)}`
and $`e_n = s_{(1^n)}` are the Schur functions of the trivial and the sign character,
$`\langle h_n, p_{\rho}\rangle = 1` and
$`\langle e_n, p_{\rho}\rangle = \varepsilon_{\rho} = (-1)^{n - \mathcal{l}(\rho)}`, which gives the
power-sum expansions $`h_n = \sum_{\mu} z_{\mu}^{-1} p_{\mu}` and
$`e_n = \sum_{\mu} \varepsilon_{\mu} z_{\mu}^{-1} p_{\mu}` over a $`\mathbb{Q}`-algebra.

## Main results

* {forward}`TauCeti.stableHallInner_stablePsumPart`: *the power sums are orthogonal*,
  $`\langle p_{\mu}, p_{\nu}\rangle = z_{\mu} \delta_{\mu\nu}`.
* {forward}`TauCeti.stableCauchy_eq_sum_smul_stablePsumPart_tmul`: over a $`\mathbb{Q}`-algebra,
  *the power-sum form of the Cauchy element*
  $`C_n = \sum_{\mu} z_{\mu}^{-1} p_{\mu} \otimes p_{\mu}`.
* {forward}`TauCeti.stableDualCauchy_eq_sum_smul_stablePsumPart_tmul`: over a $`\mathbb{Q}`-algebra,
  *the power-sum form of the dual Cauchy element*
  $`C'_n = \sum_{\mu} \varepsilon_{\mu} z_{\mu}^{-1} p_{\mu} \otimes p_{\mu}`.
* {forward}`TauCeti.SymmetricFunction.hallInner_of_stablePsum_of_stablePsum`:
  $`\langle p_m, p_n\rangle = n \delta_{mn}`.
* {forward}`TauCeti.SymmetricFunction.hallInner_psumPartBasis`: over a $`\mathbb{Q}`-algebra, the
  power-sum basis of $`\Lambda_R` is orthogonal,
  $`\langle p_{\mu}, p_{\nu}\rangle = \delta_{\mu\nu} z_{\mu}`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stablePsum_comp_mulLeft_sub_mulLeft_comp_skew`: the
  commutator $`p_m^{\perp} \circ p_n - p_n \circ p_m^{\perp}` of the skewing operator $`p_m^{\perp}`
  with multiplication by $`p_n` is multiplication by $`n \delta_{mn}`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stablePsum_apply_psumAlgHom`,
  {forward}`TauCeti.SymmetricFunction.psumAlgEquiv_symm_skew_of_stablePsum_apply`: $`p_n^{\perp}` is
  $`n \partial/\partial X_{n - 1}` in the power sums.
* {forward}`TauCeti.eq_sum_smul_stablePsumPart`: over a $`\mathbb{Q}`-algebra,
  $`f = \sum_{\mu} z_{\mu}^{-1} \langle f, p_{\mu}\rangle p_{\mu}`.
* {forward}`TauCeti.stableHallInner_stablePsumPart_stableSchur`: Frobenius's formula
  $`\langle p_{\rho}, s_{\mu}\rangle = \chi^{\mu}(\rho)`.
* {forward}`TauCeti.stableHallInner_stableHsymm_stablePsumPart`,
  {forward}`TauCeti.stableHallInner_stableEsymm_stablePsumPart`: $`\langle h_n, p_{\rho}\rangle = 1`
  and $`\langle e_n, p_{\rho}\rangle = (-1)^{n - \mathcal{l}(\rho)}`.
* {forward}`TauCeti.stableHsymm_eq_sum_smul_stablePsumPart`,
  {forward}`TauCeti.stableEsymm_eq_sum_smul_stablePsumPart`: over a $`\mathbb{Q}`-algebra, *the
  power-sum expansions* $`h_n = \sum_{\mu} z_{\mu}^{-1} p_{\mu}` and
  $`e_n = \sum_{\mu} \varepsilon_{\mu} z_{\mu}^{-1} p_{\mu}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2: the expansions (2.14) and (2.14') of $`h_n` and $`e_n` in the power sums; Section 4:
  the orthogonality (4.7) of the power sums, and the power-sum forms (4.1) and (4.1′) of the Cauchy
  kernel and the dual Cauchy kernel; Section 5, Example 3: the adjoints $`p_n^{\perp}`, and
  $`p_n^{\perp} = n \partial/\partial p_n` over $`\mathbb{Q}`; Section 7: Frobenius's formula (7.8).
-/

public section

namespace TauCeti

open MvPolynomial TensorProduct

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *The power sums are orthogonal for the Hall inner product*:
$`\langle p_{\mu}, p_{\nu}\rangle = z_{\mu} \delta_{\mu\nu}` for the power-sum products of
partitions of {lean}`n`, where $`z_{\mu} = \prod_i i^{m_i} m_i!` is the order of the centralizer of
a permutation of cycle type {lean}`μ` ({name}`TauCeti.zPart`). This holds over every commutative
ring. -/
@[simp]
theorem stableHallInner_stablePsumPart (μ ν : n.Partition) :
    stableHallInner R n (stablePsumPart R μ) (stablePsumPart R ν) =
      if μ = ν then (zPart μ : R) else 0 := by
  have h (ρ : n.Partition) : stableSymmetricProj R n n (stablePsumPart R ρ) =
      ⟨psumPart (Fin n) R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stablePsumPart R ρ n)
  rw [← hallInner_stableSymmetricProj le_rfl, h, h, hallInner_psumPart (by simp)]

/-- *The power-sum form of the Cauchy element*: over a $`\mathbb{Q}`-algebra,
$`C_n = \sum_{\mu \vdash n} z_{\mu}^{-1} p_{\mu} \otimes p_{\mu}`, since the families
$`z_{\mu}^{-1} p_{\mu}` and $`p_{\mu}` are dual for the Hall inner product. Over $`\mathbb{F}_2` the
coefficient $`z_{(2)}^{-1} = 1/2` has no meaning. -/
theorem stableCauchy_eq_sum_smul_stablePsumPart_tmul [Algebra ℚ R] :
    stableCauchy R n = ∑ μ : n.Partition,
      algebraMap ℚ R (zPart μ : ℚ)⁻¹ • (stablePsumPart R μ ⊗ₜ[R] stablePsumPart R μ) := by
  simp_rw [smul_tmul']
  refine ((sum_tmul_eq_stableCauchy_iff_stableHallInner _ _).mpr fun μ ν => ?_).symm
  rw [LinearMap.map_smul₂, stableHallInner_stablePsumPart]
  split_ifs <;>
    simp [← Algebra.smul_def, inv_smul_eq_iff₀, Nat.cast_smul_eq_nsmul, (zPart_pos μ).ne']

/-- *The power-sum form of the dual Cauchy element*: over a $`\mathbb{Q}`-algebra,
$`C'_n = \sum_{\mu \vdash n} \varepsilon_{\mu} z_{\mu}^{-1} p_{\mu} \otimes p_{\mu}` with the sign
$`\varepsilon_{\mu} = (-1)^{n - \mathcal{l}(\mu)}`, the image of
$`C_n = \sum_{\mu} z_{\mu}^{-1} p_{\mu} \otimes p_{\mu}` under $`id \otimes \omega`, since
$`\omega(p_{\mu}) = \varepsilon_{\mu} p_{\mu}`. -/
theorem stableDualCauchy_eq_sum_smul_stablePsumPart_tmul [Algebra ℚ R] :
    stableDualCauchy R n = ∑ μ : n.Partition,
      ((-1 : R) ^ (n - μ.parts.card) * algebraMap ℚ R (zPart μ : ℚ)⁻¹) •
        (stablePsumPart R μ ⊗ₜ[R] stablePsumPart R μ) := by
  rw [← lTensor_stableOmega_stableCauchy, stableCauchy_eq_sum_smul_stablePsumPart_tmul]
  simp [tmul_smul, mul_smul, smul_comm ((-1 : R) ^ _)]

/-- *Frobenius's formula in the symmetric functions*:
$`\langle p_{\rho}, s_{\mu}\rangle = \chi^{\mu}(\rho)`, the value of the irreducible character of
$`S_n` indexed by {lean}`μ` on the permutations of cycle type {lean}`ρ`, over every commutative
ring. Read in the Schur basis, it says $`p_{\rho} = \sum_{\mu} \chi^{\mu}(\rho) s_{\mu}`. -/
theorem stableHallInner_stablePsumPart_stableSchur (ρ μ : n.Partition) :
    stableHallInner R n (stablePsumPart R ρ) (stableSchur R μ) = spechtCharValue μ ρ := by
  have hμ : μ.parts.card ≤ Fintype.card (Fin n) := by simpa using μ.card_parts_le
  have hp : stableSymmetricProj R n n (stablePsumPart R ρ) =
      ⟨psumPart (Fin n) R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stablePsumPart R ρ n)
  have hs : stableSymmetricProj R n n (stableSchur R μ) = schurPolyBasis (Fin n) R n ⟨μ, hμ⟩ :=
    Subtype.ext (by rw [coe_stableSymmetricProj_stableSchur, coe_schurPolyBasis])
  rw [← hallInner_stableSymmetricProj le_rfl, hp, hs, hallInner_psumPart_schurPolyBasis]

/-- *The complete homogeneous symmetric function pairs to one with every power sum*:
$`\langle h_n, p_{\rho}\rangle = 1`, the value of the trivial character of $`S_n`. -/
@[simp]
theorem stableHallInner_stableHsymm_stablePsumPart (ρ : n.Partition) :
    stableHallInner R n (stableHsymm R n) (stablePsumPart R ρ) = 1 := by
  rw [stableHallInner_comm, ← stableSchur_indiscrete, stableHallInner_stablePsumPart_stableSchur,
    spechtCharValue_indiscrete, Int.cast_one]

/-- *The elementary symmetric function pairs with a power sum to its sign*:
$`\langle e_n, p_{\rho}\rangle = (-1)^{n - \mathcal{l}(\rho)}`, the value of the sign character of
$`S_n` on the permutations of cycle type {lean}`ρ`. -/
@[simp]
theorem stableHallInner_stableEsymm_stablePsumPart (ρ : n.Partition) :
    stableHallInner R n (stableEsymm R n) (stablePsumPart R ρ) = (-1) ^ (n - ρ.parts.card) := by
  rw [stableHallInner_comm, ← stableSchur_ones, stableHallInner_stablePsumPart_stableSchur,
    spechtCharValue_ones]
  push_cast
  rw [add_comm, neg_one_pow_add_eq_sub ρ.card_parts_le]

/-- *The power-sum expansion of a symmetric function*: over a $`\mathbb{Q}`-algebra,
$`f = \sum_{\mu} z_{\mu}^{-1} \langle f, p_{\mu}\rangle p_{\mu}` for every symmetric function
{lean}`f` of degree {lean}`n`. It is the reproducing property of the power-sum form of the Cauchy
element. -/
theorem eq_sum_smul_stablePsumPart [Algebra ℚ R] (f : stableSymmetricSubmodule R n) :
    f = ∑ μ : n.Partition, (algebraMap ℚ R (zPart μ : ℚ)⁻¹ *
      stableHallInner R n f (stablePsumPart R μ)) • stablePsumPart R μ := by
  conv_lhs => rw [← lid_rTensor_stableHallInner_stableCauchy f,
    stableCauchy_eq_sum_smul_stablePsumPart_tmul]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_smul]

/-- *The power-sum expansion of the complete homogeneous symmetric function*: over a
$`\mathbb{Q}`-algebra, $`h_n = \sum_{\mu \vdash n} z_{\mu}^{-1} p_{\mu}`. -/
theorem stableHsymm_eq_sum_smul_stablePsumPart [Algebra ℚ R] :
    stableHsymm R n = ∑ μ : n.Partition, algebraMap ℚ R (zPart μ : ℚ)⁻¹ • stablePsumPart R μ := by
  conv_lhs => rw [eq_sum_smul_stablePsumPart (stableHsymm R n)]
  simp

/-- *The power-sum expansion of the elementary symmetric function*: over a $`\mathbb{Q}`-algebra,
$`e_n = \sum_{\mu \vdash n} \varepsilon_{\mu} z_{\mu}^{-1} p_{\mu}`, with the sign
$`\varepsilon_{\mu} = (-1)^{n - \mathcal{l}(\mu)}` of a permutation of cycle type $`\mu`. -/
theorem stableEsymm_eq_sum_smul_stablePsumPart [Algebra ℚ R] :
    stableEsymm R n = ∑ μ : n.Partition,
      algebraMap ℚ R ((-1) ^ (n - μ.parts.card) / zPart μ) • stablePsumPart R μ := by
  conv_lhs => rw [eq_sum_smul_stablePsumPart (stableEsymm R n)]
  simp [div_eq_mul_inv, mul_comm]

namespace SymmetricFunction

open DirectSum

/-- *The power sums are orthogonal in $`\Lambda_R`*: $`\langle p_m, p_n\rangle = n \delta_{mn}` for
positive {lean}`m` and {lean}`n`, since $`z_{(n)} = n`. -/
theorem hallInner_of_stablePsum_of_stablePsum {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    hallInner R (of _ m (stablePsum R hm)) (of _ n (stablePsum R hn)) =
      if m = n then (n : R) else 0 := by
  split_ifs with h
  · subst h
    rw [hallInner_of_of, ← stablePsumPart_indiscrete R hm, stableHallInner_stablePsumPart,
      ite_eq_left rfl, zPart_indiscrete hm]
  · exact hallInner_of_of_of_ne h _ _

/-- *The commutator of $`p_m^{\perp}` with multiplication by $`p_n`*:
$`p_m^{\perp} \circ p_n - p_n \circ p_m^{\perp}` is multiplication by $`n \delta_{mn}`, over every
commutative ring, where $`p_n` stands for multiplication by $`p_n`. -/
theorem skew_of_stablePsum_comp_mulLeft_sub_mulLeft_comp_skew {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    skew R (of _ m (stablePsum R hm)) ∘ₗ LinearMap.mulLeft R (of _ n (stablePsum R hn)) -
        LinearMap.mulLeft R (of _ n (stablePsum R hn)) ∘ₗ skew R (of _ m (stablePsum R hm)) =
      (if m = n then (n : R) else 0) • LinearMap.id := by
  rw [skew_comp_mulLeft_sub_mulLeft_comp_skew (isPrimitiveElem_of_stablePsum R hm)
    (isPrimitiveElem_of_stablePsum R hn), hallInner_of_stablePsum_of_stablePsum]

/-- *Skewing by $`p_n` differentiates in the power sums*: for $`n \ge 1` and a polynomial {lean}`q`
in the variables $`X(r)`, with $`X(r)` standing for the power sum $`p_{r + 1}`,
$`p_n^{\perp} q(p_1, p_2, \ldots) = n \left(\partial q/\partial X_{n - 1}\right)(p_1, p_2, \ldots)`,
over every commutative ring. -/
theorem skew_of_stablePsum_apply_psumAlgHom (hn : n ≠ 0) (q : MvPolynomial ℕ R) :
    skew R (of _ n (stablePsum R hn)) (psumAlgHom R q) = n • psumAlgHom R (pderiv (n - 1) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h1 : skew R (of _ n (stablePsum R hn)) 1 = 0 := by
      simpa using skew_of_stablePsum_apply_mul hn (1 : SymmetricFunction R) 1
    simp [Algebra.algebraMap_eq_smul_one, h1]
  | add p q hp hq => simp [hp, hq]
  | mul_X p r hp =>
    have hX : skew R (of _ n (stablePsum R hn)) (of _ (r + 1) (stablePsum R r.succ_ne_zero)) =
        if n = r + 1 then (n : SymmetricFunction R) else 0 := by
      rw [skew_apply_of_isPrimitiveElem _ (isPrimitiveElem_of_stablePsum R _),
        (isPrimitiveElem_of_stablePsum R hn).counit_eq_zero, hallInner_of_stablePsum_of_stablePsum]
      split_ifs with h <;> simp [Algebra.smul_def, h]
    rw [map_mul, skew_of_stablePsum_apply_mul, hp, psumAlgHom_X, hX, Derivation.leibniz, pderiv_X,
      Pi.single_apply]
    by_cases h : n = r + 1
    · subst h
      simp [psumAlgHom_X, nsmul_eq_mul]
      ring
    · simp [h, show r ≠ n - 1 by omega, psumAlgHom_X, nsmul_eq_mul]
      ring

/-- *Over a $`\mathbb{Q}`-algebra, $`p_n^{\perp}` is $`n \partial/\partial X_{n - 1}` in the
power-sum presentation*: under {name}`TauCeti.SymmetricFunction.psumAlgEquiv`, which identifies
$`\Lambda_R` with the polynomials in the variables $`X(r)` standing for $`p_{r + 1}`, the skewing
operator $`p_n^{\perp}` for $`n \ge 1` is {lean}`n` times the partial derivative in $`X_{n - 1}`. -/
theorem psumAlgEquiv_symm_skew_of_stablePsum_apply [Algebra ℚ R] (hn : n ≠ 0)
    (x : SymmetricFunction R) :
    (psumAlgEquiv R).symm (skew R (of _ n (stablePsum R hn)) x) =
      n • pderiv (n - 1) ((psumAlgEquiv R).symm x) := by
  obtain ⟨q, rfl⟩ := psumAlgHom_surjective R x
  rw [skew_of_stablePsum_apply_psumAlgHom, map_nsmul, psumAlgEquiv_symm_psumAlgHom,
    psumAlgEquiv_symm_psumAlgHom]

/-- *The power-sum basis is orthogonal for the Hall inner product*: over a $`\mathbb{Q}`-algebra,
$`\langle p_{\mu}, p_{\nu}\rangle = \delta_{\mu\nu} z_{\mu}` for the vectors of
{name}`TauCeti.SymmetricFunction.psumPartBasis` of all degrees. -/
theorem hallInner_psumPartBasis [Algebra ℚ R] (μ ν : Σ n : ℕ, n.Partition) :
    hallInner R (psumPartBasis R μ) (psumPartBasis R ν) = if μ = ν then (zPart μ.2 : R) else 0 := by
  obtain ⟨n, μ⟩ := μ
  obtain ⟨k, ν⟩ := ν
  simp only [psumPartBasis_apply]
  by_cases hnk : n = k
  · subst hnk
    simp [stableHallInner_stablePsumPart]
  · simp [hallInner_of_of_of_ne hnk, hnk]

end SymmetricFunction

end TauCeti
