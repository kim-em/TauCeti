/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Partitions
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The power sums and the permutation characters of $`S_n`

Let $`\psi^{\nu}` be the character of the Young permutation module $`M^{\nu}`, the permutation
representation of $`S_n` on the $`\nu`-tabloids. These characters are the coefficients of the
power-sum product $`p_{\rho}` of a partition $`\rho` of $`n` in the monomial symmetric polynomials
$`m_{\nu}`,

$`p_{\rho} = \sum_{\nu \vdash n} \psi^{\nu}(\rho) m_{\nu}`,

where $`\psi^{\nu}(\rho)` is the value of $`\psi^{\nu}` at any permutation of cycle type $`\rho`.
Equivalently, the coefficient of $`x^d` in $`p_{\rho}`, when $`\operatorname{degree}(d) = n`, is the
number of tabloids fixed by such a permutation, for the shape obtained by sorting the exponents of
$`x^d`.

The proof reads both sides as counts of invariant colourings. A $`\nu`-tabloid is a colouring of
{forward_lean}`Fin n` by the rows of $`\nu` ({name}`TauCeti.quotientFiberSubgroupEquiv`, applied to
the row map {forward_lean}`TauCeti.youngBlock ν`), and it is fixed by $`\pi` exactly when the
colouring is constant on the cycles of $`\pi`; on the other side, the coefficient of $`x^d` in
$`p_{\rho}` counts the colourings constant on the cycles of $`\pi` with $`d(i)` points of colour
$`i` ({name}`TauCeti.coeff_psumPart_partition`). Writing the rows of $`\nu` as letters of the
alphabet puts the two counts side by side at the sorted monomial of $`\nu`, and the symmetry of
$`p_{\rho}` moves any other monomial of degree $`n` there
({name}`TauCeti.coeff_eq_coeff_partWeight`).

Combined with Young's rule, $`\psi^{\nu} = \sum_{\lambda} K_{\lambda\nu} \chi^{\lambda}`
({name (scope := "TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule")}`TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`),
and the monomial expansion of the Schur polynomials
$`s_{\lambda} = \sum_{\nu} K_{\lambda\nu} m_{\nu}`
({name}`TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm`), this expansion is Frobenius's formula
$`p_{\rho} = \sum_{\lambda} \chi^{\lambda}(\rho) s_{\lambda}` for the irreducible characters.

Summing the power sums against a permutation character instead gives $`n!` times a product of
complete homogeneous symmetric polynomials:
$`\sum_{\pi} \psi^{\nu}(\pi) p_{\rho(\pi)} = n! h_{\nu}`. Read at the sorted monomial of a second
partition $`\xi`, this computes $`\sum_{\pi} \psi^{\nu}(\pi) \psi^{\xi}(\pi)` through the
coefficients of $`h_{\nu}`, which is how Young's rule is proved.

## Main results

* {forward}`TauCeti.coeff_partWeight_psumPart_partition`: the coefficient of the power-sum product
  over the cycle type of $`\pi` at the sorted monomial of $`\nu` counts the $`\nu`-tabloids fixed by
  $`\pi`.
* {forward}`TauCeti.coeff_psumPart_eq_card_fixedPoints`: *the coefficient of $`p_{\rho}` at any
  monomial of degree $`n`* counts the tabloids fixed by a permutation of cycle type $`\rho`, for the
  shape of the monomial.
* {forward}`TauCeti.psumPart_eq_sum_card_fixedPoints_smul_msymm`: *the monomial expansion of
  $`p_{\rho}`*, with the fixed-tabloid counts as coefficients.
* {forward}`TauCeti.psumPart_eq_sum_character_smul_msymm`: the same expansion over any commutative
  ring, with the characters of the Young permutation modules as coefficients.
* {forward}`TauCeti.mergeCount_eq_card_fixedPoints`: the fixed-tabloid counts are the merge counts
  {forward_lean}`Nat.Partition.mergeCount ρ ν`, the coefficients of the expansion
  {name}`TauCeti.psumPart_eq_sum_mergeCount_smul_msymm` of $`p_{\rho}` in the $`m_{\nu}`.
* {forward}`TauCeti.sum_card_fixedPoints_smul_psumPart_partition`:
  *$`\sum_{\pi} \psi^{\nu}(\pi) \cdot p_{\rho(\pi)} = n! \cdot h_{\nu}`*, the power-sum form of the
  statement that the Frobenius characteristic of $`\psi^{\nu}` is $`h_{\nu}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 7.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Proposition 7.7.1.
-/

public section

namespace TauCeti

open Equiv Finset MvPolynomial

variable {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R] {n : ℕ}

/-! ### The rows of a partition as letters -/

/-- The rows of {lean}`ν` fit in an alphabet with at least as many letters as {lean}`ν` has parts.
-/
private theorem length_sort_parts_le (ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card σ) :
    (ν.parts.sort (· ≥ ·)).length ≤ Fintype.card σ :=
  (Multiset.length_sort _).trans_le hν

/-- The power-sum product of the partition indexing the class of {lean}`π` is the power-sum product
over the cycle type of {lean}`π`: both take one power sum per cycle. -/
theorem psumPart_eq_psumPart_partition {ρ : n.Partition} {π : Perm (Fin n)}
    (hπ : ConjClasses.mk π = partitionEquivConjClasses n ρ) :
    psumPart σ R ρ = psumPart σ R π.partition := by
  rw [psumPart, psumPart, ← (partitionEquivConjClasses n).symm_apply_apply ρ, ← hπ,
    parts_partitionEquivConjClasses_symm_mk]

/-- The colouring of {lean}`Fin n` by the rows of {lean}`ν`, the $`i`-th row being written as the
$`i`-th letter of the alphabet {lean}`σ`. -/
private noncomputable def youngColouring (ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card σ) :
    Fin n → σ :=
  (Fintype.equivFin σ).symm ∘ Fin.castLE (length_sort_parts_le ν hν) ∘ youngBlock ν

/-- The permutations preserving the colouring by rows are the Young subgroup. -/
private theorem fiberSubgroup_youngColouring (ν : n.Partition)
    (hν : ν.parts.card ≤ Fintype.card σ) :
    fiberSubgroup (youngColouring ν hν) = youngSubgroup ν := by
  rw [youngColouring, ← Function.comp_assoc, youngSubgroup_eq_fiberSubgroup]
  exact fiberSubgroup_comp_of_injective
    ((Fintype.equivFin σ).symm.injective.comp (Fin.castLE_injective _)) _

/-- In the colouring by rows, each letter of {lean}`σ` is used as often as the sorted monomial of
{lean}`ν` prescribes: the $`i`-th letter as often as the $`i`-th part, and the letters beyond the
last part not at all. -/
private theorem card_filter_youngColouring [DecidableEq σ] (ν : n.Partition)
    (hν : ν.parts.card ≤ Fintype.card σ) (x : σ) :
    #{j | youngColouring ν hν j = x} = partWeight σ ν x := by
  rw [partWeight_apply, YoungDiagram.rowLen_ofPartition]
  rcases lt_or_ge (Fintype.equivFin σ x : ℕ) (ν.parts.sort (· ≥ ·)).length with hx | hx
  · -- The letter `x` is the row `i`, whose cells are the fibre of `youngBlock ν` over `i`.
    let i : Fin (ν.parts.sort (· ≥ ·)).length := ⟨Fintype.equivFin σ x, hx⟩
    have hfilter : (univ.filter fun j => youngColouring ν hν j = x) =
        univ.filter fun j => youngBlock ν j = i := by
      refine Finset.filter_congr fun j _ => ?_
      rw [youngColouring, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq,
        Fin.ext_iff, Fin.ext_iff, Fin.val_castLE, eq_comm]
    rw [hfilter, ← Fintype.card_subtype, ← Fintype.card_congr (youngBlockEquiv ν i),
      Fintype.card_fin, List.getD_eq_getElem _ _ hx]
  · -- The letter `x` lies beyond the last row, so it is not used.
    rw [List.getD_eq_default _ _ hx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    rw [youngColouring, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq,
      Fin.ext_iff, Fin.val_castLE] at hj
    omega

/-! ### The coefficients of a power-sum product -/

/-- *The coefficient of $`p_{\rho}` at the sorted monomial of {lean}`ν` counts the
{lean}`ν`-tabloids fixed by a permutation {lean}`π` of cycle type $`\rho`.* Here $`\rho` is the
cycle type of {lean}`π`, fixed points included, and the alphabet has at least as many letters as
{lean}`ν` has parts. -/
theorem coeff_partWeight_psumPart_partition (π : Perm (Fin n)) (ν : n.Partition)
    (hν : ν.parts.card ≤ Fintype.card σ) :
    (psumPart σ R π.partition).coeff (partWeight σ ν) =
      Nat.card {q : Perm (Fin n) ⧸ youngSubgroup ν // π • q = q} := by
  classical
  rw [coeff_psumPart_partition, ← fiberSubgroup_youngColouring ν hν,
    card_fixedPoints_quotient_fiberSubgroup]
  congr 3
  case e_s => ext x; simp
  ext f
  exact and_congr_right' (forall_congr' fun i => by rw [card_filter_youngColouring ν hν i])

/-- *The permutation character of $`M^{\nu}` against the power sums is $`n! \cdot h_{\nu}`*:
$`\sum_{\pi} \psi^{\nu}(\pi) \cdot p_{\rho(\pi)} = n! \cdot h_{\nu}`, where $`\psi^{\nu}(\pi)` is
the number of {lean}`ν`-tabloids fixed by $`\pi` and $`h_{\nu} = h_{\nu_1} \cdots h_{\nu_k}`.
Dividing by $`n!`, this says that the Frobenius characteristic of the permutation character
$`\psi^{\nu}` is $`h_{\nu}`. It is {name}`TauCeti.sum_card_smul_psumPart_partition` for the
colouring of {lean}`Fin n` by the rows of {lean}`ν`. -/
theorem sum_card_fixedPoints_smul_psumPart_partition [DecidableEq σ] (ν : n.Partition) :
    ∑ π : Perm (Fin n), Nat.card {q : Perm (Fin n) ⧸ youngSubgroup ν // π • q = q} •
        psumPart σ R π.partition = n.factorial • hsymmPart σ R ν := by
  have hr : ∑ i, #{a | youngBlock ν a = i} = Fintype.card (Fin n) :=
    (card_eq_sum_card_fiberwise fun a _ => mem_univ (youngBlock ν a)).symm
  have key := sum_card_smul_psumPart_partition (σ := σ) R _ hr
  rw [show n.factorial = (Fintype.card (Fin n)).factorial by rw [Fintype.card_fin]]
  convert key using 3 with π
  · rw [youngSubgroup_eq_fiberSubgroup, card_fixedPoints_quotient_fiberSubgroup]
    -- the two counts differ only in the instance deciding equality of rows
    convert rfl
  · -- the rows of `ν` have the sizes of its parts
    rw [hsymmPart]
    conv_lhs => rw [← Multiset.sort_eq ν.parts (· ≥ ·)]
    rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
    refine prod_congr rfl fun i _ => congrArg _ ?_
    rw [← Fintype.card_subtype, ← Fintype.card_congr (youngBlockEquiv ν i), Fintype.card_fin]

/-- Local decidable equality for alphabet-indexed monomials. -/
noncomputable local instance instDecidableEqPermutationModuleColour : DecidableEq σ :=
  Classical.decEq σ

/-- *The coefficient of $`p_{\rho}` at a monomial of degree {lean}`n` counts fixed tabloids*: at
$`x^d` it is the number of tabloids fixed by a permutation {lean}`π` of cycle type {lean}`ρ`, for
the shape obtained by sorting the exponents of $`x^d`. That count is the value at {lean}`π` of the
permutation character of the corresponding Young permutation module
({name}`TauCeti.char_permutationModule`). -/
theorem coeff_psumPart_eq_card_fixedPoints {ρ : n.Partition} {π : Perm (Fin n)}
    (hπ : ConjClasses.mk π = partitionEquivConjClasses n ρ) {d : σ →₀ ℕ}
    (h : d.degree = n) :
    (psumPart σ R ρ).coeff d =
      Nat.card {q : Perm (Fin n) ⧸ youngSubgroup (weightPartition d h) // π • q = q} := by
  rw [coeff_eq_coeff_partWeight (psumPart_isSymmetric R ρ) h, psumPart_eq_psumPart_partition R hπ,
    coeff_partWeight_psumPart_partition R π _ (card_parts_weightPartition_le d h)]

/-! ### The monomial expansion -/

/-- *The monomial expansion of a power-sum product*:
$`p_{\rho} = \sum_{\nu \vdash n} \psi^{\nu}(\pi) m_{\nu}` for any permutation {lean}`π` of cycle
type {lean}`ρ`, where $`\psi^{\nu}(\pi)` is the number of $`\nu`-tabloids fixed by {lean}`π`. The
sum runs over every partition of {lean}`n`: those with more parts than the alphabet has letters
contribute nothing, their monomial symmetric polynomial vanishing there. -/
theorem psumPart_eq_sum_card_fixedPoints_smul_msymm {ρ : n.Partition} {π : Perm (Fin n)}
    (hπ : ConjClasses.mk π = partitionEquivConjClasses n ρ) :
    psumPart σ R ρ = ∑ ν : n.Partition,
      (Nat.card {q : Perm (Fin n) ⧸ youngSubgroup ν // π • q = q} : R) • msymm σ R ν :=
  eq_sum_smul_msymm_of_coeff (isHomogeneous_psumPart R ρ) _ fun _ hd =>
    coeff_psumPart_eq_card_fixedPoints R hπ hd

/-- *The monomial expansion of a power-sum product in terms of permutation characters*:
$`p_{\rho} = \sum_{\nu \vdash n} \psi^{\nu}(\pi) m_{\nu}` over any commutative ring, where
$`\psi^{\nu}` is the character of the Young permutation module $`M^{\nu}` and {lean}`π` is any
permutation of cycle type {lean}`ρ`. -/
theorem psumPart_eq_sum_character_smul_msymm (R : Type*) [CommRing R]
    {ρ : n.Partition} {π : Perm (Fin n)}
    (hπ : ConjClasses.mk π = partitionEquivConjClasses n ρ) :
    psumPart σ R ρ = ∑ ν : n.Partition,
      (permutationModule (R := R) ν).ρ.character π • msymm σ R ν := by
  refine (psumPart_eq_sum_card_fixedPoints_smul_msymm (σ := σ) R hπ).trans
    (Finset.sum_congr rfl fun ν _ => ?_)
  rw [char_permutationModule]

/-- *The fixed-tabloid counts are merge counts*: the number of {lean}`ν`-tabloids fixed by a
permutation {lean}`π` of cycle type {lean}`ρ` is the number of ways of merging the parts of
{lean}`ρ` into those of {lean}`ν`. Both count the monomial coordinate of $`p_{\rho}` at $`m_{\nu}`:
a fixed tabloid is a colouring of {lean}`Fin n` constant on the cycles of {lean}`π`, that is, a
choice of a row of {lean}`ν` for each cycle. -/
theorem mergeCount_eq_card_fixedPoints {ρ : n.Partition} {π : Perm (Fin n)}
    (hπ : ConjClasses.mk π = partitionEquivConjClasses n ρ) (ν : n.Partition) :
    Nat.Partition.mergeCount ρ ν =
      Nat.card {q : Perm (Fin n) ⧸ youngSubgroup ν // π • q = q} := by
  have hν : ν.parts.card ≤ Fintype.card (Fin n) := by simpa using ν.card_parts_le
  have h := coeff_partWeight_psumPart_partition ℕ π ν hν
  rwa [← psumPart_eq_psumPart_partition ℕ hπ, coeff_partWeight_psumPart ℕ ρ ν hν,
    Nat.cast_id] at h

end TauCeti
