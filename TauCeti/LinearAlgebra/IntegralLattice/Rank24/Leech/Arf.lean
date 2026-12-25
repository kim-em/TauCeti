/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ModTwo
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Classification
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.NormEightVectors.Count
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leech lattice modulo two as a quadratic space

The Leech lattice $`\Lambda` is even, so it carries the integral quadratic form
$`q(x) = B(x, x) / 2` ({name}`TauCeti.IntegralLattice.quadraticForm`). Its reduction $`Q_2` modulo
two is a quadratic form over {lean}`ZMod 2` on $`\Lambda / 2\Lambda`, a space of dimension $`24`
with $`2^{24}` elements, and $`Q_2` is nonsingular because $`\Lambda` is unimodular. On the class of
a vector of norm $`2k` it takes the value $`k` modulo two.

This file proves that $`Q_2` has Arf invariant $`0`, that is, that $`\Lambda / 2\Lambda` is a
quadratic space of plus type. In the congruence coordinates $`x = a / 2` the vectors
$`a = (4, -4, 0, \ldots)` and their translates along the first twelve coordinates, closed up by
$`(4, 0, \ldots, 0, 4, 0, \ldots)`, are twelve minimal vectors with even pairings, so their classes
span a subspace on which $`Q_2` vanishes. Pairing them against the vectors $`(\mp3, \pm1^{23})`
attached to the Golay codewords whose message is $`1` on a final segment of the information
coordinates gives the identity matrix modulo two, so the subspace has dimension $`12`, half of
$`24`. Such a subspace exists exactly when the Arf invariant vanishes
({name}`QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq`).

Consequently $`Q_2` vanishes at $`2^{23} + 2^{11} = 8390656` classes and is $`1` at the other
$`2^{23} - 2^{11} = 8386560`. The zero class, the $`98280` classes of the minimal vectors and the
classes of the vectors of norm $`8` are pairwise distinct zeros of $`Q_2`, so at most
$`8390656 - 1 - 98280 = 8292375` classes contain a vector of norm $`8`. On the other hand the
minimum of $`\Lambda` is $`4`, so a class contains at most $`48` vectors of norm $`8`, pairwise
opposite or orthogonal
({name}`TauCeti.IntegralLattice.ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo`), and there are
$`398034000 = 48 \cdot 8292375` such vectors. So exactly $`8292375` classes contain a vector of norm
$`8`.

The quadratic space $`\Lambda / 2\Lambda` is the one on which the first Conway group acts, and the
squaring map of the extraspecial group $`2^{1 + 24}` in the centralizer of an involution of the
Monster is $`Q_2`: Arf invariant $`0` is what makes that group of plus type.

## Main results

* {forward}`TauCeti.finrank_quotSMulTop_two_leechLattice` and
  {forward}`TauCeti.natCard_quotSMulTop_two_leechLattice`: $`\Lambda / 2\Lambda` has dimension $`24`
  over {lean}`ZMod 2` and $`2^{24}` elements.
* {forward}`TauCeti.arf_reduceModTwo_quadraticForm_leechLattice`: the reduction modulo two of the
  quadratic refinement of the Leech lattice has Arf invariant $`0`.
* {forward}`TauCeti.natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_zero` and
  {forward}`TauCeti.natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_one`: it
  vanishes at $`8390656` classes and takes the value $`1` at $`8386560`.
* {forward}`TauCeti.ncard_normClassesModTwo_eight_leechLattice`: exactly $`8292375` classes of
  $`\Lambda / 2\Lambda` contain a vector of norm $`8`.

## References

* J. H. Conway, _A characterisation of Leech's lattice_, Invent. Math. *7* (1969), 137–142, and
  J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 10, §3.3
  (Theorem 28), for the classes of $`\Lambda / 2\Lambda` and their counts.
* R. A. Wilson, _The Finite Simple Groups_, §5.4, for the quadratic form on $`\Lambda / 2\Lambda`.
* J. Milnor and D. Husemoller, _Symmetric Bilinear Forms_, Appendix 1, for the Arf invariant.
-/

public section

namespace TauCeti

open BinaryGolay IntegralLattice Module

/-- $`\Lambda / 2\Lambda` has dimension $`24` over {lean}`ZMod 2`. -/
theorem finrank_quotSMulTop_two_leechLattice :
    finrank (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice) = 24 := by
  rw [finrank_zmod_quotSMulTop_two, finrank_leechLattice]

/-- $`\Lambda / 2\Lambda` has $`2^{24}` elements. -/
theorem natCard_quotSMulTop_two_leechLattice :
    Nat.card (QuotSMulTop (2 : ℤ) leechLattice) = 2 ^ 24 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    finrank_quotSMulTop_two_leechLattice]

/-! ### A totally singular subspace of half the dimension -/

/-- The Leech lattice vector $`2s e_i + 2t e_j`, the half of {lean}`leechPairVector i j s t`. -/
private noncomputable def pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) : leechLattice :=
  ⟨_, (leechPairVector_mem hij s t).1⟩

/-- The Leech lattice vector of shape $`(\mp3, \pm1^{23})` attached to the Golay codeword that
encodes the message {lean}`a`, with its coordinate $`\pm3` at the first check position. -/
private noncomputable def oddElem (a : Fin 12 → ZMod 2) : leechLattice :=
  ⟨_, (leechOddVector_mem (mem_code_iff.mpr ⟨a, rfl⟩) (Fin.natAdd 12 (0 : Fin 12))).1⟩

/-- The ambient coordinates of $`2s e_i + 2t e_j`. -/
private theorem coe_pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) :
    (pairElem hij s t : Fin 24 → ℚ) = fun k ↦ (leechPairVector i j s t k : ℚ) / 2 :=
  (rfl)

/-- The vectors $`2s e_i + 2t e_j` have norm $`4`. -/
private theorem integralNorm_pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) :
    leechLattice.integralNorm (pairElem hij s t) = 4 := by
  refine leechLattice.mem_vectorsOfNorm_intCast.mp ?_
  rw [mem_vectorsOfNorm, coe_pairElem, leechLattice_norm_intCast_div_two,
    (leechPairVector_mem hij s t).2]
  norm_num

/-- Twice the pairing of $`2s e_i + 2t e_j` with the lattice vector $`b / 2` is $`s b_i + t b_j`. -/
private theorem two_mul_integralForm_pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ)
    {b : Fin 24 → ℤ} (hb : (fun k ↦ (b k : ℚ) / 2) ∈ leechLattice.carrier) :
    2 * leechLattice.integralForm (pairElem hij s t) ⟨_, hb⟩ = s * b i + t * b j := by
  have h := leechLattice.integralForm_cast (pairElem hij s t) ⟨_, hb⟩
  rw [coe_pairElem, leechLattice_form_leechPairVector_div_two hij] at h
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, h]
  push_cast
  ring

/-- The classes of two vectors $`2s e_i + 2t e_j` pair to zero in $`\Lambda / 2\Lambda`. -/
private theorem intCast_integralForm_pairElem_pairElem {i j k l : Fin 24} (hij : i ≠ j)
    (hkl : k ≠ l) (s t u v : ℤˣ) :
    ((leechLattice.integralForm (pairElem hij s t) (pairElem hkl u v) : ℤ) : ZMod 2) = 0 := by
  have h : 2 * leechLattice.integralForm (pairElem hij s t) (pairElem hkl u v) = _ :=
    two_mul_integralForm_pairElem hij s t (leechPairVector_mem hkl u v).1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [leechPairVector_apply] at h
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg] at h <;> split_ifs at h <;> omega

/-- Half of $`s(1 - 2x) + t(1 - 2y)` is $`x + y` modulo two, plus $`1` when $`s = t`, for signs
{lean}`s`, {lean}`t` and bits {lean}`x`, {lean}`y`. -/
private theorem intCast_signed_bits_ediv_two (s t : ℤˣ) (x y : ZMod 2) :
    (((s * (1 - 2 * x.val) + t * (1 - 2 * y.val)) / 2 : ℤ) : ZMod 2) =
      x + y + if s = t then 1 else 0 := by
  revert s t x y
  decide

/-- The class of $`2s e_i + 2t e_j` pairs with the class of the vector $`(\mp3, \pm1^{23})` of the
message {lean}`a` to $`a_i + a_j`, plus $`1` when $`s = t`, for {lean}`i` and {lean}`j` among the
information coordinates. -/
private theorem intCast_integralForm_pairElem_oddElem {i j : Fin 12}
    (hij : i.castAdd 12 ≠ j.castAdd 12) (s t : ℤˣ) (a : Fin 12 → ZMod 2) :
    ((leechLattice.integralForm (pairElem hij s t) (oddElem a) : ℤ) : ZMod 2) =
      a i + a j + if s = t then 1 else 0 := by
  have h : 2 * leechLattice.integralForm (pairElem hij s t) (oddElem a) = _ :=
    two_mul_integralForm_pairElem hij s t
      (leechOddVector_mem (mem_code_iff.mpr ⟨a, rfl⟩) (Fin.natAdd 12 (0 : Fin 12))).1
  have hne (k : Fin 12) : k.castAdd 12 ≠ Fin.natAdd 12 0 := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [leechOddVector_apply, hne, ↓reduceIte, Fin.append_left, one_mul] at h
  rw [Int.eq_ediv_of_mul_eq_right two_ne_zero h]
  exact intCast_signed_bits_ediv_two s t (a i) (a j)

/-- Consecutive information coordinates, taken cyclically, are distinct. -/
private theorem castAdd_ne_castAdd_add_one (k : Fin 12) :
    k.castAdd 12 ≠ (k + 1).castAdd 12 :=
  (Fin.castAdd_injective 12 12).ne <| by revert k; decide

/-- The twelve Lagrangian vectors: $`2 e_k - 2 e_{k+1}` for $`k < 11`, and $`2 e_{11} + 2 e_0`. The
sign of the last one matters: the twelve cyclic differences $`2 e_k - 2 e_{k+1}` sum to zero. -/
private noncomputable def lagrangianElem (k : Fin 12) : leechLattice :=
  pairElem (castAdd_ne_castAdd_add_one k) 1 (if k = 11 then 1 else -1)

/-- The classes in $`\Lambda / 2\Lambda` of the twelve Lagrangian vectors. -/
private noncomputable def lagrangianClass (k : Fin 12) : QuotSMulTop (2 : ℤ) leechLattice :=
  Submodule.Quotient.mk (lagrangianElem k)

/-- The message $`(0, \ldots, 0, 1, \ldots, 1)` with its first $`1` at position $`l + 1`. The
vectors $`(\mp3, \pm1^{23})` of the Golay codewords encoding these messages pair with the Lagrangian
vectors as the identity matrix modulo two. -/
private def dualMessage (l : Fin 12) : Fin 12 → ZMod 2 := fun m ↦ if l < m then 1 else 0

/-- The pairings of the Lagrangian vectors with the dual vectors, read off the messages, form the
identity matrix. -/
private theorem dualMessage_add_dualMessage (k l : Fin 12) :
    dualMessage l k + dualMessage l (k + 1) +
        (if (1 : ℤˣ) = if k = 11 then 1 else -1 then 1 else 0) =
      if l = k then 1 else 0 := by
  revert k l
  decide

/-- The classes of the twelve Lagrangian vectors span a totally singular subspace for $`Q_2`. -/
private theorem isTotallyIsotropic_span_lagrangianClass :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.IsTotallyIsotropic
      (Submodule.span (ZMod 2) (Set.range lagrangianClass)) := by
  refine QuadraticMap.isTotallyIsotropic_span_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [lagrangianClass, QuadraticForm.reduceModTwo_mk, quadraticForm_apply, lagrangianElem,
      integralNorm_pairElem]
    decide
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    rw [lagrangianClass, lagrangianClass, QuadraticForm.polar_reduceModTwo_mk,
      polar_quadraticForm, lagrangianElem, lagrangianElem, intCast_integralForm_pairElem_pairElem]

/-- The classes of the twelve Lagrangian vectors are linearly independent: their polar pairings with
the classes of the vectors $`(\mp3, \pm1^{23})` of the messages {name}`dualMessage` form the
identity matrix. -/
private theorem linearIndependent_lagrangianClass : LinearIndependent (ZMod 2) lagrangianClass := by
  let Q₂ := (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
  let f : QuotSMulTop (2 : ℤ) leechLattice →ₗ[ZMod 2] Fin 12 → ZMod 2 :=
    LinearMap.pi fun l ↦ Q₂.polarBilin.flip (Submodule.Quotient.mk (oddElem (dualMessage l)))
  refine LinearIndependent.of_comp f ?_
  convert (Pi.basisFun (ZMod 2) (Fin 12)).linearIndependent using 1
  ext k l
  simp only [Function.comp_apply, f, LinearMap.pi_apply, LinearMap.flip_apply,
    QuadraticMap.polarBilin_apply_apply, Q₂, lagrangianClass, QuadraticForm.polar_reduceModTwo_mk,
    polar_quadraticForm, Pi.basisFun_apply, Pi.single_apply, lagrangianElem,
    intCast_integralForm_pairElem_oddElem]
  exact dualMessage_add_dualMessage k l

/-! ### The Arf invariant and the values of the quadratic form -/

/-- *The quadratic refinement of the Leech lattice has Arf invariant zero modulo two.* The reduction
modulo two of the half-norm quadratic form $`B(x, x) / 2` of the Leech lattice $`\Lambda`, a
nonsingular quadratic form over {lean}`ZMod 2` on $`\Lambda / 2\Lambda`, has Arf invariant $`0`: the
space $`\Lambda / 2\Lambda` contains a totally singular subspace of dimension $`12`. -/
theorem arf_reduceModTwo_quadraticForm_leechLattice :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.arf = 0 := by
  rw [QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
      isUnimodular_leechLattice)]
  refine ⟨_, isTotallyIsotropic_span_lagrangianClass, ?_⟩
  rw [finrank_span_eq_card linearIndependent_lagrangianClass, Fintype.card_fin,
    finrank_quotSMulTop_two_leechLattice]

/-- *The zeros of the quadratic refinement of the Leech lattice modulo two.* The reduction
modulo two of the half-norm quadratic form of the Leech lattice $`\Lambda` vanishes at exactly
$`8390656 = 2^{23} + 2^{11}` of the $`2^{24}` classes of $`\Lambda / 2\Lambda`. -/
theorem natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_zero :
    Nat.card {c : QuotSMulTop (2 : ℤ) leechLattice //
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 0} = 8390656 := by
  rw [QuadraticMap.natCard_subtype_apply_eq_zero_of_arf_eq_zero
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
      isUnimodular_leechLattice)
    (m := 12) (by decide) finrank_quotSMulTop_two_leechLattice
    arf_reduceModTwo_quadraticForm_leechLattice]
  norm_num

/-- *The classes of odd half-norm in the Leech lattice modulo two.* The reduction modulo two of
the half-norm quadratic form of the Leech lattice $`\Lambda` takes the value $`1` at exactly
$`8386560 = 2^{23} - 2^{11}` of the $`2^{24}` classes of $`\Lambda / 2\Lambda`. -/
theorem natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_one :
    Nat.card {c : QuotSMulTop (2 : ℤ) leechLattice //
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 1} = 8386560 := by
  rw [QuadraticMap.natCard_subtype_apply_eq_one_of_arf_eq_zero
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
      isUnimodular_leechLattice)
    (m := 12) (by decide) finrank_quotSMulTop_two_leechLattice
    arf_reduceModTwo_quadraticForm_leechLattice]
  norm_num

/-! ### The classes of the vectors of norm eight -/

/-- *At most $`8292375` classes of $`\Lambda / 2\Lambda` contain a vector of norm $`8`.* These
classes, the $`98280` classes of the minimal vectors and the zero class are pairwise distinct, and
the quadratic form $`B(x, x) / 2` modulo two vanishes at all of them, which it does at $`8390656`
classes. -/
private theorem ncard_normClassesModTwo_eight_leechLattice_le :
    (leechLattice.normClassesModTwo 8).ncard ≤ 8292375 := by
  have hzero : (0 : QuotSMulTop (2 : ℤ) leechLattice) ∈ leechLattice.normClassesModTwo 0 :=
    leechLattice.mk_mem_normClassesModTwo (x := 0) (mem_vectorsOfNorm.mpr (by simp))
  have h0 : (0 : QuotSMulTop (2 : ℤ) leechLattice) ∉
      leechLattice.normClassesModTwo 4 ∪ leechLattice.normClassesModTwo 8 := by
    rintro (h | h) <;>
      exact (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num)).le_bot ⟨hzero, h⟩
  have hsub : insert 0 (leechLattice.normClassesModTwo 4 ∪ leechLattice.normClassesModTwo 8) ⊆
      {c | (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 0} := by
    rintro c (rfl | hc | hc)
    · exact map_zero _
    · exact (reduceModTwo_quadraticForm_of_mem_normClassesModTwo isEven_leechLattice (t := 4)
        (by exact_mod_cast hc)).trans (by decide)
    · exact (reduceModTwo_quadraticForm_of_mem_normClassesModTwo isEven_leechLattice (t := 8)
        (by exact_mod_cast hc)).trans (by decide)
  have hcard : {c | (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 0}.ncard =
      8390656 := by
    rw [← Nat.card_coe_set_eq, Set.coe_ofPred,
      natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_zero]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_union_eq
      (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num)),
    ncard_normClassesModTwo_four_leechLattice, hcard] at hle
  omega

/-- *Exactly $`8292375` classes of $`\Lambda / 2\Lambda` contain a vector of norm $`8`.* The Leech
lattice $`\Lambda` has $`398034000` vectors of norm $`8`, and a class modulo $`2\Lambda` contains at
most $`48` of them, because $`\Lambda` has rank $`24` and minimum $`4`; so they represent at least
$`398034000 / 48 = 8292375` classes. Counting the zeros of the quadratic form $`B(x, x) / 2` modulo
two shows that there are no more. -/
theorem ncard_normClassesModTwo_eight_leechLattice :
    (leechLattice.normClassesModTwo 8).ncard = 8292375 := by
  have h := leechLattice.ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo (n := 8) (by norm_num)
    fun z hz ↦ by linarith [four_le_norm_leechLattice z.property fun h0 ↦ hz (Subtype.ext h0)]
  rw [ncard_vectorsOfNorm_eight_leechLattice, finrank_leechLattice] at h
  have h' := ncard_normClassesModTwo_eight_leechLattice_le
  omega

end TauCeti
