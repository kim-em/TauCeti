/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Golay.ParkerLoop
public import TauCeti.InformationTheory.Coding.DotProductDual
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Arf
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import Mathlib.GroupTheory.GroupExtension.Defs
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.CentralExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Conway's group $`Q_x` and the Leech lattice modulo two

Conway's construction of the Monster starts from the extraspecial group $`Q_x` of order $`2^{25}`,
the diagonal extension {name}`TauCeti.BinaryCode.CodeLoop.DiagonalExtension` of the Parker loop,
whose elements are the products $`x_d \cdot x_{\delta}` for $`d` in the Parker loop and $`\delta` a
linear form on the extended binary Golay code. This file identifies the quotient of $`Q_x` by its
centre $`\{1, x_{-1}\}` with the Leech lattice modulo two, $`\Lambda / 2\Lambda`, compatibly with
squares and commutators.

In the coordinates of {name}`TauCeti.leechLattice`, where the form is half the dot product, put

* $`\lambda_i = (-3/2 \text{ at } i, 1/2 \text{ elsewhere})` for a coordinate $`i`, and
* $`\lambda_d = (1 \text{ on } d, 0 \text{ elsewhere}) + (|d| / 4) (1, \ldots, 1)` for a Golay
  codeword $`d`.

The classes of the $`\lambda_i` in $`\Lambda / 2\Lambda` are additive in $`i` modulo the Golay code,
so they define a linear map {forward}`TauCeti.leechCocodeMap` from the dual of the Golay code, the
Golay cocode, to $`\Lambda / 2\Lambda`. The classes of the $`\lambda_d` are additive up to this map:
$`\lambda_d + \lambda_e` is congruent to $`\lambda_{d + e}` plus the image of the linear form
$`f \mapsto |d \cap e \cap f| \bmod 2` ({forward}`TauCeti.mk_leechGolayVector_add`). This is exactly
the defect of multiplicativity of $`d \mapsto x_d`, so
$`x_d \cdot x_{\delta} \mapsto \lambda_d + \lambda_{\delta}` is a group homomorphism
{forward}`TauCeti.BinaryGolay.leechModTwoHom` from $`Q_x` to $`\Lambda / 2\Lambda`. It is surjective
with kernel the centre, and it carries the squaring map and the commutator of $`Q_x` to the
quadratic form $`x \mapsto \langle x, x \rangle / 2 \bmod 2` of $`\Lambda / 2\Lambda` and to its
polar form. So $`Q_x` is an extension of $`\Lambda / 2\Lambda` by a group of order two with squaring
form this quadratic form, and the linear automorphisms of $`\Lambda / 2\Lambda` induced by
automorphisms of $`Q_x` are exactly its isometries.

This is the isomorphism of Seysen, Theorem 6.1: in his coordinates, which are twice the ones used
here, $`\lambda_d` is congruent modulo $`2\Lambda` to the vector
$`(2 \text{ on } d, 0 \text{ elsewhere})` or $`(0 \text{ on } d, 2 \text{ elsewhere})` according as
$`|d|` is $`0` or $`4` modulo $`8`. It differs from the homomorphism of Conway, Theorem 2, which
uses $`(2 \text{ on } d, 0 \text{ elsewhere})` for every $`d`.

## Main definitions

* {forward}`TauCeti.leechCoordinateVector`: the minimal vector $`\lambda_i` of the Leech lattice.
* {forward}`TauCeti.leechGolayVector`: the vector $`\lambda_d` of the Leech lattice.
* {forward}`TauCeti.leechCocodeMap`: the linear map from the dual of the Golay code to
  $`\Lambda / 2\Lambda` sending the form $`c \mapsto w \cdot c` to the class of
  $`\sum_i w_i \lambda_i`.
* {forward}`TauCeti.BinaryGolay.leechModTwoHom`: the homomorphism from $`Q_x` to
  $`\Lambda / 2\Lambda`.
* {forward}`TauCeti.BinaryGolay.centerQuotientEquivLeechModTwo`: the induced isomorphism from $`Q_x`
  modulo its centre onto $`\Lambda / 2\Lambda`.
* {forward}`TauCeti.BinaryGolay.leechModTwoAutHom`: the automorphism of $`\Lambda / 2\Lambda`
  induced by an automorphism of $`Q_x`.
* {forward}`TauCeti.BinaryGolay.leechModTwoExtension`: the group $`Q_x` as an extension of
  $`\Lambda / 2\Lambda` by a group of order two.

## Main results

* {forward}`TauCeti.isTotallyIsotropic_range_leechCocodeMap` and
  {forward}`TauCeti.leechCocodeMap_injective`: the Golay cocode embeds in $`\Lambda / 2\Lambda` as a
  totally singular subspace.
* {forward}`TauCeti.mk_leechGolayVector_add`: the classes of the $`\lambda_d` are additive up to the
  image of the associator form of the Golay code.
* {forward}`TauCeti.BinaryGolay.ker_leechModTwoHom` and
  {forward}`TauCeti.BinaryGolay.leechModTwoHom_surjective`: the homomorphism is onto, and its kernel
  is the centre $`\{1, x_{-1}\}`.
* {forward}`TauCeti.BinaryGolay.ker_leechModTwoAutHom`: the automorphisms of $`Q_x` acting trivially
  on $`\Lambda / 2\Lambda` are the inner automorphisms.
* {forward}`TauCeti.BinaryGolay.mul_self_eq_ofLoop_ofSign_reduceModTwo`: the square of $`x` is
  $`x_{-1}^q(v)` for the quadratic form $`q` of $`\Lambda / 2\Lambda` and the image $`v` of $`x`.
* {forward}`TauCeti.BinaryGolay.mul_eq_ofLoop_ofSign_polar_mul_swap`: the commutator of $`x` and
  $`y` is $`x_{-1}^b(v, w)` for the polar form $`b` of $`q` and the images $`v`, $`w` of $`x`, $`y`.
* {forward}`TauCeti.BinaryGolay.exists_mulAut_leechModTwoHom_eq_iff_mem_orthogonalGroup`: a linear
  automorphism of $`\Lambda / 2\Lambda` is induced by an automorphism of $`Q_x` exactly when it
  preserves $`q`.

## References

* J. H. Conway, _A simple construction for the Fischer–Griess monster group_, Invent. Math.
  *79* (1985), 513–540, Theorem 2.
* M. Seysen, _A computer-friendly construction of the monster_, arXiv:2002.10921, Theorem 6.1.
* G. Höhn and M. Seysen, _The order of the Monster finite simple group_, arXiv:2508.01037,
  §2.1.
-/

public section

namespace TauCeti

open IntegralLattice BinaryGolay BinaryCode Matrix

/-! ### The vectors $`\lambda_i` -/

/-- The vector with coordinate $`-3/2` at {lean}`i` and $`1/2` elsewhere lies in the Leech lattice:
it is the minimal vector of shape $`(-3, 1^{23})` of the zero codeword. -/
private theorem coordinateVector_mem (i : Fin 24) :
    (fun k ↦ if k = i then -(3 / 2) else 1 / 2 : Fin 24 → ℚ) ∈ leechLattice.carrier := by
  have h : (fun k ↦ if k = i then -(3 / 2) else 1 / 2 : Fin 24 → ℚ) =
      fun k ↦ (leechOddVector 0 i k : ℚ) / 2 := by
    funext k
    by_cases hk : k = i <;> simp [hk]
    norm_num
  exact h ▸ (leechOddVector_mem BinaryGolay.code.zero_mem i).1

/-- *The vector $`\lambda_i`.* The minimal vector of the Leech lattice with coordinate $`-3/2` at
{lean}`i` and $`1/2` elsewhere. The elements $`x_i` of Conway's group $`Q_x` map to its class modulo
$`2\Lambda`. -/
noncomputable def leechCoordinateVector (i : Fin 24) : leechLattice :=
  ⟨fun k ↦ if k = i then -(3 / 2) else 1 / 2, coordinateVector_mem i⟩

/-- The coordinates of $`\lambda_i`. -/
@[simp]
theorem leechCoordinateVector_apply (i k : Fin 24) :
    (leechCoordinateVector i : Fin 24 → ℚ) k = if k = i then -(3 / 2) else 1 / 2 :=
  (rfl)

/-- The vector $`\lambda_0` is the odd shift generating the Leech lattice over the Golay
Construction B lattice. -/
theorem coe_leechCoordinateVector_zero :
    (leechCoordinateVector 0 : Fin 24 → ℚ) = leechShift :=
  funext fun k ↦ (leechCoordinateVector_apply 0 k).trans (leechShift_apply k).symm

/-- The dot product with $`\lambda_i` is half the coordinate sum minus twice the coordinate
{lean}`i`. -/
theorem dotProduct_leechCoordinateVector (x : Fin 24 → ℚ) (i : Fin 24) :
    x ⬝ᵥ (leechCoordinateVector i : Fin 24 → ℚ) = (∑ k, x k) / 2 - 2 * x i := by
  have h (k : Fin 24) : (leechCoordinateVector i : Fin 24 → ℚ) k =
      1 / 2 - 2 * if k = i then 1 else 0 := by
    rw [leechCoordinateVector_apply]
    split_ifs <;> norm_num
  simp only [dotProduct, h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The coordinate sum of $`\lambda_i` is $`10`. -/
private theorem sum_leechCoordinateVector (i : Fin 24) :
    ∑ k, (leechCoordinateVector i : Fin 24 → ℚ) k = 10 := by
  have h := dotProduct_leechCoordinateVector 1 i
  rw [one_dotProduct] at h
  rw [h]
  norm_num

/-- The vectors $`\lambda_i` have norm $`4`: they are minimal vectors of the Leech lattice. -/
@[simp]
theorem norm_leechCoordinateVector (i : Fin 24) :
    leechLattice.norm (leechCoordinateVector i : Fin 24 → ℚ) = 4 := by
  rw [norm_apply, leechLattice_form, ConstructionA.form_apply, dotProduct_leechCoordinateVector,
    sum_leechCoordinateVector, leechCoordinateVector_apply]
  norm_num

/-! ### The vectors $`\lambda_d` -/

/-- An integer vector that reduces modulo two to a Golay codeword plus a constant reduces to a
Golay codeword, because the all-ones word is a codeword. -/
private theorem intCast_mem_code_of_eq_add {c : Fin 24 → ZMod 2} (hc : c ∈ BinaryGolay.code)
    (a : ZMod 2) (b : Fin 24 → ℤ) (h : ∀ k, (b k : ZMod 2) = c k + a) :
    (fun k ↦ (b k : ZMod 2)) ∈ BinaryGolay.code := by
  have hb : (fun k ↦ (b k : ZMod 2)) = c + a • 1 := by
    funext k
    simp [h]
  rw [hb]
  exact BinaryGolay.code.add_mem hc
    (BinaryGolay.code.smul_mem _ (one_mem_of_isSelfDual BinaryGolay.isSelfDual_code))

/-- The weight of a Golay codeword {lean}`d` is $`4 n` for the quotient $`n = |d| / 4` that occurs
in the vector $`\lambda_d`. -/
private theorem exists_hammingNorm_eq_four_mul (d : BinaryGolay.code) :
    ∃ n, hammingNorm (d : Fin 24 → ZMod 2) = 4 * n ∧
      hammingNorm (d : Fin 24 → ZMod 2) / 4 = n :=
  ⟨_, (Nat.mul_div_cancel'
    (isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code d d.property)).symm, rfl⟩

/-- The vector with coordinates $`1` on a Golay codeword {lean}`d` and $`0` elsewhere, shifted by
$`|d| / 4` times the all-ones vector, lies in the Leech lattice. -/
private theorem golayVector_mem (d : BinaryGolay.code) :
    (fun k ↦ (((d : Fin 24 → ZMod 2) k).val : ℚ) +
      (hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ)) ∈ leechLattice.carrier := by
  obtain ⟨n, hn, hdiv⟩ := exists_hammingNorm_eq_four_mul d
  rw [hdiv]
  -- The integer vector `d + n (1, …, 1)` reduces to a codeword and has coordinate sum `28 n`.
  have hmem := (ConstructionB.intCast_mem_lattice BinaryGolay.code
    fun k ↦ (((d : Fin 24 → ZMod 2) k).val : ℤ) + n).mpr ⟨?_, ?_⟩
  · refine constructionBLattice_carrier_le_leechLattice_carrier (constructionBLattice_carrier ▸ ?_)
    simpa using hmem
  · exact intCast_mem_code_of_eq_add d.property n _ fun k ↦ by simp
  · simp only [Finset.sum_add_distrib, ← Nat.cast_sum, sum_val_eq_hammingNorm, hn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega

/-- *The vector $`\lambda_d`.* For a codeword {lean}`d` of the extended binary Golay code, the
vector of the Leech lattice with coordinates $`1` on {lean}`d` and $`0` elsewhere, shifted by
$`|d| / 4` times the all-ones vector. The elements $`x_d` of Conway's group $`Q_x` map to its class
modulo $`2\Lambda`. -/
noncomputable def leechGolayVector (d : BinaryGolay.code) : leechLattice :=
  ⟨fun k ↦ (((d : Fin 24 → ZMod 2) k).val : ℚ) + (hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ),
    golayVector_mem d⟩

/-- The coordinates of $`\lambda_d`. -/
@[simp]
theorem leechGolayVector_apply (d : BinaryGolay.code) (k : Fin 24) :
    (leechGolayVector d : Fin 24 → ℚ) k =
      (((d : Fin 24 → ZMod 2) k).val : ℚ) + (hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ) :=
  (rfl)

/-! ### Congruences modulo $`2\Lambda` and pairings in coordinates -/

/-- Two vectors of the Leech lattice whose difference is twice an integer vector reducing to a
Golay codeword and of coordinate sum divisible by four are congruent modulo $`2\Lambda`. -/
private theorem mk_eq_mk_of_sub_eq {x y : leechLattice} (b : Fin 24 → ℤ)
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ BinaryGolay.code) (hsum : 4 ∣ ∑ i, b i)
    (h : ∀ k, (x : Fin 24 → ℚ) k - (y : Fin 24 → ℚ) k = 2 * b k) :
    (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) leechLattice) = Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨⟨fun i ↦ (b i : ℚ), constructionBLattice_carrier_le_leechLattice_carrier
    (constructionBLattice_carrier ▸ (ConstructionB.intCast_mem_lattice _ b).mpr ⟨hb, hsum⟩)⟩,
    Submodule.mem_top, Subtype.ext (funext fun k ↦ ?_)⟩
  simp only [Submodule.coe_smul, Pi.smul_apply, Submodule.coe_sub, Pi.sub_apply, zsmul_eq_mul,
    Int.cast_ofNat]
  exact (h k).symm

/-- The integral form of the Leech lattice is half the dot product of coordinates. -/
private theorem integralForm_eq_of_dotProduct_eq {x y : leechLattice} {N : ℤ}
    (h : (x : Fin 24 → ℚ) ⬝ᵥ (y : Fin 24 → ℚ) = 2 * N) : leechLattice.integralForm x y = N := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [integralForm_cast, leechLattice_form, ConstructionA.form_apply, h]
  exact mul_div_cancel_left₀ _ two_ne_zero

/-- The quadratic form of $`\Lambda / 2\Lambda` at the class of a vector whose dot product with
itself is $`4 N` is {lean}`N` modulo two. -/
private theorem reduceModTwo_mk_of_dotProduct_eq {x : leechLattice} {N : ℤ}
    (h : (x : Fin 24 → ℚ) ⬝ᵥ (x : Fin 24 → ℚ) = 4 * N) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo (Submodule.Quotient.mk x) =
      (N : ZMod 2) := by
  rw [QuadraticForm.reduceModTwo_mk, quadraticForm_apply, integralNorm_apply,
    integralForm_eq_of_dotProduct_eq (N := 2 * N) (by rw [h]; push_cast; ring),
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The polar form of $`\Lambda / 2\Lambda` at the classes of two vectors whose dot product is
$`2 N` is {lean}`N` modulo two. -/
private theorem polar_reduceModTwo_mk_of_dotProduct_eq {x y : leechLattice} {N : ℤ}
    (h : (x : Fin 24 → ℚ) ⬝ᵥ (y : Fin 24 → ℚ) = 2 * N) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = (N : ZMod 2) := by
  rw [QuadraticForm.polar_reduceModTwo_mk, polar_quadraticForm,
    integralForm_eq_of_dotProduct_eq h]

/-- The vectors $`\lambda_i` are singular modulo two: they have norm $`4`. -/
private theorem reduceModTwo_mk_leechCoordinateVector (i : Fin 24) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechCoordinateVector i)) = 0 := by
  rw [reduceModTwo_mk_of_dotProduct_eq (N := 2)]
  · decide
  · rw [dotProduct_leechCoordinateVector, sum_leechCoordinateVector, leechCoordinateVector_apply]
    norm_num

/-- The vectors $`\lambda_i` are pairwise orthogonal modulo two: their inner products are $`4` and
$`2`. -/
private theorem polar_reduceModTwo_mk_leechCoordinateVector (i j : Fin 24) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechCoordinateVector i))
      (Submodule.Quotient.mk (leechCoordinateVector j)) = 0 := by
  rw [polar_reduceModTwo_mk_of_dotProduct_eq (N := if j = i then 4 else 2)]
  · split_ifs <;> decide
  · rw [dotProduct_leechCoordinateVector, sum_leechCoordinateVector, leechCoordinateVector_apply]
    split_ifs <;> norm_num

/-- The vector $`\lambda_d` of the zero codeword is zero. -/
@[simp]
theorem leechGolayVector_zero : leechGolayVector 0 = 0 :=
  Subtype.ext (funext fun k ↦ by simp)

/-- *The quadratic form at $`\lambda_d`*: the class of $`\lambda_d` in $`\Lambda / 2\Lambda` is
singular or not according as $`|d| / 4` is even or odd, as for the squares of the elements of the
Parker loop. -/
theorem reduceModTwo_mk_leechGolayVector (d : BinaryGolay.code) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d)) =
        ((hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ) : ZMod 2) := by
  obtain ⟨n, hn, hdiv⟩ := exists_hammingNorm_eq_four_mul d
  rw [reduceModTwo_mk_of_dotProduct_eq (N := n + 8 * n ^ 2), hdiv]
  · have h8 : (8 : ZMod 2) = 0 := by decide
    simp [h8]
  · -- The coordinates are `0` or `1` shifted by `n`, and `4 n` of them are shifted ones.
    have hsq (k : Fin 24) :
        (leechGolayVector d : Fin 24 → ℚ) k * (leechGolayVector d : Fin 24 → ℚ) k =
          (((d : Fin 24 → ZMod 2) k).val : ℚ) + 2 * n * (((d : Fin 24 → ZMod 2) k).val : ℚ) +
            (n : ℚ) ^ 2 := by
      have h : ((((d : Fin 24 → ZMod 2) k).val : ℚ)) * (((d : Fin 24 → ZMod 2) k).val : ℚ) =
          (((d : Fin 24 → ZMod 2) k).val : ℚ) :=
        mod_cast (by decide : ∀ a : ZMod 2, a.val * a.val = a.val) _
      rw [leechGolayVector_apply, hdiv]
      linear_combination h
    simp only [dotProduct, hsq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      sum_val_eq_hammingNorm, hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-- The inner product of $`\lambda_d` and $`\lambda_i` is the coordinate {lean}`i` of {lean}`d`
modulo two. -/
private theorem polar_reduceModTwo_mk_leechGolayVector_mk_leechCoordinateVector
    (d : BinaryGolay.code) (i : Fin 24) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d))
      (Submodule.Quotient.mk (leechCoordinateVector i)) = (d : Fin 24 → ZMod 2) i := by
  obtain ⟨n, hn, hdiv⟩ := exists_hammingNorm_eq_four_mul d
  rw [polar_reduceModTwo_mk_of_dotProduct_eq (N := 6 * n - ((d : Fin 24 → ZMod 2) i).val)]
  · have h6 : (6 : ZMod 2) = 0 := by decide
    simp [h6]
  · rw [dotProduct_leechCoordinateVector]
    simp only [leechGolayVector_apply, hdiv, Finset.sum_add_distrib, ← Nat.cast_sum,
      sum_val_eq_hammingNorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hn]
    push_cast
    ring

/-! ### The Golay cocode in $`\Lambda / 2\Lambda` -/

/-- The linear map from binary words to $`\Lambda / 2\Lambda` sending the coordinate word $`e_i` to
the class of $`\lambda_i`. -/
private noncomputable def coordinateMap :
    (Fin 24 → ZMod 2) →ₗ[ZMod 2] QuotSMulTop (2 : ℤ) leechLattice :=
  Fintype.linearCombination (ZMod 2) fun i ↦ Submodule.Quotient.mk (leechCoordinateVector i)

/-- The image of a binary word is the sum of the classes of the $`\lambda_i` over its support. -/
private theorem coordinateMap_apply (w : Fin 24 → ZMod 2) :
    coordinateMap w = ∑ i, w i •
      (Submodule.Quotient.mk (leechCoordinateVector i) : QuotSMulTop (2 : ℤ) leechLattice) :=
  Fintype.linearCombination_apply _ _ _

/-- The image of a binary word is the class of the sum of the $`\lambda_i` over its support. -/
private theorem coordinateMap_eq_mk (w : Fin 24 → ZMod 2) :
    coordinateMap w = Submodule.Quotient.mk (∑ i, (w i).val • leechCoordinateVector i) := by
  rw [coordinateMap_apply, ← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← Nat.cast_smul_eq_nsmul (ZMod 2),
    ZMod.natCast_zmod_val]

/-- The sum of the $`\lambda_i` over the support of a binary word {lean}`w` has coordinates
$`|w| / 2` off the support and $`|w| / 2 - 2` on it. -/
private theorem sum_val_smul_leechCoordinateVector_apply (w : Fin 24 → ZMod 2) (k : Fin 24) :
    ((∑ i, (w i).val • leechCoordinateVector i : leechLattice) : Fin 24 → ℚ) k =
      (hammingNorm w : ℚ) / 2 - 2 * (w k).val := by
  have h := dotProduct_leechCoordinateVector (fun i ↦ ((w i).val : ℚ)) k
  rw [← Nat.cast_sum, sum_val_eq_hammingNorm] at h
  rw [← h, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, nsmul_eq_mul,
    leechCoordinateVector_apply, eq_comm]

/-- The sum of the $`\lambda_i` over the support of a Golay codeword lies in $`2\Lambda`. -/
private theorem coordinateMap_eq_zero_of_mem {c : Fin 24 → ZMod 2} (hc : c ∈ BinaryGolay.code) :
    coordinateMap c = 0 := by
  obtain ⟨n, hn⟩ := isDoublyEven_iff.mp isDoublyEven_code c hc
  rw [coordinateMap_eq_mk, ← Submodule.Quotient.mk_zero]
  -- Half the sum is the integer vector `n (1, …, 1) - c`, of coordinate sum `20 n`.
  refine mk_eq_mk_of_sub_eq (fun k ↦ (n : ℤ) - (c k).val) ?_ ?_ fun k ↦ ?_
  · exact intCast_mem_code_of_eq_add hc n _ fun k ↦ by simp [CharTwo.sub_eq_add, add_comm]
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_sum, sum_val_eq_hammingNorm, hn, nsmul_eq_mul]
    omega
  · rw [sum_val_smul_leechCoordinateVector_apply, hn]
    simp only [Submodule.coe_zero, Pi.zero_apply]
    push_cast
    ring

/-- *The Golay cocode in the Leech lattice modulo two.* The linear map from the dual of the extended
binary Golay code to $`\Lambda / 2\Lambda` sending the linear form $`c \mapsto w \cdot c` of a
binary word $`w` to the class of the sum of the vectors $`\lambda_i` over the support of $`w`. The
elements $`x_{\delta}` of Conway's group $`Q_x` map to its values. -/
noncomputable def leechCocodeMap :
    Module.Dual (ZMod 2) BinaryGolay.code →ₗ[ZMod 2] QuotSMulTop (2 : ℤ) leechLattice :=
  (LinearMap.ker (Submodule.dotProductDual BinaryGolay.code)).liftQ coordinateMap
      (by
        rw [Submodule.ker_dotProductDual, euclideanDual_code]
        exact fun c hc ↦ LinearMap.mem_ker.mpr (coordinateMap_eq_zero_of_mem hc)) ∘ₗ
    ((Submodule.dotProductDual BinaryGolay.code).quotKerEquivOfSurjective
      (Submodule.dotProductDual_surjective BinaryGolay.code)).symm.toLinearMap

/-- The map from the Golay cocode to $`\Lambda / 2\Lambda` lifts the map on binary words. -/
private theorem leechCocodeMap_dotProductDual_eq_coordinateMap (w : Fin 24 → ZMod 2) :
    leechCocodeMap (Submodule.dotProductDual BinaryGolay.code w) = coordinateMap w := by
  simp [leechCocodeMap]

/-- The image of the linear form $`c \mapsto w \cdot c` on the Golay code is the sum of the classes
of the vectors $`\lambda_i` over the support of {lean}`w`. -/
theorem leechCocodeMap_dotProductDual (w : Fin 24 → ZMod 2) :
    leechCocodeMap (Submodule.dotProductDual BinaryGolay.code w) = ∑ i, w i •
      (Submodule.Quotient.mk (leechCoordinateVector i) : QuotSMulTop (2 : ℤ) leechLattice) := by
  rw [leechCocodeMap_dotProductDual_eq_coordinateMap, coordinateMap_apply]

/-- *The image of $`x_i`*: the linear form $`c \mapsto c i` on the Golay code maps to the class of
$`\lambda_i`. -/
@[simp]
theorem leechCocodeMap_dotProductDual_single (i : Fin 24) :
    leechCocodeMap (Submodule.dotProductDual BinaryGolay.code (Pi.single i 1)) =
      Submodule.Quotient.mk (leechCoordinateVector i) := by
  simp [leechCocodeMap_dotProductDual, Pi.single_apply]

/-- *The image of the Golay cocode is totally singular*: the quadratic form of $`\Lambda / 2\Lambda`
vanishes on it, because the vectors $`\lambda_i` have norm $`4` and inner products $`2`. -/
theorem isTotallyIsotropic_range_leechCocodeMap :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.IsTotallyIsotropic
      (LinearMap.range leechCocodeMap) := by
  have hcomp : leechCocodeMap ∘ₗ Submodule.dotProductDual BinaryGolay.code = coordinateMap :=
    LinearMap.ext leechCocodeMap_dotProductDual_eq_coordinateMap
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (Submodule.dotProductDual_surjective BinaryGolay.code)), hcomp, coordinateMap,
    Fintype.range_linearCombination, QuadraticMap.isTotallyIsotropic_span_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact reduceModTwo_mk_leechCoordinateVector i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact polar_reduceModTwo_mk_leechCoordinateVector i j

/-- *The pairing of $`\lambda_d` with the Golay cocode*: the inner product modulo two of
$`\lambda_d` with the image of a linear form {lean}`χ` on the Golay code is {lean}`χ d`. -/
theorem polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap (d : BinaryGolay.code)
    (χ : Module.Dual (ZMod 2) BinaryGolay.code) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d)) (leechCocodeMap χ) = χ d := by
  obtain ⟨w, rfl⟩ := Submodule.dotProductDual_surjective BinaryGolay.code χ
  rw [leechCocodeMap_dotProductDual, ← QuadraticMap.polarBilin_apply_apply, map_sum]
  simp only [map_smul, QuadraticMap.polarBilin_apply_apply,
    polar_reduceModTwo_mk_leechGolayVector_mk_leechCoordinateVector, smul_eq_mul,
    Submodule.dotProductDual_apply, dotProduct]

/-- *The quadratic form at $`\lambda_d + \lambda_{\delta}`*: the quadratic form of
$`\Lambda / 2\Lambda` at the sum of the class of $`\lambda_d` and of the image of a linear form
{lean}`χ` on the Golay code is $`|d| / 4 + \chi d` modulo two. -/
theorem reduceModTwo_mk_leechGolayVector_add_leechCocodeMap (d : BinaryGolay.code)
    (χ : Module.Dual (ZMod 2) BinaryGolay.code) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d) + leechCocodeMap χ) =
        ((hammingNorm (d : Fin 24 → ZMod 2) / 4 : ℕ) : ZMod 2) + χ d :=
  (QuadraticMap.map_add _ _ _).trans <| by
    rw [reduceModTwo_mk_leechGolayVector, polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap,
      isTotallyIsotropic_range_leechCocodeMap.apply_eq_zero (LinearMap.mem_range_self _ _),
      add_zero]

/-- The map from the Golay cocode to $`\Lambda / 2\Lambda` is injective: a linear form on the Golay
code is recovered from the pairings of its image with the vectors $`\lambda_d`. -/
theorem leechCocodeMap_injective : Function.Injective leechCocodeMap := by
  refine (injective_iff_map_eq_zero leechCocodeMap).mpr fun χ hχ ↦ LinearMap.ext fun d ↦ ?_
  rw [← polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap, hχ, LinearMap.zero_apply]
  exact QuadraticMap.polar_zero_right _ _

/-- *The classes of the vectors $`\lambda_d` are additive up to the Golay cocode*: the class of
$`\lambda_{d + e}` in $`\Lambda / 2\Lambda` is the sum of the classes of $`\lambda_d` and
$`\lambda_e` and of the image of the linear form $`f \mapsto |d \cap e \cap f| \bmod 2`, the
associator form of the Golay code. -/
theorem mk_leechGolayVector_add (d e : BinaryGolay.code) :
    (Submodule.Quotient.mk (leechGolayVector (d + e)) : QuotSMulTop (2 : ℤ) leechLattice) =
      Submodule.Quotient.mk (leechGolayVector d) + Submodule.Quotient.mk (leechGolayVector e) +
        leechCocodeMap (associatorForm BinaryGolay.code d e) := by
  have hform : associatorForm BinaryGolay.code d e = Submodule.dotProductDual BinaryGolay.code
      ((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) :=
    LinearMap.ext fun f ↦ by rw [associatorForm_apply, Submodule.dotProductDual_apply]
  obtain ⟨a, ha, ha'⟩ := exists_hammingNorm_eq_four_mul d
  obtain ⟨b, hb, hb'⟩ := exists_hammingNorm_eq_four_mul e
  obtain ⟨c, hc, hc'⟩ := exists_hammingNorm_eq_four_mul (d + e)
  rw [Submodule.coe_add] at hc hc'
  have hval : ∀ s t : ZMod 2, (s + t).val + 2 * (s * t).val = s.val + t.val := by decide
  -- The supports of `d` and `e` meet in `2 m` coordinates, with `a + b = c + m`.
  have hw : hammingNorm ((d : Fin 24 → ZMod 2) + (e : Fin 24 → ZMod 2)) +
      2 * hammingNorm ((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) =
        hammingNorm (d : Fin 24 → ZMod 2) + hammingNorm (e : Fin 24 → ZMod 2) := by
    simp only [← sum_val_eq_hammingNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hval _ _
  obtain ⟨m, hm, habc⟩ : ∃ m,
      hammingNorm ((d : Fin 24 → ZMod 2) * (e : Fin 24 → ZMod 2)) = 2 * m ∧ a + b = c + m :=
    ⟨a + b - c, by omega, by omega⟩
  have habc' : (a : ℚ) + b = c + m := mod_cast habc
  rw [hform, leechCocodeMap_dotProductDual_eq_coordinateMap, coordinateMap_eq_mk,
    ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add]
  -- The two sides differ by twice the constant vector `-m (1, …, 1)`.
  refine mk_eq_mk_of_sub_eq (fun _ ↦ -(m : ℤ)) ?_ ?_ fun k ↦ ?_
  · exact intCast_mem_code_of_eq_add BinaryGolay.code.zero_mem (-(m : ZMod 2)) _ fun k ↦ by simp
  · exact ⟨-(6 * m), by simp; ring⟩
  · have hadd : ((((d : Fin 24 → ZMod 2) k + (e : Fin 24 → ZMod 2) k).val : ℕ) : ℚ) +
        2 * (((d : Fin 24 → ZMod 2) k * (e : Fin 24 → ZMod 2) k).val : ℕ) =
          ((d : Fin 24 → ZMod 2) k).val + ((e : Fin 24 → ZMod 2) k).val :=
      mod_cast hval _ _
    simp only [Submodule.coe_add, Pi.add_apply, leechGolayVector_apply,
      sum_val_smul_leechCoordinateVector_apply, ha', hb', hc', hm]
    rw [Pi.mul_apply]
    push_cast
    linear_combination hadd - habc'

open Finset in
/-- *The inner product of $`\lambda_d` and $`\lambda_e`* modulo two is half the size of the
intersection of the supports of {lean}`d` and {lean}`e`, as for the commutators of the elements of
the Parker loop. -/
theorem polar_reduceModTwo_mk_leechGolayVector (d e : BinaryGolay.code) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (Submodule.Quotient.mk (leechGolayVector d)) (Submodule.Quotient.mk (leechGolayVector e)) =
        ((#{i | (d : Fin 24 → ZMod 2) i ≠ 0 ∧ (e : Fin 24 → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2) := by
  have hadd : (Submodule.Quotient.mk (leechGolayVector d) : QuotSMulTop (2 : ℤ) leechLattice) +
      Submodule.Quotient.mk (leechGolayVector e) =
        Submodule.Quotient.mk (leechGolayVector (d + e)) +
          leechCocodeMap (associatorForm BinaryGolay.code d e) := by
    simp [mk_leechGolayVector_add, add_assoc, ZModModule.add_self]
  rw [QuadraticMap.polar, hadd, reduceModTwo_mk_leechGolayVector_add_leechCocodeMap,
    associatorForm_apply, Submodule.coe_add, dotProduct_add, mul_dotProduct_left,
    mul_dotProduct_right]
  simp only [reduceModTwo_mk_leechGolayVector,
    isDoublyEven_code.natCast_hammingNorm_add_div_four d.property e.property]
  linear_combination CharTwo.add_self_eq_zero ((d : Fin 24 → ZMod 2) ⬝ᵥ (e : Fin 24 → ZMod 2))

namespace BinaryGolay

open CodeLoop

variable (θ : LoopFactorSet code)

/-! ### The homomorphism from $`Q_x` onto $`\Lambda / 2\Lambda` -/

/-- The class of $`\lambda_d` plus the image of $`\delta` is additive in the element
$`x_d \cdot x_{\delta}` of the diagonal extension: the defect of additivity of
$`d \mapsto \lambda_d` cancels the associator form in the product of the diagonal extension. -/
private theorem mk_leechGolayVector_add_leechCocodeMap_mul (x y : DiagonalExtension θ) :
    (Submodule.Quotient.mk (leechGolayVector (x * y).loop.word) :
        QuotSMulTop (2 : ℤ) leechLattice) + leechCocodeMap (x * y).form =
      Submodule.Quotient.mk (leechGolayVector x.loop.word) + leechCocodeMap x.form +
        (Submodule.Quotient.mk (leechGolayVector y.loop.word) + leechCocodeMap y.form) := by
  have hw : (x * y).loop.word = x.loop.word + y.loop.word := by
    rw [DiagonalExtension.mul_loop, mul_word, diagonalAut_apply]
  rw [hw, DiagonalExtension.mul_form, mk_leechGolayVector_add, map_add, map_add]
  -- The image of the associator form occurs twice, and `Λ / 2Λ` has exponent two.
  linear_combination (norm := abel)
    ZModModule.add_self (leechCocodeMap (associatorForm code x.loop.word y.loop.word))

/-- *The homomorphism from Conway's group $`Q_x` to the Leech lattice modulo two*, sending the
element $`x_d \cdot x_{\delta}` of the diagonal extension of a code loop of the extended binary
Golay code, in particular of the Parker loop, to the class of $`\lambda_d` plus the image of
$`\delta` under {name}`TauCeti.leechCocodeMap`. -/
noncomputable def leechModTwoHom :
    DiagonalExtension θ →* Multiplicative (QuotSMulTop (2 : ℤ) leechLattice) :=
  MonoidHom.mk'
    (fun x ↦ .ofAdd (Submodule.Quotient.mk (leechGolayVector x.loop.word) + leechCocodeMap x.form))
    fun x y ↦ (congrArg Multiplicative.ofAdd
      (mk_leechGolayVector_add_leechCocodeMap_mul θ x y)).trans (ofAdd_add _ _)

/-- The image of $`x_d \cdot x_{\delta}` in $`\Lambda / 2\Lambda` is the class of $`\lambda_d` plus
the image of $`\delta`. -/
theorem leechModTwoHom_apply (x : DiagonalExtension θ) :
    leechModTwoHom θ x = .ofAdd
      (Submodule.Quotient.mk (leechGolayVector x.loop.word) + leechCocodeMap x.form) :=
  (rfl)

/-- The image of $`x_d` in $`\Lambda / 2\Lambda` is the class of $`\lambda_d`. -/
@[simp]
theorem leechModTwoHom_ofLoop (x : CodeLoop θ) :
    leechModTwoHom θ (DiagonalExtension.ofLoop x) =
      .ofAdd (Submodule.Quotient.mk (leechGolayVector x.word)) := by
  simp [leechModTwoHom_apply]

/-- The image of $`x_{\delta}` in $`\Lambda / 2\Lambda` is the image of $`\delta` under
{name}`TauCeti.leechCocodeMap`. -/
@[simp]
theorem leechModTwoHom_ofForm (χ : Multiplicative (Module.Dual (ZMod 2) code)) :
    leechModTwoHom θ (DiagonalExtension.ofForm θ χ) = .ofAdd (leechCocodeMap χ.toAdd) := by
  simp [leechModTwoHom_apply]

/-- *The kernel of the homomorphism from $`Q_x` to $`\Lambda / 2\Lambda` is the centre*
$`\{1, x_{-1}\}`. -/
theorem ker_leechModTwoHom :
    (leechModTwoHom θ).ker = Subgroup.center (DiagonalExtension θ) := by
  ext x
  rw [MonoidHom.mem_ker, DiagonalExtension.mem_center_iff, leechModTwoHom_apply, ofAdd_eq_one]
  refine ⟨fun h ↦ ?_, fun ⟨hw, hf⟩ ↦ by simp [hw, hf]⟩
  -- Pairing with the images of the linear forms shows that the codeword below `x` vanishes.
  have hw : x.loop.word = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp fun ψ ↦ ?_
    have hψ := congrArg (fun v ↦ QuadraticMap.polar
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo v (leechCocodeMap ψ)) h
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_zero_left,
      polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap] at hψ
    rwa [isTotallyIsotropic_range_leechCocodeMap.polar_eq_zero (LinearMap.mem_range_self _ _)
      (LinearMap.mem_range_self _ _), add_zero] at hψ
  refine ⟨hw, leechCocodeMap_injective ?_⟩
  simpa [hw] using h

/-- *The fibres of the homomorphism from $`Q_x` to $`\Lambda / 2\Lambda` are the pairs
$`\{x, x_{-1} \cdot x\}`*: two elements have the same image exactly when they are equal or differ by
the central element $`x_{-1}`. -/
theorem leechModTwoHom_eq_iff {x y : DiagonalExtension θ} :
    leechModTwoHom θ x = leechModTwoHom θ y ↔ x = y ∨ x = DiagonalExtension.ofLoop (-1) * y := by
  rw [MonoidHom.eq_iff, ker_leechModTwoHom, DiagonalExtension.mem_center_iff_eq_one_or,
    inv_mul_eq_one, inv_mul_eq_iff_eq_mul,
    Subgroup.mem_center_iff.mp (DiagonalExtension.ofLoop_neg_one_mem_center (θ := θ)) y, eq_comm]

/-- *The homomorphism from $`Q_x` to $`\Lambda / 2\Lambda` is onto*: its kernel has order two, and
$`Q_x` has twice as many elements as $`\Lambda / 2\Lambda`. -/
theorem leechModTwoHom_surjective : Function.Surjective (leechModTwoHom θ) := by
  rw [← MonoidHom.range_eq_top]
  refine Subgroup.eq_top_of_card_eq _ ?_
  have h := Subgroup.card_mul_index (leechModTwoHom θ).ker
  rw [Subgroup.index_ker, ker_leechModTwoHom, DiagonalExtension.natCard_center,
    natCard_diagonalExtension_codeLoop] at h
  rw [Nat.card_congr Multiplicative.toAdd, natCard_quotSMulTop_two_leechLattice]
  omega

/-- *The quotient of Conway's group $`Q_x` by its centre is the Leech lattice modulo two*: the
isomorphism induced by {name}`TauCeti.BinaryGolay.leechModTwoHom`. -/
noncomputable def centerQuotientEquivLeechModTwo :
    DiagonalExtension θ ⧸ Subgroup.center (DiagonalExtension θ) ≃*
      Multiplicative (QuotSMulTop (2 : ℤ) leechLattice) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_leechModTwoHom θ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (leechModTwoHom_surjective θ))

/-- The isomorphism from $`Q_x` modulo its centre onto $`\Lambda / 2\Lambda` sends the class of
{lean}`x` to the image of {lean}`x`. -/
@[simp]
theorem centerQuotientEquivLeechModTwo_mk (x : DiagonalExtension θ) :
    centerQuotientEquivLeechModTwo θ (x : DiagonalExtension θ ⧸ Subgroup.center _) =
      leechModTwoHom θ x :=
  (rfl)

/-- *The automorphism of the Leech lattice modulo two induced by an automorphism of $`Q_x`*: an
automorphism of Conway's group $`Q_x` preserves the centre, the kernel of
{name}`TauCeti.BinaryGolay.leechModTwoHom`, so it induces an automorphism of the quotient
$`\Lambda / 2\Lambda`. -/
noncomputable def leechModTwoAutHom : MulAut (DiagonalExtension θ) →*
    MulAut (Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) :=
  (MulAut.congr (centerQuotientEquivLeechModTwo θ)).toMonoidHom.comp
    (MulAut.mapQuotient (Subgroup.center (DiagonalExtension θ)))

/-- The automorphism of $`\Lambda / 2\Lambda` induced by an automorphism {lean}`α` of $`Q_x` sends
the image of {lean}`x` to the image of {lean}`α x`. -/
@[simp]
theorem leechModTwoAutHom_apply_leechModTwoHom (α : MulAut (DiagonalExtension θ))
    (x : DiagonalExtension θ) :
    leechModTwoAutHom θ α (leechModTwoHom θ x) = leechModTwoHom θ (α x) := by
  simp [leechModTwoAutHom, ← centerQuotientEquivLeechModTwo_mk]

/-- *The automorphisms of $`Q_x` acting trivially on the Leech lattice modulo two are the inner
automorphisms*, because $`Q_x` is a finite extraspecial group. -/
theorem ker_leechModTwoAutHom :
    (leechModTwoAutHom θ).ker = (MulAut.conj : DiagonalExtension θ →* _).range := by
  rw [leechModTwoAutHom, MonoidHom.ker_comp_of_injective _ _ (MulAut.congr _).injective,
    (isExtraspecial_diagonalExtension_codeLoop θ).ker_mapQuotient_center]

/-! ### Squares and commutators -/

/-- The quadratic form of $`\Lambda / 2\Lambda` at the image of $`x_d \cdot x_{\delta}` is
$`|d| / 4 + \delta(d)`. -/
theorem reduceModTwo_leechModTwoHom (x : DiagonalExtension θ) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo (leechModTwoHom θ x).toAdd =
      ((hammingNorm (x.loop.word : Fin 24 → ZMod 2) / 4 : ℕ) : ZMod 2) + x.form x.loop.word := by
  rw [leechModTwoHom_apply, toAdd_ofAdd, reduceModTwo_mk_leechGolayVector_add_leechCocodeMap]

open Finset in
/-- The polar form of $`\Lambda / 2\Lambda` at the images of $`x_d \cdot x_{\delta}` and
$`x_e \cdot x_{\varepsilon}` is $`\delta(e) + \varepsilon(d) + |d \cap e| / 2`. -/
theorem polar_reduceModTwo_leechModTwoHom (x y : DiagonalExtension θ) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd =
        x.form y.loop.word + y.form x.loop.word +
          ((#{i | (x.loop.word : Fin 24 → ZMod 2) i ≠ 0 ∧
            (y.loop.word : Fin 24 → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2) := by
  simp only [leechModTwoHom_apply, toAdd_ofAdd, QuadraticMap.polar_add_left,
    QuadraticMap.polar_add_right, polar_reduceModTwo_mk_leechGolayVector,
    polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap]
  rw [QuadraticMap.polar_comm _ (leechCocodeMap x.form),
    polar_reduceModTwo_mk_leechGolayVector_leechCocodeMap,
    isTotallyIsotropic_range_leechCocodeMap.polar_eq_zero (LinearMap.mem_range_self _ _)
      (LinearMap.mem_range_self _ _)]
  ring

/-- *Squares in $`Q_x` are the quadratic form of $`\Lambda / 2\Lambda`*: the square of {lean}`x` is
the sign $`x_{-1}^q(v)`, for $`q` the quadratic form $`v \mapsto \langle v, v\rangle / 2` modulo two
and $`v` the image of {lean}`x` in $`\Lambda / 2\Lambda`. -/
theorem mul_self_eq_ofLoop_ofSign_reduceModTwo (x : DiagonalExtension θ) :
    x * x = DiagonalExtension.ofLoop (ofSign
      ((leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (leechModTwoHom θ x).toAdd)) := by
  rw [reduceModTwo_leechModTwoHom, DiagonalExtension.mul_self]

/-- *Commutators in $`Q_x` are the inner product of $`\Lambda / 2\Lambda`*: the elements {lean}`x`
and {lean}`y` commute up to the sign $`x_{-1}^{\langle v, w \rangle}`, for the inner product modulo
two of their images $`v` and $`w` in $`\Lambda / 2\Lambda`. -/
theorem mul_eq_ofLoop_ofSign_polar_mul_swap (x y : DiagonalExtension θ) :
    x * y = DiagonalExtension.ofLoop (ofSign
      (QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd)) * (y * x) := by
  rw [polar_reduceModTwo_leechModTwoHom, ← DiagonalExtension.mul_eq_ofLoop_ofSign_mul_swap]

/-! ### $`Q_x` as an extension of $`\Lambda / 2\Lambda`, and its automorphisms -/

/-- *Conway's group $`Q_x` as an extension of the Leech lattice modulo two* by a group of order
two: the kernel is embedded by the signs, $`a \mapsto x_{-1}^a`, and the projection is
{name}`TauCeti.BinaryGolay.leechModTwoHom`. -/
noncomputable def leechModTwoExtension :
    GroupExtension (Multiplicative (ZMod 2)) (DiagonalExtension θ)
      (Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) where
  inl := MonoidHom.mk' (fun a ↦ DiagonalExtension.ofLoop (ofSign a.toAdd)) fun a b ↦ by
    rw [toAdd_mul, ofSign_add, DiagonalExtension.ofLoop_ofSign_mul]
  rightHom := leechModTwoHom θ
  inl_injective a b h :=
    Multiplicative.toAdd.injective (ofSign_injective (DiagonalExtension.ofLoop_injective h))
  range_inl_eq_ker_rightHom := by
    ext x
    rw [ker_leechModTwoHom, MonoidHom.mem_range]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨a, rfl⟩
      exact DiagonalExtension.ofLoop_ofSign_mem_center a.toAdd
    · obtain ⟨hw, hf⟩ := DiagonalExtension.mem_center_iff.mp hx
      refine ⟨.ofAdd x.loop.sign, ?_⟩
      ext : 1
      · ext : 1 <;> simp [hw]
      · simp [hf]
  rightHom_surjective := leechModTwoHom_surjective θ

/-- The kernel of the extension $`Q_x` of $`\Lambda / 2\Lambda` is embedded by the signs. -/
@[simp]
theorem leechModTwoExtension_inl_apply (a : Multiplicative (ZMod 2)) :
    (leechModTwoExtension θ).inl a = DiagonalExtension.ofLoop (ofSign a.toAdd) :=
  (rfl)

/-- The projection of the extension $`Q_x` of $`\Lambda / 2\Lambda` is
{name}`TauCeti.BinaryGolay.leechModTwoHom`. -/
@[simp]
theorem leechModTwoExtension_rightHom :
    (leechModTwoExtension θ).rightHom = leechModTwoHom θ :=
  (rfl)

/-- *The automorphisms of $`Q_x` induce the orthogonal group of $`\Lambda / 2\Lambda`*: a linear
automorphism {lean}`γ` of the Leech lattice modulo two is induced by an automorphism of Conway's
group $`Q_x` exactly when {lean}`γ` preserves the quadratic form
$`v \mapsto \langle v, v\rangle / 2` modulo two. The extension $`Q_x` of $`\Lambda / 2\Lambda` is a
Heisenberg group of that form, whose isometries lift. -/
theorem exists_mulAut_leechModTwoHom_eq_iff_mem_orthogonalGroup
    (γ : QuotSMulTop (2 : ℤ) leechLattice ≃ₗ[ZMod 2] QuotSMulTop (2 : ℤ) leechLattice) :
    (∃ α : MulAut (DiagonalExtension θ),
        ∀ x, leechModTwoHom θ (α x) = .ofAdd (γ (leechModTwoHom θ x).toAdd)) ↔
      γ ∈ QuadraticMap.orthogonalGroup
        (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo :=
  have : Module.Finite (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice) := Module.Finite.of_finite
  (leechModTwoExtension θ).exists_mulAut_rightHom_eq_iff_mem_orthogonalGroup
    (mul_self_eq_ofLoop_ofSign_reduceModTwo θ) γ

end BinaryGolay

end TauCeti
