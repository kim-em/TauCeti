/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.StandardCoordinates
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# The two ten-curve lattices of an $`I_4^*` fibre on an Enriques surface

Let $`C_0 + C_1 + 2 (C_2 + \cdots + C_6) + C_7 + C_8` be a fibre of Kodaira type $`I_4^*` (affine
$`D_8`) of a genus-one fibration on an Enriques surface. The components $`C_1, \ldots, C_8` span a
copy of $`D_8(-1)`: in the order $`C_1, \ldots, C_8` they have square $`-2` and meet exactly along
the edges

```
(C₁, C₂), (C₂, C₃), (C₃, C₄), (C₄, C₅), (C₅, C₆), (C₆, C₇), (C₆, C₈).
```

Schröer's exclusion of $`I_4^*` fibres on Enriques surfaces over $`\mathbb{F}_2` uses two rank-ten
extensions of this configuration:

* {forward_lean}`N₁ = TauCeti.EnriquesTenCurve.firstGram`, the Gram matrix of
  $`(C_1, \ldots, C_8, R, F)` for a $`(-2)`-curve $`R` meeting only $`C_4`, once, and a half-fibre
  $`F` of the pencil, with $`R \cdot F = 1`;
* {forward_lean}`N₂ = TauCeti.EnriquesTenCurve.secondGram`, the Gram matrix of
  $`(C_1, \ldots, C_8, F', F)` for two half-fibres with $`F \cdot F' = 1`, both orthogonal to the
  components; this is $`D_8(-1) \oplus U`.

This file realizes both on the standard coordinate space $`\mathbb{Q}^{10}` with carrier
$`\mathbb{Z}^{10}`, and computes their discriminant forms. Both matrices have determinant $`-4`, and
$`2 N^{-1}` is an integer matrix, so the discriminant group has order four and exponent two: it is
$`(\mathbb{Z}/2)^2`. Its nonzero classes are those of the dual basis vectors $`C_1^*`, $`C_7^*` and
$`C_8^*`. The vector class $`C_1^*` has full norm $`-1`, so the half-norm discriminant form takes
the value $`1/2` on it, while the two spinor classes $`C_7^*` and $`C_8^*` have full norm $`-2` and
are isotropic. Consequently each lattice has exactly three isotropic discriminant classes, including
zero. Since an even overlattice of index two is obtained by gluing an isotropic class, this is the
input for locating the numerical lattice of the surface, which contains each configuration with
index two, among the overlattices of $`N_1` and $`N_2`.

The inverses $`N_1^{-1}` and $`N_2^{-1}` are Schröer's matrices $`(14)` and $`(16)`; this file
records the integer matrices $`2 N_1^{-1}` and $`2 N_2^{-1}`.

## Main definitions

* {forward}`TauCeti.EnriquesTenCurve.firstGram`, {forward}`TauCeti.EnriquesTenCurve.secondGram`: the
  matrices $`N_1` and $`N_2`.
* {forward}`TauCeti.EnriquesTenCurve.firstLattice`,
  {forward}`TauCeti.EnriquesTenCurve.secondLattice`: the integral lattices they present on
  $`\mathbb{Q}^{10}`, with carrier $`\mathbb{Z}^{10}`
  ({forward}`TauCeti.EnriquesTenCurve.mem_firstLattice_carrier_iff`) and Gram matrix $`N_1`, resp.
  $`N_2`, on the coordinate vectors
  ({forward}`TauCeti.EnriquesTenCurve.form_firstLattice_single_single`).
* {forward}`TauCeti.EnriquesTenCurve.firstGramTwiceInverse`,
  {forward}`TauCeti.EnriquesTenCurve.secondGramTwiceInverse`: the integer matrices $`2 N_1^{-1}` and
  $`2 N_2^{-1}`.
* {forward}`TauCeti.EnriquesTenCurve.firstDualVector`,
  {forward}`TauCeti.EnriquesTenCurve.secondDualVector`: the dual basis vectors, the columns of
  $`N^{-1}`.
* {forward}`TauCeti.EnriquesTenCurve.firstDualClass`,
  {forward}`TauCeti.EnriquesTenCurve.secondDualClass`: their discriminant classes.

## Main results

* {forward}`TauCeti.EnriquesTenCurve.det_firstGram`,
  {forward}`TauCeti.EnriquesTenCurve.det_secondGram`: both determinants are $`-4`.
* {forward}`TauCeti.EnriquesTenCurve.isEven_firstLattice`,
  {forward}`TauCeti.EnriquesTenCurve.isEven_secondLattice`: both lattices are even.
* {forward}`TauCeti.EnriquesTenCurve.natCard_discriminantGroup_firstLattice` and
  {forward}`TauCeti.EnriquesTenCurve.exponent_discriminantGroup_firstLattice`, with their
  {forward (full := TauCeti.EnriquesTenCurve.secondLattice)}`secondLattice` counterparts: the
  discriminant groups have order four and exponent two.
* {forward}`TauCeti.EnriquesTenCurve.firstDualClass_eq_firstDualClass_iff` and
  {forward}`TauCeti.EnriquesTenCurve.firstDualClass_eq_zero_iff`, with their
  {forward (full := TauCeti.EnriquesTenCurve.secondDualClass)}`secondDualClass` counterparts: dual
  basis classes are compared through the columns of $`2 N^{-1}` modulo two. The simp lemmas
  {forward}`TauCeti.EnriquesTenCurve.firstDualClass_one` through
  {forward}`TauCeti.EnriquesTenCurve.firstDualClass_nine` (and likewise for
  {forward (full := TauCeti.EnriquesTenCurve.secondDualClass)}`secondDualClass`) identify every dual
  basis class other than $`C_1^*`, $`C_7^*` and $`C_8^*` with $`0` or $`C_1^*`.
* {forward}`TauCeti.EnriquesTenCurve.bijective_vecCons_zero_firstDualClass`,
  {forward}`TauCeti.EnriquesTenCurve.bijective_vecCons_zero_secondDualClass`: the discriminant group
  consists of the four distinct classes $`0`, $`C_1^*`, $`C_7^*`, $`C_8^*`.
* {forward}`TauCeti.EnriquesTenCurve.setOf_discriminantQuadraticMap_firstLattice_eq_zero` and
  {forward}`TauCeti.EnriquesTenCurve.ncard_setOf_discriminantQuadraticMap_firstLattice_eq_zero`,
  with their {forward (full := TauCeti.EnriquesTenCurve.secondLattice)}`secondLattice` counterparts:
  the isotropic classes are $`0`, $`C_7^*` and $`C_8^*`, three in all.

## Implementation notes

The dual vectors, their classes, the order-two statement and the quadratic values are
specializations of the standard-coordinate discriminant API in
{module}`TauCeti.LinearAlgebra.IntegralLattice.Discriminant.StandardCoordinates`, applied to
$`N (2 N^{-1}) = 2`.

The determinant of $`N_2` is read off from its block decomposition $`D_8(-1) \oplus U` and
{name}`CartanMatrix.D_det`. The matrix $`N_1` is congruent to $`N_2` under a product of two
transvections: in a lattice with Gram matrix $`N_2` in the basis $`(C_1, \ldots, C_8, F', F)`,
replacing $`C_4` by $`C_4 + F` and $`F'` by $`F' - F` gives a basis with Gram matrix $`N_1`. The two
Gram matrices are therefore integrally congruent; the lattices are kept separate because their bases
carry different geometric meaning.

## References

* S. Schröer, _There is no Enriques surface over the integers_, Annals of Mathematics 197 (2023),
  §12, Propositions 12.2 and 12.3, matrices (14) and (16).
-/

public section

open Matrix

namespace TauCeti.EnriquesTenCurve

open IntegralLattice

/-! ## The Gram matrices -/

/-- The Gram matrix $`N_1` of the ten curves $`(C_1, \ldots, C_8, R, F)`: the components
$`C_1, \ldots, C_8` of an $`I_4^*` fibre forming $`D_8(-1)`, a $`(-2)`-curve $`R` meeting only
$`C_4`, once, and a half-fibre $`F` of square zero meeting only $`R`, once. -/
@[expose] def firstGram : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-2, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -2, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -2, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, -2, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 1, -2, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, -2, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 1, -2, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, -2, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, -2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- The Gram matrix $`N_2 = D_8(-1) \oplus U` of the ten curves $`(C_1, \ldots, C_8, F', F)`: the
components $`C_1, \ldots, C_8` of an $`I_4^*` fibre forming $`D_8(-1)`, and two half-fibres $`F'`
and $`F` of square zero, orthogonal to the components and meeting each other once. -/
@[expose] def secondGram : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-2, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -2, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -2, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, -2, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, -2, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, -2, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 1, -2, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, -2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- The matrix $`N_1` is symmetric. -/
theorem firstGram_isSymm : firstGram.IsSymm := by
  decide

/-- The matrix $`N_2` is symmetric. -/
theorem secondGram_isSymm : secondGram.IsSymm := by
  decide

/-- $`N_2` is the orthogonal sum of the negated Cartan matrix of type $`D_8` and the hyperbolic
plane. The components $`C_1, \ldots, C_8` are numbered in the reverse of the order of
{name}`CartanMatrix.D`. -/
private theorem secondGram_eq_reindex_fromBlocks :
    secondGram = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (-(CartanMatrix.D 8).submatrix Fin.rev Fin.rev) 0 0 !![0, 1; 1, 0]) := by
  decide

/-- $`N_1` is congruent to $`N_2`: replacing $`C_4` by $`C_4 + F` and $`F'` by $`F' - F` in a basis
with Gram matrix $`N_2` gives a basis with Gram matrix $`N_1`. -/
private theorem firstGram_eq_transpose_mul_secondGram_mul :
    firstGram = (transvection 9 3 1 * transvection 9 8 (-1))ᵀ * secondGram *
      (transvection 9 3 1 * transvection 9 8 (-1)) := by
  decide

/-- The determinant of $`N_2 = D_8(-1) \oplus U` is $`-4`. -/
theorem det_secondGram : secondGram.det = -4 := by
  rw [secondGram_eq_reindex_fromBlocks, det_reindex_self, det_fromBlocks_zero₂₁, det_neg,
    show (CartanMatrix.D 8).submatrix Fin.rev Fin.rev =
      (CartanMatrix.D 8).submatrix Fin.revPerm Fin.revPerm from rfl,
    det_submatrix_equiv_self, CartanMatrix.D_det (by norm_num), det_fin_two_of]
  norm_num

/-- The determinant of $`N_1` is $`-4`. -/
theorem det_firstGram : firstGram.det = -4 := by
  rw [firstGram_eq_transpose_mul_secondGram_mul, det_mul, det_mul, det_transpose, det_mul,
    det_transvection_of_ne _ _ (by decide), det_transvection_of_ne _ _ (by decide), det_secondGram]
  norm_num

/-! ## The first ten-curve lattice -/

/-- The first ten-curve lattice: the integral lattice on $`\mathbb{Q}^{10}` with Gram matrix $`N_1`
in the standard coordinate basis. Its carrier is $`\mathbb{Z}^{10}`. -/
noncomputable def firstLattice : IntegralLattice (Fin 10 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 10)) firstGram firstGram_isSymm

/-- The first ten-curve lattice is the lattice presented by $`N_1` on standard coordinates. -/
theorem firstLattice_def :
    firstLattice = ofGramMatrix (Pi.basisFun ℚ (Fin 10)) firstGram firstGram_isSymm :=
  (rfl)

/-- The form of the first ten-curve lattice in coordinates. -/
theorem form_firstLattice_apply (x y : Fin 10 → ℚ) :
    firstLattice.form x y = ∑ i, x i * ∑ j, ((firstGram i j : ℤ) : ℚ) * y j :=
  form_ofGramMatrix_basisFun_apply _ _ x y

/-- The Gram matrix of the first ten-curve lattice in the standard coordinate basis is $`N_1`. -/
@[simp]
theorem form_firstLattice_single_single (i j : Fin 10) :
    firstLattice.form (Pi.single i 1) (Pi.single j 1) = ((firstGram i j : ℤ) : ℚ) := by
  rw [firstLattice]
  simpa only [Pi.basisFun_apply] using form_ofGramMatrix_basisFun_basisFun _ firstGram_isSymm i j

/-- The carrier of the first ten-curve lattice is $`\mathbb{Z}^{10}`. -/
@[simp]
theorem mem_firstLattice_carrier_iff (x : Fin 10 → ℚ) :
    x ∈ firstLattice.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i :=
  mem_ofGramMatrix_basisFun_carrier_iff _ _ x

/-- The first ten-curve lattice is even. -/
theorem isEven_firstLattice : firstLattice.IsEven := by
  rw [firstLattice, isEven_ofGramMatrix_iff]
  decide

-- `ofGramMatrix` computes determinants with classical decidable equality on `Fin 10`, so `convert`
-- identifies its determinant with the one in `det_firstGram`.
instance : firstLattice.IsNondegenerate :=
  isNondegenerate_ofGramMatrix _ _ _ (by convert det_firstGram.trans_ne (by decide : (-4 : ℤ) ≠ 0))

/-- The discriminant group of the first ten-curve lattice has order four. -/
@[simp]
theorem natCard_discriminantGroup_firstLattice :
    Nat.card firstLattice.DiscriminantGroup = 4 := by
  have h : firstGram.det.natAbs = 4 := by simp [det_firstGram]
  rw [firstLattice, natCard_discriminantGroup_ofGramMatrix]
  -- As for the instance above, `convert` reconciles the classical decidable equality on `Fin 10`.
  convert h

/-- Twice the inverse of $`N_1`, an integer matrix; $`N_1^{-1}` is Schröer's matrix (14). -/
@[expose] def firstGramTwiceInverse : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-2, -2, -2, -2, -2, -2, -1, -1, 0, 2;
    -2, -4, -4, -4, -4, -4, -2, -2, 0, 4;
    -2, -4, -6, -6, -6, -6, -3, -3, 0, 6;
    -2, -4, -6, -8, -8, -8, -4, -4, 0, 8;
    -2, -4, -6, -8, -10, -10, -5, -5, 0, 8;
    -2, -4, -6, -8, -10, -12, -6, -6, 0, 8;
    -1, -2, -3, -4, -5, -6, -4, -3, 0, 4;
    -1, -2, -3, -4, -5, -6, -3, -4, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    2, 4, 6, 8, 8, 8, 4, 4, 2, -4]

/-- $`N_1^{-1}` has denominator two: $`N_1 (2 N_1^{-1}) = 2`. -/
theorem firstGram_mul_firstGramTwiceInverse :
    firstGram * firstGramTwiceInverse = (2 : ℤ) • 1 := by
  decide

/-- The vector of $`\mathbb{Q}^{10}` dual to the {lean}`i`-th coordinate vector for the first
ten-curve lattice: the {lean}`i`-th column of $`N_1^{-1}`. -/
def firstDualVector (i : Fin 10) : Fin 10 → ℚ :=
  fun j ↦ (firstGramTwiceInverse j i : ℚ) / 2

/-- The coordinates of {lean}`firstDualVector i` are the entries of the {lean}`i`-th column of
$`N_1^{-1}`. -/
@[simp]
theorem firstDualVector_apply (i j : Fin 10) :
    firstDualVector i j = (firstGramTwiceInverse j i : ℚ) / 2 :=
  (rfl)

/-- The vector {lean}`firstDualVector i` lies in the dual of the first ten-curve lattice. -/
theorem firstDualVector_mem_dualCarrier (i : Fin 10) :
    firstDualVector i ∈ firstLattice.dualCarrier :=
  mem_ofGramMatrix_basisFun_dualCarrier_of_mul_eq_smul_one _ _ firstGram_mul_firstGramTwiceInverse
    two_ne_zero i

/-- {lean}`firstDualVector i` pairs every vector with its {lean}`i`-th coordinate. -/
@[simp]
theorem form_firstDualVector (y : Fin 10 → ℚ) (i : Fin 10) :
    firstLattice.form y (firstDualVector i) = y i :=
  form_ofGramMatrix_basisFun_of_mul_eq_smul_one _ _ firstGram_mul_firstGramTwiceInverse
    two_ne_zero y i

/-- The discriminant class of the dual basis vector {lean}`firstDualVector i`. For $`i = 0, 6, 7`
these are the classes of $`C_1^*`, $`C_7^*` and $`C_8^*`. -/
noncomputable def firstDualClass (i : Fin 10) : firstLattice.DiscriminantGroup :=
  Submodule.Quotient.mk ⟨firstDualVector i, firstDualVector_mem_dualCarrier i⟩

/-- The class of {lean}`firstDualVector i` in the discriminant group is {lean}`firstDualClass i`. -/
@[simp]
theorem mk_firstDualVector (i : Fin 10) :
    (Submodule.Quotient.mk ⟨firstDualVector i, firstDualVector_mem_dualCarrier i⟩ :
      firstLattice.DiscriminantGroup) = firstDualClass i :=
  (rfl)

/-- Two dual basis classes of the first ten-curve lattice agree exactly when the corresponding
columns of $`2 N_1^{-1}` are congruent modulo two. -/
theorem firstDualClass_eq_firstDualClass_iff (i i' : Fin 10) :
    firstDualClass i = firstDualClass i' ↔
      ∀ j, 2 ∣ firstGramTwiceInverse j i - firstGramTwiceInverse j i' :=
  discriminantGroup_mk_eq_mk_iff_of_mul_eq_smul_one _ _ firstGram_mul_firstGramTwiceInverse
    two_ne_zero i i'

/-- A dual basis class of the first ten-curve lattice vanishes exactly when the corresponding
column of $`2 N_1^{-1}` is even. -/
theorem firstDualClass_eq_zero_iff (i : Fin 10) :
    firstDualClass i = 0 ↔ ∀ j, 2 ∣ firstGramTwiceInverse j i :=
  discriminantGroup_mk_eq_zero_iff_of_mul_eq_smul_one _ _ firstGram_mul_firstGramTwiceInverse
    two_ne_zero i

/-- The class of $`C_2^*` is zero. -/
@[simp]
theorem firstDualClass_one : firstDualClass 1 = 0 :=
  (firstDualClass_eq_zero_iff 1).mpr (by decide)

/-- The class of $`C_3^*` is the vector class $`C_1^*`. -/
@[simp]
theorem firstDualClass_two : firstDualClass 2 = firstDualClass 0 :=
  (firstDualClass_eq_firstDualClass_iff 2 0).mpr (by decide)

/-- The class of $`C_4^*` is zero. -/
@[simp]
theorem firstDualClass_three : firstDualClass 3 = 0 :=
  (firstDualClass_eq_zero_iff 3).mpr (by decide)

/-- The class of $`C_5^*` is the vector class $`C_1^*`. -/
@[simp]
theorem firstDualClass_four : firstDualClass 4 = firstDualClass 0 :=
  (firstDualClass_eq_firstDualClass_iff 4 0).mpr (by decide)

/-- The class of $`C_6^*` is zero. -/
@[simp]
theorem firstDualClass_five : firstDualClass 5 = 0 :=
  (firstDualClass_eq_zero_iff 5).mpr (by decide)

/-- The class of $`R^*` is zero. -/
@[simp]
theorem firstDualClass_eight : firstDualClass 8 = 0 :=
  (firstDualClass_eq_zero_iff 8).mpr (by decide)

/-- The class of $`F^*` is zero. -/
@[simp]
theorem firstDualClass_nine : firstDualClass 9 = 0 :=
  (firstDualClass_eq_zero_iff 9).mpr (by decide)

/-- Every discriminant class of the first ten-curve lattice is killed by two. -/
theorem two_nsmul_discriminantGroup_firstLattice (a : firstLattice.DiscriminantGroup) :
    2 • a = 0 :=
  nsmul_discriminantGroup_ofGramMatrix_basisFun_eq_zero _ _ firstGram_mul_firstGramTwiceInverse a

private theorem firstDualClass_pairwise_ne :
    firstDualClass 0 ≠ 0 ∧ firstDualClass 6 ≠ 0 ∧ firstDualClass 7 ≠ 0 ∧
      firstDualClass 0 ≠ firstDualClass 6 ∧ firstDualClass 0 ≠ firstDualClass 7 ∧
      firstDualClass 6 ≠ firstDualClass 7 := by
  simp only [Ne, firstDualClass_eq_zero_iff, firstDualClass_eq_firstDualClass_iff]
  decide

/-- *The discriminant group of the first ten-curve lattice* consists of the four distinct
classes $`0`, $`C_1^*`, $`C_7^*` and $`C_8^*`. -/
theorem bijective_vecCons_zero_firstDualClass :
    Function.Bijective ![0, firstDualClass 0, firstDualClass 6, firstDualClass 7] := by
  obtain ⟨h0, h6, h7, h06, h07, h67⟩ := firstDualClass_pairwise_ne
  have : Finite firstLattice.DiscriminantGroup := Nat.finite_of_card_ne_zero (by simp)
  refine Function.Injective.bijective_of_nat_card_le (fun i j hij ↦ ?_) (by simp)
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The discriminant group of the first ten-curve lattice has exponent two. Together with
{name}`natCard_discriminantGroup_firstLattice`, it is $`(\mathbb{Z}/2)^2` rather than
$`\mathbb{Z}/4`. -/
@[simp]
theorem exponent_discriminantGroup_firstLattice :
    AddMonoid.exponent firstLattice.DiscriminantGroup = 2 :=
  have : Nontrivial firstLattice.DiscriminantGroup :=
    ⟨⟨_, _, firstDualClass_pairwise_ne.1⟩⟩
  (AddMonoid.exponent_eq_prime_iff Nat.prime_two).mpr fun a ha ↦
    addOrderOf_eq_prime (two_nsmul_discriminantGroup_firstLattice a) ha

/-- The quadratic value of the class of {lean}`firstDualVector i` is a quarter of the {lean}`i`-th
diagonal entry of $`2 N_1^{-1}`, that is, half the full norm $`N_1^{-1} i i` of
{lean}`firstDualVector i`. -/
theorem discriminantQuadraticMap_firstDualClass (i : Fin 10) :
    firstLattice.discriminantQuadraticMap isEven_firstLattice (firstDualClass i) =
      (((firstGramTwiceInverse i i : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) :=
  (discriminantQuadraticMap_mk_of_mul_eq_smul_one _ _ firstGram_mul_firstGramTwiceInverse
    two_ne_zero isEven_firstLattice i).trans (by norm_num)

/-- The vector class $`C_1^*` of the first ten-curve lattice has full norm $`-1`, so its quadratic
value is $`1/2`. -/
@[simp]
theorem discriminantQuadraticMap_firstDualClass_zero :
    firstLattice.discriminantQuadraticMap isEven_firstLattice (firstDualClass 0) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [discriminantQuadraticMap_firstDualClass, show firstGramTwiceInverse 0 0 = -2 from rfl,
    ← AddCircle.coe_add_period (1 : ℚ) (((-2 : ℤ) : ℚ) / 4)]
  norm_num

/-- The spinor class $`C_7^*` of the first ten-curve lattice has full norm $`-2` and is
isotropic. -/
@[simp]
theorem discriminantQuadraticMap_firstDualClass_six :
    firstLattice.discriminantQuadraticMap isEven_firstLattice (firstDualClass 6) = 0 := by
  rw [discriminantQuadraticMap_firstDualClass, show firstGramTwiceInverse 6 6 = -4 from rfl,
    AddCircle.coe_eq_zero_iff]
  exact ⟨-1, by norm_num⟩

/-- The spinor class $`C_8^*` of the first ten-curve lattice has full norm $`-2` and is
isotropic. -/
@[simp]
theorem discriminantQuadraticMap_firstDualClass_seven :
    firstLattice.discriminantQuadraticMap isEven_firstLattice (firstDualClass 7) = 0 := by
  rw [discriminantQuadraticMap_firstDualClass, show firstGramTwiceInverse 7 7 = -4 from rfl,
    AddCircle.coe_eq_zero_iff]
  exact ⟨-1, by norm_num⟩

/-- The isotropic discriminant classes of the first ten-curve lattice are $`0` and the two spinor
classes $`C_7^*` and $`C_8^*`. -/
theorem setOf_discriminantQuadraticMap_firstLattice_eq_zero :
    {a | firstLattice.discriminantQuadraticMap isEven_firstLattice a = 0} =
      {0, firstDualClass 6, firstDualClass 7} := by
  obtain ⟨h0, -, -, h06, h07, -⟩ := firstDualClass_pairwise_ne
  have h : ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)]
    norm_num
  ext a
  obtain ⟨k, rfl⟩ := bijective_vecCons_zero_firstDualClass.2 a
  fin_cases k <;> simp [h, h0, h06, h07]

/-- The first ten-curve lattice has exactly three isotropic discriminant classes. -/
theorem ncard_setOf_discriminantQuadraticMap_firstLattice_eq_zero :
    {a | firstLattice.discriminantQuadraticMap isEven_firstLattice a = 0}.ncard = 3 := by
  obtain ⟨-, h6, h7, -, -, h67⟩ := firstDualClass_pairwise_ne
  rw [setOf_discriminantQuadraticMap_firstLattice_eq_zero]
  exact Set.ncard_eq_three.mpr ⟨0, _, _, h6.symm, h7.symm, h67, rfl⟩

/-! ## The second ten-curve lattice -/

/-- The second ten-curve lattice: the integral lattice on $`\mathbb{Q}^{10}` with Gram matrix $`N_2`
in the standard coordinate basis. Its carrier is $`\mathbb{Z}^{10}`. -/
noncomputable def secondLattice : IntegralLattice (Fin 10 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 10)) secondGram secondGram_isSymm

/-- The second ten-curve lattice is the lattice presented by $`N_2` on standard coordinates. -/
theorem secondLattice_def :
    secondLattice = ofGramMatrix (Pi.basisFun ℚ (Fin 10)) secondGram secondGram_isSymm :=
  (rfl)

/-- The form of the second ten-curve lattice in coordinates. -/
theorem form_secondLattice_apply (x y : Fin 10 → ℚ) :
    secondLattice.form x y = ∑ i, x i * ∑ j, ((secondGram i j : ℤ) : ℚ) * y j :=
  form_ofGramMatrix_basisFun_apply _ _ x y

/-- The Gram matrix of the second ten-curve lattice in the standard coordinate basis is $`N_2`. -/
@[simp]
theorem form_secondLattice_single_single (i j : Fin 10) :
    secondLattice.form (Pi.single i 1) (Pi.single j 1) = ((secondGram i j : ℤ) : ℚ) := by
  rw [secondLattice]
  simpa only [Pi.basisFun_apply] using form_ofGramMatrix_basisFun_basisFun _ secondGram_isSymm i j

/-- The carrier of the second ten-curve lattice is $`\mathbb{Z}^{10}`. -/
@[simp]
theorem mem_secondLattice_carrier_iff (x : Fin 10 → ℚ) :
    x ∈ secondLattice.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i :=
  mem_ofGramMatrix_basisFun_carrier_iff _ _ x

/-- The second ten-curve lattice is even. -/
theorem isEven_secondLattice : secondLattice.IsEven := by
  rw [secondLattice, isEven_ofGramMatrix_iff]
  decide

-- `ofGramMatrix` computes determinants with classical decidable equality on `Fin 10`, so `convert`
-- identifies its determinant with the one in `det_secondGram`.
instance : secondLattice.IsNondegenerate :=
  isNondegenerate_ofGramMatrix _ _ _ (by convert det_secondGram.trans_ne (by decide : (-4 : ℤ) ≠ 0))

/-- The discriminant group of the second ten-curve lattice has order four. -/
@[simp]
theorem natCard_discriminantGroup_secondLattice :
    Nat.card secondLattice.DiscriminantGroup = 4 := by
  have h : secondGram.det.natAbs = 4 := by simp [det_secondGram]
  rw [secondLattice, natCard_discriminantGroup_ofGramMatrix]
  -- As for the instance above, `convert` reconciles the classical decidable equality on `Fin 10`.
  convert h

/-- Twice the inverse of $`N_2`, an integer matrix; $`N_2^{-1}` is Schröer's matrix (16). -/
@[expose] def secondGramTwiceInverse : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-2, -2, -2, -2, -2, -2, -1, -1, 0, 0;
    -2, -4, -4, -4, -4, -4, -2, -2, 0, 0;
    -2, -4, -6, -6, -6, -6, -3, -3, 0, 0;
    -2, -4, -6, -8, -8, -8, -4, -4, 0, 0;
    -2, -4, -6, -8, -10, -10, -5, -5, 0, 0;
    -2, -4, -6, -8, -10, -12, -6, -6, 0, 0;
    -1, -2, -3, -4, -5, -6, -4, -3, 0, 0;
    -1, -2, -3, -4, -5, -6, -3, -4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0]

/-- $`N_2^{-1}` has denominator two: $`N_2 (2 N_2^{-1}) = 2`. -/
theorem secondGram_mul_secondGramTwiceInverse :
    secondGram * secondGramTwiceInverse = (2 : ℤ) • 1 := by
  decide

/-- The vector of $`\mathbb{Q}^{10}` dual to the {lean}`i`-th coordinate vector for the second
ten-curve lattice: the {lean}`i`-th column of $`N_2^{-1}`. -/
def secondDualVector (i : Fin 10) : Fin 10 → ℚ :=
  fun j ↦ (secondGramTwiceInverse j i : ℚ) / 2

/-- The coordinates of {lean}`secondDualVector i` are the entries of the {lean}`i`-th column of
$`N_2^{-1}`. -/
@[simp]
theorem secondDualVector_apply (i j : Fin 10) :
    secondDualVector i j = (secondGramTwiceInverse j i : ℚ) / 2 :=
  (rfl)

/-- The vector {lean}`secondDualVector i` lies in the dual of the second ten-curve lattice. -/
theorem secondDualVector_mem_dualCarrier (i : Fin 10) :
    secondDualVector i ∈ secondLattice.dualCarrier :=
  mem_ofGramMatrix_basisFun_dualCarrier_of_mul_eq_smul_one _ _ secondGram_mul_secondGramTwiceInverse
    two_ne_zero i

/-- {lean}`secondDualVector i` pairs every vector with its {lean}`i`-th coordinate. -/
@[simp]
theorem form_secondDualVector (y : Fin 10 → ℚ) (i : Fin 10) :
    secondLattice.form y (secondDualVector i) = y i :=
  form_ofGramMatrix_basisFun_of_mul_eq_smul_one _ _ secondGram_mul_secondGramTwiceInverse
    two_ne_zero y i

/-- The discriminant class of the dual basis vector {lean}`secondDualVector i`. For $`i = 0, 6, 7`
these are the classes of $`C_1^*`, $`C_7^*` and $`C_8^*`. -/
noncomputable def secondDualClass (i : Fin 10) : secondLattice.DiscriminantGroup :=
  Submodule.Quotient.mk ⟨secondDualVector i, secondDualVector_mem_dualCarrier i⟩

/-- The class of {lean}`secondDualVector i` in the discriminant group is {lean}`secondDualClass i`.
-/
@[simp]
theorem mk_secondDualVector (i : Fin 10) :
    (Submodule.Quotient.mk ⟨secondDualVector i, secondDualVector_mem_dualCarrier i⟩ :
      secondLattice.DiscriminantGroup) = secondDualClass i :=
  (rfl)

/-- Two dual basis classes of the second ten-curve lattice agree exactly when the corresponding
columns of $`2 N_2^{-1}` are congruent modulo two. -/
theorem secondDualClass_eq_secondDualClass_iff (i i' : Fin 10) :
    secondDualClass i = secondDualClass i' ↔
      ∀ j, 2 ∣ secondGramTwiceInverse j i - secondGramTwiceInverse j i' :=
  discriminantGroup_mk_eq_mk_iff_of_mul_eq_smul_one _ _ secondGram_mul_secondGramTwiceInverse
    two_ne_zero i i'

/-- A dual basis class of the second ten-curve lattice vanishes exactly when the corresponding
column of $`2 N_2^{-1}` is even. -/
theorem secondDualClass_eq_zero_iff (i : Fin 10) :
    secondDualClass i = 0 ↔ ∀ j, 2 ∣ secondGramTwiceInverse j i :=
  discriminantGroup_mk_eq_zero_iff_of_mul_eq_smul_one _ _ secondGram_mul_secondGramTwiceInverse
    two_ne_zero i

/-- The class of $`C_2^*` is zero. -/
@[simp]
theorem secondDualClass_one : secondDualClass 1 = 0 :=
  (secondDualClass_eq_zero_iff 1).mpr (by decide)

/-- The class of $`C_3^*` is the vector class $`C_1^*`. -/
@[simp]
theorem secondDualClass_two : secondDualClass 2 = secondDualClass 0 :=
  (secondDualClass_eq_secondDualClass_iff 2 0).mpr (by decide)

/-- The class of $`C_4^*` is zero. -/
@[simp]
theorem secondDualClass_three : secondDualClass 3 = 0 :=
  (secondDualClass_eq_zero_iff 3).mpr (by decide)

/-- The class of $`C_5^*` is the vector class $`C_1^*`. -/
@[simp]
theorem secondDualClass_four : secondDualClass 4 = secondDualClass 0 :=
  (secondDualClass_eq_secondDualClass_iff 4 0).mpr (by decide)

/-- The class of $`C_6^*` is zero. -/
@[simp]
theorem secondDualClass_five : secondDualClass 5 = 0 :=
  (secondDualClass_eq_zero_iff 5).mpr (by decide)

/-- The class of $`F'^*` is zero. -/
@[simp]
theorem secondDualClass_eight : secondDualClass 8 = 0 :=
  (secondDualClass_eq_zero_iff 8).mpr (by decide)

/-- The class of $`F^*` is zero. -/
@[simp]
theorem secondDualClass_nine : secondDualClass 9 = 0 :=
  (secondDualClass_eq_zero_iff 9).mpr (by decide)

/-- Every discriminant class of the second ten-curve lattice is killed by two. -/
theorem two_nsmul_discriminantGroup_secondLattice (a : secondLattice.DiscriminantGroup) :
    2 • a = 0 :=
  nsmul_discriminantGroup_ofGramMatrix_basisFun_eq_zero _ _ secondGram_mul_secondGramTwiceInverse a

private theorem secondDualClass_pairwise_ne :
    secondDualClass 0 ≠ 0 ∧ secondDualClass 6 ≠ 0 ∧ secondDualClass 7 ≠ 0 ∧
      secondDualClass 0 ≠ secondDualClass 6 ∧ secondDualClass 0 ≠ secondDualClass 7 ∧
      secondDualClass 6 ≠ secondDualClass 7 := by
  simp only [Ne, secondDualClass_eq_zero_iff, secondDualClass_eq_secondDualClass_iff]
  decide

/-- *The discriminant group of the second ten-curve lattice* consists of the four distinct
classes $`0`, $`C_1^*`, $`C_7^*` and $`C_8^*`. -/
theorem bijective_vecCons_zero_secondDualClass :
    Function.Bijective ![0, secondDualClass 0, secondDualClass 6, secondDualClass 7] := by
  obtain ⟨h0, h6, h7, h06, h07, h67⟩ := secondDualClass_pairwise_ne
  have : Finite secondLattice.DiscriminantGroup := Nat.finite_of_card_ne_zero (by simp)
  refine Function.Injective.bijective_of_nat_card_le (fun i j hij ↦ ?_) (by simp)
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The discriminant group of the second ten-curve lattice has exponent two. Together with
{name}`natCard_discriminantGroup_secondLattice`, it is $`(\mathbb{Z}/2)^2` rather than
$`\mathbb{Z}/4`. -/
@[simp]
theorem exponent_discriminantGroup_secondLattice :
    AddMonoid.exponent secondLattice.DiscriminantGroup = 2 :=
  have : Nontrivial secondLattice.DiscriminantGroup :=
    ⟨⟨_, _, secondDualClass_pairwise_ne.1⟩⟩
  (AddMonoid.exponent_eq_prime_iff Nat.prime_two).mpr fun a ha ↦
    addOrderOf_eq_prime (two_nsmul_discriminantGroup_secondLattice a) ha

/-- The quadratic value of the class of {lean}`secondDualVector i` is a quarter of the {lean}`i`-th
diagonal entry of $`2 N_2^{-1}`, that is, half the full norm $`N_2^{-1} i i` of
{lean}`secondDualVector i`. -/
theorem discriminantQuadraticMap_secondDualClass (i : Fin 10) :
    secondLattice.discriminantQuadraticMap isEven_secondLattice (secondDualClass i) =
      (((secondGramTwiceInverse i i : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) :=
  (discriminantQuadraticMap_mk_of_mul_eq_smul_one _ _ secondGram_mul_secondGramTwiceInverse
    two_ne_zero isEven_secondLattice i).trans (by norm_num)

/-- The vector class $`C_1^*` of the second ten-curve lattice has full norm $`-1`, so its quadratic
value is $`1/2`. -/
@[simp]
theorem discriminantQuadraticMap_secondDualClass_zero :
    secondLattice.discriminantQuadraticMap isEven_secondLattice (secondDualClass 0) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [discriminantQuadraticMap_secondDualClass, show secondGramTwiceInverse 0 0 = -2 from rfl,
    ← AddCircle.coe_add_period (1 : ℚ) (((-2 : ℤ) : ℚ) / 4)]
  norm_num

/-- The spinor class $`C_7^*` of the second ten-curve lattice has full norm $`-2` and is
isotropic. -/
@[simp]
theorem discriminantQuadraticMap_secondDualClass_six :
    secondLattice.discriminantQuadraticMap isEven_secondLattice (secondDualClass 6) = 0 := by
  rw [discriminantQuadraticMap_secondDualClass, show secondGramTwiceInverse 6 6 = -4 from rfl,
    AddCircle.coe_eq_zero_iff]
  exact ⟨-1, by norm_num⟩

/-- The spinor class $`C_8^*` of the second ten-curve lattice has full norm $`-2` and is
isotropic. -/
@[simp]
theorem discriminantQuadraticMap_secondDualClass_seven :
    secondLattice.discriminantQuadraticMap isEven_secondLattice (secondDualClass 7) = 0 := by
  rw [discriminantQuadraticMap_secondDualClass, show secondGramTwiceInverse 7 7 = -4 from rfl,
    AddCircle.coe_eq_zero_iff]
  exact ⟨-1, by norm_num⟩

/-- The isotropic discriminant classes of the second ten-curve lattice are $`0` and the two spinor
classes $`C_7^*` and $`C_8^*`. -/
theorem setOf_discriminantQuadraticMap_secondLattice_eq_zero :
    {a | secondLattice.discriminantQuadraticMap isEven_secondLattice a = 0} =
      {0, secondDualClass 6, secondDualClass 7} := by
  obtain ⟨h0, -, -, h06, h07, -⟩ := secondDualClass_pairwise_ne
  have h : ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)]
    norm_num
  ext a
  obtain ⟨k, rfl⟩ := bijective_vecCons_zero_secondDualClass.2 a
  fin_cases k <;> simp [h, h0, h06, h07]

/-- The second ten-curve lattice has exactly three isotropic discriminant classes. -/
theorem ncard_setOf_discriminantQuadraticMap_secondLattice_eq_zero :
    {a | secondLattice.discriminantQuadraticMap isEven_secondLattice a = 0}.ncard = 3 := by
  obtain ⟨-, h6, h7, -, -, h67⟩ := secondDualClass_pairwise_ne
  rw [setOf_discriminantQuadraticMap_secondLattice_eq_zero]
  exact Set.ncard_eq_three.mpr ⟨0, _, _, h6.symm, h7.symm, h67, rfl⟩

end TauCeti.EnriquesTenCurve
