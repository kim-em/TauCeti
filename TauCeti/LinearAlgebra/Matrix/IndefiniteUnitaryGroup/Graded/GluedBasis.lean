/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.EvenGluedBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.OddGluedBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The glued basis of a graded space for either parity of the string

A graded space with definite block {forward_lean}`X ⊕ Unit` and a string of length $`s` has a glued
basis for units $`a`, $`\pi` and a unitary $`u` of the coefficient ring. For even $`s` it is
{name}`TauCeti.evenGluedBasis`, which rescales the two halves of the string. For odd $`s` it is
{name}`TauCeti.oddGluedBasis`, which mixes the last definite vector with the middle string vector.
This file packages the two cases on the common index set {forward_lean}`(X ⊕ Unit) ⊕ Fin s`.

When $`N = \pi \cdot \operatorname{star}(\pi)`, the Gram matrix of the glued basis is
{forward}`TauCeti.gradedGluedGram`: the graded Gram matrix itself for even $`s`, and
{name}`TauCeti.oddGluedGram` for odd $`s`. Its entries are $`0`, $`1`, $`-1` and $`-N`, so it is
defined over any ring containing $`N`. It is hermitian when $`N` is self-adjoint, and its
determinant is a unit for every $`N`.

## Main definitions

* {forward}`TauCeti.gradedGluedBasis` applied to $`X`, $`s`, $`u`, $`a` and $`\pi`: the glued
  basis on {forward_lean}`(X ⊕ Unit) ⊕ Fin s`.
* {forward}`TauCeti.gradedGluedGram` applied to $`X`, $`s` and $`N`: its Gram matrix.
* {forward}`TauCeti.gradedGluedEvenEquiv`, {forward}`TauCeti.gradedGluedOddEquiv`: the index set
  {forward_lean}`(X ⊕ Unit) ⊕ Fin s` in the layouts of the even and the odd glued basis.

## Main results

* {forward}`TauCeti.isUnit_gradedGluedBasis`: the glued basis is invertible.
* {forward}`TauCeti.conjTranspose_gradedGluedBasis_mul_gradedGram_mul`: if
  $`N = \pi \cdot \operatorname{star}(\pi)`, the graded Gram matrix in the glued basis is
  {forward}`TauCeti.gradedGluedGram` applied to $`X`, $`s` and $`N`.
* {forward}`TauCeti.gradedGluedGram_map`, {forward}`TauCeti.isHermitian_gradedGluedGram`,
  {forward}`TauCeti.isUnit_det_gradedGluedGram`: the glued Gram matrix is compatible with ring
  homomorphisms, hermitian for self-adjoint $`N`, and unimodular.

## Attribution

This follows the source's graded lattice basis and the source's unimodularity lemma for the Gram
matrix of the graded lattice basis in
[grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean][AdmissibleCombinations] of
lsernau/grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC,
revision [72fead1][grhlean-72fead1]).

[AdmissibleCombinations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} (X : Type*) [DecidableEq X] (s : ℕ)

/-- For even {lean}`s`, the string {lean}`Fin s` read as {lean}`Fin (2 * (s / 2))`. -/
def gradedGluedEvenEquiv (hs : Even s) : (X ⊕ Unit) ⊕ Fin s ≃ (X ⊕ Unit) ⊕ Fin (2 * (s / 2)) :=
  Equiv.sumCongr (Equiv.refl _) (finCongr (Nat.two_mul_div_two_of_even hs).symm)

/-- For odd {lean}`s`, the index set {lean}`(X ⊕ Unit) ⊕ Fin s` in the split layout of the odd
gluing. -/
def gradedGluedOddEquiv (hs : ¬ Even s) :
    (X ⊕ Unit) ⊕ Fin s ≃ SplitIndex (s / 2) (X ⊕ Fin 2) :=
  (Equiv.sumCongr (Equiv.refl _)
    (finCongr (Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.mp hs)).symm)).trans
    (oddGluedIndexEquiv X (s / 2))

variable {X s}

omit [DecidableEq X] in
/-- {name}`gradedGluedEvenEquiv` is the identity on {lean}`X ⊕ Unit` and {name}`Fin.cast` on the
string. -/
@[simp]
theorem gradedGluedEvenEquiv_apply (hs : Even s) (k : (X ⊕ Unit) ⊕ Fin s) :
    gradedGluedEvenEquiv X s hs k = Sum.map id (Fin.cast (Nat.two_mul_div_two_of_even hs).symm) k :=
  -- `Equiv.sumCongr` and `finCongr` act by `Sum.map` and `Fin.cast`.
  (rfl)

omit [DecidableEq X] in
/-- {name}`gradedGluedOddEquiv` is {name}`oddGluedIndexEquiv` after {name}`Fin.cast` on the string.
-/
@[simp]
theorem gradedGluedOddEquiv_apply (hs : ¬ Even s) (k : (X ⊕ Unit) ⊕ Fin s) :
    gradedGluedOddEquiv X s hs k = oddGluedIndexEquiv X (s / 2) (Sum.map id
      (Fin.cast (Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.mp hs)).symm) k) :=
  -- `Equiv.trans`, `Equiv.sumCongr` and `finCongr` act by composition, `Sum.map` and `Fin.cast`.
  (rfl)

/-- For even {lean}`s`, the graded Gram matrix is that of the string of length $`2 \cdot (s / 2)`.
-/
theorem gradedGram_submatrix_gradedGluedEvenEquiv [Zero R] [One R] [Neg R] (hs : Even s)
    (N : R) :
    (gradedGram (X ⊕ Unit) (2 * (s / 2)) N).submatrix (gradedGluedEvenEquiv X s hs)
        (gradedGluedEvenEquiv X s hs) = gradedGram (X ⊕ Unit) s N :=
  gradedGram_submatrix_finCongr _ N

/-- For odd {lean}`s`, the graded Gram matrix is the split Gram matrix with middle block
$`\operatorname{diag}(1, -N, 1)`, read along {name}`gradedGluedOddEquiv`. -/
theorem splitGram_submatrix_gradedGluedOddEquiv [Zero R] [One R] [Neg R] (hs : ¬ Even s)
    (N : R) :
    (splitGram (s / 2) (fromBlocks (1 : Matrix X X R) 0 0 !![-N, 0; 0, 1])).submatrix
        (gradedGluedOddEquiv X s hs) (gradedGluedOddEquiv X s hs) = gradedGram (X ⊕ Unit) s N := by
  rw [← reindex_gradedGram_oddGlued]
  simp only [gradedGluedOddEquiv, reindex_apply, submatrix_submatrix, Equiv.coe_trans,
    Function.comp_def, Equiv.symm_apply_apply]
  -- `Equiv.sumCongr` and `finCongr` act by `Sum.map` and `Fin.cast`.
  exact gradedGram_submatrix_finCongr _ N

variable (X s)

/-- *The glued basis of a graded space.* On the definite block {lean}`X ⊕ Unit` and a string of
length {lean}`s`, it is {lean}`TauCeti.evenGluedBasis (X := X ⊕ Unit) (s / 2) u a` for even
{lean}`s` and {lean}`TauCeti.oddGluedBasis (X := X) (s / 2) u π` for odd {lean}`s`, read on
{lean}`(X ⊕ Unit) ⊕ Fin s`. Only the even case uses {lean}`a`, and only the odd case uses {lean}`π`.
-/
def gradedGluedBasis [Fintype X] [Semiring R] [StarMul R] (u : unitary R) (a π : Rˣ) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) R :=
  if hs : Even s then
    (evenGluedBasis (X := X ⊕ Unit) (s / 2) u a).val.submatrix (gradedGluedEvenEquiv X s hs)
      (gradedGluedEvenEquiv X s hs)
  else
    (oddGluedBasis (X := X) (s / 2) u π).submatrix (gradedGluedOddEquiv X s hs)
      (gradedGluedOddEquiv X s hs)

/-- *The Gram matrix of the glued basis.* It is the graded Gram matrix for even {lean}`s` and
{lean}`TauCeti.oddGluedGram (X := X) (s / 2) N` for odd {lean}`s`, read on
{lean}`(X ⊕ Unit) ⊕ Fin s`. -/
def gradedGluedGram [Zero R] [One R] [Neg R] (N : R) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) R :=
  if hs : Even s then gradedGram (X ⊕ Unit) s N
  else (oddGluedGram (X := X) (s / 2) N).submatrix (gradedGluedOddEquiv X s hs)
    (gradedGluedOddEquiv X s hs)

variable {X s}

/-- For even {lean}`s` the glued basis is the even glued basis. -/
theorem gradedGluedBasis_of_even [Fintype X] [Semiring R] [StarMul R] (hs : Even s)
    (u : unitary R) (a π : Rˣ) :
    gradedGluedBasis X s u a π = (evenGluedBasis (X := X ⊕ Unit) (s / 2) u a).val.submatrix
      (gradedGluedEvenEquiv X s hs) (gradedGluedEvenEquiv X s hs) :=
  by simp only [gradedGluedBasis, hs, ↓reduceDIte]

/-- For odd {lean}`s` the glued basis is the odd glued basis. -/
theorem gradedGluedBasis_of_not_even [Fintype X] [Semiring R] [StarMul R] (hs : ¬ Even s)
    (u : unitary R) (a π : Rˣ) :
    gradedGluedBasis X s u a π = (oddGluedBasis (X := X) (s / 2) u π).submatrix
      (gradedGluedOddEquiv X s hs) (gradedGluedOddEquiv X s hs) :=
  by simp only [gradedGluedBasis, hs, ↓reduceDIte]

/-- For even {lean}`s` the glued Gram matrix is the graded Gram matrix. -/
@[simp]
theorem gradedGluedGram_of_even [Zero R] [One R] [Neg R] (hs : Even s) (N : R) :
    gradedGluedGram X s N = gradedGram (X ⊕ Unit) s N :=
  by simp only [gradedGluedGram, hs, ↓reduceDIte]

/-- For odd {lean}`s` the glued Gram matrix is the odd glued Gram matrix. -/
theorem gradedGluedGram_of_not_even [Zero R] [One R] [Neg R] (hs : ¬ Even s) (N : R) :
    gradedGluedGram X s N = (oddGluedGram (X := X) (s / 2) N).submatrix
      (gradedGluedOddEquiv X s hs) (gradedGluedOddEquiv X s hs) :=
  by simp only [gradedGluedGram, hs, ↓reduceDIte]

/-- The glued basis is invertible. -/
theorem isUnit_gradedGluedBasis [Fintype X] [CommRing R] [StarMul R] (u : unitary R)
    (a π : Rˣ) : IsUnit (gradedGluedBasis X s u a π) := by
  by_cases hs : Even s
  · rw [gradedGluedBasis_of_even hs]
    exact (isUnit_submatrix_equiv _ _).2 (evenGluedBasis (s / 2) u a).isUnit
  · rw [gradedGluedBasis_of_not_even hs]
    exact (isUnit_submatrix_equiv _ _).2
      ((isUnit_iff_isUnit_det _).2 (isUnit_det_oddGluedBasis (s / 2) u π))

/-- *The Gram matrix in the glued basis.* If {lean}`N = π * star π`, the graded Gram matrix with
middle norm $`-N` reads {lean}`gradedGluedGram X s N` in the glued basis. -/
theorem conjTranspose_gradedGluedBasis_mul_gradedGram_mul [Fintype X] [CommRing R]
    [StarRing R] {π : Rˣ} {N : R} (hN : (π : R) * star (π : R) = N) (u : unitary R) (a : Rˣ) :
    (gradedGluedBasis X s u a π)ᴴ * gradedGram (X ⊕ Unit) s N * gradedGluedBasis X s u a π =
      gradedGluedGram X s N := by
  by_cases hs : Even s
  · -- The even glued basis preserves the graded Gram matrix.
    rw [gradedGluedBasis_of_even hs, gradedGluedGram_of_even hs,
      ← gradedGram_submatrix_gradedGluedEvenEquiv hs N, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_evenGluedBasis_mul_gradedGram_mul]
  · -- In the split layout the graded Gram matrix has middle block `diag(1, -N, 1)`, which the
    -- odd glued basis carries to `oddGluedGram`.
    rw [gradedGluedBasis_of_not_even hs, gradedGluedGram_of_not_even hs,
      ← splitGram_submatrix_gradedGluedOddEquiv hs N, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, ← hN, conjTranspose_oddGluedBasis_mul_mul]

/-- The glued Gram matrix is compatible with ring homomorphisms. -/
@[simp]
theorem gradedGluedGram_map {S : Type*} [NonAssocRing R] [NonAssocRing S] (f : R →+* S)
    (N : R) : (gradedGluedGram X s N).map f = gradedGluedGram X s (f N) := by
  by_cases hs : Even s
  · rw [gradedGluedGram_of_even hs, gradedGluedGram_of_even hs, gradedGram_map]
  · rw [gradedGluedGram_of_not_even hs, gradedGluedGram_of_not_even hs, ← submatrix_map,
      oddGluedGram_map]

/-- The glued Gram matrix is hermitian when {lean}`N` is self-adjoint. -/
theorem isHermitian_gradedGluedGram [NonAssocRing R] [StarRing R] {N : R}
    (hN : star N = N) : (gradedGluedGram X s N).IsHermitian := by
  by_cases hs : Even s
  · rw [gradedGluedGram_of_even hs]
    exact isHermitian_gradedGram hN
  · rw [gradedGluedGram_of_not_even hs]
    exact ((isHermitian_oddGluedGram_iff (s / 2)).2 hN).submatrix _

/-- The glued Gram matrix is unimodular for every {lean}`N`. -/
theorem isUnit_det_gradedGluedGram [Fintype X] [CommRing R] (N : R) :
    IsUnit (gradedGluedGram X s N).det := by
  by_cases hs : Even s
  · rw [gradedGluedGram_of_even hs]
    exact isUnit_det_gradedGram_of_even hs N
  · rw [gradedGluedGram_of_not_even hs, det_submatrix_equiv_self]
    exact isUnit_det_oddGluedGram (s / 2) N

end TauCeti
