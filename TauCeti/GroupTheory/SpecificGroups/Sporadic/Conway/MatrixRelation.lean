/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.One
public import TauCeti.LinearAlgebra.Matrix.PackedMatrix
import TauCeti.Data.ZMod.IntCast
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.CoordinateMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Relations in $`\mathrm{Co}_0` checked on packed integer matrices

An isometry of the Leech lattice is determined by its rational matrix in the standard coordinates of
$`\mathbb{Q}^{24}`. For the isometries that occur in practice, products of sign changes, coordinate
permutations and Conway's sextet isometries, four times the matrix is integral. This file gives the
criterion by which a relation $`g_1 \cdots g_L = \varepsilon` with $`\varepsilon = \pm1` between
such isometries is checked by a computation with machine integers.

The relation is equivalent to the identity $`A_1 \cdots A_L = \varepsilon 4^L` between the integer
matrices $`A_i = 4 g_i`. This identity is checked modulo a number $`m`, on the packed matrices of
{name}`TauCeti.PackedMatrix`, whose products the kernel evaluates. The check modulo $`m` is
conclusive when $`2 \cdot 4^L < m`: the image of a coordinate vector under an isometry has the norm
of that vector, so the entries of the matrix of an isometry have absolute value at most $`1`, and
those of $`A_1 \cdots A_L` at most $`4^L`. Two integers of absolute value at most $`4^L` that are
congruent modulo $`m` are equal.

## Main results

* {forward}`TauCeti.Sporadic.Co0.abs_apply_single_le_one`: the entries of the matrix of an isometry
  of the Leech lattice have absolute value at most $`1`.
* {forward}`TauCeti.Sporadic.Co0.list_prod_eq_unitsSMul`: a product of isometries of the Leech
  lattice is $`\varepsilon = \pm1` as soon as the product of the packed matrices of four times their
  matrices is the scalar $`\varepsilon \cdot 4^L` modulo $`m`, for $`2 \cdot 4^L < m`.
-/

public section

namespace TauCeti.Sporadic.Co0

open IntegralLattice

/-- *The entries of the matrix of an isometry of the Leech lattice* in the standard coordinates
have absolute value at most $`1`: the image of the coordinate vector $`e_j` has the same norm as
$`e_j`, so the squares of its coordinates add up to $`1`. -/
theorem abs_apply_single_le_one (g : Co0) (j i : Fin 24) : |g (Pi.single j 1) i| ≤ 1 := by
  have h := g.map_app (Pi.single j 1) (Pi.single j 1)
  rw [leechLattice_form, ConstructionA.form_apply, ConstructionA.form_apply,
    single_one_dotProduct, Pi.single_eq_same,
    div_left_inj₀ (Nat.cast_ne_zero.mpr two_ne_zero)] at h
  rw [abs_le_one_iff_mul_self_le_one]
  exact (Finset.single_le_sum (f := fun k ↦ g (Pi.single j 1) k * g (Pi.single j 1) k)
    (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)).trans_eq h

variable {α : Type*} {φ : α → Co0} {M : α → ℕ → ℕ → ℤ}

/-- The product of the integer matrices $`4 g_i` of a word in isometries is $`4^L` times the
matrix of the product of the word. -/
private theorem mapMatrix_list_prod_eq_smul
    (hM : ∀ a (j i : Fin 24), φ a (Pi.single j 1) i = (M a j i : ℚ) / 4) (l : List α) :
    (Int.castRingHom ℚ).mapMatrix (l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod =
      (4 : ℚ) ^ l.length • Isometry.toMatrix' leechLattice (l.map φ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j : Fin 24 ↦ M a j i) =
        (4 : ℚ) • Isometry.toMatrix' leechLattice (φ a) := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
        Matrix.smul_apply, Isometry.toMatrix'_apply, hM, smul_eq_mul,
        mul_div_cancel₀ _ four_ne_zero]
    rw [List.map_cons, List.prod_cons, map_mul, ih, ha, List.map_cons, List.prod_cons, map_mul,
      List.length_cons, pow_succ, smul_mul_smul_comm, mul_comm]

/-- The entries of the product of the integer matrices $`4 g_i` of a word of length $`L` in
isometries have absolute value at most $`4^L`. -/
private theorem abs_list_prod_apply_le
    (hM : ∀ a (j i : Fin 24), φ a (Pi.single j 1) i = (M a j i : ℚ) / 4) (l : List α)
    (i j : Fin 24) :
    |(l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod i j| ≤ 4 ^ l.length := by
  have h := congrFun (congrFun (mapMatrix_list_prod_eq_smul hM l) i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.smul_apply,
    Isometry.toMatrix'_apply, smul_eq_mul] at h
  have h1 : |(((l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod i j : ℤ) : ℚ)| ≤
      4 ^ l.length := by
    rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 4 ^ l.length)]
    exact mul_le_of_le_one_right (by positivity) (abs_apply_single_le_one _ j i)
  exact_mod_cast h1

/-- The matrix modulo {lean}`m` of the product of the packed matrices of a word is the reduction of
the product of the integer matrices. -/
private theorem toMatrixHom_list_prod (M : α → ℕ → ℕ → ℤ) (m : ℕ) [NeZero m] (l : List α) :
    PackedMatrix.toMatrixHom (ZMod m)
        (l.map fun a ↦ PackedMatrix.ofFn m 24 fun i j ↦ (M a j i % m).toNat).prod =
      (Int.castRingHom (ZMod m)).mapMatrix
        (l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ ↦ ?_)
  ext i j
  rw [Function.comp_apply, Function.comp_apply, PackedMatrix.coe_toMatrixHom,
    PackedMatrix.toMatrix_ofFn_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    eq_intCast, ZMod.natCast_toNat_emod]

/-- *A relation in $`\mathrm{Co}_0` from a computation with packed matrices.* Let $`\varphi a` be
isometries of the Leech lattice for which four times the matrix is the integer matrix {lean}`M`
$`a`, with $`M(a, j, i)` the coordinate $`i` of the image of $`4 e_j`. If the packed matrices of the
{lean}`M` $`a` modulo {lean}`m`, multiplied along a word {lean}`l`, give the scalar matrix
{lean}`(ε : ℤ) * 4 ^ l.length` modulo {lean}`m`, and {lean}`2 * 4 ^ l.length < m`, then the product
of the isometries along {lean}`l` is {lean}`ε`. -/
theorem list_prod_eq_unitsSMul
    (hM : ∀ a (j i : Fin 24), φ a (Pi.single j 1) i = (M a j i : ℚ) / 4)
    {m : ℕ} [NeZero m] {l : List α} (hm : 2 * 4 ^ l.length < m) {ε : ℤˣ}
    (h : (l.map fun a ↦ PackedMatrix.ofFn m 24 fun i j ↦ (M a j i % m).toNat).prod =
      PackedMatrix.ofFn m 24 fun i j ↦ if i = j then ((ε : ℤ) * 4 ^ l.length % m).toNat else 0) :
    (l.map φ).prod = Isometry.unitsSMul ε leechLattice := by
  have hε : |(ε : ℤ)| = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  -- The product of the integer matrices is the scalar matrix `ε * 4 ^ L`.
  have key (i j : Fin 24) : (l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod i j =
      if i = j then (ε : ℤ) * 4 ^ l.length else 0 := by
    have hz := congrFun (congrFun (toMatrixHom_list_prod M m l) i) j
    have hc : ((if i = j then (ε : ℤ) * 4 ^ l.length else 0 : ℤ) : ZMod m) =
        ((if (i : ℕ) = j then ((ε : ℤ) * 4 ^ l.length % m).toNat else 0 : ℕ) : ZMod m) := by
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left (congrArg Fin.val hij), ZMod.natCast_toNat_emod]
      · rw [ite_eq_right hij, ite_eq_right (Fin.val_ne_of_ne hij), Int.cast_zero, Nat.cast_zero]
    rw [h, PackedMatrix.coe_toMatrixHom, PackedMatrix.toMatrix_ofFn_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, ← hc,
      ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
    refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hz ?_)
    have h1 := abs_list_prod_apply_le hM l i j
    have h2 : |if i = j then (ε : ℤ) * 4 ^ l.length else 0| ≤ 4 ^ l.length := by
      split_ifs
      · rw [abs_mul, hε, one_mul, abs_of_nonneg (by positivity)]
      · rw [abs_zero]
        positivity
    have h3 : ((2 * 4 ^ l.length : ℕ) : ℤ) < m := Int.ofNat_lt.mpr hm
    push_cast at h3
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  -- Hence the matrix of the product of the isometries is the scalar matrix `ε`.
  refine Isometry.toMatrix'_injective leechLattice (Matrix.ext fun i j ↦ ?_)
  have hq := congrFun (congrFun (mapMatrix_list_prod_eq_smul hM l) i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, key, Matrix.smul_apply,
    smul_eq_mul] at hq
  refine mul_left_cancel₀ (pow_ne_zero l.length (four_ne_zero (α := ℚ))) ?_
  rw [← hq, Isometry.toMatrix'_apply, Isometry.unitsSMul_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp [mul_comm]

end TauCeti.Sporadic.Co0
