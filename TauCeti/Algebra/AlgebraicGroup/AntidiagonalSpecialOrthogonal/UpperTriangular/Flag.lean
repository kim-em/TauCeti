/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import scripts.DocRoles

set_option doc.verso true

/-!
# The isotropic flag and the middle swap in $`\operatorname{SO}_l^J`

Let $`J_l` be the antidiagonal matrix and $`O_l^J = \{g : g J_l g^T = J_l\}`, so that
$`\operatorname{SO}_l^J = O_l^J \cap \operatorname{SL}_l`
({name}`TauCeti.AntidiagonalSpecialOrthogonal.groupScheme`).
The subspaces $`\langle e_1, \ldots, e_k\rangle` for $`k \le l / 2` form an isotropic flag for the
form of $`J_l`. This file proves two matrix facts about the upper triangular subgroup of
$`\operatorname{SO}_l^J`
({name}`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.pointsSubgroup`), which are the matrix
part of the conjugation step in the proof that it is a Borel subgroup.

* *The isotropic flag determines the complete flag.* A matrix of $`O_l^J` over any commutative ring
  whose first $`l / 2` columns are upper triangular is upper triangular. Its inverse is its
  antitranspose $`g^{A}(i, j) = g(\operatorname{rev}(j), \operatorname{rev}(i))`, which is block
  upper triangular for the blocks $`\{0\}, \ldots, \{l / 2 - 1\}` and the rest, and reflecting this
  through the antidiagonal covers the remaining entries. No assumption on $`2` is needed.
* *The middle swap.* For the transposition $`\sigma` of an index $`a` and its mirror
  $`\operatorname{rev}(a)`, the permutation matrix {name}`TauCeti.permutationGL` of σ lies in
  $`O_l^J`
  ({name}`TauCeti.AntidiagonalSpecialOrthogonal.permutationGL_mem_constantForm_pointsSubgroup` with
  {name}`Fin.rev_swap_rev_apply`) and has determinant $`-1` when $`a \ne \operatorname{rev}(a)`
  ({name}`TauCeti.det_permutationGL` with {name}`Equiv.Perm.sign_swap`). When
  $`\operatorname{rev}(a) = a + 1`, which for even $`l = 2n \ge 2` is the case $`a = n - 1`,
  conjugation by it maps the upper triangular subgroup of $`\operatorname{SO}_l^J` to itself,
  provided $`2` is a unit: the $`(a, a)` entry of $`g J_l g^T = J_l` reads
  $`2 g_{aa} g_{a, a+1} = 0`, so $`g_{a, a+1} = 0`.

Together they let a change-of-basis matrix in $`O_l^J` adapted to an isotropic flag be corrected to
one in $`\operatorname{SO}_l^J`: for even $`l`, compose with the middle swap when the determinant is
$`-1`.

## Main declarations

* {forward}`TauCeti.AntidiagonalSpecialOrthogonal.isUpperTriangular_iff_of_mul_formMatrix_mul_transpose`:
  a matrix of $`O_l^J` is upper triangular exactly when its first $`l / 2` columns are.
* {forward}`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.mem_pointsSubgroup_iff_of_mem`:
  the same statement for the points of $`\operatorname{SO}_l^J`.
* {forward}`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.apply_rev_eq_zero_of_mem`: an
  upper triangular point of $`\operatorname{SO}_l^J` vanishes at $`(a, a + 1)` when
  $`\operatorname{rev}(a) = a + 1` and $`2` is a unit.
* {forward}`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.conj_swap_mem_pointsSubgroup`:
  conjugation by the middle swap preserves the upper triangular points of $`\operatorname{SO}_l^J`.
-/

public section

open Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

variable {A : Type*} [CommRing A] {l : ℕ}

/-! ### The isotropic flag determines the complete flag -/

/-- *The isotropic flag determines the complete flag.* A matrix with $`g J_l g^T = J_l` is upper
triangular exactly when its first $`l / 2` columns are. -/
theorem isUpperTriangular_iff_of_mul_formMatrix_mul_transpose {g : Matrix (Fin l) (Fin l) A}
    (hg : g * formMatrix A l * gᵀ = formMatrix A l) :
    g.IsUpperTriangular ↔ ∀ i j : Fin l, (j : ℕ) < l / 2 → j < i → g i j = 0 := by
  refine ⟨fun h i j _ hij ↦ h hij, fun h ↦ ?_⟩
  rw [mul_formMatrix_mul_transpose_eq_iff] at hg
  let b : Fin l → ℕ := fun i ↦ min (i : ℕ) (l / 2)
  have hb : g.BlockTriangular b := fun i j hij ↦ by
    simp only [b] at hij
    exact h i j (by omega) (by rw [Fin.lt_def]; omega)
  let : Invertible g := invertibleOfRightInverse g _ hg
  have hinv := blockTriangular_inv_of_blockTriangular hb
  rw [inv_eq_right_inv hg] at hinv
  intro i j hij
  have hij' : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hij
  by_cases hj : (j : ℕ) < l / 2
  · exact h i j hj (Fin.lt_def.mpr hij')
  have := hinv (i := Fin.rev j) (j := Fin.rev i) (by
    simp only [b, Fin.val_rev]
    omega)
  simpa using this

namespace UpperTriangular

/-- *The upper triangular points of $`\operatorname{SO}_l^J` are the stabilizer of the isotropic
flag.* A point of $`\operatorname{SO}_l^J` is upper triangular exactly when its first $`l / 2`
columns are. -/
theorem mem_pointsSubgroup_iff_of_mem {g : GL (Fin l) A}
    (hg : g ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l A) :
    g ∈ pointsSubgroup l A ↔
      ∀ i j : Fin l, (j : ℕ) < l / 2 → j < i → (g : Matrix (Fin l) (Fin l) A) i j = 0 := by
  rw [mem_pointsSubgroup_iff, ← isUpperTriangular_iff_of_mul_formMatrix_mul_transpose
    ((AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff g).mp hg).2]
  exact and_iff_right hg

/-! ### The middle swap -/

/-- *The entry next to the middle vanishes.* If $`\operatorname{rev}(a) = a + 1` and $`2` is a unit,
an upper triangular point {lean}`g` of $`\operatorname{SO}_l^J` has
$`g(a, \operatorname{rev}(a)) = 0`: the $`(a, a)` entry of $`g J_l g^T = J_l` is
$`2 g_{aa} g_{a, \operatorname{rev}(a)} = 0`. -/
theorem apply_rev_eq_zero_of_mem (h2 : IsUnit (2 : A)) {a : Fin l}
    (ha : (Fin.rev a : ℕ) = a + 1) {g : GL (Fin l) A} (hg : g ∈ pointsSubgroup l A) :
    (g : Matrix (Fin l) (Fin l) A) a (Fin.rev a) = 0 := by
  obtain ⟨hSO, hupper⟩ := (mem_pointsSubgroup_iff g).mp hg
  have hJeq := ((AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff g).mp hSO).2
  have hJ : ((g : Matrix (Fin l) (Fin l) A) * formMatrix A l * (g : Matrix (Fin l) (Fin l) A)ᵀ)
      a a = formMatrix A l a a := by
    rw [hJeq]
  have hne : a ≠ Fin.rev a := fun h ↦ by rw [← h] at ha; omega
  rw [formMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Matrix.mul_apply,
    Finset.sum_eq_add a (Fin.rev a) hne (fun c _ hc ↦ ?_) (by simp) (by simp)] at hJ
  · simp only [mul_formMatrix_apply, transpose_apply, Fin.rev_rev] at hJ
    have hunit : IsUnit ((g : Matrix (Fin l) (Fin l) A) a a) := by
      rw [← UpperTriangularGroup.diag_apply_val ⟨g, UpperTriangularGroup.mem_iff.mpr hupper⟩ a]
      exact Units.isUnit _
    have h2g : (2 * (g : Matrix (Fin l) (Fin l) A) a a) *
        (g : Matrix (Fin l) (Fin l) A) a (Fin.rev a) = 0 := by
      rw [← hJ]
      ring
    exact (h2.mul hunit).mul_right_eq_zero.mp h2g
  · simp only [mul_formMatrix_apply, transpose_apply]
    obtain ⟨hca, hcr⟩ := hc
    rcases lt_or_gt_of_ne hca with h | h
    · rw [hupper h, mul_zero]
    · have hlt : Fin.rev c < a := by
        rw [Fin.lt_def, Fin.val_rev]
        have := c.isLt
        rw [Fin.lt_def] at h
        have : (c : ℕ) ≠ Fin.rev a := fun h' ↦ hcr (Fin.ext h')
        rw [Fin.val_rev] at ha this
        omega
      rw [show (g : Matrix (Fin l) (Fin l) A) a c.rev = 0 from hupper hlt, zero_mul]

/-- *The middle swap normalizes the upper triangular subgroup.* If $`\operatorname{rev}(a) = a + 1`
and $`2` is a unit, conjugation by the permutation matrix of the transposition of {lean}`a` and
$`\operatorname{rev}(a)` preserves the upper triangular points of $`\operatorname{SO}_l^J`. -/
theorem conj_swap_mem_pointsSubgroup (h2 : IsUnit (2 : A)) {a : Fin l}
    (ha : (Fin.rev a : ℕ) = a + 1) {g : GL (Fin l) A} (hg : g ∈ pointsSubgroup l A) :
    permutationGL (k := A) (Equiv.swap a (Fin.rev a)) * g *
        permutationGL (k := A) (Equiv.swap a (Fin.rev a)) ∈ pointsSubgroup l A := by
  obtain ⟨hSO, hupper⟩ := (mem_pointsSubgroup_iff g).mp hg
  rw [mem_pointsSubgroup_iff, ← UpperTriangularGroup.mem_iff]
  refine ⟨?_, UpperTriangularGroup.conj_swap_mem_of_apply_eq_zero
    (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr ha.symm))
    (UpperTriangularGroup.mem_iff.mpr hupper) (apply_rev_eq_zero_of_mem h2 ha hg)⟩
  simpa only [permutationGL_swap_inv] using mul_mul_inv_mem_pointsSubgroup
    (permutationGL_mem_constantForm_pointsSubgroup (Fin.rev_swap_rev_apply a)) hSO

end UpperTriangular

end TauCeti.AntidiagonalSpecialOrthogonal
