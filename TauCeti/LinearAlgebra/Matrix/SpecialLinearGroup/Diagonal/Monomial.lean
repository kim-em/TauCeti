/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Normalizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant-one monomial matrices and the normalizer of the diagonal torus of
$`\operatorname{SL}_n`

The determinant-one monomial matrices, the preimage in $`\operatorname{SL}_n(k)` of the monomial
subgroup {name}`TauCeti.monomialGL` for $`k` and $`n` of $`\operatorname{GL}_n(k)`, always normalize
the diagonal torus of $`\operatorname{SL}_n(k)`. This file determines when they are the whole
normalizer: over a nontrivial commutative ring with cancellation by nonzero elements, this holds
exactly when the determinant-one diagonal torus separates every pair of coordinates.

If the torus does not separate the coordinates $`i` and $`j`, every determinant-one diagonal matrix
has equal entries at $`i` and $`j`, so it commutes with the transvections $`1 + c E_{ij}`. These
centralize the torus, and for $`c \ne 0` they are not monomial. This is what happens for
$`\operatorname{SL}_2` over $`\mathbb{F}_2` and $`\mathbb{F}_3`, where the torus is the centre and
its normalizer is all of $`\operatorname{SL}_2`, and for every $`\operatorname{SL}_n` with
$`n \ge 2` over $`\mathbb{F}_2`, where it is trivial.

## Main declarations

* {forward}`Matrix.SpecialLinearGroup.comap_monomialGL_le_normalizer_diagonalTorus`: determinant-one
  monomial matrices normalize the diagonal torus.
* {forward}`Matrix.SpecialLinearGroup.transvection_mem_centralizer_diagonalTorus`: a transvection at
  two coordinates that the torus does not separate commutes with the torus.
* {forward}`Matrix.SpecialLinearGroup.normalizer_diagonalTorus_eq_comap_monomialGL_iff`: the
  normalizer of the diagonal torus is the group of determinant-one monomial matrices exactly when
  the torus separates coordinates.
* {forward}`Matrix.SpecialLinearGroup.normalizer_diagonalTorus_two_eq_top`: over a ring in which
  every unit has square one, the normalizer of the diagonal torus of $`\operatorname{SL}_2` is the
  whole group.

## References

* J. E. Humphreys, _Linear Algebraic Groups_ (1975), Section 26.3.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Chapter IV, §2.
-/

public section

open Matrix TauCeti

namespace Matrix.SpecialLinearGroup

universe u

variable {k : Type u} {n : ℕ} [CommRing k]

/-- The determinant-one monomial matrices normalize the diagonal torus of $`\operatorname{SL}_n(k)`.
-/
theorem comap_monomialGL_le_normalizer_diagonalTorus :
    (monomialGL k n).comap toGL ≤
      Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) :=
  fun _ hg ↦ mem_normalizer_diagonalTorus_of_toGL_mem (monomialGL_le_normalizer hg)

/-- *A transvection at two coordinates that the diagonal torus does not separate centralizes the
torus.* If every determinant-one diagonal matrix of units has the same entry at {lean}`i` and at
{lean}`j`, then the transvection $`1 + c E_{ij}` commutes with the diagonal torus of
$`\operatorname{SL}_n(k)`. -/
theorem transvection_mem_centralizer_diagonalTorus {i j : Fin n} (hij : i ≠ j)
    (h : ∀ t : Fin n → kˣ, ∏ r, (t r : k) = 1 → t i = t j) (c : k) :
    transvection hij c ∈
      Subgroup.centralizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) := by
  refine Subgroup.mem_centralizer_iff.mpr fun g hg ↦ ?_
  obtain ⟨t, ht⟩ := mem_diagonalTorus_iff_exists_diagGL.mp (mem_diagonalTorus_iff_toGL_mem.mp hg)
  have hprod : ∏ r, (t r : k) = 1 := by
    rw [← Units.coe_prod, ← det_diagGL, ht, coeToGL_det, Units.val_one]
  have hc : (((t i)⁻¹ : kˣ) : k) * c * (t j : k) = c := by
    rw [h t hprod, mul_right_comm, Units.inv_mul, one_mul]
  apply toGL_injective
  rw [map_mul, map_mul, toGL_transvection_eq_transvectionUnit, ← ht,
    transvectionUnit_mul_diagGL, hc]

/-- *Over a ring in which every unit has square one, every matrix of $`\operatorname{SL}_2(k)`
normalizes the diagonal torus*, because the torus is then the centre
({name}`Matrix.SpecialLinearGroup.diagonalTorus_two_eq_center_iff`). This applies to $`\mathbb{F}_2`
and $`\mathbb{F}_3`. -/
theorem normalizer_diagonalTorus_two_eq_top (h : ∀ a : kˣ, a ^ 2 = 1) :
    Subgroup.normalizer (diagonalTorus k 2 : Set (SpecialLinearGroup (Fin 2) k)) = ⊤ := by
  rw [diagonalTorus_two_eq_center_iff.mpr h]
  exact (Subgroup.center (SpecialLinearGroup (Fin 2) k)).normalizer_eq_top

variable [IsCancelMulZero k]

/-- When the determinant-one diagonal torus separates coordinates, its normalizer in
$`\operatorname{SL}_n(k)` is the group of determinant-one monomial matrices. -/
theorem normalizer_diagonalTorus_eq_comap_monomialGL
    (hsep : DiagonalTorusSeparatesCoordinates k n) :
    Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) =
      (monomialGL k n).comap toGL := by
  refine le_antisymm (fun g hg ↦ Subgroup.mem_comap.mpr ?_)
    comap_monomialGL_le_normalizer_diagonalTorus
  by_cases hn : Subsingleton (Fin n)
  · -- In dimensions zero and one every matrix is diagonal.
    exact diagonalTorus_le_monomialGL
      (TauCeti.mem_diagonalTorus_iff.mpr (Matrix.isDiag_of_subsingleton _))
  · have := hsep.nontrivial_of_not_subsingleton hn
    rw [← normalizer_diagonalTorus_eq_monomialGL]
    exact (mem_normalizer_diagonalTorus_iff_toGL_mem hsep).mp hg

/-- *The normalizer of the diagonal torus of $`\operatorname{SL}_n(k)` is the group of
determinant-one monomial matrices exactly when the torus separates coordinates.* If two coordinates
$`i` and $`j` are not separated, the transvections $`1 + c E_{ij}` with $`c \ne 0` normalize the
torus without being monomial. -/
theorem normalizer_diagonalTorus_eq_comap_monomialGL_iff [Nontrivial k] :
    Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) =
        (monomialGL k n).comap toGL ↔
      DiagonalTorusSeparatesCoordinates k n := by
  refine ⟨fun h ↦ diagonalTorusSeparatesCoordinates_iff.mpr fun i j hij ↦ ?_,
    normalizer_diagonalTorus_eq_comap_monomialGL⟩
  by_contra hne
  push Not at hne
  have hmem := Subgroup.centralizer_le_normalizer _
    (transvection_mem_centralizer_diagonalTorus hij hne 1)
  rw [h, Subgroup.mem_comap, toGL_transvection_eq_transvectionUnit] at hmem
  exact transvectionUnit_notMem_monomialGL hij one_ne_zero hmem

end Matrix.SpecialLinearGroup
