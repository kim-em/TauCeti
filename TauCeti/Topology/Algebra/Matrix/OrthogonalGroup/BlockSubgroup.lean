/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.NormalForm
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# The block subgroups $`O(1)^a \times \operatorname{SO}(2)^b` of the orthogonal group

For finite index types $`\iota` and $`\kappa`, the group
$`O(1)^{\iota} \times \operatorname{SO}(2)^{\kappa}` acts on $`\mathbb{R}^{\iota \oplus 2\kappa}`
block-diagonally: the factor $`u(j) \in O(1) = \{\pm 1\}` acts on the $`j`-th coordinate line and
the factor $`R k \in \operatorname{SO}(2)` rotates the $`k`-th coordinate plane. Composing with a
reindexing {forward_lean (ns := TauCeti)}`e : ι ⊕ Fin 2 × κ ≃ n` of the coordinates gives a
continuous injective homomorphism of topological groups

{forward}`TauCeti.orthogonalBlockHom` $`e`, a map
$`O(1)^{\iota} \times \operatorname{SO}(2)^{\kappa} \to O(n)`,

whose image is a _block subgroup_ of $`O(n)`. Its value is the block matrix
$`\operatorname{diag}(u(1), \ldots, u(a), R(1), \ldots, R(b))`, and its determinant is the product
of the signs $`u(j)` ({forward}`TauCeti.det_orthogonalBlockHom`), so the block subgroups detect the
determinant, which the connected subgroup $`\operatorname{SO}(n)` cannot.

The real normal form of an orthogonal matrix
({name}`Matrix.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_diagonalRotationBlockMatrix`)
says that the block subgroups meet every conjugacy class of $`O(n)`: every orthogonal matrix is
conjugate in $`O(n)` to an element of some block subgroup
({forward}`TauCeti.exists_mul_orthogonalBlockHom_mul_inv_eq`). Since characters are class functions,
this is what makes restriction to the block subgroups detect the representation ring of $`O(n)`, the
reduction Atiyah and Singer use to compute the $`O(n)`-equivariant index of the Bott class.

## Main definitions

* {forward}`TauCeti.orthogonalBlockHom` $`e`: the block embedding of
  $`O(1)^{\iota} \times \operatorname{SO}(2)^{\kappa}` into $`O(n)`, a continuous group
  homomorphism, along the reindexing {forward_lean (ns := TauCeti)}`e : ι ⊕ Fin 2 × κ ≃ n`.

## Main results

* {forward}`TauCeti.coe_orthogonalBlockHom_apply`: its value is the reindexed block-diagonal matrix.
* {forward}`TauCeti.orthogonalBlockHom_injective`: it is injective.
* {forward}`TauCeti.det_orthogonalBlockHom`: its determinant is the product of the $`O(1)` factors.
* {forward}`TauCeti.exists_mul_orthogonalBlockHom_mul_inv_eq`: every element of $`O(n)` is conjugate
  to an element of a block subgroup.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §4, for the reduction from $`O(n)` to the subgroups
  $`O(1)^a \times \operatorname{SO}(2)^b`.
-/

public section

open Matrix

namespace TauCeti

variable {ι κ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n]
  [DecidableEq n]

variable (ι κ) in
/-- The block-diagonal embedding of $`O(1)^{\iota} \times \operatorname{SO}(2)^{\kappa}` into
$`O(1 \times \iota \oplus 2\kappa)`, a continuous group homomorphism,, before reindexing: the
block-diagonal sum of the block-diagonal embeddings of the signs, as $`1 \times 1` blocks, and of
the rotations. -/
private def orthogonalBlockHomAux :
    (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ) →ₜ*
      orthogonalGroup (Fin 1 × ι ⊕ Fin 2 × κ) ℝ :=
  ⟨UnitaryGroup.sum.comp <| UnitaryGroup.blockDiagonal.prodMap <| UnitaryGroup.blockDiagonal.comp <|
      (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup).compLeft κ,
    UnitaryGroup.continuous_sum.comp <| UnitaryGroup.continuous_blockDiagonal.prodMap <|
      UnitaryGroup.continuous_blockDiagonal.comp <| by
        refine continuous_pi fun k ↦ ?_
        exact (continuous_subtypeVal.comp (continuous_apply k)).subtype_mk _⟩

/-- The unreindexed block embedding is the block-diagonal sum of its two block-diagonal
factors. -/
private theorem orthogonalBlockHomAux_apply
    (p : (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ)) :
    orthogonalBlockHomAux ι κ p = UnitaryGroup.sum (UnitaryGroup.blockDiagonal p.1,
      UnitaryGroup.blockDiagonal fun k ↦ Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup
        (p.2 k)) :=
  rfl

/-- *The block embedding* of $`O(1)^{\iota} \times \operatorname{SO}(2)^{\kappa}` into $`O(n)`, a
continuous group homomorphism, along a reindexing {lean}`e : ι ⊕ Fin 2 × κ ≃ n` of the coordinates:
the pair $`(u, R)` goes to the orthogonal matrix that multiplies the coordinate
$`e(\operatorname{inl}(j))` by the sign $`u(j)` and rotates the coordinate plane of
$`e(\operatorname{inr}(0, k))` and $`e(\operatorname{inr}(1, k))` by $`R(k)`. Its image is a block
subgroup of $`O(n)`. -/
noncomputable def orthogonalBlockHom (e : ι ⊕ Fin 2 × κ ≃ n) :
    (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ) →ₜ*
      orthogonalGroup n ℝ :=
  (unitaryReindexContinuousMulEquiv ℝ
    (((Equiv.uniqueProd ι (Fin 1)).sumCongr (Equiv.refl _)).trans e)).toContinuousMonoidHom.comp
      (orthogonalBlockHomAux ι κ)

/-- The value of the block embedding is the reindexed block-diagonal matrix with the signs $`u(j)`
on the diagonal and the rotations $`R(k)` as $`2 \times 2` blocks. -/
@[simp]
theorem coe_orthogonalBlockHom_apply (e : ι ⊕ Fin 2 × κ ≃ n)
    (p : (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ)) :
    (orthogonalBlockHom e p : Matrix n n ℝ) =
      reindex e e (fromBlocks (diagonal fun j ↦ (p.1 j : Matrix (Fin 1) (Fin 1) ℝ) 0 0) 0 0
        (blockDiagonal fun k ↦ (p.2 k : Matrix (Fin 2) (Fin 2) ℝ))) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rcases a with a | a <;> rcases b with b | b <;>
    simp [orthogonalBlockHom, orthogonalBlockHomAux_apply, blockDiagonal_apply, diagonal_apply]

/-- The block embedding is injective, so $`O(1)^{\iota} \times \operatorname{SO}(2)^{\kappa}` is
isomorphic to its image. -/
theorem orthogonalBlockHom_injective (e : ι ⊕ Fin 2 × κ ≃ n) :
    Function.Injective (orthogonalBlockHom e) :=
  (unitaryReindexContinuousMulEquiv ℝ _).injective.comp <| UnitaryGroup.sum_injective.comp <|
    UnitaryGroup.blockDiagonal_injective.prodMap <| UnitaryGroup.blockDiagonal_injective.comp <|
      (Submonoid.inclusion_injective specialUnitaryGroup_le_unitaryGroup).comp_left

/-- The determinant of an element of a block subgroup is the product of its $`O(1)` factors: the
rotation blocks have determinant $`1`. -/
theorem det_orthogonalBlockHom (e : ι ⊕ Fin 2 × κ ≃ n)
    (p : (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ)) :
    (orthogonalBlockHom e p : Matrix n n ℝ).det =
      ∏ j, (p.1 j : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have h (k : κ) := (mem_specialOrthogonalGroup_iff.1 (p.2 k).property).2
  simp [det_fromBlocks_zero₂₁, det_blockDiagonal, h]

/-- The $`1 \times 1` orthogonal matrix of a sign $`\varepsilon = \pm1`. -/
private def signOrthogonal {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : orthogonalGroup (Fin 1) ℝ :=
  ⟨diagonal fun _ ↦ ε, by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    rcases hε with rfl | rfl <;> norm_num⟩

/-- The block subgroup element with signs $`\varepsilon j` and rotation angles $`\theta k` is the
block matrix {lean}`TauCeti.diagonalRotationBlockMatrix ε θ` of the real normal form, reindexed
along {lean}`e`. -/
private theorem coe_orthogonalBlockHom_signOrthogonal_planeRotation (e : ι ⊕ Fin 2 × κ ≃ n)
    {ε : ι → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) (θ : κ → ℝ) :
    (orthogonalBlockHom e (fun j ↦ signOrthogonal (hε j),
        fun k ↦ SpecialOrthogonalGroup.planeRotation (θ k)) : Matrix n n ℝ) =
      reindex e e (diagonalRotationBlockMatrix ε θ) := by
  simp [diagonalRotationBlockMatrix_def, signOrthogonal]

/-- *Every orthogonal matrix is conjugate into a block subgroup.* For every $`g \in O(n)` there are
$`s` signs and $`r` rotations, a reindexing
$`e : \operatorname{Fin}(s) \oplus \operatorname{Fin}(2) \times \operatorname{Fin}(r) \simeq n` and
$`c \in O(n)` such that $`g = c \cdot \operatorname{orthogonalBlockHom}(e, p) \cdot c^{-1}` for some
$`p \in O(1)^s \times \operatorname{SO}(2)^r`. This is the real normal form of an orthogonal matrix
read in the group $`O(n)`. -/
theorem exists_mul_orthogonalBlockHom_mul_inv_eq (g : orthogonalGroup n ℝ) :
    ∃ (s r : ℕ) (e : Fin s ⊕ Fin 2 × Fin r ≃ n)
      (p : (Fin s → orthogonalGroup (Fin 1) ℝ) × (Fin r → specialOrthogonalGroup (Fin 2) ℝ))
      (c : orthogonalGroup n ℝ), c * orthogonalBlockHom e p * c⁻¹ = g := by
  obtain ⟨s, r, e, ε, θ, hε, -, P, hP, hPg⟩ :=
    exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_diagonalRotationBlockMatrix g.property
  refine ⟨s, r, e, (fun j ↦ signOrthogonal (hε j),
    fun k ↦ SpecialOrthogonalGroup.planeRotation (θ k)), ⟨P, hP⟩, Subtype.ext ?_⟩
  -- `P` is orthogonal, so conjugating `Pᵀ g P` back by `P` recovers `g`.
  have hPt : P * Pᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hP
  simp only [Submonoid.coe_mul, coe_orthogonalBlockHom_signOrthogonal_planeRotation e hε θ, ← hPg,
    UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPt, Matrix.one_mul, Matrix.mul_assoc, hPt,
    Matrix.mul_one]

end TauCeti
