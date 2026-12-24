/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mumford–Tate group of $`H_1 \oplus H_1` of a CM elliptic curve

For the elliptic curve $`\mathbb{C}/\mathbb{Z}[i]`, with complex multiplication by $`\mathbb{Q}(i)`,
the real representation of the Deligne torus $`S` on
$`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{R}) = \mathbb{C}` is the tautological one
({name}`TauCeti.DeligneTorus.tautologicalComodule`), and its Mumford–Tate group lies in the torus
$`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`, the centralizer of the matrix $`J` of
multiplication by $`i`
({name}`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_tautologicalComodule`).
This file treats $`H_1 \oplus H_1`, the representation $`\mathbb{C} \times \mathbb{C}` with $`S`
acting diagonally, in the basis $`(1, i, 1, i)` ({forward}`TauCeti.DeligneTorus.squareBasis`). Its
Mumford–Tate group is the diagonal copy of
$`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`, not its square. This file checks:

* the Mumford–Tate group lies in
  $`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \operatorname{GL}_2`, the centralizer of
  $`J \oplus J`, because multiplication by $`i` on both factors is an endomorphism of the
  representation, with matrix $`J \oplus J`;
* it lies in the block diagonal $`\{\operatorname{diag}(A, A)\}`: the swap of the two factors and
  the projection onto the first are endomorphisms of the representation, so
  $`X_{i,j} - X_{i+2,j+2}`, $`X_{i,j+2}` and $`X_{i+2,j}` lie in its ideal. Together with the first
  item, it lies in the diagonal copy $`\{\operatorname{diag}(A, A) : AJ = JA\}` of
  $`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`;
* so it is not the square
  $`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m \times \operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`,
  the block-diagonal matrices commuting with $`J \oplus J`: the point
  $`\operatorname{diag}(1, 1, 2, 2)` of the square does not lie in it.

## Main declarations

All in the namespace TauCeti.DeligneTorus:

* {forward (full := TauCeti.DeligneTorus.tautologicalSquareComodule)}`tautologicalSquareComodule`:
  the representation $`\mathbb{C} \times \mathbb{C}` of $`S`.
* {forward (full := TauCeti.DeligneTorus.centralizerHopfIdeal_mulI_le_mumfordTateHopfIdeal_tautologicalSquareComodule)}`centralizerHopfIdeal_mulI_le_mumfordTateHopfIdeal_tautologicalSquareComodule`:
  $`\operatorname{MT} \subseteq \operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \operatorname{GL}_2`,
  the centralizer of $`J \oplus J`.
* {forward (full := TauCeti.DeligneTorus.genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalSquareComodule)}`genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalSquareComodule`,
  {forward (full := TauCeti.DeligneTorus.genericMatrix_castAdd_natAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule)}`genericMatrix_castAdd_natAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule`,
  {forward (full := TauCeti.DeligneTorus.genericMatrix_natAdd_castAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule)}`genericMatrix_natAdd_castAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule`:
  $`\operatorname{MT} \subseteq \{\operatorname{diag}(A, A)\}`.
* {forward (full := TauCeti.DeligneTorus.not_mumfordTateHopfIdeal_tautologicalSquareComodule_le_ker_blockPoint)}`not_mumfordTateHopfIdeal_tautologicalSquareComodule_le_ker_blockPoint`:
  $`\operatorname{diag}(1, 1, 2, 2)`, a point of the square (block-diagonal, and commuting with
  $`J \oplus J` by {forward (full := TauCeti.DeligneTorus.blockPoint_commute)}`blockPoint_commute`),
  is not in $`\operatorname{MT}`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, p. 31 (the aside after Definition 2.16).
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- The representation $`\mathbb{C} \times \mathbb{C}` of {name}`S`. -/
noncomputable abbrev tautologicalSquareComodule : Comodule ℝ S (ℂ × ℂ) :=
  letI := tautologicalComodule
  Comodule.Prod

attribute [local instance] tautologicalSquareComodule

/-- The basis $`((1, 0), (i, 0), (0, 1), (0, i))` of $`\mathbb{C} \times \mathbb{C}`, the product of
the bases $`(1, i)` of the two factors. -/
noncomputable abbrev squareBasis : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

private theorem finSumFinEquiv_symm_zero : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl 0 :=
  rfl
private theorem finSumFinEquiv_symm_one : finSumFinEquiv.symm (1 : Fin (2 + 2)) = Sum.inl 1 :=
  rfl
private theorem finSumFinEquiv_symm_two : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr 0 :=
  rfl
private theorem finSumFinEquiv_symm_three : finSumFinEquiv.symm (3 : Fin (2 + 2)) = Sum.inr 1 :=
  rfl

local notation "hsq" => comoduleDeligneHom (M := ℂ × ℂ) squareBasis

/-- The Mumford–Tate ideal of $`H_1 \oplus H_1` contains the centralizer ideal of the block-swap
matrix: the swap of the two factors is an endomorphism of the representation
$`\mathbb{C} \times \mathbb{C}`. -/
theorem centralizerHopfIdeal_swap_le_mumfordTateHopfIdeal_tautologicalSquareComodule :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 4)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 4)).symm
          !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]) ≤
      mumfordTateHopfIdeal hsq := by
  let := tautologicalComodule
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    ((LinearMap.snd ℝ ℂ ℂ).prod (LinearMap.fst ℝ ℂ ℂ))
    (Comodule.prodLift Comodule.prodSnd Comodule.prodFst).map_coact _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, finSumFinEquiv_symm_zero,
    finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- The Mumford–Tate ideal of $`H_1 \oplus H_1` contains the centralizer ideal of
$`\operatorname{diag}(1, 1, 0, 0)`, the matrix of the projection onto the first factor, an
endomorphism of the representation $`\mathbb{C} \times \mathbb{C}`. -/
theorem centralizerHopfIdeal_proj_le_mumfordTateHopfIdeal_tautologicalSquareComodule :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 4)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 4)).symm
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]) ≤
      mumfordTateHopfIdeal hsq := by
  let := tautologicalComodule
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    (LinearMap.inl ℝ ℂ ℂ ∘ₗ LinearMap.fst ℝ ℂ ℂ)
    (Comodule.prodInl.comp Comodule.prodFst).map_coact _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, finSumFinEquiv_symm_zero,
    finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- *The Mumford–Tate group of $`H_1 \oplus H_1` lies in
$`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \operatorname{GL}_2`*, the centralizer of
$`J \oplus J`: multiplication by $`i` on both factors is an endomorphism of
$`\mathbb{C} \times \mathbb{C}`, with matrix $`J \oplus J`. -/
theorem centralizerHopfIdeal_mulI_le_mumfordTateHopfIdeal_tautologicalSquareComodule :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ 4)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 4)).symm
          !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]) ≤
      mumfordTateHopfIdeal hsq := by
  let := tautologicalComodule
  let mulI : Comodule.Hom ℝ S ℂ ℂ :=
    ⟨LinearMap.mulLeft ℝ Complex.I, map_mulLeft_comp_tautologicalComodule_coact Complex.I⟩
  refine centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _
    ((LinearMap.mulLeft ℝ Complex.I ∘ₗ LinearMap.fst ℝ ℂ ℂ).prod
      (LinearMap.mulLeft ℝ Complex.I ∘ₗ LinearMap.snd ℝ ℂ ℂ))
    (Comodule.prodLift (mulI.comp Comodule.prodFst) (mulI.comp Comodule.prodSnd)).map_coact _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, finSumFinEquiv_symm_zero,
    finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- *The two diagonal blocks agree on the Mumford–Tate group of $`H_1 \oplus H_1`*:
$`X_{i,j} - X_{i+2,j+2}` lies in its ideal. -/
theorem genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalSquareComodule (i j : Fin 2) :
    genericMatrix ℚ 4 (Fin.castAdd 2 i) (Fin.castAdd 2 j) -
        genericMatrix ℚ 4 (Fin.natAdd 2 i) (Fin.natAdd 2 j) ∈
      mumfordTateHopfIdeal hsq := by
  refine centralizerHopfIdeal_swap_le_mumfordTateHopfIdeal_tautologicalSquareComodule ?_
  convert commutator_entry_mem_centralizerHopfIdeal
    (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ)
    (Fin.castAdd 2 i) (Fin.natAdd 2 j) using 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- *The upper right block vanishes on the Mumford–Tate group of $`H_1 \oplus H_1`*: $`X_{i,j+2}`
lies in its ideal. -/
theorem genericMatrix_castAdd_natAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule
    (i j : Fin 2) :
    genericMatrix ℚ 4 (Fin.castAdd 2 i) (Fin.natAdd 2 j) ∈ mumfordTateHopfIdeal hsq := by
  refine centralizerHopfIdeal_proj_le_mumfordTateHopfIdeal_tautologicalSquareComodule ?_
  rw [← HopfIdeal.mem_toIdeal, ← Ideal.neg_mem_iff, HopfIdeal.mem_toIdeal]
  convert commutator_entry_mem_centralizerHopfIdeal
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ)
    (Fin.castAdd 2 i) (Fin.natAdd 2 j) using 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- *The lower left block vanishes on the Mumford–Tate group of $`H_1 \oplus H_1`*: $`X_{i+2,j}`
lies in its ideal. -/
theorem genericMatrix_natAdd_castAdd_mem_mumfordTateHopfIdeal_tautologicalSquareComodule
    (i j : Fin 2) :
    genericMatrix ℚ 4 (Fin.natAdd 2 i) (Fin.castAdd 2 j) ∈ mumfordTateHopfIdeal hsq := by
  refine centralizerHopfIdeal_proj_le_mumfordTateHopfIdeal_tautologicalSquareComodule ?_
  convert commutator_entry_mem_centralizerHopfIdeal
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ)
    (Fin.natAdd 2 i) (Fin.castAdd 2 j) using 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The rational point $`\operatorname{diag}(1, 1, 2, 2)` of $`\operatorname{GL}_4`: the pair
$`(1, 2)` of points of $`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m` in the two
diagonal blocks. -/
noncomputable abbrev blockPoint : GL (Fin 4) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, 1, 2, 2])
    (by simp [Fin.prod_univ_four])

/-- $`\operatorname{diag}(1, 1, 2, 2)` commutes with $`J \oplus J`, the matrix of multiplication by
$`i` on both factors. Since it is also block-diagonal, it is a point of
$`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m \times \operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`.
-/
theorem blockPoint_commute :
    Commute (blockPoint : Matrix (Fin 4) (Fin 4) ℚ)
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- *The Mumford–Tate group of $`H_1 \oplus H_1` is not the square of the torus.* The point
$`\operatorname{diag}(1, 1, 2, 2)` of
$`\operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m \times \operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`
(block-diagonal, and commuting with $`J \oplus J` by {name}`blockPoint_commute`) does not lie in the
Mumford–Tate group: it takes the value $`-1` on $`X_{00} - X_{22}`, which lies in its ideal. -/
theorem not_mumfordTateHopfIdeal_tautologicalSquareComodule_le_ker_blockPoint :
    ¬ (mumfordTateHopfIdeal hsq).toIdeal ≤
      RingHom.ker ((generalLinearToPoint (R := ℚ) 4 blockPoint).ofConv : _ →+* ℚ) := by
  intro h
  have := h (genericMatrix_sub_mem_mumfordTateHopfIdeal_tautologicalSquareComodule 0 0)
  rw [RingHom.mem_ker] at this
  norm_num [genericMatrix_apply] at this

end TauCeti.DeligneTorus
