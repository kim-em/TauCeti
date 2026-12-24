/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Algebra.Lie.Symplectic.SpecialLinear
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary
import TauCeti.Algebra.Lie.SpecialLinear.Killing
import TauCeti.Algebra.Lie.Symplectic.Killing
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

set_option doc.verso true

/-!
# $`\operatorname{Sp}(2, \mathbb{R})`, $`O(2)` and $`\operatorname{GL}(1, \mathbb{C})` in rank one,
and the Killing forms of $`\mathfrak{sp}(2)` and $`\mathfrak{sp}(4)`

Inside the real $`2 \times 2` matrices, indexed by {lean}`Fin 1 ⊕ Fin 1` with
$`J = [[0, -1], [1, 0]]`, three conditions are in play: being symplectic, $`A^T J A = J`; being
orthogonal, $`A A^T = 1`; and commuting with $`J`, that is, being the realification of a complex
$`1 \times 1` matrix. Any two of them imply the third
({name}`Matrix.symplecticGroup_inf_orthogonalGroup`,
{name}`Matrix.symplecticGroup_inf_centralizer_J`, {name}`Matrix.orthogonalGroup_inf_centralizer_J`),
and in rank one each pairwise intersection is $`\operatorname{SO}(2)`, the realification of $`U(1)`.
This file checks that no single condition suffices:

* $`\operatorname{diag}(1, -1)` is orthogonal, but has determinant $`-1`, so is not symplectic, and
  does not commute with $`J`;
* $`\operatorname{diag}(2, 1/2)` has determinant $`1`, so is symplectic since
  $`\operatorname{Sp}(2, \mathbb{R}) = \operatorname{SL}(2, \mathbb{R})`
  ({name}`Matrix.mem_symplecticGroup_iff_det_eq_one`), but is neither orthogonal nor commuting with
  $`J`;
* the realification $`2 \cdot 1` of the complex scalar $`2` commutes with $`J`, but has determinant
  $`4`, so is not symplectic, and is not orthogonal.

The realification of $`e^{i\theta}` is the rotation
$`[[\cos \theta, -\sin \theta], [\sin \theta, \cos \theta]]`, an element of $`\operatorname{SO}(2)`.

On the Lie algebra side, $`\mathfrak{sp}(2, \mathbb{R}) = \mathfrak{sl}(2, \mathbb{R})`
({name}`LieAlgebra.Symplectic.sp_eq_sl`), and both Killing forms are $`4 \operatorname{trace}(X Y)`,
the classical Killing form of $`\mathfrak{sl}(2)`. For
$`\mathfrak{sp}(4, \mathbb{R}) \subseteq \mathfrak{sl}(4, \mathbb{R})` the Killing form of
$`\mathfrak{sp}(4)` is $`6 \operatorname{trace}(X Y)`, whereas the Killing form
$`8 \operatorname{trace}(X Y)` of $`\mathfrak{sl}(4)` restricts to a different form on
$`\mathfrak{sp}(4)`: the Killing form of a Lie subalgebra need not be the restriction of the ambient
Killing form.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 2.2.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Graduate Texts in
  Mathematics 9, Springer, 1972, §1.2 and §5.1.
-/

public section

open Matrix LieAlgebra LieAlgebra.Symplectic LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.SymplecticRankOne

/-- *$`\operatorname{diag}(1, -1)` is orthogonal, but neither symplectic nor commuting with
{name}`J`.* -/
theorem mem_orthogonalGroup_and_notMem_symplecticGroup_and_not_commute_J :
    (fromBlocks !![1] 0 0 !![-1] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
        orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      (fromBlocks !![1] 0 0 !![-1] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉
        symplecticGroup (Fin 1) ℝ ∧
      ¬ Commute (J (Fin 1) ℝ) (fromBlocks !![1] 0 0 !![-1]) := by
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
    -- A `1 × 1` matrix is diagonal, hence symmetric.
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [(isDiag_of_subsingleton _).isSymm.eq]
  · rw [mem_symplecticGroup_iff_det_eq_one, det_fromBlocks_zero₂₁]
    norm_num
  · have h₀₁ := congr_fun₂ h.eq (Sum.inl 0) (Sum.inr 0)
    norm_num [J, fromBlocks_multiply] at h₀₁

/-- *$`\operatorname{diag}(2, 1/2)` is symplectic, but neither orthogonal nor commuting with
{name}`J`.* -/
theorem mem_symplecticGroup_and_notMem_orthogonalGroup_and_not_commute_J :
    (fromBlocks !![2] 0 0 !![1 / 2] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
        symplecticGroup (Fin 1) ℝ ∧
      (fromBlocks !![2] 0 0 !![1 / 2] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉
        orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      ¬ Commute (J (Fin 1) ℝ) (fromBlocks !![2] 0 0 !![1 / 2]) := by
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_symplecticGroup_iff_det_eq_one, det_fromBlocks_zero₂₁]
    norm_num
  · rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply,
      ← fromBlocks_one] at h
    have h₀₀ := congr_fun₂ h (Sum.inl 0) (Sum.inl 0)
    norm_num [(isDiag_of_subsingleton _).isSymm.eq] at h₀₀
  · have h₀₁ := congr_fun₂ h.eq (Sum.inl 0) (Sum.inr 0)
    norm_num [J, fromBlocks_multiply] at h₀₁

/-- The realification of the complex scalar $`2` is $`2 \cdot 1`. -/
theorem realify_two : (2 : Matrix (Fin 1) (Fin 1) ℂ).realify = 2 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply]

/-- *The realification $`2 \cdot 1` of the complex scalar $`2` commutes with {name}`J`, but is
neither symplectic nor orthogonal.* -/
theorem commute_J_and_notMem_symplecticGroup_and_notMem_orthogonalGroup :
    Commute (J (Fin 1) ℝ) (2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∧
      (2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉ symplecticGroup (Fin 1) ℝ ∧
      (2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉ orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  refine ⟨realify_two ▸ commute_J_realify _, ?_, fun h ↦ ?_⟩
  · rw [mem_symplecticGroup_iff_det_eq_one, ← diagonal_ofNat, det_diagonal]
    norm_num
  · rw [mem_orthogonalGroup_iff, ← diagonal_ofNat, diagonal_transpose, diagonal_mul_diagonal,
      ← diagonal_one, diagonal_eq_diagonal_iff] at h
    norm_num at h

/-- *Each pairwise intersection of $`\operatorname{Sp}(2, \mathbb{R})`, $`O(2)` and
$`\operatorname{GL}(1, \mathbb{C})` is $`\operatorname{SO}(2)`.* -/
theorem inf_eq_specialOrthogonalGroup :
    symplecticGroup (Fin 1) ℝ ⊓ orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ =
        specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      symplecticGroup (Fin 1) ℝ ⊓ Submonoid.centralizer {J (Fin 1) ℝ} =
        specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ⊓ Submonoid.centralizer {J (Fin 1) ℝ} =
        specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  simp only [symplecticGroup_inf_orthogonalGroup, symplecticGroup_inf_centralizer_J,
    orthogonalGroup_inf_centralizer_J, map_realifyAlgHom_unitaryGroup_eq_specialOrthogonalGroup,
    and_self]

/-- *The realification of $`e^{i\theta}` is the rotation by {lean}`θ`*,
$`[[\cos \theta, -\sin \theta], [\sin \theta, \cos \theta]]`.
-/
theorem realify_exp_mul_I_smul_one (θ : ℝ) :
    (Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).realify =
      fromBlocks !![Real.cos θ] !![-Real.sin θ] !![Real.sin θ] !![Real.cos θ] := by
  rw [realify_smul_one]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [J, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The rotation by {lean}`θ` lies in $`\operatorname{SO}(2)`. -/
theorem rotation_mem_specialOrthogonalGroup (θ : ℝ) :
    (fromBlocks !![Real.cos θ] !![-Real.sin θ] !![Real.sin θ] !![Real.cos θ] :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
      specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  rw [← realify_exp_mul_I_smul_one, ← map_realifyAlgHom_unitaryGroup_eq_specialOrthogonalGroup]
  refine Submonoid.mem_map.mpr ⟨_, ?_, realifyAlgHom_apply _⟩
  rw [mem_unitaryGroup_iff]
  simp [smul_smul, Complex.conj_mul']

/-- *The Killing form of $`\mathfrak{sp}(2, \mathbb{R})` is $`4 \operatorname{trace}(X Y)`*, the
classical Killing form of $`\mathfrak{sl}(2, \mathbb{R})`, which restricts to it along
$`\mathfrak{sp}(2, \mathbb{R}) = \mathfrak{sl}(2, \mathbb{R})`. -/
theorem killingForm_sp_fin_one_apply (X Y : sp (Fin 1) ℝ) :
    killingForm ℝ (sp (Fin 1) ℝ) X Y =
        4 * ((X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * Y).trace ∧
      killingForm ℝ (sl (Fin 1 ⊕ Fin 1) ℝ) (LieSubalgebra.inclusion sp_le_sl X)
          (LieSubalgebra.inclusion sp_le_sl Y) =
        killingForm ℝ (sp (Fin 1) ℝ) X Y := by
  refine ⟨?_, ?_⟩
  · rw [Symplectic.killingForm_apply]
    norm_num
  · exact LinearMap.congr_fun₂ (killingForm_sl_compl₁₂_inclusion_eq_iff.mpr (by simp)) X Y

/-- *The Killing form of $`\mathfrak{sp}(4, \mathbb{R})` is $`6 \operatorname{trace}(X Y)`, whereas
the Killing form of $`\mathfrak{sl}(4, \mathbb{R})` restricts to $`8 \operatorname{trace}(X Y)` on
$`\mathfrak{sp}(4, \mathbb{R})`.* -/
theorem killingForm_sp_fin_two_apply (X Y : sp (Fin 2) ℝ) :
    killingForm ℝ (sp (Fin 2) ℝ) X Y =
        6 * ((X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) * Y).trace ∧
      killingForm ℝ (sl (Fin 2 ⊕ Fin 2) ℝ) (LieSubalgebra.inclusion sp_le_sl X)
          (LieSubalgebra.inclusion sp_le_sl Y) =
        8 * ((X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) * Y).trace := by
  refine ⟨?_, ?_⟩
  · rw [Symplectic.killingForm_apply]
    norm_num
  · rw [killingForm_sl_inclusion_apply]
    norm_num

/-- *The Killing form of $`\mathfrak{sp}(4, \mathbb{R})` is not the restriction of the Killing form
of $`\mathfrak{sl}(4, \mathbb{R})`.* -/
theorem killingForm_sl_compl₁₂_inclusion_ne_killingForm_sp_fin_two :
    (killingForm ℝ (sl (Fin 2 ⊕ Fin 2) ℝ)).compl₁₂
        (LieSubalgebra.inclusion (sp_le_sl (l := Fin 2))).toLinearMap
        (LieSubalgebra.inclusion sp_le_sl).toLinearMap ≠ killingForm ℝ (sp (Fin 2) ℝ) := by
  rw [Ne, killingForm_sl_compl₁₂_inclusion_eq_iff]
  simp

end TauCeti.Examples.SymplecticRankOne
