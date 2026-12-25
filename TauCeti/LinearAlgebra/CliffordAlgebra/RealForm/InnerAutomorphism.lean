/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Pauli
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inner automorphisms of real Clifford algebras not induced by isometries

An isometry $`f` of $`Q` induces the algebra automorphism {name}`CliffordAlgebra.equivOfIsometry`
applied to $`f`, which maps the vectors {name}`LinearMap.range` of {name}`CliffordAlgebra.ι` $`Q`
onto themselves, and so also the first step
$`\operatorname{filtration}(Q, 1) = R \oplus \operatorname{range}(\iota(Q))` of the word filtration.
This file gives two inner automorphisms of real Clifford algebras showing that neither condition
comes for free.

*The positive plane.* In the Pauli model {name}`TauCeti.realCliffordTwoZeroEquivPauli` of
$`\operatorname{Cliff}(2, 0)`, the generators $`e_1, e_2` are the matrices
{forward_lean}`X = !![0, 1; 1, 0]` and {forward_lean}`Z = !![1, 0; 0, -1]`, so the vectors are the
plane $`\operatorname{span}_{\mathbb{R}} \{X, Z\}` of traceless symmetric matrices
({name}`TauCeti.ι_range_map_realCliffordTwoZeroEquivPauli`). Conjugation by
{forward_lean}`D = !![2, 0; 0, 1]` fixes $`Z`, but sends $`X` to {lean}`!![0, 2; 1/2, 0]`, which is
not symmetric. Its transport {forward}`TauCeti.realCliffordTwoZeroDiagConj` to
$`\operatorname{Cliff}(2, 0)` is therefore an algebra automorphism moving the generator $`e_1` out
of the vectors, and so it is not $`\operatorname{equivOfIsometry}(f)` for any isometry $`f`
({forward}`TauCeti.realCliffordTwoZeroDiagConj_ne_equivOfIsometry`). So the subgroup of
automorphisms preserving the vectors is a proper subgroup of the automorphism group.

*The grading is weaker than the filtration.* In $`\operatorname{Cliff}(4, 0)` the volume element
$`\omega = e_1 e_2 e_3 e_4` satisfies $`\omega^2 = 1`
({forward}`TauCeti.realCliffordFourZeroVolume_mul_self`), is even, and anticommutes with every
generator. Hence $`u = 2 + \omega` is an even unit with inverse $`(2 - \omega) / 3`. Conjugation by
it, {forward}`TauCeti.realCliffordFourZeroVolumeConj`, preserves both pieces of the
$`\mathbb{Z}/2`-grading ({forward}`TauCeti.evenOdd_map_realCliffordFourZeroVolumeConj`), but sends
$`e_1` to $`(5 e_1 - 4 e_2 e_3 e_4) / 3`, outside $`\operatorname{filtration}(Q, 1)`. So a criterion
stated on {name}`CliffordAlgebra.evenOdd` instead of on $`\operatorname{filtration}(Q, 1)` would
accept an automorphism that no isometry induces.

## Main definitions

* {forward}`TauCeti.realCliffordTwoZeroDiagConj`: conjugation by $`\operatorname{diag}(2, 1)` in the
  Pauli model of $`\operatorname{Cliff}(2, 0)`.
* {forward}`TauCeti.realCliffordFourZeroVolume`: the volume element $`e_1 e_2 e_3 e_4` of
  $`\operatorname{Cliff}(4, 0)`.
* {forward}`TauCeti.realCliffordFourZeroVolumeUnit`: the unit $`2 + \omega`, with inverse
  $`(2 - \omega) / 3`.
* {forward}`TauCeti.realCliffordFourZeroVolumeConj`: conjugation by $`2 + \omega`.

## Main results

* {forward}`TauCeti.realCliffordTwoZeroDiagConj_ι_single_one`: the automorphism fixes $`e_2`.
* {forward}`TauCeti.realCliffordTwoZeroDiagConj_ι_single_zero`: it sends $`e_1` to
  $`(5 e_1 - 3 e_1 e_2) / 4`.
* {forward}`TauCeti.ι_range_map_realCliffordTwoZeroDiagConj_ne`: it does not preserve the vectors.
* {forward}`TauCeti.evenOdd_map_realCliffordFourZeroVolumeConj`: conjugation by $`2 + \omega`
  preserves the $`\mathbb{Z}/2`-grading.
* {forward}`TauCeti.realCliffordFourZeroVolumeConj_ι_single_zero`: it sends $`e_1` to
  $`(5 e_1 - 4 e_2 e_3 e_4) / 3`.
* {forward}`TauCeti.filtration_one_map_realCliffordFourZeroVolumeConj_ne`: it does not preserve the
  first step of the word filtration.
* {forward}`TauCeti.realCliffordTwoZeroDiagConj_ne_equivOfIsometry` and
  {forward}`TauCeti.realCliffordFourZeroVolumeConj_ne_equivOfIsometry`: neither automorphism is
  induced by an isometry.

## Implementation notes

The plane example is often written with $`e_1 \mapsto Z` and $`e_2 \mapsto X`. The existing Pauli
model {name}`TauCeti.realCliffordTwoZeroEquivPauli` uses the opposite order, $`e_1 \mapsto X` and
$`e_2 \mapsto Z`, so here the fixed generator is $`e_2` and the moved one is $`e_1`. The plane
automorphism is built from {name}`Matrix.GeneralLinearGroup.innerAut`; conjugation by $`2 + \omega`
is Mathlib's {name}`MulSemiringAction.toAlgEquiv` for the conjugation action {name}`ConjAct` of a
unit.

## References

* J. Gallier, _Clifford Algebras, Clifford Groups, and a Generalization of the Quaternions_,
  arXiv:0805.0311v3, Definition 1.3 and Theorem 1.4.
* C. Chevalley, _The Algebraic Theory of Spinors_ (1954), Chapter II.
-/

public section

open CliffordAlgebra

namespace TauCeti

/-! ### The positive plane -/

/-- The invertible matrix $`\operatorname{diag}(2, 1)`. -/
private noncomputable def diagTwoOne : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.diagonal ![Units.mk0 2 two_ne_zero, 1]

/-- Conjugation by $`D = \operatorname{diag}(2, 1)` in the Pauli model of
$`\operatorname{Cliff}(2, 0)`, transported back to $`\operatorname{Cliff}(2, 0)`. It fixes
$`e_2 \mapsto Z` but moves $`e_1 \mapsto X` out of the vectors. -/
noncomputable def realCliffordTwoZeroDiagConj :
    CliffordAlgebra (realCliffordForm 2 0) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 2 0) :=
  realCliffordTwoZeroEquivPauli.trans <|
    (Matrix.GeneralLinearGroup.innerAut diagTwoOne).trans realCliffordTwoZeroEquivPauli.symm

/-- In the Pauli model, the automorphism is $`A \mapsto D A D^{-1}` for
$`D = \operatorname{diag}(2, 1)`. -/
theorem realCliffordTwoZeroEquivPauli_realCliffordTwoZeroDiagConj
    (x : CliffordAlgebra (realCliffordForm 2 0)) :
    realCliffordTwoZeroEquivPauli (realCliffordTwoZeroDiagConj x) =
      !![2, 0; 0, 1] * realCliffordTwoZeroEquivPauli x * !![1 / 2, 0; 0, 1] := by
  simp only [realCliffordTwoZeroDiagConj, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    Matrix.GeneralLinearGroup.innerAut_apply, diagTwoOne, ← map_inv,
        Matrix.GeneralLinearGroup.coe_diagonal_apply]
  congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- The automorphism sends the generator $`e_1`, the matrix $`X`, to {lean}`!![0, 2; 1/2, 0]`. -/
theorem realCliffordTwoZeroEquivPauli_realCliffordTwoZeroDiagConj_ι_single_zero :
    realCliffordTwoZeroEquivPauli
        (realCliffordTwoZeroDiagConj (ι (realCliffordForm 2 0) (Pi.single 0 1))) =
      !![0, 2; 1 / 2, 0] := by
  rw [realCliffordTwoZeroEquivPauli_realCliffordTwoZeroDiagConj, realCliffordTwoZeroEquivPauli_ι]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The automorphism fixes the generator $`e_2`, the matrix $`Z`, which commutes with $`D`. -/
@[simp]
theorem realCliffordTwoZeroDiagConj_ι_single_one :
    realCliffordTwoZeroDiagConj (ι (realCliffordForm 2 0) (Pi.single 1 1)) =
      ι (realCliffordForm 2 0) (Pi.single 1 1) := by
  apply realCliffordTwoZeroEquivPauli.injective
  rw [realCliffordTwoZeroEquivPauli_realCliffordTwoZeroDiagConj, realCliffordTwoZeroEquivPauli_ι]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The automorphism sends the generator $`e_1` to $`(5 e_1 - 3 e_1 e_2) / 4`. -/
theorem realCliffordTwoZeroDiagConj_ι_single_zero :
    realCliffordTwoZeroDiagConj (ι (realCliffordForm 2 0) (Pi.single 0 1)) =
      (5 / 4 : ℝ) • ι (realCliffordForm 2 0) (Pi.single 0 1) -
        (3 / 4 : ℝ) • (ι (realCliffordForm 2 0) (Pi.single 0 1) *
          ι (realCliffordForm 2 0) (Pi.single 1 1)) := by
  rw [← realCliffordTwoZeroEquivPauli.symm_apply_apply (realCliffordTwoZeroDiagConj _),
    realCliffordTwoZeroEquivPauli_realCliffordTwoZeroDiagConj_ι_single_zero,
    realCliffordTwoZeroEquivPauli_symm_apply]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  norm_num
  module

/-- The automorphism moves the generator $`e_1` out of the vectors. -/
theorem realCliffordTwoZeroDiagConj_ι_single_zero_notMem_range_ι :
    realCliffordTwoZeroDiagConj (ι (realCliffordForm 2 0) (Pi.single 0 1)) ∉
      LinearMap.range (ι (realCliffordForm 2 0)) := by
  intro h
  have h' := Submodule.mem_map_of_mem (f := realCliffordTwoZeroEquivPauli.toLinearMap) h
  rw [ι_range_map_realCliffordTwoZeroEquivPauli, AlgEquiv.toLinearMap_apply,
    realCliffordTwoZeroEquivPauli_realCliffordTwoZeroDiagConj_ι_single_zero,
    Submodule.mem_span_pair] at h'
  -- In the plane of `X` and `Z` the two off-diagonal entries agree, but here they are `2, 1/2`.
  obtain ⟨a, b, hab⟩ := h'
  have h01 := congrFun (congrFun hab 0) 1
  have h10 := congrFun (congrFun hab 1) 0
  simp at h01 h10
  linarith

/-- The automorphism does not map the vectors onto themselves. -/
theorem ι_range_map_realCliffordTwoZeroDiagConj_ne :
    (LinearMap.range (ι (realCliffordForm 2 0))).map realCliffordTwoZeroDiagConj.toLinearMap ≠
      LinearMap.range (ι (realCliffordForm 2 0)) := fun h ↦
  realCliffordTwoZeroDiagConj_ι_single_zero_notMem_range_ι <|
    h ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)

/-- *Conjugation by $`\operatorname{diag}(2, 1)` is not induced by an isometry.* -/
theorem realCliffordTwoZeroDiagConj_ne_equivOfIsometry
    (f : (realCliffordForm 2 0).IsometryEquiv (realCliffordForm 2 0)) :
    realCliffordTwoZeroDiagConj ≠ equivOfIsometry f := fun h ↦
  realCliffordTwoZeroDiagConj_ι_single_zero_notMem_range_ι <| by
    rw [h, equivOfIsometry_apply, map_apply_ι]
    exact LinearMap.mem_range_self _ _

/-! ### The grading is weaker than the filtration -/

/-- The volume element $`\omega = e_1 e_2 e_3 e_4` of $`\operatorname{Cliff}(4, 0)`, the ordered
product of the four coordinate generators. The frame-free
{name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Oriented")}`CliffordAlgebra.volumeElement`
needs an inner product space, which the coordinate space {lean}`Fin 4 → ℝ` is not. -/
noncomputable def realCliffordFourZeroVolume : CliffordAlgebra (realCliffordForm 4 0) :=
  ι _ (Pi.single 0 1) * ι _ (Pi.single 1 1) * ι _ (Pi.single 2 1) * ι _ (Pi.single 3 1)

/-- The volume element is the ordered product of the four coordinate generators. -/
theorem realCliffordFourZeroVolume_def :
    realCliffordFourZeroVolume =
      ι (realCliffordForm 4 0) (Pi.single 0 1) * ι _ (Pi.single 1 1) * ι _ (Pi.single 2 1) *
        ι _ (Pi.single 3 1) := (rfl)

/-- The list of the four coordinate vectors of {lean}`Fin 4 → ℝ`. -/
private def basisList : List (Fin (4 + 0) → ℝ) :=
  [Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]

private theorem realCliffordFourZeroVolume_eq_prod :
    realCliffordFourZeroVolume = (basisList.map (ι (realCliffordForm 4 0))).prod := by
  simp [realCliffordFourZeroVolume_def, basisList, mul_assoc]

private theorem pairwise_isOrtho_basisList :
    basisList.Pairwise (realCliffordForm 4 0).IsOrtho := by
  simp only [basisList, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
    implies_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> apply isOrtho_realCliffordForm_single <;> decide

private theorem span_basisList :
    Submodule.span ℝ {x | x ∈ basisList} = ⊤ := by
  refine eq_top_iff.mpr ((Pi.basisFun ℝ (Fin (4 + 0))).span_eq ▸ Submodule.span_mono ?_)
  refine Set.range_subset_iff.mpr fun i ↦ ?_
  fin_cases i <;> simp [basisList]

private theorem realCliffordForm_ne_zero_of_mem_basisList :
    ∀ v ∈ basisList, realCliffordForm 4 0 v ≠ 0 := by
  simp [basisList, realCliffordForm_zero_single_one]

/-- $`\omega^2 = 1`. -/
@[simp]
theorem realCliffordFourZeroVolume_mul_self :
    realCliffordFourZeroVolume * realCliffordFourZeroVolume = 1 := by
  rw [realCliffordFourZeroVolume_eq_prod, prod_map_ι_sq_scalar pairwise_isOrtho_basisList]
  simp [basisList, realCliffordForm_zero_single_one, Nat.choose_two_right]
  norm_num

/-- The volume element anticommutes with every generator. -/
theorem realCliffordFourZeroVolume_mul_ι (v : Fin (4 + 0) → ℝ) :
    realCliffordFourZeroVolume * ι (realCliffordForm 4 0) v =
      -(ι (realCliffordForm 4 0) v * realCliffordFourZeroVolume) := by
  rw [realCliffordFourZeroVolume_eq_prod]
  exact prod_map_ι_mul_ι_of_even_length pairwise_isOrtho_basisList (by decide)
    (span_basisList ▸ Submodule.mem_top)

/-- The volume element is even. -/
theorem realCliffordFourZeroVolume_mem_evenOdd_zero :
    realCliffordFourZeroVolume ∈ evenOdd (realCliffordForm 4 0) 0 := by
  rw [realCliffordFourZeroVolume_eq_prod]
  exact prod_map_ι_mem_evenOdd_zero_of_even_length (by decide)

/-- $`(2 + \omega) (2 - \omega) = (2 - \omega) (2 + \omega) = 3`. -/
private theorem mul_volume_sub_volume :
    (2 + realCliffordFourZeroVolume) * (2 - realCliffordFourZeroVolume) = 3 ∧
      (2 - realCliffordFourZeroVolume) * (2 + realCliffordFourZeroVolume) = 3 := by
  have h := algebraMap_add_smul_mul_algebraMap_sub_smul
    (realCliffordFourZeroVolume_mul_self.trans (map_one _).symm) (2 : ℝ) 1
  norm_num [map_ofNat] at h
  exact h

private theorem ι_single_zero_mul_volume :
    ι (realCliffordForm 4 0) (Pi.single 0 1) * realCliffordFourZeroVolume =
      ι (realCliffordForm 4 0) (Pi.single 1 1) * ι _ (Pi.single 2 1) * ι _ (Pi.single 3 1) := by
  have hee : ι (realCliffordForm 4 0) (Pi.single 0 1) * ι _ (Pi.single 0 1) = 1 := by
    rw [ι_sq_scalar, realCliffordForm_zero_single_one, map_one]
  simp only [realCliffordFourZeroVolume_def, ← mul_assoc, hee, one_mul]

/-- The unit $`u = 2 + \omega` of $`\operatorname{Cliff}(4, 0)`, with inverse $`(2 - \omega) / 3`.
-/
noncomputable def realCliffordFourZeroVolumeUnit : (CliffordAlgebra (realCliffordForm 4 0))ˣ where
  val := 2 + realCliffordFourZeroVolume
  inv := (3⁻¹ : ℝ) • (2 - realCliffordFourZeroVolume)
  val_inv := by
    rw [mul_smul_comm, mul_volume_sub_volume.1, Algebra.smul_def,
      ← map_ofNat (algebraMap ℝ (CliffordAlgebra (realCliffordForm 4 0))) 3, ← map_mul]
    norm_num
  inv_val := by
    rw [smul_mul_assoc, mul_volume_sub_volume.2, Algebra.smul_def,
      ← map_ofNat (algebraMap ℝ (CliffordAlgebra (realCliffordForm 4 0))) 3, ← map_mul]
    norm_num

/-- The unit $`u` is $`2 + \omega`. -/
@[simp]
theorem val_realCliffordFourZeroVolumeUnit :
    (realCliffordFourZeroVolumeUnit : CliffordAlgebra (realCliffordForm 4 0)) =
      2 + realCliffordFourZeroVolume := (rfl)

/-- The inverse of $`u` is $`(2 - \omega) / 3`. -/
@[simp]
theorem val_inv_realCliffordFourZeroVolumeUnit :
    ((realCliffordFourZeroVolumeUnit⁻¹ : (CliffordAlgebra (realCliffordForm 4 0))ˣ) :
        CliffordAlgebra (realCliffordForm 4 0)) =
      (3⁻¹ : ℝ) • (2 - realCliffordFourZeroVolume) := (rfl)

/-- Conjugation $`x \mapsto u x u^{-1}` of $`\operatorname{Cliff}(4, 0)` by the even unit
$`u = 2 + \omega`. -/
noncomputable def realCliffordFourZeroVolumeConj :
    CliffordAlgebra (realCliffordForm 4 0) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 4 0) :=
  MulSemiringAction.toAlgEquiv ℝ _ (ConjAct.toConjAct realCliffordFourZeroVolumeUnit)

/-- Conjugation by $`u` is $`x \mapsto (2 + \omega) x (2 - \omega) / 3`. -/
theorem realCliffordFourZeroVolumeConj_apply (x : CliffordAlgebra (realCliffordForm 4 0)) :
    realCliffordFourZeroVolumeConj x =
      (2 + realCliffordFourZeroVolume) * x * ((3⁻¹ : ℝ) • (2 - realCliffordFourZeroVolume)) := by
  simp [realCliffordFourZeroVolumeConj, ConjAct.units_smul_def]

/-- *Conjugation by $`2 + \omega` preserves the $`\mathbb{Z}/2`-grading.* -/
theorem evenOdd_map_realCliffordFourZeroVolumeConj (i : ZMod 2) :
    (evenOdd (realCliffordForm 4 0) i).map realCliffordFourZeroVolumeConj.toLinearMap =
      evenOdd (realCliffordForm 4 0) i := by
  have h2 : (2 : CliffordAlgebra (realCliffordForm 4 0)) ∈ evenOdd (realCliffordForm 4 0) 0 := by
    rw [← (one_add_one_eq_two : (1 : CliffordAlgebra (realCliffordForm 4 0)) + 1 = 2)]
    exact add_mem (Submodule.one_le.mp (one_le_evenOdd_zero _))
      (Submodule.one_le.mp (one_le_evenOdd_zero _))
  have hplus := add_mem h2 realCliffordFourZeroVolume_mem_evenOdd_zero
  have hminus := Submodule.smul_mem _ (3⁻¹ : ℝ)
    (sub_mem h2 realCliffordFourZeroVolume_mem_evenOdd_zero)
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_) fun x hx ↦
    ⟨realCliffordFourZeroVolumeConj.symm x, ?_, by simp⟩
  · rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, realCliffordFourZeroVolumeConj_apply]
    simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded hplus hx) hminus
  · simp only [realCliffordFourZeroVolumeConj, MulSemiringAction.toAlgEquiv_symm_apply,
      ConjAct.units_smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv,
      val_inv_realCliffordFourZeroVolumeUnit, val_realCliffordFourZeroVolumeUnit]
    simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded hminus hx) hplus

/-- Conjugation by $`2 + \omega` sends the generator $`e_1` to $`(5 e_1 - 4 e_2 e_3 e_4) / 3`. -/
theorem realCliffordFourZeroVolumeConj_ι_single_zero :
    realCliffordFourZeroVolumeConj (ι (realCliffordForm 4 0) (Pi.single 0 1)) =
      (5 / 3 : ℝ) • ι (realCliffordForm 4 0) (Pi.single 0 1) -
        (4 / 3 : ℝ) • (ι (realCliffordForm 4 0) (Pi.single 1 1) * ι _ (Pi.single 2 1) *
          ι _ (Pi.single 3 1)) := by
  have key := algebraMap_add_smul_mul_ι_mul_algebraMap_sub_smul
    (realCliffordFourZeroVolume_mul_self.trans (map_one _).symm)
    (realCliffordFourZeroVolume_mul_ι (Pi.single 0 1)) (2 : ℝ) 1
  norm_num [map_ofNat] at key
  rw [realCliffordFourZeroVolumeConj_apply, mul_smul_comm, key, realCliffordFourZeroVolume_mul_ι,
    ι_single_zero_mul_volume]
  module

/-- Conjugation by $`2 + \omega` moves the generator $`e_1` out of the first step of the word
filtration. -/
theorem realCliffordFourZeroVolumeConj_ι_single_zero_notMem_filtration_one :
    realCliffordFourZeroVolumeConj (ι (realCliffordForm 4 0) (Pi.single 0 1)) ∉
      filtration (realCliffordForm 4 0) 1 := by
  intro h
  -- The degree-three part `e₂ e₃ e₄ = e₁ ω = -(ω e₁)` would lie in `filtration Q 1`.
  have hmem : realCliffordFourZeroVolume * ι (realCliffordForm 4 0) (Pi.single 0 1) ∈
      filtration (realCliffordForm 4 0) 1 := by
    rw [realCliffordFourZeroVolumeConj_ι_single_zero, ← ι_single_zero_mul_volume] at h
    rw [realCliffordFourZeroVolume_mul_ι]
    have h' := Submodule.smul_mem _ (3 / 4 : ℝ)
      (sub_mem h (Submodule.smul_mem _ (5 / 3 : ℝ) (ι_mem_filtration_one _ (Pi.single 0 1))))
    convert h' using 1
    module
  -- It is odd, so its scalar part vanishes and it lies in the vectors.
  have hodd : realCliffordFourZeroVolume * ι (realCliffordForm 4 0) (Pi.single 0 1) ∈
      evenOdd (realCliffordForm 4 0) 1 := by
    simpa using SetLike.mul_mem_graded realCliffordFourZeroVolume_mem_evenOdd_zero
      (ι_mem_evenOdd_one _ (Pi.single 0 1))
  rw [← range_scalarAddVector] at hmem
  obtain ⟨⟨r, m⟩, hrm⟩ := hmem
  rw [scalarAddVector_apply] at hrm
  have hr : algebraMap ℝ (CliffordAlgebra (realCliffordForm 4 0)) r = 0 := by
    have h0 : algebraMap ℝ (CliffordAlgebra (realCliffordForm 4 0)) r ∈
        evenOdd (realCliffordForm 4 0) 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.one_le.mp (one_le_evenOdd_zero _))
    have h1 : algebraMap ℝ (CliffordAlgebra (realCliffordForm 4 0)) r ∈
        evenOdd (realCliffordForm 4 0) 1 := by
      rw [eq_sub_of_add_eq hrm]
      exact sub_mem hodd (ι_mem_evenOdd_one _ m)
    exact Submodule.disjoint_def.mp (evenOdd_isCompl _).disjoint _ h0 h1
  rw [hr, zero_add] at hrm
  -- But the volume element of four orthogonal anisotropic vectors moves `e₁` out of the vectors.
  refine prod_map_ι_mul_ι_notMem_range_ι pairwise_isOrtho_basisList (by decide) (by decide)
    realCliffordForm_ne_zero_of_mem_basisList (v := Pi.single 0 1) (by simp [basisList]) ?_
  rw [← realCliffordFourZeroVolume_eq_prod, ← hrm]
  exact LinearMap.mem_range_self _ m

/-- *Conjugation by $`2 + \omega` does not preserve the first step of the word filtration*, although
it preserves the $`\mathbb{Z}/2`-grading
({name}`TauCeti.evenOdd_map_realCliffordFourZeroVolumeConj`). -/
theorem filtration_one_map_realCliffordFourZeroVolumeConj_ne :
    (filtration (realCliffordForm 4 0) 1).map realCliffordFourZeroVolumeConj.toLinearMap ≠
      filtration (realCliffordForm 4 0) 1 := fun h ↦
  realCliffordFourZeroVolumeConj_ι_single_zero_notMem_filtration_one <|
    h ▸ Submodule.mem_map_of_mem (ι_mem_filtration_one _ _)

/-- *Conjugation by $`2 + \omega` is not induced by an isometry.* -/
theorem realCliffordFourZeroVolumeConj_ne_equivOfIsometry
    (f : (realCliffordForm 4 0).IsometryEquiv (realCliffordForm 4 0)) :
    realCliffordFourZeroVolumeConj ≠ equivOfIsometry f := fun h ↦
  realCliffordFourZeroVolumeConj_ι_single_zero_notMem_filtration_one <| by
    rw [h, equivOfIsometry_apply, map_apply_ι]
    exact ι_mem_filtration_one _ _

end TauCeti
