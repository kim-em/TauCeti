/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.IntervalMatrix
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.VectorPartition
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The type-A Kostant partition function as an interval-matrix count

Let $`b` be a base of Cartan type $`A_n` of a finite reduced crystallographic root pairing over a
characteristic-zero integral domain. Its simple roots $`\alpha_0, \ldots, \alpha_{n-1}` are labelled
by {forward_lean}`Fin n` in Bourbaki order (label $`i` is Bourbaki node $`i + 1`). The positive
roots are then the sums $`\alpha_i + \cdots + \alpha_{j-1}` for $`0 \le i < j \le n`, that is the
roots $`e_i - e_j` of the classical model, and the column of simple-root coefficients of
$`e_i - e_j` is the indicator of the interval of nodes $`i \le k < j`. These columns are the columns
of the interval matrix {forward_lean}`TauCeti.intervalMatrix (n + 1)`, so the Kostant partition
function of $`b` is its vector partition function:
$`P\left(\sum_k c_k \alpha_k\right) = \#\{d : \operatorname{PositiveInterval}(n + 1) \to \mathbb{N} \mid \operatorname{intervalMatrix}(n + 1) \cdot d = c\}`
({forward}`TauCeti.kostantPartition_eq_vectorPartitionCount_intervalMatrix`).

This identifies the native Kostant partition function of every root system of type $`A` in this
setting with the count to which the chamber theory of unimodular vector partition functions applies:
the interval matrix is totally unimodular ({name}`TauCeti.intervalMatrix_isTotallyUnimodular`) and
the all-ones covector is positive on its columns ({name}`TauCeti.sum_intervalMatrix_apply_pos`).

The positive roots are identified with intervals through the pinned datum
{forward_lean}`TauCeti.DynkinType.typeASimplyConnectedRootDatum n`, whose roots are indexed by
ordered pairs and whose root coefficients are known explicitly
({name}`TauCeti.DynkinType.rootCoefficients_typeASimplyConnectedBase`). A labelling of the simple
roots of $`b` realizing the Cartan matrix $`A_n` extends to a bijection of root indices with the
pinned datum preserving root coefficients ({name}`RootPairing.Base.indexEquivOfCartanMatrixEq`).

## Main definitions

* {forward}`TauCeti.typeAPosRootEquiv`: the labelling of the positive roots of a base of Cartan type
  $`A_n` by the intervals $`(i, j)`, $`0 \le i < j \le n`.

## Main results

* {forward}`TauCeti.rootCoefficients_typeAPosRootEquiv`: the column of simple-root coefficients of
  the positive root labelled by the interval $`(i, j)` is the column $`(i, j)` of the interval
  matrix.
* {forward}`TauCeti.kostantPartition_eq_vectorPartitionCount_intervalMatrix`: the Kostant partition
  function of a base of Cartan type $`A_n` is the vector partition function of the interval matrix.
* {forward}`TauCeti.kostantPartition_typeASimplyConnectedRootDatum_two`: in type $`A_2`,
  $`a \alpha_0 + b \alpha_1` has {forward_lean}`min a b + 1` Kostant partitions when $`a, b \ge 0`
  and none otherwise.

## References

* S. Billey, V. Guillemin and E. Rassart, *A vector partition function for the multiplicities
  of $`sl_k \mathbb{C}`*, J. Algebra *278* (2004), 251–293, §1.3.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate I.
-/

public section

namespace TauCeti

open DynkinType

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] {b : P.Base} {n : ℕ}

/-- The relabelling of the simple roots of {lean}`b` along which its Cartan matrix is that of the
pinned base of type $`A_n`. -/
private def pinnedSupportEquiv (e : Fin n ≃ b.support) :
    b.support ≃ (typeASimplyConnectedBase n).support :=
  e.symm.trans (typeASimpleSupportEquiv n)

omit [IsDomain R] [CharZero R] [Finite ι] [P.IsReduced] in
private lemma cartanMatrix_pinnedSupportEquiv {e : Fin n ≃ b.support}
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A n i j) (i j : b.support) :
    (typeASimplyConnectedBase n).cartanMatrix (pinnedSupportEquiv e i) (pinnedSupportEquiv e j) =
      b.cartanMatrix i j := by
  simpa [pinnedSupportEquiv, cartanMatrix_typeASimpleSupportEquiv] using
    (he (e.symm i) (e.symm j)).symm

variable {e : Fin n ≃ b.support} (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A n i j)

/-- The bijection of root indices with the pinned datum of type $`A_n` extending the labelling
{lean}`e` of the simple roots. -/
private noncomputable def pinnedIndexEquiv : ι ≃ Fin (n * (n + 1)) :=
  b.indexEquivOfCartanMatrixEq (typeASimplyConnectedBase n) (pinnedSupportEquiv e)
    (cartanMatrix_pinnedSupportEquiv he)

private lemma isPos_pinnedIndexEquiv_iff (i : ι) :
    (typeASimplyConnectedBase n).IsPos (pinnedIndexEquiv he i) ↔ b.IsPos i :=
  b.isPos_indexEquivOfCartanMatrixEq_iff _ _ _ i

private lemma rootCoefficients_pinnedIndexEquiv (i : ι) (k : Fin n) :
    (typeASimplyConnectedBase n).rootCoefficients (pinnedIndexEquiv he i)
      (typeASimpleSupportEquiv n k) = b.rootCoefficients i (e k) := by
  rw [pinnedIndexEquiv, b.rootCoefficients_indexEquivOfCartanMatrixEq, Function.comp_apply]
  simp [pinnedSupportEquiv]

private lemma isPos_pinnedIndexEquiv_symm_iff (j : Fin (n * (n + 1))) :
    (typeASimplyConnectedBase n).IsPos j ↔ (pinnedIndexEquiv he).symm j ∈ posRootsFinset P b := by
  simpa [mem_posRootsFinset, mem_posRoots] using
    isPos_pinnedIndexEquiv_iff he ((pinnedIndexEquiv he).symm j)

/-- The positive roots of a base {lean}`b` of Cartan type $`A_n`, labelled along {lean}`e` by the
intervals of the classical model: the interval $`(i, j)` labels the positive root
$`\alpha_i + \cdots + \alpha_{j-1}`. -/
noncomputable def typeAPosRootEquiv : PositiveInterval (n + 1) ≃ posRootsFinset P b :=
  ((Equiv.subtypeSubtypeEquivSubtype (p := fun q : Fin (n + 1) × Fin (n + 1) ↦ q.1 ≠ q.2)
      (q := fun q ↦ q.1 < q.2) fun h ↦ h.ne).symm.trans
    ((typeAIndexEquiv n).subtypeEquiv fun q ↦ (isPos_typeAIndexEquiv_iff q).symm)).trans
    ((pinnedIndexEquiv he).symm.subtypeEquiv (isPos_pinnedIndexEquiv_symm_iff he))

/-- The root index of an interval is transported back from the pinned type-A datum. -/
private lemma coe_typeAPosRootEquiv (p : PositiveInterval (n + 1)) :
    (typeAPosRootEquiv he p : ι) =
      (pinnedIndexEquiv he).symm (typeAIndexEquiv n ⟨p.val, p.property.ne⟩) := by
  simp only [typeAPosRootEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  exact congrArg (fun q ↦ (pinnedIndexEquiv he).symm (typeAIndexEquiv n q))
    (Subtype.ext (Equiv.subtypeSubtypeEquivSubtype_symm_apply_coe_coe _ p))

private lemma pinnedIndexEquiv_typeAPosRootEquiv (p : PositiveInterval (n + 1)) :
    pinnedIndexEquiv he (typeAPosRootEquiv he p) = typeAIndexEquiv n ⟨p.val, p.property.ne⟩ := by
  rw [coe_typeAPosRootEquiv, Equiv.apply_symm_apply]

/-- The interval column identity in the pinned type-A datum. -/
private lemma rootCoefficients_pinned_interval (p : PositiveInterval (n + 1)) (k : Fin n) :
    (typeASimplyConnectedBase n).rootCoefficients (typeAIndexEquiv n ⟨p.val, p.property.ne⟩)
      (typeASimpleSupportEquiv n k) = intervalMatrix (n + 1) k p := by
  have hl : typeASimpleSupportEquiv n k = ⟨typeASimpleIndex n k, by simp⟩ :=
    Subtype.ext (coe_typeASimpleSupportEquiv k)
  rw [hl, rootCoefficients_typeASimplyConnectedBase, coroot_typeAIndexEquiv, intervalMatrix_apply]
  have hp : p.val.1 < p.val.2 := p.property
  simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc] at hp ⊢
  split_ifs <;> omega

/-- *The positive roots of type $`A_n` are the intervals of simple roots.* The column of
simple-root coefficients of the positive root labelled by the interval $`(i, j)` is the column
$`(i, j)` of the interval matrix: the coefficient of $`\alpha_k` is $`1` for $`i \le k < j` and $`0`
otherwise. -/
@[simp]
theorem rootCoefficients_typeAPosRootEquiv (p : PositiveInterval (n + 1)) (k : Fin n) :
    b.rootCoefficients (typeAPosRootEquiv he p) (e k) = intervalMatrix (n + 1) k p := by
  rw [← rootCoefficients_pinnedIndexEquiv he, pinnedIndexEquiv_typeAPosRootEquiv]
  exact rootCoefficients_pinned_interval p k

/-- The positive root labelled by $`(a, c)` is the sum of the simple roots from $`a` up to
but excluding $`c`. -/
theorem root_typeAPosRootEquiv (p : PositiveInterval (n + 1)) :
    P.root (typeAPosRootEquiv he p) =
      ∑ k : Fin n, if p.val.1.val ≤ k.val ∧ k.val < p.val.2.val then P.root (e k) else 0 := by
  rw [← b.sum_rootCoefficients_smul_root, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rootCoefficients_typeAPosRootEquiv, intervalMatrix_apply]
  split <;> simp

/-- Reversing the simple chain sends the positive root $`e_a - e_b` to
$`e_{n-b} - e_{n-a}` in the interval labelling of {name}`TauCeti.typeAPosRootEquiv`. -/
theorem _root_.RootPairing.Base.indexEquiv_typeAPosRootEquiv_of_rev {σ : P.Aut}
    (hr : ∀ i, σ.indexEquiv (e i) = e i.rev) {a c : Fin (n + 1)} (hac : a < c) :
    σ.indexEquiv (typeAPosRootEquiv he ⟨(a, c), hac⟩) =
      typeAPosRootEquiv he ⟨(c.rev, a.rev), Fin.rev_lt_rev.mpr hac⟩ := by
  apply P.root.injective
  rw [← RootPairing.Hom.root_weightMap_apply, root_typeAPosRootEquiv, root_typeAPosRootEquiv,
    map_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> first | omega | simp [RootPairing.Hom.root_weightMap_apply, hr]

/-- A positive root has interval label {lean}`p` exactly when its simple-root coefficient column is
the interval column of {lean}`p`. -/
theorem typeAPosRootEquiv_symm_apply_eq_iff (i : posRootsFinset P b)
    (p : PositiveInterval (n + 1)) :
    (typeAPosRootEquiv he).symm i = p ↔
      ∀ k, b.rootCoefficients i (e k) = intervalMatrix (n + 1) k p := by
  rw [Equiv.symm_apply_eq]
  constructor
  · rintro rfl
    exact fun k ↦ rootCoefficients_typeAPosRootEquiv he p k
  · intro h
    apply Subtype.ext
    apply b.rootCoefficients_injective
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    exact (h k).trans (rootCoefficients_typeAPosRootEquiv he p k).symm

include he in
/-- *The Kostant partition function of type $`A_n` is the vector partition function of the interval
matrix.* For a base {lean}`b` of a finite reduced crystallographic root pairing whose simple roots,
labelled by {lean}`e`, realize the Cartan matrix $`A_n`, the number of ways of writing
$`\sum_k c_k \alpha_k` as a sum of positive roots is the number of vectors $`d` of natural numbers
with $`\operatorname{intervalMatrix}(n + 1) \cdot d = c`. -/
theorem kostantPartition_eq_vectorPartitionCount_intervalMatrix (c : Fin n → ℤ) :
    kostantPartition P b (∑ k, c k • P.root (e k)) =
      (intervalMatrix (n + 1)).vectorPartitionCount c :=
  kostantPartition_eq_vectorPartitionCount (r := e) (s := typeAPosRootEquiv he)
    (fun k p ↦ (rootCoefficients_typeAPosRootEquiv he p k).symm) c

/-! ### The example of $`A_2` -/

/-- The columns $`(0, 1)`, $`(1, 2)`, $`(0, 2)` of the interval matrix of $`A_2`, which are the
simple roots $`\alpha_0`, $`\alpha_1` and the highest root $`\alpha_0 + \alpha_1`. -/
private def positiveIntervalThreeEquiv : Fin 3 ≃ PositiveInterval 3 where
  toFun := ![⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩]
  invFun p := if p.val = (0, 1) then 0 else if p.val = (1, 2) then 1 else 2
  left_inv := by decide
  right_inv := by decide

private lemma intervalMatrix_three_submatrix :
    (intervalMatrix 3).submatrix id positiveIntervalThreeEquiv = !![1, 0, 1; 0, 1, 1] := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [positiveIntervalThreeEquiv]

/-- *The Kostant partition function of $`A_2`.* In the pinned root datum of type $`A_2`, the element
$`a \alpha_0 + b \alpha_1` is a sum of positive roots in {lean}`min a b + 1` ways when
$`a, b \ge 0`, and in none otherwise: the partitions are
$`(a - z) \alpha_0 + (b - z) \alpha_1 + z (\alpha_0 + \alpha_1)` for $`0 \le z \le \min a b`. -/
theorem kostantPartition_typeASimplyConnectedRootDatum_two (a b : ℤ) :
    kostantPartition (typeASimplyConnectedRootDatum 2) (typeASimplyConnectedBase 2)
      (a • (typeASimplyConnectedRootDatum 2).root (typeASimpleIndex 2 0) +
        b • (typeASimplyConnectedRootDatum 2).root (typeASimpleIndex 2 1)) =
      (min a b + 1).toNat := by
  have h := kostantPartition_eq_vectorPartitionCount_intervalMatrix
    (cartanMatrix_typeASimpleSupportEquiv (n := 2)) ![a, b]
  simp only [Fin.sum_univ_two, coe_typeASimpleSupportEquiv, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [h, ← Matrix.vectorPartitionCount_a2, ← intervalMatrix_three_submatrix,
    Matrix.vectorPartitionCount_submatrix_equiv]

end TauCeti
