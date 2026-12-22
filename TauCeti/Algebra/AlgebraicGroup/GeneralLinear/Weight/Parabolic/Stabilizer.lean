/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Coordinate
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight parabolics of $`\operatorname{GL}_N` as stabilizers of flags

Over a field $`k`, a weight {forward_lean (ns := TauCeti.GeneralLinear)}`fun (w : Fin N → α) => w`
filters the column space $`k^N` by the coordinate subspaces spanned by the standard basis vectors of
weight at least $`r`. The weight parabolic of $`w` is the stabilizer of this filtration as a closed
subgroup scheme of $`\operatorname{GL}_N`: its defining Hopf ideal is the supremum of the stabilizer
Hopf ideals of the filtration steps. In particular it is the largest closed subgroup stabilizing
every step.

For the standard block weight of a label $`J \subseteq \operatorname{Fin}(n)`, the filtration steps
are the subspaces $`k^d` of the standard ascending flag of $`k^{n+1}` whose dimensions $`d = j + 1`
come from the indices $`j \notin J`. Thus the standard parabolic $`P_J` is the scheme-theoretic
stabilizer of the standard partial flag with dimensions $`\{j + 1 \mid j \notin J\}`. The empty
label recovers the upper-triangular subgroup as the stabilizer of the full flag, and the complement
of a single index $`j` gives the stabilizer of the single subspace $`k^{j+1}`, the maximal parabolic
attached to a Grassmannian.

The stabilizers are the native {name}`Submodule.stabilizerHopfIdeal` of the standard representation,
so their points with values in any $`k`-algebra $`A` are the points carrying the scalar extension of
each flag member to $`A` onto itself ({name}`Submodule.stabilizerHopfIdeal_le_ker_iff`).

## Main declarations

All declarations below are in the TauCeti.GeneralLinear namespace.

* {forward (full := TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal_eq_iSup_stabilizerHopfIdeal)}`weightParabolicDefiningHopfIdeal_eq_iSup_stabilizerHopfIdeal`:
  a weight parabolic is the stabilizer of its weight filtration.
* {forward (full := TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal_standardWeight_eq_iSup_stabilizerHopfIdeal_flag)}`weightParabolicDefiningHopfIdeal_standardWeight_eq_iSup_stabilizerHopfIdeal_flag`:
  the standard parabolic $`P_J` is the stabilizer of the standard partial flag with dimensions
  $`\{j + 1 \mid j \notin J\}`.
* {forward (full := TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal_eq_iSup_stabilizerHopfIdeal_flag)}`UpperTriangular.definingHopfIdeal_eq_iSup_stabilizerHopfIdeal_flag`:
  the upper-triangular subgroup is the stabilizer of the standard full flag.
* {forward (full := TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal_standardWeight_compl_singleton)}`weightParabolicDefiningHopfIdeal_standardWeight_compl_singleton`:
  the maximal standard parabolic omitting $`j` is the stabilizer of the single subspace $`k^{j+1}`.
* {forward (full := TauCeti.GeneralLinear.stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero)}`stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero`:
  the stabilizer of the line $`k e_0` of $`k^{n+2}` is the standard parabolic $`P_{\{0\}^c}`.
* {forward (full := TauCeti.GeneralLinear.UpperTriangular.stabilizerHopfIdeal_span_single_eq_definingHopfIdeal)}`UpperTriangular.stabilizerHopfIdeal_span_single_eq_definingHopfIdeal`:
  the upper-triangular subgroup of $`\operatorname{GL}_2` is the stabilizer of the line $`k e_0`.

## References

* J. E. Humphreys, _Linear Algebraic Groups_, §30.1 (standard parabolics).
* J. S. Milne, _Algebraic Groups_ (2017), Chapters 4 and 10 (stabilizers of subspaces).
-/

public section

open Module

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] {N : ℕ} {α : Type*} [LinearOrder α]

attribute [local instance] standardComodule

/-- The ideal of a weight parabolic is the supremum of the stabilizer ideals of a family of
coordinate subspaces, as soon as the family separates exactly the pairs of indices forbidden by
the weight. -/
private theorem weightParabolicDefiningHopfIdeal_toIdeal_eq_iSup {T : Type*} (w : Fin N → α)
    (S : T → Set (Fin N)) (hS : ∀ i j, w i < w j ↔ ∃ t, i ∉ S t ∧ j ∈ S t) :
    (weightParabolicDefiningHopfIdeal k w).toIdeal =
      ⨆ t, ((Submodule.span k (Pi.basisFun k (Fin N) '' S t)).stabilizerHopfIdeal
        (coordinateHopfAlgebra k N)).toIdeal := by
  apply le_antisymm
  · rw [weightParabolicDefiningHopfIdeal_toIdeal, Ideal.span_le]
    intro x hx
    obtain ⟨i, j, hij, rfl⟩ := (mem_weightParabolicRelationSet_iff k w x).mp hx
    obtain ⟨t, hi, hj⟩ := (hS i j).mp hij
    refine Submodule.mem_iSup_of_mem t (HopfIdeal.mem_toIdeal.mpr ?_)
    have hmem := ((Pi.basisFun k (Fin N)).stabilizerHopfIdeal_span_image_le_iff
      (H := coordinateHopfAlgebra k N) (S t) _).mp le_rfl i hi j hj
    rwa [coefficientMatrix_basisFun, genericMatrix_apply] at hmem
  · refine iSup_le fun t ↦ ?_
    rw [HopfIdeal.toIdeal_le_toIdeal, Basis.stabilizerHopfIdeal_span_image_le_iff,
      coefficientMatrix_basisFun]
    intro i hi j hj
    rw [genericMatrix_apply, ← HopfIdeal.mem_toIdeal, weightParabolicDefiningHopfIdeal_toIdeal]
    exact Ideal.subset_span (X_mem_weightParabolicRelationSet k w ((hS i j).mpr ⟨t, hi, hj⟩))

/-- *A weight parabolic is the stabilizer of its weight filtration.* The closed subgroup of
$`\operatorname{GL}_N` cut out by the weight parabolic of {lean}`w` is the scheme-theoretic
stabilizer of the coordinate subspaces spanned by the standard basis vectors of weight at least
$`r`, for all $`r`. -/
theorem weightParabolicDefiningHopfIdeal_eq_iSup_stabilizerHopfIdeal (w : Fin N → α) :
    weightParabolicDefiningHopfIdeal k w =
      ⨆ r, (Submodule.span k (Pi.basisFun k (Fin N) '' {i | r ≤ w i})).stabilizerHopfIdeal
        (coordinateHopfAlgebra k N) := by
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal, HopfIdeal.iSup_toIdeal,
    weightParabolicDefiningHopfIdeal_toIdeal_eq_iSup k w (fun r ↦ {i | r ≤ w i}) fun i j ↦
      ⟨fun h ↦ ⟨w j, h.not_ge, le_rfl⟩,
        fun ⟨_, hi, hj⟩ ↦ (not_le.mp hi).trans_le hj⟩]

variable {n : ℕ}

/-- *The standard parabolic $`P_J` is the stabilizer of a partial flag.* The standard block
parabolic of $`\operatorname{GL}_{n+1}` with Levi label {lean}`J` is the scheme-theoretic stabilizer
of the subspaces $`k^{j+1}` of the standard ascending flag of $`k^{n+1}` for $`j \notin J`. -/
theorem weightParabolicDefiningHopfIdeal_standardWeight_eq_iSup_stabilizerHopfIdeal_flag
    (J : Finset (Fin n)) :
    weightParabolicDefiningHopfIdeal k (standardWeight J) =
      ⨆ (j : Fin n) (_ : j ∉ J),
        ((Pi.basisFun k (Fin (n + 1))).flag j.succ.castSucc).stabilizerHopfIdeal
          (coordinateHopfAlgebra k (n + 1)) := by
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal]
  simp only [HopfIdeal.iSup_toIdeal, Basis.flag]
  rw [iSup_subtype', weightParabolicDefiningHopfIdeal_toIdeal_eq_iSup k _
    (fun t : {j : Fin n // j ∉ J} ↦ {i | i.castSucc < t.val.succ.castSucc}) fun i j ↦ ?_]
  rw [standardWeight_lt_iff]
  constructor
  · rintro ⟨a, hja, hai, ha⟩
    exact ⟨⟨a, ha⟩, by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
  · rintro ⟨⟨a, ha⟩, hi, hj⟩
    simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hi hj
    exact ⟨a, by omega, by omega, ha⟩

/-- *The upper-triangular subgroup is the stabilizer of the standard full flag.* -/
theorem UpperTriangular.definingHopfIdeal_eq_iSup_stabilizerHopfIdeal_flag :
    UpperTriangular.definingHopfIdeal k (n + 1) =
      ⨆ j : Fin n, ((Pi.basisFun k (Fin (n + 1))).flag j.succ.castSucc).stabilizerHopfIdeal
        (GeneralLinear.coordinateHopfAlgebra k (n + 1)) := by
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← weightParabolicDefiningHopfIdeal_standardWeight_empty,
    weightParabolicDefiningHopfIdeal_standardWeight_eq_iSup_stabilizerHopfIdeal_flag,
    ← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal]
  simp only [HopfIdeal.iSup_toIdeal, Finset.notMem_empty, not_false_eq_true, iSup_pos]

/-- *Maximal standard parabolics are stabilizers of single subspaces.* The standard parabolic
whose Levi label omits only {lean}`j` is the stabilizer of the coordinate subspace $`k^{j+1}`, the
point of the Grassmannian of $`(j+1)`-planes fixed by the upper-triangular subgroup. -/
theorem weightParabolicDefiningHopfIdeal_standardWeight_compl_singleton (j : Fin n) :
    weightParabolicDefiningHopfIdeal k (standardWeight ({j}ᶜ : Finset (Fin n))) =
      ((Pi.basisFun k (Fin (n + 1))).flag j.succ.castSucc).stabilizerHopfIdeal
        (coordinateHopfAlgebra k (n + 1)) := by
  refine HopfIdeal.ext fun x ↦ ?_
  rw [weightParabolicDefiningHopfIdeal_standardWeight_eq_iSup_stabilizerHopfIdeal_flag,
    ← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal]
  simp only [HopfIdeal.iSup_toIdeal, Finset.mem_compl, Finset.mem_singleton, not_not,
    iSup_iSup_eq_left]


variable {n : ℕ} in
/-- *The line $`k e_0` has stabilizer $`P_{\{0\}^c}`.* The scheme-theoretic stabilizer of the line
spanned by the first standard basis vector of $`k^{n+2}` is the maximal standard parabolic of
$`\operatorname{GL}_{n+2}` whose Levi label omits only the first simple reflection. -/
theorem
    stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero :
    (k ∙ (Pi.single 0 1 : Fin (n + 2) → k)).stabilizerHopfIdeal
        (coordinateHopfAlgebra k (n + 2)) =
      weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1)))) := by
  -- The flag member of index `0.succ.castSucc = 1` is the line `k e₀`.
  have hidx : ((0 : Fin (n + 1)).succ.castSucc : Fin (n + 3)) = (0 : Fin (n + 2)).succ :=
    Fin.ext (by simp)
  rw [weightParabolicDefiningHopfIdeal_standardWeight_compl_singleton, hidx, Basis.flag_succ]
  simp

/-- *The upper-triangular subgroup of $`\operatorname{GL}_2` is the stabilizer of a line.* The
upper-triangular subgroup $`B` of $`\operatorname{GL}_2` is the scheme-theoretic stabilizer of the
line $`k e_0` of the standard representation $`k^2`. -/
theorem UpperTriangular.stabilizerHopfIdeal_span_single_eq_definingHopfIdeal :
    (k ∙ (Pi.single 0 1 : Fin 2 → k)).stabilizerHopfIdeal
        (GeneralLinear.coordinateHopfAlgebra k 2) =
      UpperTriangular.definingHopfIdeal k 2 := by
  -- For `GL₂` the Levi label `{0}ᶜ ⊆ Fin 1` is empty.
  have hJ : ({0}ᶜ : Finset (Fin 1)) = ∅ := by
    rw [Finset.singleton_eq_univ, Finset.compl_univ]
  rw [stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero,
    hJ, weightParabolicDefiningHopfIdeal_standardWeight_empty]

end TauCeti.GeneralLinear
