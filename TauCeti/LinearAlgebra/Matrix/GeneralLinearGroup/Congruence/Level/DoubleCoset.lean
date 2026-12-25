/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.GroupTheory.DoubleCoset.RightCoset
import scripts.DocRoles

set_option doc.verso true

/-!
# Right coset decompositions of the double coset of $`\operatorname{diag}(\pi, 1)`

Let $`R` be a commutative ring, $`K` a commutative $`R`-algebra into which $`R` injects, and
$`\varpi \in R` an element whose image $`\pi` in $`K` is a unit: for instance the valuation ring of
a nonarchimedean local field, a uniformizer, and the fraction field. Inside
$`\operatorname{GL}_2(K)` consider the images of the congruence levels $`K_0(\rho)` and $`K_1(\rho)`
of $`\operatorname{GL}_2(R)` ({name}`TauCeti.GL2K0`, {name}`TauCeti.GL2K1`) for $`\rho \in R`, and
the element $`\eta = \operatorname{diag}(\pi, 1)`. This file computes the right cosets $`U x` making
up the double coset $`U \eta U` for these levels $`U`. They index the Hecke operators that act on
the right on forms of level $`U`, $`\varphi \mapsto \sum \varphi \mid x`: here the operator $`U_v`
at the levels $`K_0(\varpi^t)` and $`K_1(\varpi^t)` with $`t \ge 1`. The operator $`T_v` at the
maximal level $`\operatorname{GL}_2(R)` uses the same representatives and is in
{module -checked}`TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets`.

The representatives are the lower triangular matrices
$`x_c = \begin{pmatrix} \pi & 0 \\ c & 1 \end{pmatrix} = \eta \begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}`
({forward}`TauCeti.lowerTriRep`). The computation rests on conjugation by $`\eta`: for
$`w \in \operatorname{GL}_2(R)`, the matrix $`\eta w \eta^{-1}` has entries
$`w_{00}, \varpi w_{01}, w_{10} / \varpi, w_{11}`, so it lies in $`K_0(I)` exactly when
$`w_{10} \in \varpi I` ({forward}`TauCeti.diagGL_mul_map_mul_inv_mem_map_GL2K0_iff`). In particular
$`U \cap \eta^{-1} U \eta` is cut out by $`w_{10} \in \varpi \rho R`.

If $`\varpi \mid \rho` and the residues modulo $`\varpi` of a family $`\alpha i` enumerate
$`R / \varpi`, then $`U \eta U` is the disjoint union of the right cosets $`U x_{\rho \alpha i}`,
for $`U` the image of $`K_0(\rho)`
({forward}`TauCeti.GL2K0.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep`,
{forward}`TauCeti.GL2K0.pairwise_disjoint_rightCoset_lowerTriRep`) and for $`U` the image of
$`K_1(\rho)` (the same names in {name}`TauCeti.GL2K1`). Covering needs only that every residue
occurs, and disjointness only that residues are distinct and $`\rho` is a nonzerodivisor; any
section of $`R \to R / \varpi` may be used. Over a local field with residue field of $`q` elements
and $`\rho = \varpi^t`, $`t \ge 1`, these are the $`q` cosets
$`U \begin{pmatrix} \pi & 0 \\ \varpi^t \alpha & 1 \end{pmatrix}`, whereas the $`T_v` double coset
at $`\operatorname{GL}_2(R)` has $`q + 1` cosets, so $`U_v` is not the specialisation of $`T_v` to a
deeper level.

The central element $`\pi` normalizes every level, so its double coset is the single coset $`U \pi`
({name (scope := "TauCeti.GroupTheory.DoubleCoset.Normalizer")}`DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer`).

## References

* D. Jacobs, _Slopes of compact Hecke operators_, PhD thesis, Imperial College London (2003),
  §1.6, for the operator $`U_p` as a sum over right coset representatives, over $`\mathbb{Q}`.
* F. Diamond and J. Shurman, _A First Course in Modular Forms_, GTM 228, §5.2, for the
  decomposition of $`\Gamma \operatorname{diag}(1, p) \Gamma` into right cosets.
-/

public section

open Function Matrix MulOpposite DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-! ### The representatives -/

/-- The lower triangular matrix {forward_lean}`!![π, 0; c, 1]` of $`\operatorname{GL}_2(K)`, for a
unit {lean}`π` of {lean}`K` and $`c \in R`, written as
$`\operatorname{diag}(\pi, 1) \begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}`. With
$`c = \varpi^t \alpha` for $`\alpha` running over representatives of the residues modulo $`\varpi`,
these are the right coset representatives of the double coset of $`\operatorname{diag}(\pi, 1)` at
the levels $`K_0(\varpi^t)` and $`K_1(\varpi^t)`. -/
def lowerTriRep (π : Kˣ) (c : R) : GL (Fin 2) K :=
  GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K)
    (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) c)

/-- {lean}`TauCeti.lowerTriRep π c` is
$`\operatorname{diag}(\pi, 1) \begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}`. -/
theorem lowerTriRep_def (π : Kˣ) (c : R) :
    lowerTriRep π c = GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K)
      (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) c) :=
  (rfl)

/-- The matrix of {lean}`TauCeti.lowerTriRep π c` is {forward_lean}`!![π, 0; c, 1]`. -/
@[simp]
theorem coe_lowerTriRep (π : Kˣ) (c : R) :
    (lowerTriRep π c : Matrix (Fin 2) (Fin 2) K) = !![(π : K), 0; algebraMap R K c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerTriRep_def, Matrix.mul_apply, Fin.sum_univ_two, -coe_transvectionUnit,
      coe_transvectionUnit_eq_one_add_single]

/-- Two representatives differ by the conjugate under $`\operatorname{diag}(\pi, 1)` of a lower
unipotent matrix:
$`x_c x_{c'}^{-1} = \operatorname{diag}(\pi, 1) \begin{pmatrix} 1 & 0 \\ c - c' & 1 \end{pmatrix} \operatorname{diag}(\pi, 1)^{-1}`.
-/
theorem lowerTriRep_mul_inv_lowerTriRep (π : Kˣ) (c c' : R) :
    lowerTriRep π c * (lowerTriRep π c')⁻¹ =
      GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K)
        (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (c - c')) *
            (GeneralLinearGroup.diagonal ![π, 1])⁻¹ := by
  rw [lowerTriRep_def, lowerTriRep_def, _root_.mul_inv_rev, ← map_inv, transvectionUnit_inv,
    sub_eq_add_neg, transvectionUnit_add, map_mul]
  simp only [mul_assoc]

/-- Dividing $`\operatorname{diag}(\pi, 1) w` on the right by a representative $`x_c` gives a
conjugate by $`\operatorname{diag}(\pi, 1)`:
$`\operatorname{diag}(\pi, 1) w x_c^{-1} = \operatorname{diag}(\pi, 1) \left(w \begin{pmatrix} 1 & 0 \\ -c & 1 \end{pmatrix}\right) \operatorname{diag}(\pi, 1)^{-1}`.
-/
theorem diagGL_mul_map_mul_inv_lowerTriRep (π : Kˣ) (c : R) (w : GL (Fin 2) R) :
    GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w *
        (lowerTriRep π c)⁻¹ =
      GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K)
        (w * transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (-c)) *
            (GeneralLinearGroup.diagonal ![π, 1])⁻¹ := by
  rw [lowerTriRep_def, _root_.mul_inv_rev, ← map_inv, transvectionUnit_inv, ← mul_assoc,
    mul_assoc _ (GeneralLinearGroup.map _ w), ← map_mul]

/-! ### Conjugation by $`\operatorname{diag}(\pi, 1)` -/

variable [FaithfulSMul R K] {ϖ : R} {π : Kˣ}

/-- *Conjugating an integral matrix by $`\operatorname{diag}(\pi, 1)`.* For
$`w, w' \in \operatorname{GL}_2(R)`, the image of {lean}`w'` in $`\operatorname{GL}_2(K)` is
$`\operatorname{diag}(\pi, 1) w \operatorname{diag}(\pi, 1)^{-1}` exactly when {lean}`w'` has
entries $`w_{00}, \varpi w_{01}, w_{10} / \varpi, w_{11}`. -/
theorem map_eq_diagGL_mul_map_mul_inv_iff (hπ : algebraMap R K ϖ = π)
    {w w' : GL (Fin 2) R} :
    GeneralLinearGroup.map (algebraMap R K) w' =
        GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w *
            (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ↔
      (w' : Matrix (Fin 2) (Fin 2) R) 0 0 = (w : Matrix (Fin 2) (Fin 2) R) 0 0 ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 0 1 = ϖ * (w : Matrix (Fin 2) (Fin 2) R) 0 1 ∧
      ϖ * (w' : Matrix (Fin 2) (Fin 2) R) 1 0 = (w : Matrix (Fin 2) (Fin 2) R) 1 0 ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 1 1 = (w : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  rw [GeneralLinearGroup.ext_iff]
  have hconj (a : K) : (π : K) * a * ((π⁻¹ : Kˣ) : K) = a := by
    rw [mul_comm (π : K), Units.mul_inv_cancel_right]
  have h10 (a b : R) : algebraMap R K a = algebraMap R K b * ((π⁻¹ : Kˣ) : K) ↔ ϖ * a = b := by
    rw [Units.eq_mul_inv_iff_mul_eq, mul_comm, ← hπ, ← map_mul, hinj.eq_iff]
  simp only [Fin.forall_fin_two, diagGL_mul_mul_inv_apply, GeneralLinearGroup.map_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, inv_one, one_mul, mul_one, hconj]
  simp only [h10, ← hπ, ← map_mul, hinj.eq_iff, and_assoc]

/-- If $`\varpi c` is the lower left entry of $`w \in \operatorname{GL}_2(R)`, then
$`\operatorname{diag}(\pi, 1) w \operatorname{diag}(\pi, 1)^{-1}` is the image of a matrix of
$`\operatorname{GL}_2(R)` with lower row $`(c, w_{11})`. -/
private theorem exists_map_eq_diagGL_mul_map_mul_inv (hπ : algebraMap R K ϖ = π) {w : GL (Fin 2) R}
    {c : R} (hc : ϖ * c = (w : Matrix (Fin 2) (Fin 2) R) 1 0) :
    ∃ w' : GL (Fin 2) R, GeneralLinearGroup.map (algebraMap R K) w' =
        GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w *
            (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 1 0 = c ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 1 1 = (w : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  set A := (w : Matrix (Fin 2) (Fin 2) R)
  have hdet : (!![A 0 0, ϖ * A 0 1; c, A 1 1] : Matrix (Fin 2) (Fin 2) R).det = A.det := by
    rw [Matrix.det_fin_two_of, Matrix.det_fin_two, ← hc]
    ring
  refine ⟨GeneralLinearGroup.mk'' !![A 0 0, ϖ * A 0 1; c, A 1 1]
    (by rw [hdet]; exact isUnits_det_units w), ?_, rfl, rfl⟩
  exact (map_eq_diagGL_mul_map_mul_inv_iff hπ).mpr ⟨rfl, rfl, hc, rfl⟩

/-- *Conjugation into $`K_0(I)`.* For $`w \in \operatorname{GL}_2(R)`, the conjugate
$`\operatorname{diag}(\pi, 1) w \operatorname{diag}(\pi, 1)^{-1}` lies in the image of $`K_0(I)` in
$`\operatorname{GL}_2(K)` exactly when the lower left entry of {lean}`w` lies in $`\varpi I`. -/
theorem diagGL_mul_map_mul_inv_mem_map_GL2K0_iff (hπ : algebraMap R K ϖ = π) (I : Ideal R)
    (w : GL (Fin 2) R) :
    GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w *
        (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ∈
        (GL2K0 I).map (GeneralLinearGroup.map (algebraMap R K)) ↔
      (w : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * I := by
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨w', hw', h⟩
    exact ⟨_, GL2K0.mem_iff.mp hw', ((map_eq_diagGL_mul_map_mul_inv_iff hπ).mp h).2.2.1⟩
  · rintro ⟨c, hc, h10⟩
    obtain ⟨w', h, h'10, -⟩ := exists_map_eq_diagGL_mul_map_mul_inv hπ h10
    exact ⟨w', GL2K0.mem_iff.mpr (h'10 ▸ hc), h⟩

/-- *Conjugation into $`K_1(I)`.* For $`w \in \operatorname{GL}_2(R)`, the conjugate
$`\operatorname{diag}(\pi, 1) w \operatorname{diag}(\pi, 1)^{-1}` lies in the image of $`K_1(I)` in
$`\operatorname{GL}_2(K)` exactly when the lower left entry of {lean}`w` lies in $`\varpi I` and its
lower right entry is $`1` modulo {lean}`I`. -/
theorem diagGL_mul_map_mul_inv_mem_map_GL2K1_iff (hπ : algebraMap R K ϖ = π) (I : Ideal R)
    (w : GL (Fin 2) R) :
    GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w *
        (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ∈
        (GL2K1 I).map (GeneralLinearGroup.map (algebraMap R K)) ↔
      (w : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * I ∧
        (w : Matrix (Fin 2) (Fin 2) R) 1 1 - 1 ∈ I := by
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨w', hw', h⟩
    obtain ⟨-, -, h10, h11⟩ := (map_eq_diagGL_mul_map_mul_inv_iff hπ).mp h
    exact ⟨⟨_, (GL2K1.mem_iff.mp hw').1, h10⟩, h11 ▸ (GL2K1.mem_iff.mp hw').2⟩
  · rintro ⟨⟨c, hc, h10⟩, h11⟩
    obtain ⟨w', h, h'10, h'11⟩ := exists_map_eq_diagGL_mul_map_mul_inv hπ h10
    exact ⟨w', GL2K1.mem_iff.mpr ⟨h'10 ▸ hc, h'11 ▸ h11⟩, h⟩

/-! ### The operator $`U_v` at the levels $`K_0(\rho)` and $`K_1(\rho)` -/

variable {ι : Type*} {ρ : R} {α : ι → R}

/-- If the lower right entry of $`w \in \operatorname{GL}_2(R)` is a unit modulo {lean}`ϖ` and its
lower left entry is $`r \rho`, then for some $`i` the matrix
$`w \begin{pmatrix} 1 & 0 \\ \rho \alpha i & 1 \end{pmatrix}^{-1}` has lower left entry in
$`\varpi \rho R`: take $`\alpha i \equiv r / w_{11}` modulo {lean}`ϖ`. -/
theorem exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit
    (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) {w : GL (Fin 2) R}
    {r : R} (hr : r * ρ = (w : Matrix (Fin 2) (Fin 2) R) 1 0)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) ((w : Matrix (Fin 2) (Fin 2) R) 1 1))) :
    ∃ i, ((w * transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (-(ρ * α i)) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * Ideal.span {ρ} := by
  set mk := Ideal.Quotient.mk (Ideal.span {ϖ})
  obtain ⟨i, hi⟩ := hα (mk r * ↑hu.unit⁻¹)
  have hs : mk (r - (w : Matrix (Fin 2) (Fin 2) R) 1 1 * α i) = 0 := by
    simp only [map_sub, map_mul, hi]
    rw [mul_left_comm, IsUnit.mul_val_inv, mul_one, sub_self]
  obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hs
  refine ⟨i, Ideal.mem_span_singleton_mul.mpr ⟨ρ * s, Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self ρ), ?_⟩⟩
  simp only [coe_mul_transvectionUnit_apply, ↓reduceIte]
  linear_combination hr - ρ * hs

/-- On $`K_0(\rho)` with $`\varpi \mid \rho` the lower right entry is a unit modulo {lean}`ϖ`, so
{name}`exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit` applies. -/
private theorem exists_lowerLeft_mul_transvectionUnit_mem (hρ : ϖ ∣ ρ)
    (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) {w : GL (Fin 2) R}
    (hw : w ∈ GL2K0 (Ideal.span {ρ})) :
    ∃ i, ((w * transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (-(ρ * α i)) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * Ideal.span {ρ} := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (GL2K0.mem_iff.mp hw)
  refine exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit hα hr ?_
  -- the lower right entry is a unit modulo `ϖ`, because the lower left entry vanishes there
  have hdet := (isUnits_det_units w).map (Ideal.Quotient.mk (Ideal.span {ϖ}))
  have hc : Ideal.Quotient.mk (Ideal.span {ϖ}) ((w : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (by rw [← hr]; exact dvd_mul_of_dvd_right hρ r)
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, hc, mul_zero, sub_zero] at hdet
  exact isUnit_of_mul_isUnit_right hdet

/-- *The right cosets of the $`U_v` double coset at level $`K_0(\rho)`.* If $`\varpi \mid \rho` and
every residue modulo {lean}`ϖ` is the residue of some $`\alpha i`, then for $`U` the image of
$`K_0(\rho)` in $`\operatorname{GL}_2(K)`, the double coset $`U \operatorname{diag}(\pi, 1) U` is
the union of the right cosets $`U \begin{pmatrix} \pi & 0 \\ \rho \alpha i & 1 \end{pmatrix}`. -/
theorem GL2K0.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ϖ ∣ ρ) (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    doubleCoset (GeneralLinearGroup.diagonal ![π, 1])
        ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K))
        ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K))) =
      ⋃ i, op (lowerTriRep π (ρ * α i)) •
        ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K)) := by
  refine doubleCoset_eq_iUnion_rightCosets_of_forall_exists _ _ _ _ ?_ (fun i ↦
    mem_doubleCoset.mpr ⟨1, Subgroup.one_mem _, _,
      ⟨transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (ρ * α i), GL2K0.mem_iff.mpr ?_, rfl⟩,
      by rw [one_mul, lowerTriRep_def]⟩)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := exists_lowerLeft_mul_transvectionUnit_mem hρ hα hw
    refine ⟨i, _, ?_, (inv_mul_cancel_right _ _).symm⟩
    rw [diagGL_mul_map_mul_inv_lowerTriRep]
    exact (diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ _ _).mpr hi
  · simpa using Ideal.mul_mem_right (α i) _ (Ideal.mem_span_singleton_self ρ)

/-- *The right cosets of the $`U_v` double coset at level $`K_0(\rho)` are distinct.* If {lean}`ρ`
is a nonzerodivisor and the {lean}`α i` have distinct residues modulo {lean}`ϖ`, then for $`U` the
image of $`K_0(\rho)` in $`\operatorname{GL}_2(K)` the right cosets
$`U \begin{pmatrix} \pi & 0 \\ \rho \alpha i & 1 \end{pmatrix}` are pairwise disjoint. -/
theorem GL2K0.pairwise_disjoint_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ρ ∈ nonZeroDivisors R)
    (hα : Injective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    Pairwise (Disjoint on fun i ↦ op (lowerTriRep π (ρ * α i)) •
      ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
        Set (GL (Fin 2) K))) := by
  refine Subgroup.pairwise_disjoint_rightCoset _ fun i j hij ↦ hα ?_
  rw [lowerTriRep_mul_inv_lowerTriRep, diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ,
    coe_transvectionUnit_apply_same, Ideal.mem_span_singleton_mul] at hij
  obtain ⟨_, hc, h⟩ := hij
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩)
  refine (sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hρ).mp ?_)).symm
  linear_combination -h

/-- *The right cosets of the $`U_v` double coset at level $`K_1(\rho)`.* If $`\varpi \mid \rho` and
every residue modulo {lean}`ϖ` is the residue of some $`\alpha i`, then for $`U` the image of
$`K_1(\rho)` in $`\operatorname{GL}_2(K)`, the double coset $`U \operatorname{diag}(\pi, 1) U` is
the union of the right cosets $`U \begin{pmatrix} \pi & 0 \\ \rho \alpha i & 1 \end{pmatrix}`. -/
theorem GL2K1.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ϖ ∣ ρ) (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    doubleCoset (GeneralLinearGroup.diagonal ![π, 1])
        ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K))
        ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K))) =
      ⋃ i, op (lowerTriRep π (ρ * α i)) •
        ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K)) := by
  refine doubleCoset_eq_iUnion_rightCosets_of_forall_exists _ _ _ _ ?_ (fun i ↦
    mem_doubleCoset.mpr ⟨1, Subgroup.one_mem _, _,
      ⟨transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (ρ * α i), GL2K1.mem_iff.mpr ⟨?_, ?_⟩,
        rfl⟩, by rw [one_mul, lowerTriRep_def]⟩)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := exists_lowerLeft_mul_transvectionUnit_mem hρ hα (GL2K1.le_GL2K0 _ hw)
    refine ⟨i, _, ?_, (inv_mul_cancel_right _ _).symm⟩
    rw [diagGL_mul_map_mul_inv_lowerTriRep]
    refine (diagGL_mul_map_mul_inv_mem_map_GL2K1_iff hπ _ _).mpr ⟨hi, ?_⟩
    simpa [coe_mul_transvectionUnit_apply] using (GL2K1.mem_iff.mp hw).2
  · simpa using Ideal.mul_mem_right (α i) _ (Ideal.mem_span_singleton_self ρ)
  · rw [← one_mul (transvectionUnit _ _), coe_mul_transvectionUnit_apply]
    simp

/-- *The right cosets of the $`U_v` double coset at level $`K_1(\rho)` are distinct.* If {lean}`ρ`
is a nonzerodivisor and the {lean}`α i` have distinct residues modulo {lean}`ϖ`, then for $`U` the
image of $`K_1(\rho)` in $`\operatorname{GL}_2(K)` the right cosets
$`U \begin{pmatrix} \pi & 0 \\ \rho \alpha i & 1 \end{pmatrix}` are pairwise disjoint. -/
theorem GL2K1.pairwise_disjoint_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ρ ∈ nonZeroDivisors R)
    (hα : Injective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    Pairwise (Disjoint on fun i ↦ op (lowerTriRep π (ρ * α i)) •
      ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
        Set (GL (Fin 2) K))) := fun _ _ hij ↦
  (GL2K0.pairwise_disjoint_rightCoset_lowerTriRep hπ hρ hα hij).mono
    (Set.smul_set_mono (Subgroup.map_mono (GL2K1.le_GL2K0 _)))
    (Set.smul_set_mono (Subgroup.map_mono (GL2K1.le_GL2K0 _)))

end TauCeti
