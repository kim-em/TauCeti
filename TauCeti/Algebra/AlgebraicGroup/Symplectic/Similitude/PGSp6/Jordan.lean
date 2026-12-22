/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import scripts.DocRoles

set_option doc.verso true

/-!
# The fifteen-dimensional Jordan model of $`\operatorname{PGSp}_6`

Let $`V = F^6` with basis $`e_1, \ldots, e_6`. The exterior square $`\wedge^2 V` is
fifteen-dimensional, and its elements are the alternating $`6 \times 6` matrices, with
$`x_{ij} = e_i \land e_j` the matrix with entry $`1` at $`(i, j)` and $`-1` at $`(j, i)`. The
Pfaffian is a cubic form on $`\wedge^2 V`, and with the unit $`e = x_{16} + x_{25} + x_{34}` Gan and
Savin use $`\wedge^2 V` as a model of the cubic Jordan algebra of $`3 \times 3` hermitian matrices
over the split quaternions, through which $`\operatorname{PGSp}_6` sits inside the exceptional group
of type $`E_7` attached to that Jordan algebra. This file sets up the Jordan model and identifies
the stabilizer of the unit among the isometries of the Pfaffian.

The unit is the antidiagonal symplectic form {lean}`TauCeti.JAntidiag 3`
({forward}`TauCeti.PGSp6.jordanDiagonal_one_one_one`). The Pfaffian is normalized at the unit,
$`\operatorname{Pf}(e) = 1` ({forward}`TauCeti.PGSp6.pfaffian_JAntidiag_three`), and more generally
$`\operatorname{Pf}(a x_{16} + b x_{25} + c x_{34}) = a b c`
({forward}`TauCeti.PGSp6.pfaffian_jordanDiagonal`); for instance the diagonal element with
coordinates $`(1, 2, 3)` has Pfaffian $`6`.

The group $`\operatorname{GL}_6 \times \mathbb{G}_m` acts on $`6 \times 6` matrices by the twisted
exterior-square action $`(h, r) \cdot x = r^{-1} (h x h^T)` ({forward}`TauCeti.PGSp6.jordanRep`),
preserving the alternating ones, which form the subrepresentation $`\wedge^2 V \otimes \nu^{-1}`
({forward}`TauCeti.PGSp6.jordanSubrep`) for the character $`\nu (h, r) = r`. Since
$`\operatorname{Pf}(B A B^T) = \det B \operatorname{Pf} A`
({name}`Matrix.pfaffian_mul_mul_transpose`), the action of $`(h, r)` multiplies the Pfaffian by
$`r^{-3} \det h` ({forward}`TauCeti.PGSp6.pfaffian_jordanRep`). Hence:

* the pairs whose action preserves the Pfaffian are those with $`\det h = r^3`, the subgroup
  {forward}`TauCeti.PGSp6.jordanStructureGroup`; its elements $`(h, 1)` are the matrices of
  determinant one ({forward}`TauCeti.PGSp6.mk_one_mem_jordanStructureGroup_iff`), and $`-1` acts
  trivially, so $`\operatorname{SL}_6` acts through $`\operatorname{SL}_6 / \mu_2`, the reduced
  structure group of the cubic form;
* the pairs fixing the unit $`e` are the similitudes $`h e h^T = r e` of the symplectic form $`e`,
  which pairs $`e_1, e_2, e_3` with $`e_6, e_5, e_4`
  ({forward}`TauCeti.PGSp6.jordanRep_JAntidiag_three_eq_iff`); they satisfy $`\det h = r^3`
  ({forward}`TauCeti.PGSp6.det_eq_pow_three_of_mem_pointsSubgroup`), so they lie in the structure
  group ({forward}`TauCeti.PGSp6.pointsSubgroup_le_jordanStructureGroup`);
* the twist makes the central pairs $`(z, z^2)` act trivially
  ({forward}`TauCeti.PGSp6.jordanRep_scalar`), and they form the kernel of the action on
  $`\wedge^2 V \otimes \nu^{-1}` ({forward}`TauCeti.PGSp6.ker_toRepresentation_jordanSubrep`), so
  the similitude group $`\operatorname{GSp}_6` acts on $`\wedge^2 V` through its quotient by the
  central pairs, and faithfully on that quotient: this is the action of $`\operatorname{PGSp}_6`.

The similitude group is {name}`TauCeti.ConstantFormSimilitude.pointsSubgroup` for the form $`e`.

## Main declarations

* {forward}`TauCeti.PGSp6.jordanDiagonal`: the diagonal elements; the unit is
  {lean}`TauCeti.JAntidiag 3`.
* {forward}`TauCeti.PGSp6.jordanRep`: the twisted exterior-square action of
  $`\operatorname{GL}_6 \times \mathbb{G}_m` on matrices, and {forward}`TauCeti.PGSp6.jordanSubrep`:
  its subrepresentation $`\wedge^2 F^6 \otimes \nu^{-1}` on alternating matrices.
* {forward}`TauCeti.PGSp6.jordanStructureGroup`: the pairs with $`\det h = r^3`, characterized by
  {forward}`TauCeti.PGSp6.mem_jordanStructureGroup_iff_forall_pfaffian` as the pairs preserving the
  Pfaffian.

## Main results

* {forward}`TauCeti.PGSp6.pfaffian_jordanRep`: the action of $`(h, r)` multiplies the Pfaffian by
  $`r^{-3} \det h`.
* {forward}`TauCeti.PGSp6.jordanRep_JAntidiag_three_eq_iff`: the stabilizer of the unit is the
  similitude group of $`e`, which lies in the structure group
  ({forward}`TauCeti.PGSp6.pointsSubgroup_le_jordanStructureGroup`).
* {forward}`TauCeti.PGSp6.ker_toRepresentation_jordanSubrep`: the kernel of the action on
  $`\wedge^2 F^6 \otimes \nu^{-1}` is the group of central pairs $`(z, z^2)`.

## References

* W. T. Gan and G. Savin, _Howe duality and dichotomy for exceptional theta correspondences_,
  arXiv:2102.00372v1, §9 (the Jordan algebra $`\wedge^2 F^6`, its Pfaffian and the group
  $`\operatorname{PGSp}_6`).
-/

public section

namespace TauCeti.PGSp6

open Matrix

variable {R : Type*} [CommRing R]

/-! ### Diagonal elements and the unit -/

/-- The diagonal element $`a x_{16} + b x_{25} + c x_{34}` of $`\wedge^2 F^6`, as an alternating
$`6 \times 6` matrix: the basis vectors $`e_1, \ldots, e_6` are the indices $`0, \ldots, 5`, and
$`x_{ij}` has entry $`1` at $`(i, j)` and $`-1` at $`(j, i)`. -/
def jordanDiagonal (a b c : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 0, 0, 0, a;
     0, 0, 0, 0, b, 0;
     0, 0, 0, c, 0, 0;
     0, 0, -c, 0, 0, 0;
     0, -b, 0, 0, 0, 0;
     -a, 0, 0, 0, 0, 0]

theorem jordanDiagonal_def (a b c : R) :
    jordanDiagonal a b c =
      !![0, 0, 0, 0, 0, a;
         0, 0, 0, 0, b, 0;
         0, 0, 0, c, 0, 0;
         0, 0, -c, 0, 0, 0;
         0, -b, 0, 0, 0, 0;
         -a, 0, 0, 0, 0, 0] :=
  (rfl)

/-- A diagonal element is alternating: it is the negative of its transpose. -/
theorem transpose_jordanDiagonal (a b c : R) :
    (jordanDiagonal a b c)ᵀ = -jordanDiagonal a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanDiagonal]

/-- A diagonal element is alternating: its diagonal vanishes. -/
@[simp]
theorem jordanDiagonal_apply_self (a b c : R) (i : Fin 6) : jordanDiagonal a b c i i = 0 := by
  fin_cases i <;> simp [jordanDiagonal]

/-- *The Pfaffian of a diagonal element* $`a x_{16} + b x_{25} + c x_{34}` is {lean}`a * b * c`. -/
@[simp]
theorem pfaffian_jordanDiagonal (a b c : R) : (jordanDiagonal a b c).pfaffian = a * b * c := by
  simp [jordanDiagonal, pfaffian_succ_row, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- *The unit* $`e = x_{16} + x_{25} + x_{34}` of the Jordan model is the antidiagonal symplectic
form {lean}`TauCeti.JAntidiag 3`, pairing $`e_1, e_2, e_3` with $`e_6, e_5, e_4`. -/
theorem jordanDiagonal_one_one_one : jordanDiagonal (1 : R) 1 1 = JAntidiag 3 R := by
  -- compare entries over the index type `Fin (3 + 3)` of `JAntidiag 3`, split into its halves
  ext i j
  refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) i <;>
    refine Fin.addCases (m := 3) (n := 3) (fun b ↦ ?_) (fun b ↦ ?_) j <;>
    simp only [Fin.natAdd_eq_addNat, JAntidiag_castAdd_castAdd, JAntidiag_castAdd_addNat,
      JAntidiag_addNat_castAdd, JAntidiag_addNat_addNat] <;>
    fin_cases a <;> fin_cases b <;> simp [jordanDiagonal, Fin.rev]

/-- The Pfaffian is normalized at the unit: $`\operatorname{Pf}(e) = 1`. -/
@[simp]
theorem pfaffian_JAntidiag_three : (JAntidiag 3 R).pfaffian = 1 := by
  rw [← jordanDiagonal_one_one_one, pfaffian_jordanDiagonal, mul_one, mul_one]

/-! ### The twisted action of $`\operatorname{GL}_6 \times \mathbb{G}_m` -/

/-- *The twisted exterior-square action* of $`\operatorname{GL}_6 \times \mathbb{G}_m` on all
$`6 \times 6` matrices, $`(h, r) \cdot x = r^{-1} (h x h^T)`. Its subrepresentation on the
alternating matrices is the Jordan model $`\wedge^2 F^6 \otimes \nu^{-1}`
({forward}`TauCeti.PGSp6.jordanSubrep`), where $`\nu` is the character $`(h, r) \mapsto r`. -/
def jordanRep : Representation R (GL (Fin 6) R × Rˣ) (Matrix (Fin 6) (Fin 6) R) where
  toFun p :=
    { toFun x := ((p.2⁻¹ : Rˣ) : R) • ((p.1 : Matrix (Fin 6) (Fin 6) R) * x * (p.1 : Matrix _ _ R)ᵀ)
      map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' c x := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        exact smul_comm _ _ _ }
  map_one' := by ext; simp
  map_mul' p q := by
    ext x : 1
    simp [Matrix.mul_assoc, smul_smul, mul_comm]

@[simp]
theorem jordanRep_apply (p : GL (Fin 6) R × Rˣ) (x : Matrix (Fin 6) (Fin 6) R) :
    jordanRep p x =
      ((p.2⁻¹ : Rˣ) : R) • ((p.1 : Matrix (Fin 6) (Fin 6) R) * x * (p.1 : Matrix _ _ R)ᵀ) :=
  (rfl)

/-- The twisted action of $`(h, r)` sends {lean}`x` to {lean}`y` exactly when $`h x h^T = r y`. -/
theorem jordanRep_apply_eq_iff {p : GL (Fin 6) R × Rˣ} {x y : Matrix (Fin 6) (Fin 6) R} :
    jordanRep p x = y ↔
      (p.1 : Matrix (Fin 6) (Fin 6) R) * x * (p.1 : Matrix _ _ R)ᵀ = (p.2 : R) • y := by
  rw [jordanRep_apply, ← Units.smul_def, inv_smul_eq_iff, Units.smul_def]

/-- *The Jordan model* $`\wedge^2 F^6 \otimes \nu^{-1}`: the alternating matrices ($`x^T = -x` with
zero diagonal), as a subrepresentation of the twisted action {name}`TauCeti.PGSp6.jordanRep`. -/
def jordanSubrep : Subrepresentation (jordanRep (R := R)) where
  toSubmodule :=
    { carrier := {x | xᵀ = -x ∧ ∀ i, x i i = 0}
      add_mem' {x y} hx hy :=
        ⟨by rw [transpose_add, hx.1, hy.1, neg_add], fun i ↦ by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨by rw [transpose_zero, neg_zero], fun _ ↦ rfl⟩
      smul_mem' c x hx := ⟨by rw [transpose_smul, hx.1, smul_neg], fun i ↦ by simp [hx.2]⟩ }
  apply_mem_toSubmodule p x hx :=
    ⟨by rw [jordanRep_apply, transpose_smul, transpose_mul_mul_transpose_eq_neg _ hx.1, smul_neg],
      fun i ↦ by rw [jordanRep_apply, Matrix.smul_apply, mul_mul_transpose_apply_self _ hx.1 hx.2,
        smul_zero]⟩

@[simp]
theorem mem_jordanSubrep_iff {x : Matrix (Fin 6) (Fin 6) R} :
    x ∈ jordanSubrep ↔ xᵀ = -x ∧ ∀ i, x i i = 0 :=
  Iff.rfl

theorem jordanDiagonal_mem_jordanSubrep (a b c : R) : jordanDiagonal a b c ∈ jordanSubrep :=
  mem_jordanSubrep_iff.mpr ⟨transpose_jordanDiagonal a b c, jordanDiagonal_apply_self a b c⟩

/-- The unit $`e` lies in the Jordan model. -/
theorem JAntidiag_three_mem_jordanSubrep : JAntidiag 3 R ∈ jordanSubrep := by
  rw [← jordanDiagonal_one_one_one]
  exact jordanDiagonal_mem_jordanSubrep 1 1 1

/-- *The Pfaffian under the twisted action*:
$`\operatorname{Pf}(r^{-1} (h x h^T)) = r^{-3} \det h \operatorname{Pf} x` for an alternating
{lean}`x`. -/
theorem pfaffian_jordanRep (p : GL (Fin 6) R × Rˣ) {x : Matrix (Fin 6) (Fin 6) R}
    (hx : x ∈ jordanSubrep) :
    (jordanRep p x).pfaffian =
      ((p.2⁻¹ : Rˣ) : R) ^ 3 * (p.1 : Matrix (Fin 6) (Fin 6) R).det * x.pfaffian := by
  obtain ⟨hxt, hxd⟩ := mem_jordanSubrep_iff.mp hx
  rw [jordanRep_apply, pfaffian_smul, pfaffian_mul_mul_transpose _ _ hxt hxd, Fintype.card_fin,
    mul_assoc]

/-! ### The structure group -/

/-- *The structure group of the Pfaffian* inside $`\operatorname{GL}_6 \times \mathbb{G}_m`: the
pairs $`(h, r)` with $`\det h = r^3`, which are exactly those whose twisted action preserves the
Pfaffian of every alternating matrix
({forward}`TauCeti.PGSp6.mem_jordanStructureGroup_iff_forall_pfaffian`). The pairs $`(h, 1)` in it
are the matrices of determinant one ({forward}`TauCeti.PGSp6.mk_one_mem_jordanStructureGroup_iff`).
-/
def jordanStructureGroup : Subgroup (GL (Fin 6) R × Rˣ) :=
  MonoidHom.ker (GeneralLinearGroup.det.comp (MonoidHom.fst (GL (Fin 6) R) Rˣ) /
    (powMonoidHom 3 : Rˣ →* Rˣ).comp (MonoidHom.snd (GL (Fin 6) R) Rˣ))

@[simp]
theorem mem_jordanStructureGroup_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ jordanStructureGroup ↔ (p.1 : Matrix (Fin 6) (Fin 6) R).det = (p.2 : R) ^ 3 := by
  simp [jordanStructureGroup, div_eq_one, Units.ext_iff]

/-- The elements $`(h, 1)` of the structure group are the matrices of determinant one. -/
theorem mk_one_mem_jordanStructureGroup_iff {h : GL (Fin 6) R} :
    (h, 1) ∈ jordanStructureGroup ↔ (h : Matrix (Fin 6) (Fin 6) R).det = 1 := by
  simp [mem_jordanStructureGroup_iff]

/-- *The structure group is the isometry group of the Pfaffian* among the twisted actions: a
pair $`(h, r)` satisfies $`\det h = r^3` exactly when its twisted action preserves the Pfaffian of
every alternating matrix. -/
theorem mem_jordanStructureGroup_iff_forall_pfaffian {p : GL (Fin 6) R × Rˣ} :
    p ∈ jordanStructureGroup ↔ ∀ x ∈ jordanSubrep, (jordanRep p x).pfaffian = x.pfaffian := by
  have hr : ((p.2⁻¹ : Rˣ) : R) ^ 3 * (p.2 : R) ^ 3 = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  rw [mem_jordanStructureGroup_iff]
  refine ⟨fun h x hx ↦ by rw [pfaffian_jordanRep p hx, h, hr, one_mul], fun h ↦ ?_⟩
  have h₁ := h _ JAntidiag_three_mem_jordanSubrep
  rw [pfaffian_jordanRep p JAntidiag_three_mem_jordanSubrep, pfaffian_JAntidiag_three,
    mul_one] at h₁
  linear_combination (p.2 : R) ^ 3 * h₁ - (p.1 : Matrix (Fin 6) (Fin 6) R).det * hr

/-! ### The stabilizer of the unit -/

/-- A pair $`(h, r)` is a similitude of the symplectic form $`e` when $`h e h^T = r e`. -/
theorem mem_pointsSubgroup_JAntidiag_three_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ↔
      (p.1 : Matrix (Fin 6) (Fin 6) R) * JAntidiag 3 R * (p.1 : Matrix (Fin 6) (Fin 6) R)ᵀ =
        (p.2 : R) • JAntidiag 3 R := by
  simp [ConstantFormSimilitude.mem_pointsSubgroup_iff]

/-- *The stabilizer of the unit is the similitude group* $`\operatorname{GSp}_6` of the symplectic
form $`e`: the twisted action of $`(h, r)` fixes $`e` exactly when $`h e h^T = r e`. -/
theorem jordanRep_JAntidiag_three_eq_iff {p : GL (Fin 6) R × Rˣ} :
    jordanRep p (JAntidiag 3 R) = JAntidiag 3 R ↔
      p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R := by
  rw [mem_pointsSubgroup_JAntidiag_three_iff, jordanRep_apply_eq_iff]

/-- A similitude $`(h, r)` of $`e` has determinant $`\det h = r^3`. -/
theorem det_eq_pow_three_of_mem_pointsSubgroup {p : GL (Fin 6) R × Rˣ}
    (hp : p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R) :
    (p.1 : Matrix (Fin 6) (Fin 6) R).det = (p.2 : R) ^ 3 :=
  have he := mem_jordanSubrep_iff.mp (JAntidiag_three_mem_jordanSubrep (R := R))
  det_eq_pow_of_mul_mul_transpose_eq_smul he.1 he.2
    (by rw [pfaffian_JAntidiag_three]; exact one_mem _)
    (mem_pointsSubgroup_JAntidiag_three_iff.mp hp)

/-- *The stabilizer of the unit preserves the Pfaffian*: the similitude group of $`e` lies in
the structure group. -/
theorem pointsSubgroup_le_jordanStructureGroup :
    ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ≤ jordanStructureGroup :=
  fun _ hp ↦ mem_jordanStructureGroup_iff.mpr (det_eq_pow_three_of_mem_pointsSubgroup hp)

/-! ### The action of the centre -/

/-- *The twist kills the centre*: the scalar {lean}`z` acts on $`\wedge^2 F^6` by $`z^2`, which the
twist by $`\nu^{-1} = z^{-2}` cancels, so the action of the similitude group factors through
$`\operatorname{PGSp}_6`. -/
@[simp]
theorem jordanRep_scalar (z : Rˣ) : jordanRep (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) = 1 := by
  have hz : ((z⁻¹ : Rˣ) : R) ^ 2 * ((z : R) * z) = 1 := by
    rw [← sq, ← mul_pow, Units.inv_mul, one_pow]
  ext x : 1
  simp [← smul_one_eq_diagonal, smul_smul, hz]

/-- The central pair $`(z, z^2)` is a similitude of $`e`. -/
theorem mk_scalar_mem_pointsSubgroup (z : Rˣ) :
    (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) ∈
      ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R := by
  rw [← jordanRep_JAntidiag_three_eq_iff, jordanRep_scalar, one_apply_eq_self]

/-- *Only the centre acts trivially on $`\wedge^2 F^6 \otimes \nu^{-1}`*: $`(h, r)` fixes every
alternating matrix exactly when $`h` is a scalar $`z` and $`r = z^2`. -/
theorem forall_jordanRep_eq_self_iff {p : GL (Fin 6) R × Rˣ} :
    (∀ x ∈ jordanSubrep, jordanRep p x = x) ↔
      ∃ z : Rˣ, p = (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) := by
  refine ⟨fun hp ↦ ?_, fun ⟨z, hz⟩ x _ ↦ by rw [hz, jordanRep_scalar, one_apply_eq_self]⟩
  set h : Matrix (Fin 6) (Fin 6) R := (p.1 : Matrix (Fin 6) (Fin 6) R)
  set r : R := (p.2 : R)
  -- the action on `eᵢ ∧ eⱼ` multiplies the minors of `h` by `r⁻¹`
  have hm (i j k l : Fin 6) : h k i * h l j - h k j * h l i =
      r * (Matrix.single i j (1 : R) - Matrix.single j i 1 : Matrix (Fin 6) (Fin 6) R) k l := by
    have hx := hp (Matrix.single i j 1 - Matrix.single j i 1)
      (mem_jordanSubrep_iff.mpr ⟨transpose_single_sub_single i j 1,
        fun a ↦ by by_cases ha : i = a <;> by_cases hb : j = a <;> simp [ha, hb]⟩)
    rw [jordanRep_apply_eq_iff] at hx
    rw [← mul_single_sub_single_mul_transpose_apply, hx, Matrix.smul_apply, smul_eq_mul]
  -- these are `r` times the minors of the identity matrix
  have hminor : ∀ kl ij : Fin 6 × Fin 6,
      h.pairMinor kl ij = r * (1 : Matrix (Fin 6) (Fin 6) R).pairMinor kl ij := by
    rintro ⟨k, l⟩ ⟨i, j⟩
    rw [pairMinor_eq, pairMinor_eq, hm]
    congr 1
    simp only [Matrix.sub_apply, single_apply, Matrix.one_apply, ite_zero_mul_ite_zero, mul_one,
      @eq_comm _ i, @eq_comm _ j]
  -- hence `h` is a scalar `c` with `c² = r`
  obtain ⟨c, hc, hh⟩ :=
    exists_eq_smul_one_of_pairMinor_eq_mul (by norm_num) p.2.isUnit hminor
  have hu : IsUnit c := (isUnit_pow_iff two_ne_zero).mp (hc ▸ p.2.isUnit)
  refine ⟨hu.unit, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · simp [h, hh, smul_one_eq_diagonal]
  · simp [hc]

/-- *The kernel of the action on $`\wedge^2 F^6 \otimes \nu^{-1}` is the centre* $`\{(z, z^2)\}`.
Together with {name}`TauCeti.PGSp6.jordanRep_JAntidiag_three_eq_iff`, the stabilizer
$`\operatorname{GSp}_6` of the unit acts on the Jordan model through its quotient
$`\operatorname{PGSp}_6` by the central pairs, and faithfully on that quotient.
-/
theorem ker_toRepresentation_jordanSubrep :
    (jordanSubrep (R := R)).toRepresentation.ker =
      ((GeneralLinearGroup.scalar (Fin 6)).prod (powMonoidHom 2)).range := by
  ext p
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  refine (LinearMap.ext_iff.trans ?_).trans
    (forall_jordanRep_eq_self_iff.trans (exists_congr fun z ↦ eq_comm))
  exact ⟨fun h x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩), fun h x ↦ Subtype.ext (h x.val x.property)⟩

end TauCeti.PGSp6
