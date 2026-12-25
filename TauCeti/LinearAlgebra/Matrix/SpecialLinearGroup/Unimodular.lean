/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.LinearAlgebra.Unimodular
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The special linear group acting on unimodular vectors and on $`\mathbb{P}^1(R)`

Let $`R` be a commutative ring. A matrix of determinant one sends unimodular column vectors to
unimodular column vectors and commutes with multiplication by units, so $`\operatorname{SL}(n, R)`
acts on the unimodular vectors of $`R^n` ({name}`TauCeti.Module.unimodularSubMulAction` for the
module $`n \to R`) and on their classes up to a unit. For $`n = 2` these classes are the points
$`(x : y)` of the projective line $`\mathbb{P}^1(R)`, the model of $`\mathbb{P}^1(R)` used for the
cosets of the congruence levels $`K_0(I)`.

The action of $`\operatorname{SL}(2, R)` is transitive on unimodular vectors, over every commutative
ring: if $`x b_0 + y b_1 = 1`, then the matrix {forward_lean}`!![x, -b₁; y, b₀]` has determinant one
and first column $`(x, y)`. The stabilizer of the point $`(1 : 0)` consists of the matrices with
lower-left entry zero. Through reduction modulo $`N`, these two facts identify the cosets of
$`\Gamma_0(N)` in $`\operatorname{SL}(2, \mathbb{Z})` with $`\mathbb{P}^1(\mathbb{Z}/N)`.

## Main declarations

* {forward}`Matrix.SpecialLinearGroup.instMulActionUnimodular`: $`\operatorname{SL}(n, R)` acts on
  the unimodular vectors of $`R^n` by matrix-vector multiplication, commuting with the units of
  $`R`; it therefore acts on their unit orbits.
* {forward}`Matrix.SpecialLinearGroup.exists_smul_unimodularOneZero_eq`: every unimodular vector of
  $`R^2` is the first column of a matrix of $`\operatorname{SL}(2, R)`, so
  $`\operatorname{SL}(2, R)` acts transitively on the unimodular vectors and on $`\mathbb{P}^1(R)`.
* {forward}`Matrix.SpecialLinearGroup.smul_mk_unimodularOneZero_eq_iff`: a matrix of
  $`\operatorname{SL}(2, R)` fixes $`(1 : 0)` exactly when its lower-left entry vanishes.
* {forward}`Matrix.SpecialLinearGroup.neg_one_smul_orbitQuotient_unimodular`: $`-1` acts trivially
  on $`\mathbb{P}^1(R)`, so the action of $`\operatorname{SL}(2, R)` on $`\mathbb{P}^1(R)` is one of
  $`\operatorname{SL}(2, R) / \{\pm 1\}`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer 2005, §3.8.
* J. Voight, _Quaternion Algebras_, GTM 288, §26.4, for the projective line over a ring.
-/

public section

open TauCeti.Module

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A matrix of determinant one maps a unimodular column vector to a unimodular one. -/
@[simp]
theorem isUnimodular_smul_iff (A : SpecialLinearGroup n R) {v : n → R} :
    Module.IsUnimodular R (A • v) ↔ Module.IsUnimodular R v := by
  rw [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  exact Matrix.GeneralLinearGroup.isUnimodular_mulVec_iff (toGL A)

/-- $`\operatorname{SL}(n, R)` acts on the unimodular column vectors of $`R^n` by matrix-vector
multiplication. -/
instance instMulActionUnimodular :
    MulAction (SpecialLinearGroup n R) (unimodularSubMulAction R (n → R)) where
  smul A v := ⟨A • (v : n → R), mem_unimodularSubMulAction.mpr
    ((isUnimodular_smul_iff A).mpr (mem_unimodularSubMulAction.mp v.property))⟩
  one_smul v := Subtype.ext (one_smul _ (v : n → R))
  mul_smul A B v := Subtype.ext (mul_smul A B (v : n → R))

/-- The action on unimodular vectors is matrix-vector multiplication. -/
@[simp]
theorem coe_smul_unimodular (A : SpecialLinearGroup n R) (v : unimodularSubMulAction R (n → R)) :
    ((A • v : unimodularSubMulAction R (n → R)) : n → R) = A • (v : n → R) :=
  (rfl)

/-- The action on unimodular vectors commutes with multiplication by units, so
$`\operatorname{SL}(n, R)` also acts on the unit orbits of unimodular vectors. -/
instance instSMulCommClassUnitsUnimodular :
    SMulCommClass (SpecialLinearGroup n R) Rˣ (unimodularSubMulAction R (n → R)) where
  smul_comm A u v := Subtype.ext <| by
    simp only [coe_smul_unimodular, SubMulAction.val_smul, Units.smul_def]
    exact smul_comm A (u : R) (v : n → R)

/-! ### The projective line $`\mathbb{P}^1(R)` -/

/-- A matrix of $`\operatorname{SL}(2, R)` sends $`(1, 0)` to its first column. -/
@[simp]
theorem smul_vecCons_one_zero (A : SpecialLinearGroup (Fin 2) R) :
    A • ![(1 : R), 0] = ![A 0 0, A 1 0] := by
  ext i
  fin_cases i <;> simp [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- A matrix of $`\operatorname{SL}(2, R)` sends the unimodular vector $`(1, 0)` to its first
column. -/
theorem coe_smul_unimodularOneZero (A : SpecialLinearGroup (Fin 2) R) :
    ((A • unimodularOneZero R : unimodularSubMulAction R (Fin 2 → R)) : Fin 2 → R) =
      ![A 0 0, A 1 0] := by
  simp

/-- *Every unimodular vector of $`R^2` is the first column of a matrix of
$`\operatorname{SL}(2, R)`*, over every commutative ring {lean}`R`. -/
theorem exists_smul_unimodularOneZero_eq (v : unimodularSubMulAction R (Fin 2 → R)) :
    ∃ A : SpecialLinearGroup (Fin 2) R, A • unimodularOneZero R = v := by
  obtain ⟨b, hb⟩ := TauCeti.Module.isUnimodular_pi_iff.mp (mem_unimodularSubMulAction.mp v.property)
  rw [Fin.sum_univ_two] at hb
  have hab : IsCoprime ((v : Fin 2 → R) 0) ((v : Fin 2 → R) 1) :=
    ⟨b 0, b 1, by linear_combination hb⟩
  obtain ⟨A, h0, h1⟩ := hab.exists_SL2_col 0
  refine ⟨A, Subtype.ext ?_⟩
  rw [coe_smul_unimodularOneZero, h0, h1]
  ext i
  fin_cases i <;> simp

/-- $`\operatorname{SL}(2, R)` acts transitively on the unimodular vectors of $`R^2`. -/
instance instIsPretransitiveUnimodular :
    MulAction.IsPretransitive (SpecialLinearGroup (Fin 2) R)
      (unimodularSubMulAction R (Fin 2 → R)) where
  exists_smul_eq v w := by
    obtain ⟨A, rfl⟩ := exists_smul_unimodularOneZero_eq v
    obtain ⟨B, rfl⟩ := exists_smul_unimodularOneZero_eq w
    exact ⟨B * A⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- $`\operatorname{SL}(2, R)` acts transitively on $`\mathbb{P}^1(R)`, the unimodular vectors of
$`R^2` up to a unit. -/
instance instIsPretransitiveOrbitQuotientUnimodular :
    MulAction.IsPretransitive (SpecialLinearGroup (Fin 2) R)
      (MulAction.orbitRel.Quotient Rˣ (unimodularSubMulAction R (Fin 2 → R))) where
  exists_smul_eq x y := by
    induction x using Quotient.inductionOn with | h v => ?_
    induction y using Quotient.inductionOn with | h w => ?_
    obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq (SpecialLinearGroup (Fin 2) R) v w
    exact ⟨A, MulAction.orbitRel.Quotient.smul_mk A v⟩

/-- *The stabilizer of $`(1 : 0)`.* A matrix of $`\operatorname{SL}(2, R)` fixes the point
$`(1 : 0)` of $`\mathbb{P}^1(R)` exactly when its lower-left entry vanishes. -/
theorem smul_mk_unimodularOneZero_eq_iff (A : SpecialLinearGroup (Fin 2) R) :
    A • (Quotient.mk _ (unimodularOneZero R) :
        MulAction.orbitRel.Quotient Rˣ (unimodularSubMulAction R (Fin 2 → R))) =
      Quotient.mk _ (unimodularOneZero R) ↔ A 1 0 = 0 := by
  rw [MulAction.orbitRel.Quotient.smul_mk, Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨u, hu⟩
    simpa using (congrFun (congrArg Subtype.val hu) 1).symm
  · intro h
    have hdet : A 0 0 * A 1 1 = 1 := by
      have hA := A.det_coe
      rwa [Matrix.det_fin_two, h, mul_zero, sub_zero] at hA
    refine ⟨Units.mkOfMulEqOne _ _ hdet, Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [Units.smul_def, h]

/-- The matrix $`-1` of $`\operatorname{SL}(2, R)` acts trivially on $`\mathbb{P}^1(R)`: it
multiplies by the unit $`-1`. -/
@[simp]
theorem neg_one_smul_orbitQuotient_unimodular
    (x : MulAction.orbitRel.Quotient Rˣ (unimodularSubMulAction R (Fin 2 → R))) :
    (-1 : SpecialLinearGroup (Fin 2) R) • x = x := by
  induction x using Quotient.inductionOn with | h v => ?_
  rw [MulAction.orbitRel.Quotient.smul_mk, Quotient.eq, MulAction.orbitRel_apply]
  refine ⟨-1, Subtype.ext ?_⟩
  simp [Units.smul_def, SpecialLinearGroup.smul_def]

end Matrix.SpecialLinearGroup
