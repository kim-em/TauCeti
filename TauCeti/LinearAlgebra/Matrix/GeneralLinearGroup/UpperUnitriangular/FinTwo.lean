/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.AdjacentQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-unitriangular subgroup of $`\operatorname{GL}_2`

For a ring $`R`, the upper-unitriangular subgroup $`U_2(R)` of $`\operatorname{GL}_2(R)` consists of
the matrices {forward_lean}`!![1, b; 0, 1]`, the values of
{name}`Matrix.GeneralLinearGroup.upperRightHom`. The upper right entry is the only entry of the
first superdiagonal, so {name}`TauCeti.UpperUnitriangularGroup.adjacentHom` makes
$`\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \mapsto b` an injective group homomorphism to the
additive group of $`R` ({forward}`TauCeti.UpperUnitriangularGroup.finTwoCoord`). In particular
$`U_2(R)` is commutative, and an additive character of $`R` pulls back along this coordinate to a
character of $`U_2(R)`, which is how the Whittaker characters of $`\operatorname{GL}_2` are built.

## Main definitions

* {forward}`TauCeti.UpperUnitriangularGroup.finTwoCoord`: the coordinate
  $`\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \mapsto b`.

## Main results

* {forward}`TauCeti.upperRightHom_eq_transvectionUnit`: {forward_lean}`!![1, b; 0, 1]` is the
  transvection $`1 + b E_{01}`.
* {forward}`TauCeti.UpperUnitriangularGroup.finTwoCoord_injective`: the coordinate is injective.
* {forward}`TauCeti.UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup`:
  {forward_lean}`!![1, b; 0, 1]` lies in $`U_2(R)`.
* {forward}`TauCeti.UpperUnitriangularGroup.finTwoCoord_upperRightHom`: the coordinate of
  {forward_lean}`!![1, b; 0, 1]` is $`b`.
* {forward}`TauCeti.UpperUnitriangularGroup.upperRightHom_toAdd_finTwoCoord`: every element of
  $`U_2(R)` is {forward_lean}`!![1, b; 0, 1]` for its coordinate $`b`.
* {forward}`TauCeti.UpperUnitriangularGroup.finTwoCoord_surjective`: the coordinate is surjective.
* {forward}`TauCeti.UpperUnitriangularGroup.instIsMulCommutativeFinTwo`: $`U_2(R)` is commutative.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R]

/-- The matrix {lean}`!![1, b; 0, 1]` is the transvection $`1 + b E_{01}`. -/
theorem upperRightHom_eq_transvectionUnit (b : R) :
    GeneralLinearGroup.upperRightHom b = transvectionUnit (by decide : (0 : Fin 2) ≠ 1) b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.upperRightHom, Matrix.single]

namespace UpperUnitriangularGroup

/-- The upper right coordinate $`\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \mapsto b` of the
upper-unitriangular subgroup of $`\operatorname{GL}_2`, a group homomorphism to the additive group
of {lean}`R`: the only coordinate of {name}`TauCeti.UpperUnitriangularGroup.adjacentHom`. -/
def finTwoCoord : upperUnitriangularGroup (Fin 2) R →* Multiplicative R :=
  (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ R) 0)).comp
    (adjacentHom R 1)

@[simp]
theorem finTwoCoord_apply (u : upperUnitriangularGroup (Fin 2) R) :
    finTwoCoord u = Multiplicative.ofAdd (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) := by
  simp [finTwoCoord, toAdd_adjacentHom_apply]

/-- An element of the upper-unitriangular subgroup of $`\operatorname{GL}_2` is determined by its
upper right entry. -/
theorem finTwoCoord_injective : Function.Injective (finTwoCoord (R := R)) := fun u v h ↦
  ext fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The upper-unitriangular subgroup of $`\operatorname{GL}_2` is commutative. -/
instance instIsMulCommutativeFinTwo : IsMulCommutative (upperUnitriangularGroup (Fin 2) R) :=
  ⟨⟨fun u v ↦ finTwoCoord_injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- The matrix {lean}`!![1, b; 0, 1]` is upper unitriangular. -/
theorem upperRightHom_mem_upperUnitriangularGroup (b : R) :
    GeneralLinearGroup.upperRightHom b ∈ upperUnitriangularGroup (Fin 2) R :=
  upperRightHom_eq_transvectionUnit b ▸
    transvectionUnit_mem_upperUnitriangularGroup (by decide : (0 : Fin 2) < 1) b

/-- The coordinate of {lean}`!![1, b; 0, 1]` is {lean}`b`. -/
theorem finTwoCoord_upperRightHom (b : R) :
    finTwoCoord ⟨GeneralLinearGroup.upperRightHom b, upperRightHom_mem_upperUnitriangularGroup b⟩ =
      Multiplicative.ofAdd b := by
  simp

/-- Every element of the upper-unitriangular subgroup of $`\operatorname{GL}_2` is
{forward_lean}`!![1, b; 0, 1]` for its coordinate $`b`. -/
theorem upperRightHom_toAdd_finTwoCoord (u : upperUnitriangularGroup (Fin 2) R) :
    GeneralLinearGroup.upperRightHom (finTwoCoord u).toAdd = u :=
  congrArg Subtype.val <| finTwoCoord_injective (a₂ := u)
    (finTwoCoord_upperRightHom (finTwoCoord u).toAdd)

/-- Every element of {lean}`R` is the coordinate of an element of the upper-unitriangular subgroup
of $`\operatorname{GL}_2`. -/
theorem finTwoCoord_surjective : Function.Surjective (finTwoCoord (R := R)) := fun b ↦
  ⟨⟨_, upperRightHom_mem_upperUnitriangularGroup b.toAdd⟩, finTwoCoord_upperRightHom _⟩

end UpperUnitriangularGroup

end TauCeti
