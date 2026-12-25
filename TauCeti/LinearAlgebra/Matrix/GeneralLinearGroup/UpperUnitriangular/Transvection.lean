/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import scripts.DocRoles

set_option doc.verso true

/-!
# Transvections in the upper-unitriangular group

For a ring $`R` and $`i < j`, the transvection $`e_{ij}(c) = 1 + c E_{ij}` is upper unitriangular.
This file bundles it as an element {forward}`TauCeti.UpperUnitriangularGroup.transvection` of
$`U_m(R)` and transfers the basic API of {name}`TauCeti.transvectionUnit`: injectivity in the
parameter, additivity, inverses and the Chevalley commutator relation
$`[e_{ij}(c), e_{jl}(d)] = e_{il}(cd)`. It also records the effect of right multiplication by
$`e_{ij}(c)` on the entries of a matrix, a column operation.

## Main declarations

* {forward}`TauCeti.UpperUnitriangularGroup.transvection`: the transvection $`e_{ij}(c)`, $`i < j`,
  as an element of $`U_m(R)`.
* {forward}`TauCeti.UpperUnitriangularGroup.commutatorElement_transvection`: the Chevalley
  commutator relation in $`U_m(R)`.
* {forward}`TauCeti.UpperUnitriangularGroup.coe_mul_transvection_apply`: right multiplication by
  $`e_{ij}(c)` adds $`c` times column $`i` to column $`j`.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti.UpperUnitriangularGroup

universe u

variable {R : Type u} [Ring R] {m : Type*} [Fintype m] [LinearOrder m] {i j l : m}

/-- The transvection $`e_{ij}(c) = 1 + c E_{ij}` with $`i < j`, as an element of $`U_m(R)`. -/
def transvection (hij : i < j) (c : R) : upperUnitriangularGroup m R :=
  ⟨transvectionUnit hij.ne c, by
    rw [mem_iff, isUpperUnitriangular_def]
    refine ⟨fun k l hlk ↦ ?_, fun k ↦ ?_⟩
    · have hlk' : l < k := hlk
      have hkl : ¬(i = k ∧ j = l) := fun h ↦ by
        obtain ⟨rfl, rfl⟩ := h
        exact hlk'.not_gt hij
      simp [coe_transvectionUnit_eq_one_add_single, hkl, one_apply_ne hlk'.ne']
    · have hkk : ¬(i = k ∧ j = k) := fun h ↦ hij.ne (h.1.trans h.2.symm)
      simp [coe_transvectionUnit_eq_one_add_single, hkk]⟩

/-- The underlying element of $`\operatorname{GL}_m(R)` of
{name}`TauCeti.UpperUnitriangularGroup.transvection` is {name}`TauCeti.transvectionUnit`. -/
@[simp]
theorem coe_transvection (hij : i < j) (c : R) :
    ((transvection hij c : upperUnitriangularGroup m R) : GL m R) = transvectionUnit hij.ne c :=
  (rfl)

/-- The entry of $`e_{ij}(c)` at $`(i, j)` is {lean}`c`. -/
theorem coe_transvection_apply_same (hij : i < j) (c : R) :
    (((transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) i j = c := by
  rw [coe_transvection, coe_transvectionUnit_apply_same]

/-- Away from $`(i, j)` the entries of $`e_{ij}(c)` are those of the identity. -/
theorem coe_transvection_apply_of_ne (hij : i < j) (c : R) {a b : m} (h : ¬(i = a ∧ j = b)) :
    (((transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) a b =
      (1 : Matrix m m R) a b := by
  rw [coe_transvection, coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
    single_apply_of_ne _ _ _ _ _ h, add_zero]

/-- The value of $`u (e_{ij}(c) - 1) v` is {lean}`u i * c * v j`. -/
theorem dotProduct_transvection_sub_one_mulVec (hij : i < j) (c : R) (u v : m → R) :
    u ⬝ᵥ (((((transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) - 1) *ᵥ
      v) = u i * c * v j := by
  rw [coe_transvection, coe_transvectionUnit_eq_one_add_single, add_sub_cancel_left,
    single_mulVec]
  simp [dotProduct, Function.update_apply, mul_assoc]

/-- Distinct parameters give distinct transvections. -/
theorem transvection_injective (hij : i < j) :
    Function.Injective (transvection (R := R) hij) := fun _ _ h ↦
  transvectionUnit_injective hij.ne (congrArg Subtype.val h :)

/-- Two transvections at the same position agree exactly when their parameters do. -/
@[simp]
theorem transvection_inj (hij : i < j) {c d : R} :
    transvection hij c = transvection hij d ↔ c = d :=
  (transvection_injective hij).eq_iff

/-- The transvection of parameter zero is the identity. -/
@[simp]
theorem transvection_zero (hij : i < j) : transvection hij (0 : R) = 1 :=
  Subtype.ext (transvectionUnit_zero hij.ne)

/-- A transvection is the identity exactly when its parameter is zero. -/
@[simp]
theorem transvection_eq_one_iff (hij : i < j) {c : R} : transvection hij c = 1 ↔ c = 0 := by
  rw [← transvection_zero hij, transvection_inj]

/-- The parameter of a transvection is additive. -/
@[simp]
theorem transvection_add (hij : i < j) (c d : R) :
    transvection hij (c + d) = transvection hij c * transvection hij d :=
  Subtype.ext (transvectionUnit_add hij.ne c d)

/-- The inverse of a transvection negates its parameter. -/
@[simp]
theorem transvection_inv (hij : i < j) (c : R) :
    (transvection hij c)⁻¹ = transvection hij (-c) :=
  Subtype.ext (transvectionUnit_inv hij.ne c)

/-- The Chevalley commutator relation in $`U_m(R)`: $`[e_{ij}(c), e_{jl}(d)] = e_{il}(cd)`. -/
theorem commutatorElement_transvection (hij : i < j) (hjl : j < l) (c d : R) :
    ⁅transvection hij c, transvection hjl d⁆ = transvection (hij.trans hjl) (c * d) :=
  Subtype.ext (commutatorElement_transvectionUnit hij.ne hjl.ne (hij.trans hjl).ne c d)

/-- Right multiplication by $`e_{ij}(c)` adds {lean}`c` times column {lean}`i` to column {lean}`j`.
-/
theorem coe_mul_transvection_apply (g : upperUnitriangularGroup m R) (hij : i < j)
    (c : R) (k l : m) :
    (((g * transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) k l =
      ((g : GL m R) : Matrix m m R) k l +
        if l = j then ((g : GL m R) : Matrix m m R) k i * c else 0 := by
  simpa only [Subgroup.coe_mul, coe_transvection] using
    coe_mul_transvectionUnit_apply (g : GL m R) hij.ne c k l

end TauCeti.UpperUnitriangularGroup
