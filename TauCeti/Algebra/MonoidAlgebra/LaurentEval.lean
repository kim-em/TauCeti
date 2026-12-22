/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.MonoidAlgebra.Units
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Laurent evaluation into group algebras

For a commutative semiring $`R` and an additive commutative group $`Y`, every $`y \in Y` gives a
unit $`e_y` of the group algebra $`R[Y]`, and so an evaluation $`R[T;T^{-1}] \to R[Y]` at
$`T = e_y`. Composed with the basis character {name}`Module.Basis.addMonoidAlgebraLift` applied to
$`b` and $`t`, evaluation at $`e_{b_j}` becomes evaluation at the unit $`t_j`
({forward}`Module.Basis.addMonoidAlgebraLift_groupAlgebraEval`).

## Main definitions

* {forward}`TauCeti.groupAlgebraEval` applied to $`R` and $`y`: evaluation $`R[T;T^{-1}] \to R[Y]`
  at $`T = e_y`; along an additive map $`s : Y \to \mathbb{Z}` it becomes evaluation at $`T^{s y}`
  ({forward (full := TauCeti.mapDomainAlgHom_groupAlgebraEval)}`mapDomainAlgHom_groupAlgebraEval`).
-/

public section

open LaurentPolynomial

namespace TauCeti

variable (R : Type*) [CommSemiring R] {Y : Type*} [AddCommGroup Y]

/-- Evaluation $`R[T;T^{-1}] \to R[Y]` at $`T = e_y`. -/
noncomputable abbrev groupAlgebraEval (y : Y) : R[T;T⁻¹] →ₐ[R] AddMonoidAlgebra R Y :=
  laurentEval (groupAlgebraUnit R y)

/-- Evaluation at $`e_0 = 1` is evaluation at $`1 \in R`, followed by $`R \to R[Y]`. -/
theorem groupAlgebraEval_zero (x : R[T;T⁻¹]) :
    groupAlgebraEval R (0 : Y) x = algebraMap R (AddMonoidAlgebra R Y) (laurentEval 1 x) := by
  have h : Units.map ((Algebra.ofId R (AddMonoidAlgebra R Y) : R →ₐ[R] AddMonoidAlgebra R Y) :
      R →* AddMonoidAlgebra R Y) 1 = groupAlgebraUnit R (0 : Y) := by
    rw [groupAlgebraUnit_zero, map_one]
  rw [← Algebra.ofId_apply, ← AlgHom.comp_apply, comp_laurentEval, h]

theorem groupAlgebraEval_add_T (y z : Y) (k : ℤ) :
    groupAlgebraEval R (y + z) (T k) = groupAlgebraEval R y (T k) * groupAlgebraEval R z (T k) := by
  simp only [laurentEval_T, groupAlgebraUnit_add, mul_zpow, Units.val_mul]

theorem groupAlgebraEval_neg (y : Y) (x : R[T;T⁻¹]) :
    groupAlgebraEval R (-y) x = groupAlgebraEval R y (invert x) := by
  rw [groupAlgebraEval, groupAlgebraUnit_neg, laurentEval_invert]

theorem mapDomainAlgHom_single_one (s : Y →+ ℤ) (y : Y) :
    AddMonoidAlgebra.mapDomainAlgHom R R s (AddMonoidAlgebra.single y 1) = T (s y) := by
  simp [single_eq_C_mul_T]

/-- Sending $`e_y` to $`T^{s y}` along an additive map $`s : Y \to \mathbb{Z}` turns evaluation at
$`T = e_y` into evaluation at $`T = T^{s y}`. -/
theorem mapDomainAlgHom_groupAlgebraEval (s : Y →+ ℤ) (y : Y) (p : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapDomainAlgHom R R s (groupAlgebraEval R y p) =
      laurentEval (genericUnit R ^ s y) p := by
  rw [← AlgHom.comp_apply, comp_laurentEval]
  congr 2
  refine Units.ext ?_
  rw [genericUnit_zpow_val, Units.coe_map, MonoidHom.coe_ofClass, val_groupAlgebraUnit,
    mapDomainAlgHom_single_one]

end TauCeti

namespace Module.Basis

variable {R : Type*} [CommSemiring R] {Y : Type*} [AddCommGroup Y] {κ : Type*}

@[simp] theorem addMonoidAlgebraLift_groupAlgebraEval (b : Module.Basis κ ℤ Y) (t : κ → Rˣ)
    (j : κ) (p : R[T;T⁻¹]) :
    b.addMonoidAlgebraLift t (TauCeti.groupAlgebraEval R (b j) p) =
      TauCeti.laurentEval (t j) p := by
  rw [← AlgHom.comp_apply, TauCeti.comp_laurentEval]
  congr 2
  exact Units.ext (by simp)

end Module.Basis
