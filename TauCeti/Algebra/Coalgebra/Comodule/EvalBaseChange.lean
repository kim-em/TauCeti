/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.LinearAlgebra.TensorProduct.EvalBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of a coaction in a scalar extension

Let $`N` be a right comodule over an $`R`-coalgebra $`C`, with an action of an $`R`-algebra $`A`,
and let $`T` be an $`A`-algebra. A linear map $`l : C \to T` gives the map $`N \to T \otimes_{A} N`,
$`n \mapsto \sum l(n_1) \otimes n_0`, which is {name}`TensorProduct.evalBaseChange` after the
coaction. This file proves that the counit gives the map $`n \mapsto 1 \otimes n`. No compatibility
between the coaction and the action of $`A` is necessary. It also computes the evaluation at a
convolution product of points of a bialgebra.

For $`A = R` and a point $`g` of a bialgebra, the evaluation is
{name (scope := "TauCeti.Algebra.Coalgebra.Comodule.PointsAction")}`TauCeti.Comodule.pointCochain`.

## Main results

* {forward}`TauCeti.Comodule.evalBaseChange_counit_coact`: the statement for the counit of a
  coalgebra.
* {forward}`TauCeti.Comodule.evalBaseChange_one_coact`: the statement for the unit of the monoid of
  points of a bialgebra.
* {forward}`TauCeti.Comodule.evalBaseChange_convMul`: the evaluation at a convolution product of
  points.
-/

public section

open scoped TensorProduct
open WithConv
open _root_.TensorProduct (evalBaseChange evalBaseChange_tmul evalBaseChange_comp)

namespace TauCeti.Comodule

variable {R A T N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Evaluation of the coaction at the counit: $`\sum \varepsilon(n_1) \otimes n_0 = 1 \otimes n`. -/
@[simp]
theorem evalBaseChange_counit_coact {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [Comodule R C N] [Semiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] (n : N) :
    evalBaseChange A N (Algebra.linearMap R T ∘ₗ Coalgebra.counit)
      (coact (R := R) (C := C) n) = 1 ⊗ₜ n := by
  rw [evalBaseChange_comp, lTensor_counit_coact]
  simp

/-- The unit of the monoid of points acts as the identity:
$`\sum \varepsilon(n_1) \otimes n_0 = 1 \otimes n`. -/
@[simp]
theorem evalBaseChange_one_coact {H : Type*} [Semiring H] [Bialgebra R H] [Comodule R H N]
    [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] (n : N) :
    evalBaseChange A N (1 : WithConv (H →ₐ[R] T)).ofConv.toLinearMap (coact (R := R) (C := H) n) =
      1 ⊗ₜ n := by
  have h : (1 : WithConv (H →ₐ[R] T)).ofConv.toLinearMap =
      Algebra.linearMap R T ∘ₗ Coalgebra.counit :=
    LinearMap.ext AlgHom.convOne_apply
  rw [h, evalBaseChange_counit_coact]

/-- The evaluation of {lean}`w` at a convolution product $`g \cdot h` of points is the evaluation of
$`(id \otimes \Delta) w` at the pair $`(g, h)`, a point of $`H \otimes_{R} H`. -/
theorem evalBaseChange_convMul {H : Type*} [Semiring H] [Bialgebra R H]
    [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    (g h : WithConv (H →ₐ[R] T)) (w : N ⊗[R] H) :
    evalBaseChange A N (g * h).ofConv.toLinearMap w =
      evalBaseChange A N
        (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _).toLinearMap
        ((Coalgebra.comul (R := R) (A := H)).lTensor N w) := by
  have hgh : (g * h).ofConv.toLinearMap =
      (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        Coalgebra.comul :=
    LinearMap.ext (AlgHom.convMul_apply g h)
  rw [hgh, evalBaseChange_comp]

end TauCeti.Comodule
