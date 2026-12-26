/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars of an ideal to its quotient ring

For an ideal $`J` of a commutative ring $`R`, extending scalars of the $`R`-module $`J` along the
quotient map $`R \to R / J` gives the conormal module $`J / J^2` = {name}`Ideal.Cotangent` $`J`
({name}`Ideal.extendScalarsMkEquivQuotSMul` for $`M = J`): the algebraic form of the fact that
pulling the ideal sheaf of a closed subscheme back to the subscheme gives its conormal sheaf. In the
language of {name}`IsBaseChange`, the quotient map $`J \to J / J^2` is a base change along
$`R \to R / J` ({forward}`Ideal.isBaseChange_toCotangent`).

## Main declarations

* {forward}`Ideal.extendScalarsMkEquivCotangent` $`J`: the $`R / J`-linear isomorphism between the
  extension of scalars of $`J` along {name}`Ideal.Quotient.mk` $`J` and the conormal module
  {name}`Ideal.Cotangent` of $`J`.
* {forward}`Ideal.isBaseChange_toCotangent` $`J`: $`J / J^2` is the base change of $`J` to $`R / J`.
-/

public section

open CategoryTheory

universe u

namespace Ideal

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- The extension of scalars of the {lean}`R`-module {lean}`J` along $`R \to R / J` is the conormal
module $`J / J^2`. -/
noncomputable def extendScalarsMkEquivCotangent :
    (ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj (ModuleCat.of R J) ≃ₗ[R ⧸ J]
      J.Cotangent :=
  extendScalarsMkEquivQuotSMul J J

/-- {name}`Ideal.extendScalarsMkEquivCotangent` sends {lean}`Ideal.Quotient.mk J r ⊗ₜ[R] m` to the
class of $`r \cdot m` in {lean}`J.Cotangent`. -/
@[simp]
theorem extendScalarsMkEquivCotangent_mk_tmul (r : R) (m : J) :
    extendScalarsMkEquivCotangent J
        (Ideal.Quotient.mk J r ⊗ₜ[R] m :
          (ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj (ModuleCat.of R J)) =
      J.toCotangent (r • m) := by
  rw [extendScalarsMkEquivCotangent, extendScalarsMkEquivQuotSMul_mk_tmul, Ideal.toCotangent,
    Submodule.mkQ_apply]

/-- *The conormal module is a base change.* The quotient map $`J \to J / J^2` exhibits $`J / J^2` as
the base change $`(R / J) \otimes_{R} J` of {lean}`J` along $`R \to R / J`. -/
theorem isBaseChange_toCotangent : IsBaseChange (R ⧸ J) J.toCotangent :=
  (IsBaseChange.quotient_iff J J.toCotangent).2 ⟨J.toCotangent_surjective, Submodule.ker_mkQ _⟩

end Ideal
