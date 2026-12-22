/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Simple
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.PeterWeyl
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic Peter–Weyl theorem for $`\operatorname{SL}_2`

Let $`k` be a field. The simple rational representations of $`\operatorname{SL}_2` over $`k` are the
socles $`L(d)` of the binary forms of degree $`d` ({name}`TauCeti.SpecialLinear.binaryFormsSocle`),
one for each natural number $`d`, that is, for each dominant weight of $`\operatorname{SL}_2`
({name}`TauCeti.SpecialLinear.existsUnique_hom_binaryFormsSocle_bijective_of_isSimpleOrder`). A
linear functional $`\varphi` on $`L(d)` and a vector $`v` of $`L(d)` have a matrix coefficient, the
regular function $`g \mapsto \varphi(g v)` on $`\operatorname{SL}_2`, and the matrix coefficients of
all the $`L(d)` assemble into one linear map

```
⨁_{d ≥ 0} L(d)* ⊗ L(d) → O(SL₂).
```

This file proves the following about it.

* Over every field, in every characteristic, the map is injective
  ({forward}`TauCeti.SpecialLinear.directSumMatrixCoefficientTensor_binaryFormsSocle_injective`):
  the coefficient spaces of the $`L(d)` are independent, and the coefficient space of $`L(d)` is
  $`L(d)^* \otimes L(d)`. The field need not be algebraically closed, because the endomorphisms of
  each $`L(d)` are scalars.
* Over a field of characteristic zero, where $`\operatorname{SL}_2` is linearly reductive, the map
  is an isomorphism ({forward}`TauCeti.SpecialLinear.peterWeylEquiv`): the coordinate ring of
  $`\operatorname{SL}_2` is the direct sum of the $`L(d)^* \otimes L(d)` over the dominant weights
  $`d`. In characteristic zero $`L(d)` is all of the binary forms $`R_d` of degree $`d`
  ({name}`TauCeti.SpecialLinear.binaryFormsSocle_eq_binaryForms_iff`), so this is the decomposition
  of the regular functions on $`\operatorname{SL}_2` into the spaces $`R_d^* \otimes R_d`.
* The isomorphism is an isomorphism of representations of
  $`\operatorname{SL}_2 \times \operatorname{SL}_2`
  ({forward}`TauCeti.SpecialLinear.biregularCoact_peterWeylEquiv`), for the action
  $`((a, b) \cdot f)(g) = f(a^{-1} g b)` on functions, the first factor acting on the $`L(d)^*` and
  the second on the $`L(d)`.

In positive characteristic $`\operatorname{SL}_2` is not linearly reductive
({name (scope := "TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Characteristic")}`TauCeti.SpecialLinear.not_linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra`),
and no surjectivity is asserted there.

## Main declarations

* {forward}`TauCeti.SpecialLinear.directSumMatrixCoefficientTensor_binaryFormsSocle_injective`: the
  coefficient map of the simple representations of $`\operatorname{SL}_2` is injective over every
  field.
* {forward}`TauCeti.SpecialLinear.peterWeylEquiv`: the algebraic Peter–Weyl isomorphism of
  $`\operatorname{SL}_2` in characteristic zero, indexed by the dominant weights.
* {forward}`TauCeti.SpecialLinear.peterWeylEquiv_symm_matrixCoefficient`: its inverse on a matrix
  coefficient.
* {forward}`TauCeti.SpecialLinear.biregularCoact_peterWeylEquiv`: its two-sided equivariance.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., I.3.7 and II.2.16.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 12 and Chapter 22.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k]

attribute [local instance] GeneralLinear.standardComodule standardComodule polynomialComodule

/-- *The matrix coefficients of the simple representations of $`\operatorname{SL}_2` are
independent.* Over every field, the coefficient map
$`\bigoplus L(d)^* \otimes L(d) \to O(\operatorname{SL}_2)` of the socles $`L(d)` of the binary
forms, sending $`\varphi \otimes v` in the summand of $`L(d)` to the function
$`g \mapsto \varphi(g v)`, is injective. -/
theorem directSumMatrixCoefficientTensor_binaryFormsSocle_injective :
    Function.Injective (Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k 2) fun d : ℕ ↦ ↥(binaryFormsSocle k d)) :=
  Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id _
    (fun _ _ hde g ↦ hom_binaryFormsSocle_eq_zero_of_ne hde g)
    fun _ g ↦ exists_eq_smul_id_of_hom_binaryFormsSocle g

/-- Every simple right coideal of the coordinate ring of $`\operatorname{SL}_2` has a nonzero
morphism to the socle of the binary forms of some degree, to which it is isomorphic. -/
private theorem exists_hom_binaryFormsSocle_ne_zero_of_isAtom
    {S : Subcomodule k (coordinateHopfAlgebra k 2) (coordinateHopfAlgebra k 2)} (hS : IsAtom S) :
    ∃ d : ℕ, ∃ f : Comodule.Hom k (coordinateHopfAlgebra k 2) S (binaryFormsSocle k d), f ≠ 0 := by
  have := Subcomodule.isSimpleOrder_of_isAtom hS
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k 2) S
  obtain ⟨d, g, hg⟩ := exists_hom_binaryFormsSocle_bijective_of_isSimpleOrder (k := k) (L := S)
  exact ⟨d, g, Comodule.Hom.ne_zero_of_injective hg.1⟩

variable [CharZero k]

/-- *The algebraic Peter–Weyl theorem for $`\operatorname{SL}_2`.* Over a field of characteristic
zero, the coordinate ring of $`\operatorname{SL}_2` is the direct sum, over the dominant weights
$`d : \mathbb{N}`, of the spaces $`L(d)^* \otimes L(d)`, where $`L(d)` is the simple representation
of highest weight $`d`: the socle of the binary forms of degree $`d`, which in characteristic zero
is all of them. The isomorphism sends $`\varphi \otimes v` in the summand of $`L(d)` to the matrix
coefficient $`g \mapsto \varphi(g v)`. The field need not be algebraically closed. -/
def peterWeylEquiv :
    (⨁ d : ℕ, Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) ≃ₗ[k]
      coordinateHopfAlgebra k 2 :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2))
    (fun _ _ hde g ↦ hom_binaryFormsSocle_eq_zero_of_ne hde g)
    (fun _ g ↦ exists_eq_smul_id_of_hom_binaryFormsSocle g)
    fun _ hS ↦ exists_hom_binaryFormsSocle_ne_zero_of_isAtom k hS

/-- The Peter–Weyl isomorphism of $`\operatorname{SL}_2` is the assembled coefficient map of the
simple representations. -/
@[simp]
theorem coe_peterWeylEquiv :
    ⇑(peterWeylEquiv k) = Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k 2) fun d : ℕ ↦ ↥(binaryFormsSocle k d) :=
  Coalgebra.IsLinearlyReductive.coe_peterWeylEquivOfForallExistsEqSmulId ..

variable {k} in
/-- The inverse Peter–Weyl isomorphism of $`\operatorname{SL}_2` sends the matrix coefficient of a
functional {lean}`φ` on $`L(d)` and a vector {lean}`v` of $`L(d)` to $`\varphi \otimes v` in the
summand of $`L(d)`. -/
@[simp]
theorem peterWeylEquiv_symm_matrixCoefficient (d : ℕ)
    (φ : Module.Dual k (binaryFormsSocle k d)) (v : binaryFormsSocle k d) :
    (peterWeylEquiv k).symm
        (Comodule.matrixCoefficient (C := coordinateHopfAlgebra k 2) φ v) =
      DirectSum.lof k ℕ
        (fun d ↦ Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) d (φ ⊗ₜ v) :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient ..

variable {k} in
/-- *Two-sided equivariance of the Peter–Weyl isomorphism of $`\operatorname{SL}_2`.* In
characteristic zero, the isomorphism $`\bigoplus L(d)^* \otimes L(d) \simeq O(\operatorname{SL}_2)`
intertwines the direct sum of the external coactions of the dual representations $`L(d)^*` and the
$`L(d)` with the two-sided regular coaction. So it is an isomorphism of representations of
$`\operatorname{SL}_2 \times \operatorname{SL}_2`, where $`(a, b)` acts on a function $`f` by
$`((a, b) \cdot f)(g) = f(a^{-1} g b)`, the first factor acts on the $`L(d)^*` and the second on the
$`L(d)`. -/
theorem biregularCoact_peterWeylEquiv
    (x : ⨁ d : ℕ, Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) :
    letI : ∀ d : ℕ, Comodule k (coordinateHopfAlgebra k 2 ⊗[k] coordinateHopfAlgebra k 2)
        (Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) := fun d ↦
      letI := Comodule.dual k (coordinateHopfAlgebra k 2) (binaryFormsSocle k d)
      Comodule.externalTensor
    Comodule.biregularCoact k (coordinateHopfAlgebra k 2) (peterWeylEquiv k x) =
      (peterWeylEquiv k).toLinearMap.rTensor
        (coordinateHopfAlgebra k 2 ⊗[k] coordinateHopfAlgebra k 2)
        (Comodule.directSumCoact (R := k)
          (C := coordinateHopfAlgebra k 2 ⊗[k] coordinateHopfAlgebra k 2)
          (fun d : ℕ ↦ Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) x) :=
  Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquivOfForallExistsEqSmulId ..

end TauCeti.SpecialLinear
