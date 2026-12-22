/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Classification
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.PeterWeyl
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.AbsolutelySimple
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic Peter–Weyl theorem for $`\operatorname{GL}_n`

Let $`k` be a field. The simple rational representations of $`\operatorname{GL}_n` over $`k` are the
representations $`L(d)` ({name}`TauCeti.GeneralLinear.simpleSubcomodule`), one for each dominant
weight $`d = (d_1 \ge d_2 \ge \cdots \ge d_n)` of $`\operatorname{GL}_n`
({name}`TauCeti.GeneralLinear.existsUnique_hom_simpleSubcomodule_bijective`). A linear functional
$`\varphi` on $`L(d)` and a vector $`v` of $`L(d)` have a matrix coefficient, the regular function
$`g \mapsto \varphi(g v)` on $`\operatorname{GL}_n`, and the matrix coefficients of all the $`L(d)`
assemble into one linear map

```
⨁_{d dominant} L(d)* ⊗ L(d) → O(GLₙ).
```

This file proves the following about it.

* Over every field, in every characteristic, the map is injective
  ({forward}`TauCeti.GeneralLinear.directSumMatrixCoefficientTensor_simpleSubcomodule_injective`):
  the coefficient spaces of the $`L(d)` are independent, and the coefficient space of $`L(d)` is
  $`L(d)^* \otimes L(d)`. The field need not be algebraically closed, because the endomorphisms of
  each $`L(d)` are scalars.
* Over every field, the coefficient spaces of the simple representations of $`\operatorname{GL}_n`
  are the coefficient spaces of the $`L(d)`
  ({forward}`TauCeti.GeneralLinear.range_matrixCoefficientSubmodule_simpleSubcomodule`), and
  distinct dominant weights have distinct coefficient spaces
  ({forward}`TauCeti.GeneralLinear.matrixCoefficientSubmodule_simpleSubcomodule_injective`). So the
  dominant weights index the simple coefficient spaces of the coordinate ring in every
  characteristic, whether or not these spaces span it.
* If $`\operatorname{GL}_n` is linearly reductive over $`k`, the map is an isomorphism
  ({forward}`TauCeti.GeneralLinear.peterWeylEquiv`): the coordinate ring of $`\operatorname{GL}_n`
  is the direct sum of the $`L(d)^* \otimes L(d)` over the dominant weights $`d`. Equivalently, the
  coordinate ring is the internal direct sum of the coefficient spaces of the $`L(d)`
  ({forward}`TauCeti.GeneralLinear.isInternal_matrixCoefficientSubmodule_simpleSubcomodule`). The
  hypothesis holds over every field of characteristic zero
  ({name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic")}`TauCeti.GeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra`),
  and for $`n \ge 2` only there
  ({name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Characteristic")}`TauCeti.GeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra_iff`).
* The isomorphism is an isomorphism of representations of
  $`\operatorname{GL}_n \times \operatorname{GL}_n`
  ({forward}`TauCeti.GeneralLinear.biregularCoact_peterWeylEquiv`), for the action
  $`((a, b) \cdot f)(g) = f(a^{-1} g b)` on functions, the first factor acting on the $`L(d)^*` and
  the second on the $`L(d)`.

No surjectivity is asserted when $`\operatorname{GL}_n` is not linearly reductive.

## Main declarations

* {forward}`TauCeti.GeneralLinear.directSumMatrixCoefficientTensor_simpleSubcomodule_injective`: the
  coefficient map of the simple representations of $`\operatorname{GL}_n` is injective over every
  field.
* {forward}`TauCeti.GeneralLinear.range_matrixCoefficientSubmodule_simpleSubcomodule` and
  {forward}`TauCeti.GeneralLinear.matrixCoefficientSubmodule_simpleSubcomodule_injective`: the
  simple coefficient spaces of the coordinate ring of $`\operatorname{GL}_n` are indexed by the
  dominant weights, over every field.
* {forward}`TauCeti.GeneralLinear.peterWeylEquiv`: the algebraic Peter–Weyl isomorphism of a
  linearly reductive $`\operatorname{GL}_n`, indexed by the dominant weights.
* {forward}`TauCeti.GeneralLinear.peterWeylEquiv_symm_matrixCoefficient`: its inverse on a matrix
  coefficient.
* {forward}`TauCeti.GeneralLinear.isInternal_matrixCoefficientSubmodule_simpleSubcomodule`: the
  coordinate ring is the internal direct sum of the coefficient spaces of the $`L(d)`.
* {forward}`TauCeti.GeneralLinear.biregularCoact_peterWeylEquiv`: the two-sided equivariance of the
  Peter–Weyl isomorphism.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed. (2003), I.3.7 and II.2.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 12 and Theorem 22.2.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : ℕ)

/-- *The matrix coefficients of the simple representations of $`\operatorname{GL}_n` are
independent.* Over every field, the coefficient map
$`\bigoplus L(d)^* \otimes L(d) \to O(\operatorname{GL}_n)` of the simple representations $`L(d)` of
dominant highest weight $`d`, sending $`\varphi \otimes v` in the summand of $`L(d)` to the function
$`g \mapsto \varphi(g v)`, is injective. -/
theorem directSumMatrixCoefficientTensor_simpleSubcomodule_injective :
    Function.Injective (Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k n) fun d : DominantWeight n ↦ ↥(simpleSubcomodule k d)) :=
  Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id _
    (fun _ _ hd φ ↦ hom_simpleSubcomodule_eq_zero_of_ne hd φ)
    fun _ φ ↦ exists_eq_smul_id_of_isSimpleOrder φ

/-- Every simple representation of $`\operatorname{GL}_n` has a nonzero morphism to the simple
representation $`L(d)` of some dominant highest weight $`d`, to which it is isomorphic. -/
private theorem exists_hom_simpleSubcomodule_ne_zero (L : Type*) [AddCommGroup L] [Module k L]
    [Comodule k (coordinateHopfAlgebra k n) L]
    [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)] :
    ∃ d : DominantWeight n,
      ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (simpleSubcomodule k d), φ ≠ 0 := by
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k n) L
  obtain ⟨d, ⟨φ, hφ⟩, -⟩ := existsUnique_hom_simpleSubcomodule_bijective k n L
  exact ⟨d, φ, Comodule.Hom.ne_zero_of_injective hφ.1⟩

/-- *Distinct dominant weights have distinct coefficient spaces.* Over every field, the coefficient
spaces in the coordinate ring of $`\operatorname{GL}_n` of the simple representations $`L(d)` and
$`L(d')` of dominant highest weights $`d \ne d'` are different. -/
theorem matrixCoefficientSubmodule_simpleSubcomodule_injective :
    Function.Injective fun d : DominantWeight n ↦ Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k n) (M := simpleSubcomodule k d) := fun d d' hdd' ↦ by
  obtain ⟨φ, hφ⟩ := Comodule.matrixCoefficientSubmodule_eq_iff.mp hdd'
  exact by_contra fun hd ↦ hφ (hom_simpleSubcomodule_eq_zero_of_ne hd φ)

/-- *The simple coefficient spaces of $`\operatorname{GL}_n` are indexed by the dominant weights.*
Over every field, in every characteristic, the coefficient spaces of the simple representations of
$`\operatorname{GL}_n` are exactly the coefficient spaces of the representations $`L(d)` of dominant
highest weight $`d`. -/
theorem range_matrixCoefficientSubmodule_simpleSubcomodule :
    (Set.range fun d : DominantWeight n ↦ Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k n) (M := simpleSubcomodule k d)) =
      Comodule.simpleCoefficientSubmodules k (coordinateHopfAlgebra k n) := by
  refine Set.Subset.antisymm ?_ fun P hP ↦ ?_
  · rintro _ ⟨d, rfl⟩
    exact Comodule.matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules
  · obtain ⟨M, hM, rfl⟩ := Comodule.mem_simpleCoefficientSubmodules.mp hP
    obtain ⟨d, φ, hφ⟩ := exists_hom_simpleSubcomodule_ne_zero k n M
    exact ⟨d, (Comodule.matrixCoefficientSubmodule_eq_of_ne_zero hφ).symm⟩

variable {k n} (h : linearlyReductiveCommHopfAlgProperty k (coordinateHopfAlgebra k n))

/-- *The algebraic Peter–Weyl theorem for $`\operatorname{GL}_n`.* If $`\operatorname{GL}_n` is
linearly reductive over the field {lean}`k`, as it is in characteristic zero, the coordinate ring of
$`\operatorname{GL}_n` is the direct sum, over the dominant weights $`d`, of the spaces
$`L(d)^* \otimes L(d)`, where $`L(d)` is the simple representation of highest weight $`d`. The
isomorphism sends $`\varphi \otimes v` in the summand of $`L(d)` to the matrix coefficient
$`g \mapsto \varphi(g v)`. The field need not be algebraically closed. -/
def peterWeylEquiv :
    (⨁ d : DominantWeight n, Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d)
      ≃ₗ[k] coordinateHopfAlgebra k n :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp h)
    (fun _ _ hd φ ↦ hom_simpleSubcomodule_eq_zero_of_ne hd φ)
    (fun _ φ ↦ exists_eq_smul_id_of_isSimpleOrder φ)
    fun S hS ↦
      haveI := Subcomodule.isSimpleOrder_of_isAtom hS
      exists_hom_simpleSubcomodule_ne_zero k n S

/-- The Peter–Weyl isomorphism of $`\operatorname{GL}_n` is the assembled coefficient map of the
simple representations. -/
@[simp]
theorem coe_peterWeylEquiv :
    ⇑(peterWeylEquiv h) = Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k n) fun d : DominantWeight n ↦ ↥(simpleSubcomodule k d) :=
  Coalgebra.IsLinearlyReductive.coe_peterWeylEquivOfForallExistsEqSmulId ..

/-- The inverse Peter–Weyl isomorphism of $`\operatorname{GL}_n` sends the matrix coefficient of a
functional {lean}`φ` on $`L(d)` and a vector {lean}`v` of $`L(d)` to $`\varphi \otimes v` in the
summand of $`L(d)`. -/
@[simp]
theorem peterWeylEquiv_symm_matrixCoefficient (d : DominantWeight n)
    (φ : Module.Dual k (simpleSubcomodule k d)) (v : simpleSubcomodule k d) :
    (peterWeylEquiv h).symm
        (Comodule.matrixCoefficient (C := coordinateHopfAlgebra k n) φ v) =
      DirectSum.lof k (DominantWeight n)
        (fun d ↦ Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) d (φ ⊗ₜ v) :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient ..

include h in
/-- *The coordinate ring of $`\operatorname{GL}_n` is the direct sum of the simple coefficient
spaces.* If $`\operatorname{GL}_n` is linearly reductive over the field {lean}`k`, as it is in
characteristic zero, the coordinate ring of $`\operatorname{GL}_n` is the internal direct sum, over
the dominant weights $`d`, of the coefficient spaces of the simple representations $`L(d)`: the
spaces of the functions $`g \mapsto \varphi(g v)` for $`\varphi` a functional on $`L(d)` and $`v` a
vector of $`L(d)`. -/
theorem isInternal_matrixCoefficientSubmodule_simpleSubcomodule :
    DirectSum.IsInternal fun d : DominantWeight n ↦ Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k n) (M := simpleSubcomodule k d) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Comodule.iSupIndep_matrixCoefficientSubmodule _
      fun _ _ hd φ ↦ hom_simpleSubcomodule_eq_zero_of_ne hd φ) ?_
  rw [← Comodule.range_directSumMatrixCoefficientTensor, LinearMap.range_eq_top,
    ← coe_peterWeylEquiv h]
  exact (peterWeylEquiv h).surjective

/-- *Two-sided equivariance of the Peter–Weyl isomorphism of $`\operatorname{GL}_n`.* If
$`\operatorname{GL}_n` is linearly reductive over the field {lean}`k`, the isomorphism
$`\bigoplus L(d)^* \otimes L(d) \simeq O(\operatorname{GL}_n)` intertwines the direct sum of the
external coactions of the dual representations $`L(d)^*` and the $`L(d)` with the two-sided regular
coaction. So it is an isomorphism of representations of
$`\operatorname{GL}_n \times \operatorname{GL}_n`, where $`(a, b)` acts on a function $`f` by
$`((a, b) \cdot f)(g) = f(a^{-1} g b)`, the first factor acts on the $`L(d)^*` and the second on the
$`L(d)`. -/
theorem biregularCoact_peterWeylEquiv
    (x : ⨁ d : DominantWeight n,
      Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) :
    letI : ∀ d : DominantWeight n,
        Comodule k (coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n)
          (Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) := fun d ↦
      letI := Comodule.dual k (coordinateHopfAlgebra k n) (simpleSubcomodule k d)
      Comodule.externalTensor
    Comodule.biregularCoact k (coordinateHopfAlgebra k n) (peterWeylEquiv h x) =
      (peterWeylEquiv h).toLinearMap.rTensor
        (coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n)
        (Comodule.directSumCoact (R := k)
          (C := coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n)
          (fun d : DominantWeight n ↦
            Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) x) :=
  Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquivOfForallExistsEqSmulId ..

end TauCeti.GeneralLinear
