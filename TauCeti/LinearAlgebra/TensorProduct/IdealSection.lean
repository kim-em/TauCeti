/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Tower

set_option doc.verso true

/-!
# Tensoring a module with an ideal and scalar-unit equivalences

For a commutative semiring $`R`, an ideal $`I` of $`R`, an $`R`-algebra $`S`, and an $`S`-module
$`M`, the multiplication map
{forward (full := TensorProduct.AlgebraTensorModule.idealMul)}`idealMul`, an $`S`-linear map
$`M \otimes_R I \to M`, sends $`m \otimes x` to $`x \cdot m` (with $`x` viewed in $`R`), and for
any $`t \in I`, the section
{forward (full := TensorProduct.AlgebraTensorModule.idealSection)}`idealSection`, an $`S`-linear
map $`M \to M \otimes_R I`, sends $`m` to $`m \otimes t`. When $`S` is commutative,
{forward (full := TensorProduct.AlgebraTensorModule.idealSection)}`idealSection` and
{forward (full := TensorProduct.AlgebraTensorModule.idealMul)}`idealMul` compose in both orders to
scalar multiplication by the image of $`t` in $`S` under {name}`algebraMap`.

Hence {forward (full := TensorProduct.AlgebraTensorModule.idealMul)}`idealMul` is an $`S`-linear
equivalence whenever the image of $`t` in $`S` is a unit
({forward (full := TensorProduct.AlgebraTensorModule.idealMulEquivOfIsUnit)}`idealMulEquivOfIsUnit`),
and more generally its base change along any $`S`-algebra $`K` in which the image of $`t` is a
unit, obtained by tensoring on the left with a $`K`-module $`N` over $`S`
({name (full := TensorProduct.AlgebraTensorModule.lTensor)}`AlgebraTensorModule.lTensor`), is a
$`K`-linear equivalence $`N \otimes_S (M \otimes_R I) \simeq N \otimes_S M`
({forward (full := TensorProduct.AlgebraTensorModule.lTensorIdealMulEquivOfIsUnit)}`lTensorIdealMulEquivOfIsUnit`).

Its proofs go through the general
{name (full := TensorProduct.AlgebraTensorModule.lTensorEquivOfCompEqSmul)}`lTensorEquivOfCompEqSmul`
in {module}`TauCeti.LinearAlgebra.TensorProduct.Tower`.

## References

* ShortProof: grh-lean,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207`, file
  [grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean][PeriodCoefficients] (declaration
  [New.Variety.exists\_comp\_eq\_tau\_smul\_id][PeriodCoefficients-227]); Apache 2.0, Copyright 2026
  Anthropic, PBC. Generalized from the source's ring [Ainf][Ainf-76], its ideal
  [wittOfMaxIdeal][ArtinSchreierSequence-61], its element [tau][Ainf-172], and its algebra $`S`
  to an arbitrary ideal $`I` of a commutative semiring $`R`, an element $`t \in I`, an $`S`-module
  $`M`, and base change to an $`S`-algebra $`K` in which $`t` becomes a unit.

[PeriodCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
[PeriodCoefficients-227]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean#L227
[Ainf-76]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L76
[Ainf-172]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L172
[ArtinSchreierSequence-61]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/ArtinSchreierSequence.lean#L61
-/

public section

open scoped TensorProduct

namespace TensorProduct.AlgebraTensorModule

section IdealSection

variable (R S M : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The {lean}`S`-linear multiplication map {lean}`M ⊗[R] I →ₗ[S] M` sending $`m \otimes x` to
$`(x : R) \cdot m`. -/
def idealMul (I : Ideal R) : M ⊗[R] I →ₗ[S] M :=
  (AlgebraTensorModule.rid R S M).toLinearMap.comp (AlgebraTensorModule.lTensor S M I.subtype)

@[simp]
theorem idealMul_tmul (I : Ideal R) (m : M) (x : I) :
    idealMul R S M I (m ⊗ₜ[R] x) = (x : R) • m := by
  simp [idealMul]

/-- For $`t \in I`, the {lean}`S`-linear map {lean}`M →ₗ[S] M ⊗[R] I` sending $`m` to
$`m \otimes \langle t, ht \rangle`. -/
def idealSection {I : Ideal R} {t : R} (ht : t ∈ I) : M →ₗ[S] M ⊗[R] I :=
  (AlgebraTensorModule.mk R S M I).flip ⟨t, ht⟩

@[simp]
theorem idealSection_apply {I : Ideal R} {t : R} (ht : t ∈ I) (m : M) :
    idealSection R S M ht m = m ⊗ₜ[R] (⟨t, ht⟩ : I) := by
  simp [idealSection]

end IdealSection

section IdealSectionComm

variable (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Composing {name}`idealMul` followed by {name}`idealSection` equals scalar multiplication by
{lean}`algebraMap R S t`. -/
theorem idealSection_comp_idealMul {I : Ideal R} {t : R} (ht : t ∈ I) :
    idealSection R S M ht ∘ₗ idealMul R S M I = algebraMap R S t • LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro m x
  have hcomm : (x : R) • (⟨t, ht⟩ : I) = t • x := Subtype.ext (mul_comm (x : R) t)
  simp [← tmul_smul, hcomm, Algebra.smul_def]

/-- Composing {name}`idealSection` followed by {name}`idealMul` equals scalar multiplication by
{lean}`algebraMap R S t`. -/
theorem idealMul_comp_idealSection {I : Ideal R} {t : R} (ht : t ∈ I) :
    idealMul R S M I ∘ₗ idealSection R S M ht = algebraMap R S t • LinearMap.id := by
  ext m
  simp [algebraMap_smul]

/-- If $`t \in I` maps to a unit in {lean}`S`, then {name}`idealMul` is an {lean}`S`-linear
equivalence {lean}`M ⊗[R] I ≃ₗ[S] M`. -/
noncomputable def idealMulEquivOfIsUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) : M ⊗[R] I ≃ₗ[S] M :=
  LinearEquiv.ofLinearMap (idealMul R S M I)
    ((hu.unit⁻¹ : Sˣ) • idealSection R S M ht)
    (by
      rw [LinearMap.comp_smul, idealMul_comp_idealSection, ← smul_assoc,
        Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])
    (by
      rw [LinearMap.smul_comp, idealSection_comp_idealMul, ← smul_assoc,
        Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])

@[simp]
theorem idealMulEquivOfIsUnit_toLinearMap {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) :
    (idealMulEquivOfIsUnit R S M ht hu).toLinearMap = idealMul R S M I := by
  simp [idealMulEquivOfIsUnit]

@[simp]
theorem idealMulEquivOfIsUnit_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) (y : M ⊗[R] I) :
    idealMulEquivOfIsUnit R S M ht hu y = idealMul R S M I y := by
  simp [idealMulEquivOfIsUnit]

@[simp]
theorem idealMulEquivOfIsUnit_symm_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) (m : M) :
    (idealMulEquivOfIsUnit R S M ht hu).symm m = (hu.unit⁻¹ : Sˣ) • idealSection R S M ht m := by
  simp [idealMulEquivOfIsUnit]

/-- If $`t \in I` maps to a unit in {lean}`S`, then {lean}`idealMul : M ⊗[R] I →ₗ[S] M` is
bijective. -/
theorem bijective_idealMul_of_isUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) : Function.Bijective (idealMul R S M I) :=
  (idealMulEquivOfIsUnit R S M ht hu).bijective

end IdealSectionComm

section BaseChange

variable (R S K M N : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring K]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N]

/-- After tensoring on the left with a {lean}`K`-module {lean}`N` over {lean}`S`, composing
{name}`idealMul` followed by {name}`idealSection` equals scalar multiplication by
{lean}`algebraMap R K t`. -/
theorem lTensor_idealSection_comp_lTensor_idealMul {I : Ideal R} {t : R} (ht : t ∈ I) :
    AlgebraTensorModule.lTensor K N (idealSection R S M ht) ∘ₗ
        AlgebraTensorModule.lTensor K N (idealMul R S M I) =
      algebraMap R K t • LinearMap.id := by
  rw [lTensor_comp_lTensor_eq_smul_id K N (idealSection_comp_idealMul R S M ht),
    ← IsScalarTower.algebraMap_apply R S K t]

/-- After tensoring on the left with a {lean}`K`-module {lean}`N` over {lean}`S`, composing
{name}`idealSection` followed by {name}`idealMul` equals scalar multiplication by
{lean}`algebraMap R K t`. -/
theorem lTensor_idealMul_comp_lTensor_idealSection {I : Ideal R} {t : R} (ht : t ∈ I) :
    AlgebraTensorModule.lTensor K N (idealMul R S M I) ∘ₗ
        AlgebraTensorModule.lTensor K N (idealSection R S M ht) =
      algebraMap R K t • LinearMap.id := by
  rw [lTensor_comp_lTensor_eq_smul_id K N (idealMul_comp_idealSection R S M ht),
    ← IsScalarTower.algebraMap_apply R S K t]

/-- If $`t \in I` maps to a unit in {lean}`K`, then tensoring {lean}`idealMul : M ⊗[R] I →ₗ[S] M` on
the left with any {lean}`K`-module {lean}`N` over {lean}`S` yields a {lean}`K`-linear equivalence
{lean}`N ⊗[S] (M ⊗[R] I) ≃ₗ[K] N ⊗[S] M`. -/
noncomputable def lTensorIdealMulEquivOfIsUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) : N ⊗[S] (M ⊗[R] I) ≃ₗ[K] N ⊗[S] M :=
  lTensorEquivOfCompEqSmul K N (idealMul R S M I) (idealSection R S M ht)
    (idealSection_comp_idealMul R S M ht) (idealMul_comp_idealSection R S M ht)
    (by rwa [← IsScalarTower.algebraMap_apply R S K t])

@[simp]
theorem lTensorIdealMulEquivOfIsUnit_toLinearMap {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).toLinearMap =
      AlgebraTensorModule.lTensor K N (idealMul R S M I) := by
  simp [lTensorIdealMulEquivOfIsUnit]

@[simp]
theorem lTensorIdealMulEquivOfIsUnit_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) (x : N ⊗[S] (M ⊗[R] I)) :
    lTensorIdealMulEquivOfIsUnit R S K M N ht hu x =
      AlgebraTensorModule.lTensor K N (idealMul R S M I) x := by
  simp [lTensorIdealMulEquivOfIsUnit]

@[simp]
theorem lTensorIdealMulEquivOfIsUnit_symm_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) (x : N ⊗[S] M) :
    (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).symm x =
      (hu.unit⁻¹ : Kˣ) • AlgebraTensorModule.lTensor K N (idealSection R S M ht) x :=
  lTensorEquivOfCompEqSmul_symm_apply_of_val_eq K N _ _ _ _ _ hu.unit
    (by rw [IsUnit.unit_spec, IsScalarTower.algebraMap_apply R S K t]) x

/-- If $`t \in I` maps to a unit in {lean}`K`, then {lean}`lTensor K N (idealMul R S M I)` is
bijective. -/
theorem bijective_lTensor_idealMul_of_isUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    Function.Bijective (AlgebraTensorModule.lTensor K N (idealMul R S M I)) := by
  rw [show ⇑(AlgebraTensorModule.lTensor K N (idealMul R S M I)) =
      ⇑(lTensorIdealMulEquivOfIsUnit R S K M N ht hu) from
    funext fun x ↦ (lTensorIdealMulEquivOfIsUnit_apply R S K M N ht hu x).symm]
  exact (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).bijective

end BaseChange

end TensorProduct.AlgebraTensorModule
