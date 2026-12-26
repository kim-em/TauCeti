/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded pieces of an algebra tensored on the right with an algebra

For a family of submodules $`\mathcal{A} i` of an $`R`-module $`A` and an $`R`-module $`H`,
Mathlib's {name}`DirectSum.decomposeTensor` applied to 𝒜, $`H` and $`i` is the image of
$`\mathcal{A} i \otimes_{R} H` in $`A \otimes_{R} H`; it is a decomposition of $`A \otimes_{R} H`
when $`\mathcal{A}` is one of $`A`. When $`A` and $`H` are $`R`-algebras and $`\mathcal{A}` is a
graded monoid, these pieces multiply according to the grading of $`A`: $`A \otimes_{R} H` is graded
with $`H` in degree zero.

This is the right-handed companion of Mathlib's
{name (scope := "Mathlib.RingTheory.GradedAlgebra.TensorProduct")}`GradedAlgebra.baseChange`, which
grades $`S \otimes_{R} A` by the pieces {name}`Submodule.baseChange` of 𝒜 i to S. The right-handed
form is the one met by coactions (which are $`R`-linear maps from $`V` to $`V \otimes_{R} H`) of
comodules: an algebra homomorphism over $`R` from $`A` to $`A \otimes_{R} H` sending generators of
degree one into the degree-one piece preserves every degree.

## Main results

* {forward}`TauCeti.DirectSum.tmul_mem_decomposeTensor`: a pure tensor with homogeneous left factor
  is homogeneous of the same degree.
* {forward}`TauCeti.DirectSum.decomposeTensor.gradedOne` and
  {forward}`TauCeti.DirectSum.decomposeTensor.gradedMul`: tensoring preserves the unit and
  multiplication grading separately, without requiring a decomposition into a direct sum; the
  multiplicative statement holds for non-unital, non-associative algebras.
* {forward}`TauCeti.DirectSum.decomposeTensor.gradedMonoid`: the pieces
  $`\operatorname{decomposeTensor}(\mathcal{A}, H, i)` form a graded monoid.
* {forward}`TauCeti.DirectSum.mul_mem_range_mapIncl`: when both factors are graded, the images of
  the tensor products of pieces multiply according to the bigrading.
* {forward}`TauCeti.DirectSum.mapIncl_map_lift_gMulLHom`: multiplying the pieces of both factors
  with {name}`DirectSum.gMulLHom` agrees with the multiplication of $`A \otimes_{R} H`.
-/

public section

open scoped TensorProduct

open DirectSum

namespace TauCeti.DirectSum

variable {ι R A H : Type*} [CommSemiring R]

section Module

variable [AddCommMonoid A] [Module R A] [AddCommMonoid H] [Module R H] {𝒜 : ι → Submodule R A}

/-- A pure tensor whose left factor lies in {lean}`𝒜 i` lies in the {lean}`i`-th piece of
$`A \otimes_{R} H`. -/
theorem tmul_mem_decomposeTensor {i : ι} {a : A} (ha : a ∈ 𝒜 i) (h : H) :
    a ⊗ₜ[R] h ∈ decomposeTensor 𝒜 H i := by
  rw [decomposeTensor_apply]
  exact ⟨⟨a, ha⟩ ⊗ₜ[R] h, LinearMap.rTensor_tmul _ _ _ _⟩

end Module

section One

variable [AddCommMonoidWithOne A] [Module R A] [AddCommMonoidWithOne H] [Module R H]
  (𝒜 : ι → Submodule R A)

/-- If $`1 : A` has degree zero, so does $`1 : A \otimes_{R} H`. -/
instance decomposeTensor.gradedOne [Zero ι] [SetLike.GradedOne 𝒜] :
    SetLike.GradedOne (decomposeTensor 𝒜 H) where
  one_mem := tmul_mem_decomposeTensor (SetLike.one_mem_graded 𝒜) 1

end One

section Mul

variable [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocSemiring H] [Module R H] [SMulCommClass R H H] [IsScalarTower R H H]
  (𝒜 : ι → Submodule R A)

/-- Tensoring on the right preserves graded multiplication; the index type only needs addition
and the algebras need be neither unital nor associative. -/
instance decomposeTensor.gradedMul [Add ι] [SetLike.GradedMul 𝒜] :
    SetLike.GradedMul (decomposeTensor 𝒜 H) where
  mul_mem i j x y hx hy := by
    rw [decomposeTensor_apply] at hx hy
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    induction x using TensorProduct.inductionOn with
    | tmul a h =>
      induction y using TensorProduct.inductionOn with
      | tmul b k =>
        simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
        exact tmul_mem_decomposeTensor (SetLike.mul_mem_graded a.property b.property) _
      | add y₁ y₂ h₁ h₂ =>
        simpa only [map_add, mul_add] using add_mem h₁ h₂
    | add x₁ x₂ h₁ h₂ =>
      simpa only [map_add, add_mul] using add_mem h₁ h₂

/-- Bidegrees add under multiplication: if {lean}`x` lies in the image of {lean}`𝒜 i ⊗[R] ℬ k` and
{lean}`y` in the image of {lean}`𝒜 j ⊗[R] ℬ l`, then $`x \cdot y` lies in the image of
{lean}`𝒜 (i + j) ⊗[R] ℬ (k + l)`. -/
theorem mul_mem_range_mapIncl {κ : Type*} [Add ι] [Add κ] [SetLike.GradedMul 𝒜]
    {ℬ : κ → Submodule R H} [SetLike.GradedMul ℬ] {i j : ι} {k l : κ} {x y : A ⊗[R] H}
    (hx : x ∈ LinearMap.range (TensorProduct.mapIncl (𝒜 i) (ℬ k)))
    (hy : y ∈ LinearMap.range (TensorProduct.mapIncl (𝒜 j) (ℬ l))) :
    x * y ∈ LinearMap.range (TensorProduct.mapIncl (𝒜 (i + j)) (ℬ (k + l))) := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  induction x using TensorProduct.inductionOn with
  | tmul a h =>
    induction y using TensorProduct.inductionOn with
    | tmul b g =>
      refine ⟨⟨_, SetLike.mul_mem_graded a.property b.property⟩ ⊗ₜ
        ⟨_, SetLike.mul_mem_graded h.property g.property⟩, ?_⟩
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add y₁ y₂ h₁ h₂ =>
      simpa only [map_add, mul_add] using add_mem h₁ h₂
  | add x₁ x₂ h₁ h₂ =>
    simpa only [map_add, add_mul] using add_mem h₁ h₂

end Mul

variable [Semiring A] [Algebra R A] [Semiring H] [Algebra R H] (𝒜 : ι → Submodule R A)

/-- The pieces of $`A \otimes_{R} H` induced by a graded monoid {lean}`𝒜` on {lean}`A` form a graded
monoid, with the right tensor factor {lean}`H` in degree zero. -/
instance decomposeTensor.gradedMonoid [AddMonoid ι] [SetLike.GradedMonoid 𝒜] :
    SetLike.GradedMonoid (decomposeTensor 𝒜 H) where
  toGradedOne := inferInstance
  toGradedMul := inferInstance

/-- Multiplying the pieces of both tensor factors at once, with {name}`DirectSum.gMulLHom` on each
side, agrees with the multiplication of $`A \otimes_{R} H`: for {lean}`x` in {lean}`𝒜 i ⊗[R] ℬ k`
and {lean}`y` in {lean}`𝒜 j ⊗[R] ℬ l`, the image of $`x \otimes y` in
{lean}`𝒜 (i + j) ⊗[R] ℬ (k + l)` includes to $`x \cdot y`. -/
theorem mapIncl_map_lift_gMulLHom [AddMonoid ι] [SetLike.GradedMonoid 𝒜] {κ : Type*}
    [AddMonoid κ] (ℬ : κ → Submodule R H) [SetLike.GradedMonoid ℬ] {i j : ι} {k l : κ}
    (x : 𝒜 i ⊗[R] ℬ k) (y : 𝒜 j ⊗[R] ℬ l) :
    TensorProduct.mapIncl _ _ (TensorProduct.map
        (TensorProduct.lift (DirectSum.gMulLHom R fun i ↦ 𝒜 i))
        (TensorProduct.lift (DirectSum.gMulLHom R fun k ↦ ℬ k))
        (TensorProduct.tensorTensorTensorComm R _ _ _ _ (x ⊗ₜ y))) =
      TensorProduct.mapIncl _ _ x * TensorProduct.mapIncl _ _ y := by
  induction x using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp [TensorProduct.mapIncl, Algebra.TensorProduct.tmul_mul_tmul, DirectSum.gMulLHom,
        SetLike.coe_gMul]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hy']
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hx']

end TauCeti.DirectSum
