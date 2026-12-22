/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of comodules

Let $`(M_i)` be a family of right comodules over a coalgebra $`C`, indexed by an arbitrary type. The
direct sum $`\bigoplus_i M_i` is a comodule, with the coaction which on the summand $`M_i` is the
coaction of $`M_i` followed by the inclusion of $`M_i \otimes C` in $`(\bigoplus_i M_i) \otimes C`.
The inclusions of the summands are comodule morphisms, and a family of comodule morphisms
$`M_i \to N` assembles to a comodule morphism $`\bigoplus_i M_i \to N`: the direct sum is the
coproduct of the family of comodules. For the coordinate coalgebra of an affine monoid, this is the
direct sum of a family of representations.

For a finite family the direct sum is also the product
{name (scope := "TauCeti.Algebra.Coalgebra.Comodule.Product")}`TauCeti.Comodule.pi`.

## Main declarations

* {forward}`TauCeti.Comodule.directSumCoact`: the coaction of the direct sum.
* {forward}`TauCeti.Comodule.directSum`: the direct sum comodule structure on $`\bigoplus_i M_i`.
* {forward}`TauCeti.Comodule.directSumLof`: the inclusion of a summand, as a comodule morphism.
* {forward}`TauCeti.Comodule.directSumDesc`: the comodule morphism out of the direct sum induced by
  a family of comodule morphisms.
* {forward}`TauCeti.Comodule.directSum_hom_ext`: a comodule morphism out of the direct sum is
  determined by its values on the summands.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.Comodule

universe u v

noncomputable section

variable {R : Type u} [CommSemiring R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {ι : Type*} [DecidableEq ι]
variable (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
variable [∀ i, Comodule R C (M i)]

/-- The coaction on a direct sum of comodules: on the summand $`M_i` it is the coaction of $`M_i`
followed by the inclusion of $`M_i \otimes C` in $`(\bigoplus_i M_i) \otimes C`. -/
def directSumCoact : (⨁ i, M i) →ₗ[R] (⨁ i, M i) ⊗[R] C :=
  DirectSum.toModule R ι _ fun i ↦
    (DirectSum.lof R ι M i).rTensor C ∘ₗ coact (R := R) (C := C) (M := M i)

/-- The direct sum coaction on the summand $`M_i` is the coaction of $`M_i`. -/
@[simp]
theorem directSumCoact_lof (i : ι) (m : M i) :
    directSumCoact (R := R) (C := C) M (DirectSum.lof R ι M i m) =
      (DirectSum.lof R ι M i).rTensor C (coact (R := R) (C := C) m) := by
  rw [directSumCoact, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The direct sum coaction restricted to the summand $`M_i` is the coaction of $`M_i`. -/
theorem directSumCoact_comp_lof (i : ι) :
    directSumCoact (R := R) (C := C) M ∘ₗ DirectSum.lof R ι M i =
      (DirectSum.lof R ι M i).rTensor C ∘ₗ coact (R := R) (C := C) (M := M i) :=
  LinearMap.ext fun m ↦ directSumCoact_lof M i m

/-- The direct sum coaction is coassociative. -/
theorem directSumCoact_coassoc :
    TensorProduct.assoc R (⨁ i, M i) C C ∘ₗ (directSumCoact (R := R) (C := C) M).rTensor C ∘ₗ
        directSumCoact (R := R) (C := C) M =
      Coalgebra.comul.lTensor (⨁ i, M i) ∘ₗ directSumCoact (R := R) (C := C) M := by
  ext i m
  -- The associator and the comultiplication commute with the inclusion of the summand.
  have h₁ (t : (M i ⊗[R] C) ⊗[R] C) :
      TensorProduct.assoc R (⨁ i, M i) C C (((DirectSum.lof R ι M i).rTensor C).rTensor C t) =
        (DirectSum.lof R ι M i).rTensor (C ⊗[R] C) (TensorProduct.assoc R (M i) C C t) := by
    rw [LinearMap.rTensor_tensor, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h₂ (t : M i ⊗[R] C) :
      Coalgebra.comul.lTensor (⨁ i, M i) ((DirectSum.lof R ι M i).rTensor C t) =
        (DirectSum.lof R ι M i).rTensor (C ⊗[R] C) (Coalgebra.comul.lTensor (M i) t) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, directSumCoact_lof]
  rw [← LinearMap.comp_apply (LinearMap.rTensor C _) (LinearMap.rTensor C _),
    ← LinearMap.rTensor_comp, directSumCoact_comp_lof, LinearMap.rTensor_comp,
    LinearMap.comp_apply, h₁, h₂, coassoc_apply]

/-- The counit law of the direct sum coaction. -/
theorem lTensor_counit_comp_directSumCoact :
    Coalgebra.counit.lTensor (⨁ i, M i) ∘ₗ directSumCoact (R := R) (C := C) M =
      (TensorProduct.mk R (⨁ i, M i) R).flip 1 := by
  ext i m
  simp only [LinearMap.comp_apply, directSumCoact_lof, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, lTensor_counit_coact, LinearMap.rTensor_tmul]

/-- The direct sum of a family of comodules, with the coaction {name}`directSumCoact`.

Like {name (scope := "TauCeti.Algebra.Coalgebra.Comodule.Product")}`TauCeti.Comodule.pi`, this is
deliberately not a global instance: the summands may carry several comodule structures. -/
@[instance_reducible]
def directSum : Comodule R C (⨁ i, M i) where
  coact := directSumCoact M
  coassoc := directSumCoact_coassoc M
  lTensor_counit_comp_coact := lTensor_counit_comp_directSumCoact M

/-- The coaction of the direct sum comodule is {name}`directSumCoact`. -/
@[simp]
theorem directSum_coact :
    letI := directSum (R := R) (C := C) M
    coact (R := R) (C := C) (M := ⨁ i, M i) = directSumCoact M :=
  (rfl)

/-- The inclusion of the summand $`M_i` in the direct sum comodule, as a comodule morphism. -/
def directSumLof (i : ι) :
    letI := directSum (R := R) (C := C) M
    Hom R C (M i) (⨁ j, M j) :=
  letI := directSum (R := R) (C := C) M
  { toLinearMap := DirectSum.lof R ι M i
    map_coact := (directSumCoact_comp_lof M i).symm }

/-- The underlying linear map of {name}`directSumLof` is {name}`DirectSum.lof`. -/
@[simp]
theorem directSumLof_toLinearMap (i : ι) :
    letI := directSum (R := R) (C := C) M
    (directSumLof (R := R) (C := C) M i).toLinearMap = DirectSum.lof R ι M i :=
  (rfl)

/-- Evaluating {name}`directSumLof` is {name}`DirectSum.lof`. -/
@[simp]
theorem directSumLof_apply (i : ι) (m : M i) :
    letI := directSum (R := R) (C := C) M
    directSumLof (R := R) (C := C) M i m = DirectSum.lof R ι M i m :=
  (rfl)

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- The comodule morphism out of a direct sum of comodules induced by a family of comodule
morphisms: the direct sum is the coproduct of the family. -/
def directSumDesc (f : ∀ i, Hom R C (M i) N) :
    letI := directSum (R := R) (C := C) M
    Hom R C (⨁ i, M i) N :=
  letI := directSum (R := R) (C := C) M
  { toLinearMap := DirectSum.toModule R ι N fun i ↦ (f i).toLinearMap
    map_coact := by
      ext i m
      have h (t : M i ⊗[R] C) :
          TensorProduct.map (DirectSum.toModule R ι N fun i ↦ (f i).toLinearMap) LinearMap.id
              ((DirectSum.lof R ι M i).rTensor C t) =
            TensorProduct.map (f i).toLinearMap LinearMap.id t := by
        induction t using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x c => simp
      simp only [LinearMap.comp_apply, directSum_coact, directSumCoact_lof,
        DirectSum.toModule_lof]
      rw [h]
      exact (f i).map_coact_apply m }

/-- The underlying linear map of {name}`directSumDesc` is {name}`DirectSum.toModule`. -/
@[simp]
theorem directSumDesc_toLinearMap (f : ∀ i, Hom R C (M i) N) :
    letI := directSum (R := R) (C := C) M
    (directSumDesc M f).toLinearMap = DirectSum.toModule R ι N fun i ↦ (f i).toLinearMap :=
  (rfl)

/-- On the summand $`M_i`, {name}`directSumDesc` is the {lean}`i`-th morphism of the family. -/
@[simp]
theorem directSumDesc_lof (f : ∀ i, Hom R C (M i) N) (i : ι) (m : M i) :
    letI := directSum (R := R) (C := C) M
    directSumDesc M f (DirectSum.lof R ι M i m) = f i m :=
  DirectSum.toModule_lof R i m

/-- A comodule morphism out of a direct sum of comodules is determined by its values on the
summands. -/
theorem directSum_hom_ext {f g : letI := directSum (R := R) (C := C) M; Hom R C (⨁ i, M i) N}
    (h : ∀ (i : ι) (m : M i), f (DirectSum.lof R ι M i m) = g (DirectSum.lof R ι M i m)) :
    f = g :=
  letI := directSum (R := R) (C := C) M
  Hom.toLinearMap_injective <| DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ h i m

end

end TauCeti.Comodule
