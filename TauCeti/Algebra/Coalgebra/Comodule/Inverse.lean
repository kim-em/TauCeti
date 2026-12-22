/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import TauCeti.Algebra.Coalgebra.Comodule.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverses of comodule morphisms

Let $`f` be an endomorphism of a right $`C`-comodule $`M`. If the underlying linear map of $`f` is
invertible, its inverse again commutes with the coaction: from
$`\rho \circ f = (f \otimes 1) \circ \rho`, composing with $`f^{-1}` on both sides gives
$`\rho \circ f^{-1} = (f^{-1} \otimes 1) \circ \rho`. Using {name}`Ring.inverse` in the endomorphism
ring {name}`Module.End` of the $`R`-module $`M`, which is zero on non-units, this gives a comodule
endomorphism {forward}`TauCeti.Comodule.Hom.ringInverse` of $`f` for every $`f`, with no
invertibility hypothesis.

The same computation shows that the inverse of a bijective comodule morphism
$`f : M \longrightarrow N` between two comodules is a comodule morphism
{forward}`TauCeti.Comodule.Hom.inverse` of $`f`.

## Main definitions

* {forward}`TauCeti.Comodule.Hom.ringInverse`: the comodule endomorphism with underlying linear map
  {name}`Ring.inverse` applied to $`f`.
* {forward}`TauCeti.Comodule.Hom.inverse`: the inverse of a bijective comodule morphism.

## Main results

* {forward}`TauCeti.Comodule.Hom.map_coact_of_comp_eq_id`: a two-sided linear inverse of a comodule
  morphism commutes with the coactions.
* {forward}`TauCeti.Comodule.Hom.ringInverse_comp_self` and
  {forward}`TauCeti.Comodule.Hom.comp_ringInverse`: it is a two-sided inverse of $`f` when the
  underlying linear map of $`f` is invertible.
* {forward}`TauCeti.Comodule.Hom.ringInverse_of_not_isUnit`: it is zero otherwise.
* {forward}`TauCeti.Comodule.Hom.inverse_comp_self` and
  {forward}`TauCeti.Comodule.Hom.comp_inverse`: the inverse of a bijective comodule morphism is a
  two-sided inverse.
* {forward}`TauCeti.Comodule.Hom.inverse_apply_apply`,
  {forward}`TauCeti.Comodule.Hom.apply_inverse_apply` and
  {forward}`TauCeti.Comodule.Hom.inverse_bijective`: the same on vectors, and the inverse is
  bijective.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Comodule

namespace Hom

universe u v w

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- A two-sided linear inverse {lean}`V` of a comodule morphism {lean}`f` again commutes with the
coactions:
$`\rho \circ V = (V \otimes 1) \circ \rho \circ f \circ V = (V \otimes 1) \circ (f \otimes 1) \circ \rho \circ V = \rho \circ V`.
-/
theorem map_coact_of_comp_eq_id (f : Hom R C M N) {V : N →ₗ[R] M}
    (hVf : V ∘ₗ f.toLinearMap = LinearMap.id) (hfV : f.toLinearMap ∘ₗ V = LinearMap.id) :
    TensorProduct.map V LinearMap.id ∘ₗ coact (R := R) (C := C) (M := N) =
      coact (R := R) (C := C) (M := M) ∘ₗ V := by
  set ρ := coact (R := R) (C := C) (M := N)
  rw [← LinearMap.rTensor_def]
  have h : ρ ∘ₗ f.toLinearMap = f.toLinearMap.rTensor C ∘ₗ coact := f.map_coact_eq.symm
  calc V.rTensor C ∘ₗ ρ = V.rTensor C ∘ₗ (ρ ∘ₗ f.toLinearMap) ∘ₗ V := by
        rw [LinearMap.comp_assoc, hfV, LinearMap.comp_id]
    _ = (V ∘ₗ f.toLinearMap).rTensor C ∘ₗ coact ∘ₗ V := by
        rw [h, LinearMap.rTensor_comp]
        simp only [LinearMap.comp_assoc]
    _ = coact ∘ₗ V := by
        rw [hVf, LinearMap.rTensor_id, LinearMap.id_comp]

/-- The *inverse of a comodule endomorphism*: {name}`Ring.inverse` of the underlying linear map is
again a comodule morphism. It is the two-sided inverse of {lean}`f` when the underlying linear map
of {lean}`f` is invertible, and zero otherwise. -/
noncomputable def ringInverse (f : Hom R C M M) : Hom R C M M where
  toLinearMap := Ring.inverse f.toLinearMap
  map_coact := by
    by_cases hf : IsUnit f.toLinearMap
    · exact map_coact_of_comp_eq_id f (Ring.inverse_mul_cancel _ hf) (Ring.mul_inverse_cancel _ hf)
    · rw [Ring.inverse_non_unit _ hf, ← LinearMap.rTensor_def, LinearMap.rTensor_zero,
        LinearMap.zero_comp, LinearMap.comp_zero]

/-- The underlying linear map of {lean}`ringInverse f` is {name}`Ring.inverse` of that of {lean}`f`.
-/
@[simp]
theorem ringInverse_toLinearMap (f : Hom R C M M) :
    f.ringInverse.toLinearMap = Ring.inverse f.toLinearMap :=
  (rfl)

/-- If the underlying linear map of {lean}`f` is invertible, {lean}`ringInverse f` is a left inverse
of {lean}`f`. -/
theorem ringInverse_comp_self {f : Hom R C M M} (hf : IsUnit f.toLinearMap) :
    f.ringInverse.comp f = id R C M :=
  toLinearMap_injective <| by
    rw [comp_toLinearMap, ringInverse_toLinearMap, id_toLinearMap]
    exact Ring.inverse_mul_cancel _ hf

/-- If the underlying linear map of {lean}`f` is invertible, {lean}`ringInverse f` is a right
inverse of {lean}`f`.
-/
theorem comp_ringInverse {f : Hom R C M M} (hf : IsUnit f.toLinearMap) :
    f.comp f.ringInverse = id R C M :=
  toLinearMap_injective <| by
    rw [comp_toLinearMap, ringInverse_toLinearMap, id_toLinearMap]
    exact Ring.mul_inverse_cancel _ hf

/-- If the underlying linear map of {lean}`f` is not invertible, {lean}`ringInverse f` is zero. -/
@[simp]
theorem ringInverse_of_not_isUnit {f : Hom R C M M} (hf : ¬IsUnit f.toLinearMap) :
    f.ringInverse = 0 :=
  toLinearMap_injective <| by
    rw [ringInverse_toLinearMap, zero_toLinearMap]
    exact Ring.inverse_non_unit _ hf

/-- The *inverse of a bijective comodule morphism*: the inverse linear equivalence again
commutes with the coactions. -/
noncomputable def inverse (f : Hom R C M N) (hf : Function.Bijective f) : Hom R C N M where
  toLinearMap := (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap
  map_coact := map_coact_of_comp_eq_id f (LinearEquiv.ofBijective f.toLinearMap hf).symm_comp
    (LinearEquiv.ofBijective f.toLinearMap hf).comp_symm

/-- The underlying linear map of {lean}`inverse f hf` is the inverse linear equivalence. -/
@[simp]
theorem inverse_toLinearMap (f : Hom R C M N) (hf : Function.Bijective f) :
    (f.inverse hf).toLinearMap = (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap :=
  (rfl)

/-- The inverse of a bijective comodule morphism is a left inverse. -/
@[simp]
theorem inverse_comp_self (f : Hom R C M N) (hf : Function.Bijective f) :
    (f.inverse hf).comp f = id R C M :=
  ext fun m ↦ LinearEquiv.ofBijective_symm_apply_apply (h := hf) _ m

/-- The inverse of a bijective comodule morphism is a right inverse. -/
@[simp]
theorem comp_inverse (f : Hom R C M N) (hf : Function.Bijective f) :
    f.comp (f.inverse hf) = id R C N :=
  ext fun n ↦ (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply n

/-- The inverse of a bijective comodule morphism {lean}`f` sends {lean}`f m` back to {lean}`m`. -/
@[simp]
theorem inverse_apply_apply (f : Hom R C M N) (hf : Function.Bijective f) (m : M) :
    f.inverse hf (f m) = m :=
  LinearEquiv.ofBijective_symm_apply_apply (h := hf) _ m

/-- A bijective comodule morphism {lean}`f` sends the image of {lean}`n` under its inverse back to
{lean}`n`. -/
@[simp]
theorem apply_inverse_apply (f : Hom R C M N) (hf : Function.Bijective f) (n : N) :
    f (f.inverse hf n) = n :=
  (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply n

/-- The inverse of a bijective comodule morphism is bijective. -/
theorem inverse_bijective (f : Hom R C M N) (hf : Function.Bijective f) :
    Function.Bijective (f.inverse hf) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨f, apply_inverse_apply f hf, inverse_apply_apply f hf⟩

end Hom

end Comodule

end TauCeti
