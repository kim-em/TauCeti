/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Flipping a right coaction to a left coaction

Let $`C` be a coalgebra over a commutative semiring $`k`, and let $`V` be a right $`C`-comodule with
coaction $`\rho : V \to V \otimes C`. The map $`\operatorname{swap} \circ \rho : V \to C \otimes V`
is a left coaction of $`C` for the opposite coproduct $`\operatorname{swap} \circ \Delta`. This file
proves the coassociativity and counit identities of this left coaction.

## Main definitions

* {forward}`TauCeti.Comodule.flipCoact`: the map
  $`\operatorname{swap} \circ \rho : V \to C \otimes V`.

## Main results

* {forward}`TauCeti.Comodule.flipCoact_apply`: the value of
  {forward (full := TauCeti.Comodule.flipCoact)}`flipCoact` on a vector.
* {forward}`TauCeti.Comodule.flipCoact_coassoc`,
  {forward}`TauCeti.Comodule.flipCoact_coassoc_apply`: coassociativity of
  {forward (full := TauCeti.Comodule.flipCoact)}`flipCoact` for the opposite coproduct.
* {forward}`TauCeti.Comodule.rTensor_counit_flipCoact`,
  {forward}`TauCeti.Comodule.lid_rTensor_counit_flipCoact`: the counit identity of
  {forward (full := TauCeti.Comodule.flipCoact)}`flipCoact`.
* {forward}`TauCeti.Comodule.Hom.map_flipCoact_eq`: comodule morphisms commute with
  {forward (full := TauCeti.Comodule.flipCoact)}`flipCoact`.

## References

* M. Sweedler, _Hopf Algebras_ (1969), Chapter 2, for comodules over a coalgebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {k C V : Type*} [CommSemiring k]
variable [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable [AddCommMonoid V] [Module k V] [Comodule k C V]

/-- The right coaction of {lean}`V`, followed by the swap of its tensor factors. It is a map
$`V \to C \otimes V`. -/
noncomputable def flipCoact : V →ₗ[k] C ⊗[k] V :=
  (TensorProduct.comm k V C).toLinearMap ∘ₗ coact (R := k) (C := C) (M := V)

/-- The value of {name}`flipCoact` on a vector is the swap of its right coaction. -/
theorem flipCoact_apply (m : V) :
    flipCoact m = TensorProduct.comm k V C (coact (R := k) (C := C) (M := V) m) :=
  -- This holds by unfolding the definition of `flipCoact`.
  (rfl)

/-- Coassociativity of {name}`flipCoact` for the opposite coproduct. Write $`\lambda` for
{name}`flipCoact`. Then $`(\Delta \otimes \operatorname{id}) \circ \lambda` is
$`(\operatorname{id} \otimes \lambda) \circ \lambda`, reassociated to $`(C \otimes C) \otimes V`,
with the two factors {lean}`C` swapped. Equivalently,
$`(\Delta^{\mathrm{op}} \otimes \operatorname{id}) \circ \lambda = (\operatorname{id} \otimes \lambda) \circ \lambda`
up to the associator. -/
theorem flipCoact_coassoc :
    LinearMap.rTensor V (Coalgebra.comul (R := k) (A := C)) ∘ₗ flipCoact =
      LinearMap.rTensor V (TensorProduct.comm k C C).toLinearMap ∘ₗ
        (TensorProduct.assoc k C C V).symm.toLinearMap ∘ₗ
          LinearMap.lTensor C flipCoact ∘ₗ flipCoact := by
  -- Reassociation and swapping of a tensor in `(V ⊗ C) ⊗ C`, for every element.
  have key : ∀ y : (V ⊗[k] C) ⊗[k] C,
      LinearMap.rTensor V (TensorProduct.comm k C C).toLinearMap
          ((TensorProduct.assoc k C C V).symm
            (LinearMap.lTensor C (TensorProduct.comm k V C).toLinearMap
              (TensorProduct.comm k (V ⊗[k] C) C y))) =
        TensorProduct.comm k V (C ⊗[k] C) (TensorProduct.assoc k V C C y) := by
    intro y
    refine TensorProduct.inductionOn y ?_ ?_
    · intro x d
      refine TensorProduct.inductionOn x ?_ ?_
      · intro m c
        simp [TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
          TensorProduct.assoc_symm_tmul]
      · intro x x' hx hx'
        simp only [TensorProduct.add_tmul, map_add, hx, hx']
    · intro y y' hy hy'
      simp only [map_add, hy, hy']
  -- The left factor of the flipped coaction, applied to a swapped tensor, is the swap of the
  -- coaction applied to the right factor.
  have bridge : ∀ x : V ⊗[k] C,
      LinearMap.lTensor C flipCoact (TensorProduct.comm k V C x) =
        LinearMap.lTensor C (TensorProduct.comm k V C).toLinearMap
          (TensorProduct.comm k (V ⊗[k] C) C
            (LinearMap.rTensor C (coact (R := k) (C := C) (M := V)) x)) := by
    intro x
    rw [flipCoact, LinearMap.lTensor_comp_apply, LinearMap.lTensor_comm]
  refine LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, flipCoact_apply]
  rw [bridge, LinearMap.rTensor_comm, ← coassoc_apply m]
  exact (key _).symm

/-- Coassociativity of {name}`flipCoact` for the opposite coproduct, evaluated at a vector. -/
theorem flipCoact_coassoc_apply (m : V) :
    LinearMap.rTensor V (Coalgebra.comul (R := k) (A := C)) (flipCoact m) =
      LinearMap.rTensor V (TensorProduct.comm k C C).toLinearMap
        ((TensorProduct.assoc k C C V).symm (LinearMap.lTensor C flipCoact (flipCoact m))) :=
  LinearMap.congr_fun flipCoact_coassoc m

/-- Applying the counit to the {lean}`C` factor of the flipped coaction of {lean}`m` gives
$`1 \otimes m`. -/
@[simp]
theorem rTensor_counit_flipCoact (m : V) :
    LinearMap.rTensor V (Coalgebra.counit (R := k) (A := C)) (flipCoact m) = 1 ⊗ₜ[k] m := by
  rw [flipCoact_apply, LinearMap.rTensor_comm, lTensor_counit_coact, TensorProduct.comm_tmul]

/-- Counit identity of {name}`flipCoact`: applying the counit to the {lean}`C` factor and the unitor
on $`k \otimes V` recovers the vector. -/
theorem lid_rTensor_counit_flipCoact :
    (TensorProduct.lid k V).toLinearMap ∘ₗ
        LinearMap.rTensor V (Coalgebra.counit (R := k) (A := C)) ∘ₗ flipCoact =
      LinearMap.id := by
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rTensor_counit_flipCoact,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, one_smul, LinearMap.id_apply]

namespace Hom

variable {W : Type*} [AddCommMonoid W] [Module k W] [Comodule k C W]

/-- A comodule morphism commutes with {name}`flipCoact`, evaluated at a vector. -/
@[simp]
theorem map_flipCoact_apply (f : Hom k C V W) (m : V) :
    f.toLinearMap.lTensor C (flipCoact m) = flipCoact (f m) := by
  rw [flipCoact_apply, flipCoact_apply, LinearMap.lTensor_comm, LinearMap.rTensor_def,
    ← map_coact_apply]

/-- A comodule morphism commutes with {name}`flipCoact`, as an equality of linear maps. -/
@[simp]
theorem map_flipCoact_eq (f : Hom k C V W) :
    f.toLinearMap.lTensor C ∘ₗ flipCoact = flipCoact ∘ₗ f.toLinearMap :=
  LinearMap.ext (map_flipCoact_apply f)

end Hom

end TauCeti.Comodule
