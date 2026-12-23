/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Algebra.Order.Star.Prod
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive tracial functionals and tracial states

A *positive tracial functional* on a C⋆-algebra $`A` is a positive linear functional
$`\tau : A \to \mathbb{C}` with $`\tau(a \cdot b) = \tau(b \cdot a)`. Like every positive functional
on a C⋆-algebra it is bounded, but it need not have norm one. These are the functionals that pair
with $`K_0(A)` through the unnormalized matrix trace $`\tau_m(p) = \sum_i \tau(p(i, i))`.

Tracial states are the norm-one case. This file does not define its own tracial-state predicate:
the statements below about tracial states use {name}`PositiveContinuousLinearMap.IsTracialState`, a
positive functional of norm one satisfying $`\omega(a \cdot b) = \omega(b \cdot a)`, applied to
{forward}`TauCeti.PositiveTracialFunctional.toPositiveContinuousLinearMap` of τ.

Positive tracial functionals pull back along star homomorphisms: for a star homomorphism
$`\varphi : A \to B`, of any type in {name}`NonUnitalAlgHomClass` and {name}`StarHomClass`, and a
positive tracial functional $`\tau` of $`B`, the composite $`\tau \circ \varphi` is a positive
tracial functional of $`A`. The composite of a tracial state with a star homomorphism need not be a
state, for instance $`(\lambda \mapsto (\lambda, 0))` followed by $`(a, b) \mapsto b`, which is
zero; it is one when $`A` and $`B` are unital and $`\varphi` is unital.

## Main declarations

* {forward}`TauCeti.PositiveTracialFunctional`: positive tracial functionals, with their
  {name}`FunLike`, {name}`LinearMapClass` and {name}`OrderHomClass` instances, the zero functional,
  and
  {forward (full := TauCeti.PositiveTracialFunctional.map_mul_comm)}`PositiveTracialFunctional.map_mul_comm`.
* {forward}`TauCeti.PositiveTracialFunctional.toPositiveContinuousLinearMap`: the functional is
  bounded, with
  {forward (full := TauCeti.PositiveTracialFunctional.norm_apply_le)}`PositiveTracialFunctional.norm_apply_le`.
* {forward}`TauCeti.PositiveTracialFunctional.comp`: pullback along a star homomorphism, with
  {forward (full := TauCeti.PositiveTracialFunctional.comp_id)}`comp_id`,
  {forward (full := TauCeti.PositiveTracialFunctional.comp_comp)}`comp_comp`,
  {forward (full := TauCeti.PositiveTracialFunctional.zero_comp)}`zero_comp`,
  {forward (full := TauCeti.PositiveTracialFunctional.comp_zero)}`comp_zero`, and
  {forward (full := TauCeti.PositiveTracialFunctional.toPositiveContinuousLinearMap_comp)}`toPositiveContinuousLinearMap_comp`
  identifying the bounded functional of the pullback with the pullback of the bounded functional.
* {forward}`TauCeti.PositiveTracialFunctional.isTracialState_iff_opNorm_eq_one`: a positive tracial
  functional is a tracial state exactly when it has norm one, and for unital $`A` exactly when it
  takes the value $`1` at $`1`,
  {forward (full := TauCeti.PositiveTracialFunctional.isTracialState_iff_map_one)}`isTracialState_iff_map_one`.
  Tracial states pull back to tracial states along unital star homomorphisms,
  {forward (full := TauCeti.PositiveTracialFunctional.isTracialState_comp)}`isTracialState_comp`,
  and are bounded by $`1`,
  {forward (full := TauCeti.PositiveTracialFunctional.norm_apply_le_of_isTracialState)}`norm_apply_le_of_isTracialState`.
* {forward}`TauCeti.PositiveTracialFunctional.ofMapMulComm`: a tracial bounded positive functional,
  in particular a tracial state, as a positive tracial functional.
* {forward}`TauCeti.not_isTracialState_sndTracialFunctional_comp_inl`: the pullback of the tracial
  state $`(a, b) \mapsto b` of $`\mathbb{C} \times \mathbb{C}` along $`\lambda \mapsto (\lambda, 0)`
  is zero, a positive tracial functional that is not a state.

## References

* B. Blackadar, _K-Theory for Operator Algebras_, §6.9.
* B. Blackadar, _Operator Algebras_, II.6.8.
-/

public section

open scoped ComplexOrder

namespace TauCeti

variable {A B C : Type*}

section NonUnital

variable [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- A *positive tracial functional* on a C⋆-algebra {lean}`A`: a positive linear functional
$`\tau : A \to \mathbb{C}` with $`\tau(a \cdot b) = \tau(b \cdot a)`. No normalization is imposed.
-/
structure PositiveTracialFunctional (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] extends A →ₚ[ℂ] ℂ where
  /-- The functional is tracial. -/
  map_mul_comm' (a b : A) : toPositiveLinearMap (a * b) = toPositiveLinearMap (b * a)

namespace PositiveTracialFunctional

instance instFunLike : FunLike (PositiveTracialFunctional A) A ℂ where
  coe τ := τ.toPositiveLinearMap
  coe_injective τ σ h := by
    cases τ
    cases σ
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (PositiveTracialFunctional A) ℂ A ℂ where
  map_add τ := map_add τ.toPositiveLinearMap
  map_smulₛₗ τ := map_smulₛₗ τ.toPositiveLinearMap

instance instOrderHomClass : OrderHomClass (PositiveTracialFunctional A) A ℂ where
  map_rel τ := fun {_ _} h => τ.toPositiveLinearMap.monotone h

/-- The zero functional is a positive tracial functional. Its evaluation lemmas are the generic
{name}`zero_apply` and {name}`FunLike.coe_zero`, through the {name}`IsZeroApply` instance. -/
instance instZero : Zero (PositiveTracialFunctional A) where
  zero := ⟨0, fun _ _ => by simp⟩

instance instIsZeroApply : IsZeroApply (PositiveTracialFunctional A) where

/-- Positive tracial functionals are determined by their values. -/
@[ext]
theorem ext {τ σ : PositiveTracialFunctional A} (h : ∀ a, τ a = σ a) : τ = σ :=
  DFunLike.ext τ σ h

@[simp]
theorem coe_mk (f : A →ₚ[ℂ] ℂ) (h : ∀ a b, f (a * b) = f (b * a)) :
    ⇑(⟨f, h⟩ : PositiveTracialFunctional A) = f :=
  (rfl)

@[simp]
theorem toPositiveLinearMap_apply (τ : PositiveTracialFunctional A) (a : A) :
    τ.toPositiveLinearMap a = τ a :=
  rfl

/-- A positive tracial functional is tracial. -/
theorem map_mul_comm (τ : PositiveTracialFunctional A) (a b : A) : τ (a * b) = τ (b * a) :=
  τ.map_mul_comm' a b

/-- A positive tracial functional is bounded, as every positive functional on a C⋆-algebra is. -/
noncomputable def toPositiveContinuousLinearMap (τ : PositiveTracialFunctional A) :
    A →P[ℂ] ℂ :=
  .ofClass τ

@[simp]
theorem toPositiveContinuousLinearMap_apply (τ : PositiveTracialFunctional A) (a : A) :
    τ.toPositiveContinuousLinearMap a = τ a :=
  (rfl)

/-- A positive tracial functional is bounded by the operator norm of its bounded functional. -/
theorem norm_apply_le (τ : PositiveTracialFunctional A) (a : A) :
    ‖τ a‖ ≤ ‖(τ.toPositiveContinuousLinearMap : A →L[ℂ] ℂ)‖ * ‖a‖ := by
  simpa only [PositiveContinuousLinearMap.coe_toContinuousLinearMap,
    toPositiveContinuousLinearMap_apply] using
    (τ.toPositiveContinuousLinearMap : A →L[ℂ] ℂ).le_opNorm a

@[simp]
theorem toPositiveLinearMap_zero :
    (0 : PositiveTracialFunctional A).toPositiveLinearMap = 0 :=
  rfl

@[simp]
theorem toPositiveContinuousLinearMap_zero :
    (0 : PositiveTracialFunctional A).toPositiveContinuousLinearMap = 0 := by
  ext a
  simp

section Comp

variable {F : Type*} [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- *Naturality.* The pullback $`\tau \circ \varphi` of a positive tracial functional along a star
homomorphism. -/
noncomputable def comp (τ : PositiveTracialFunctional B) (φ : F) :
    PositiveTracialFunctional A where
  toPositiveLinearMap := τ.toPositiveLinearMap.comp (.ofClass φ)
  map_mul_comm' a b := by
    -- Mathlib has no evaluation lemma for `PositiveLinearMap.ofClass`; it evaluates as `φ`.
    have hφ (x : A) : PositiveLinearMap.ofClass (R := ℂ) φ x = φ x := rfl
    simp only [PositiveLinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap, hφ, map_mul,
      toPositiveLinearMap_apply]
    exact τ.map_mul_comm (φ a) (φ b)

@[simp]
theorem comp_apply (τ : PositiveTracialFunctional B) (φ : F) (a : A) :
    τ.comp φ a = τ (φ a) :=
  (rfl)

@[simp]
theorem toPositiveLinearMap_comp (τ : PositiveTracialFunctional B) (φ : F) :
    (τ.comp φ).toPositiveLinearMap = τ.toPositiveLinearMap.comp (.ofClass φ) :=
  (rfl)

@[simp]
theorem toPositiveContinuousLinearMap_comp (τ : PositiveTracialFunctional B) (φ : F) :
    (τ.comp φ).toPositiveContinuousLinearMap =
      τ.toPositiveContinuousLinearMap.comp (.ofClass φ) := by
  ext a
  simp

@[simp]
theorem zero_comp (φ : F) : (0 : PositiveTracialFunctional B).comp φ = 0 := by
  ext a
  simp

end Comp

@[simp]
theorem comp_zero (τ : PositiveTracialFunctional B) : τ.comp (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  ext a
  simp

@[simp]
theorem comp_id (τ : PositiveTracialFunctional A) : τ.comp (NonUnitalStarAlgHom.id ℂ A) = τ := by
  ext a
  simp

theorem comp_comp (τ : PositiveTracialFunctional C) (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    (τ.comp ψ).comp φ = τ.comp (ψ.comp φ) := by
  ext a
  simp

/-- A positive tracial functional is a tracial state exactly when it has norm one. -/
theorem isTracialState_iff_opNorm_eq_one (τ : PositiveTracialFunctional A) :
    τ.toPositiveContinuousLinearMap.IsTracialState ↔
      ‖(τ.toPositiveContinuousLinearMap : A →L[ℂ] ℂ)‖ = 1 := by
  rw [PositiveContinuousLinearMap.isTracialState_iff]
  simp only [toPositiveContinuousLinearMap_apply]
  exact and_iff_left τ.map_mul_comm

/-- A tracial state is bounded by $`1`. -/
theorem norm_apply_le_of_isTracialState {τ : PositiveTracialFunctional A}
    (hτ : τ.toPositiveContinuousLinearMap.IsTracialState) (a : A) : ‖τ a‖ ≤ ‖a‖ := by
  simpa [hτ.norm_eq_one] using τ.norm_apply_le a

/-- A tracial bounded positive functional as a positive tracial functional. A tracial state
{lean}`ω` gives {forward (full := TauCeti.PositiveTracialFunctional.ofMapMulComm)}`ofMapMulComm`
applied to {lean}`ω` and {name}`PositiveContinuousLinearMap.IsTracialState.map_mul_comm` of its
tracial-state proof hω. -/
def ofMapMulComm (ω : A →P[ℂ] ℂ) (h : ∀ a b, ω (a * b) = ω (b * a)) :
    PositiveTracialFunctional A where
  toPositiveLinearMap := ω.toPositiveLinearMap
  map_mul_comm' a b := by
    simpa only [PositiveContinuousLinearMap.coe_toPositiveLinearMap] using h a b

@[simp]
theorem ofMapMulComm_apply (ω : A →P[ℂ] ℂ) (h : ∀ a b, ω (a * b) = ω (b * a)) (a : A) :
    ofMapMulComm ω h a = ω a :=
  (rfl)

@[simp]
theorem toPositiveContinuousLinearMap_ofMapMulComm (ω : A →P[ℂ] ℂ)
    (h : ∀ a b, ω (a * b) = ω (b * a)) :
    (ofMapMulComm ω h).toPositiveContinuousLinearMap = ω := by
  ext a
  simp

end PositiveTracialFunctional

end NonUnital

section Unital

variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

namespace PositiveTracialFunctional

/-- On a unital C⋆-algebra a positive tracial functional is a tracial state exactly when
{lean}`τ 1 = 1`. -/
theorem isTracialState_iff_map_one (τ : PositiveTracialFunctional A) :
    τ.toPositiveContinuousLinearMap.IsTracialState ↔ τ 1 = 1 := by
  rw [PositiveContinuousLinearMap.isTracialState_iff_map_one]
  simp only [toPositiveContinuousLinearMap_apply]
  exact and_iff_left τ.map_mul_comm

/-- Tracial states pull back to tracial states along unital star homomorphisms. -/
theorem isTracialState_comp {F : Type*} [FunLike F A B] [AlgHomClass F ℂ A B]
    [StarHomClass F A B] {τ : PositiveTracialFunctional B}
    (hτ : τ.toPositiveContinuousLinearMap.IsTracialState) (φ : F) :
    (τ.comp φ).toPositiveContinuousLinearMap.IsTracialState := by
  rw [toPositiveContinuousLinearMap_comp]
  exact hτ.comp φ

end PositiveTracialFunctional

end Unital

section Example

open PositiveTracialFunctional

/-- The second-coordinate functional $`(a, b) \mapsto b` on $`\mathbb{C} \times \mathbb{C}`, a
tracial state. -/
noncomputable def sndTracialFunctional : PositiveTracialFunctional (ℂ × ℂ) where
  toPositiveLinearMap := .mk₀ (LinearMap.snd ℂ ℂ ℂ) fun _ hx => hx.2
  map_mul_comm' a b := by simp [mul_comm]

/-- The second-coordinate functional evaluates as $`(a, b) \mapsto b`. -/
@[simp]
theorem sndTracialFunctional_apply (x : ℂ × ℂ) : sndTracialFunctional x = x.2 :=
  (rfl)

/-- The second-coordinate functional on $`\mathbb{C} \times \mathbb{C}` is a tracial state. -/
theorem isTracialState_sndTracialFunctional :
    sndTracialFunctional.toPositiveContinuousLinearMap.IsTracialState := by
  simp [isTracialState_iff_map_one]

/-- The pullback of $`(a, b) \mapsto b` along $`\lambda \mapsto (\lambda, 0)` is zero. -/
theorem sndTracialFunctional_comp_inl :
    sndTracialFunctional.comp (NonUnitalStarAlgHom.inl ℂ ℂ ℂ) = 0 := by
  ext z
  simp

/-- A pullback of a tracial state along a nonunital star homomorphism need not be a state: the
pullback of $`(a, b) \mapsto b` along $`\lambda \mapsto (\lambda, 0)` is the zero functional. So the
natural pairing with $`K_0` uses positive tracial functionals rather than tracial states. -/
theorem not_isTracialState_sndTracialFunctional_comp_inl :
    ¬ (sndTracialFunctional.comp
      (NonUnitalStarAlgHom.inl ℂ ℂ ℂ)).toPositiveContinuousLinearMap.IsTracialState := by
  rw [sndTracialFunctional_comp_inl, isTracialState_iff_map_one, zero_apply]
  exact zero_ne_one

end Example

end TauCeti
