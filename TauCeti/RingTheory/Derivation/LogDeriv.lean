/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Tactic.FieldSimp
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic derivative of units

For a derivation $`D : A \to M` of a commutative algebra into an $`A`-module, the logarithmic
derivative $`u \mapsto u^{-1} \cdot D u` of a unit is additive in $`u`: the Leibniz rule says
exactly that $`(u v)^{-1} \cdot D (u v) = u^{-1} \cdot D u + v^{-1} \cdot D v`. This file packages
it as an additive map {forward}`Derivation.logDeriv` $`D` from {name}`Additive` $`A^\times` to $`M`
out of the multiplicative group of units. Applied to the universal derivation into the Kähler
differentials it is $`u \mapsto du / u`, the differential $`\operatorname{dlog}(u)` of algebraic
geometry.

If two units satisfy $`a + b = 1` then $`D(b) = -D(a)`, so their logarithmic derivatives are
proportional: $`\operatorname{logDeriv}(b) = -(b^{-1} a) \cdot \operatorname{logDeriv}(a)`. In an
exterior algebra this makes the product $`\operatorname{dlog}(a) \land \operatorname{dlog}(b)`
vanish, which is the Steinberg relation for the differential symbol of Milnor K-theory.

Over a differential field, the equation $`f' + a f = 0` has a nonzero solution exactly when
$`a` is the logarithmic derivative of a unit.

## Main definitions

* {forward}`Derivation.logDeriv` $`D`: the additive map $`u \mapsto u^{-1} \cdot D u` on the units
  of $`A`.

## Main results

* {forward}`Derivation.logDeriv_apply`: the value $`u^{-1} \cdot D u`.
* {forward}`Derivation.val_smul_logDeriv`: $`u \cdot \operatorname{logDeriv}(u) = D(u)`.
* {forward}`Derivation.logDeriv_eq_zero_iff`: $`\operatorname{logDeriv}(u) = 0` exactly when
  $`D(u) = 0`.
* {forward}`Derivation.logDeriv_of_add_eq_one`:
  $`\operatorname{logDeriv}(b) = -(b^{-1} a) \cdot \operatorname{logDeriv}(a)` when $`a + b = 1`.
* {forward}`TauCeti.exists_ne_zero_deriv_add_mul_eq_zero_iff`: the rank-one equation $`f' + a f = 0`
  has a nonzero solution exactly when $`a` is a logarithmic derivative.
-/

public section

namespace Derivation

section CommSemiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- The *logarithmic derivative* $`u \mapsto u^{-1} \cdot D u` of a derivation, as an additive map
out of the multiplicative group of units. -/
noncomputable def logDeriv : Additive Aˣ →+ M where
  toFun u := (↑u.toMul⁻¹ : A) • D u.toMul
  map_zero' := by simp
  map_add' u v := by simp [smul_smul, mul_right_comm _ (↑u.toMul⁻¹ : A), add_comm]

@[simp]
theorem logDeriv_apply (u : Aˣ) : D.logDeriv (.ofMul u) = (↑u⁻¹ : A) • D u :=
  (rfl)

/-- Multiplying the logarithmic derivative of {lean}`u` by {lean}`u` recovers {lean}`D u`. -/
theorem val_smul_logDeriv (u : Aˣ) : (u : A) • D.logDeriv (.ofMul u) = D u := by
  simp [smul_smul]

/-- The logarithmic derivative of a unit {lean}`u` vanishes exactly when {lean}`D u` does. -/
theorem logDeriv_eq_zero_iff (u : Aˣ) : D.logDeriv (.ofMul u) = 0 ↔ D u = 0 := by
  rw [logDeriv_apply, ← Units.smul_def, smul_eq_zero_iff_eq]

end CommSemiring

section CommRing

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- If $`a + b = 1`, the logarithmic derivatives of {lean}`a` and {lean}`b` are proportional:
$`\operatorname{logDeriv}(b) = -(b^{-1} a) \cdot \operatorname{logDeriv}(a)`, since
{lean}`D b = -D a`. -/
theorem logDeriv_of_add_eq_one {a b : Aˣ} (h : (a : A) + b = 1) :
    D.logDeriv (.ofMul b) = -((↑b⁻¹ : A) * a) • D.logDeriv (.ofMul a) := by
  have hb : (b : A) = 1 - a := eq_sub_of_add_eq' h
  simp [smul_smul, mul_assoc, hb, D.map_sub, D.map_one_eq_zero]

end CommRing

end Derivation

namespace TauCeti

open scoped Differential

/-- *Rank one*: over a field, the equation $`f' + a f = 0` has a nonzero solution exactly when
{lean}`a` is the logarithmic derivative $`u' / u` of a unit $`u`; then $`f = u^{-1}` is a solution.
-/
theorem exists_ne_zero_deriv_add_mul_eq_zero_iff {F : Type*} [Field F] [Differential F]
    (a : F) : (∃ f : F, f ≠ 0 ∧ f′ + a * f = 0) ↔
      ∃ u : Fˣ, (Differential.deriv : Derivation ℤ F F).logDeriv (.ofMul u) = a := by
  constructor
  · rintro ⟨f, hf, hfa⟩
    refine ⟨(Units.mk0 f hf)⁻¹, ?_⟩
    have hf' : f′ = -(a * f) := eq_neg_of_add_eq_zero_left hfa
    simp only [ofMul_inv, map_neg, Derivation.logDeriv_apply, Units.val_inv_eq_inv_val,
      Units.val_mk0, hf', smul_eq_mul, mul_neg, neg_neg]
    field_simp
  · rintro ⟨u, rfl⟩
    refine ⟨(u⁻¹ : Fˣ), Units.ne_zero _, ?_⟩
    simp only [Units.val_inv_eq_inv_val, Derivation.leibniz_inv, inv_pow, smul_eq_mul, neg_mul,
      Derivation.logDeriv_apply]
    field_simp
    ring

end TauCeti
