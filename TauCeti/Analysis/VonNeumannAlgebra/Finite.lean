/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.DedekindFinite
import scripts.DocRoles

set_option doc.verso true

/-!
# Tracial states and finite von Neumann algebras

Tracial states and von Neumann finiteness underpin the theory of finite and II₁ von Neumann
algebras, in particular proving that discrete group von Neumann algebras $`L(\Gamma)` are finite
({name (scope := "TauCeti.Analysis.VonNeumannAlgebra.Group.Basic")}`TauCeti.isFinite_groupVonNeumannAlgebra`).
{forward}`VonNeumannAlgebra.IsTracialState` packages normalization, positivity, and traciality;
{forward}`VonNeumannAlgebra.IsFinite` states that every isometry in $`M` is unitary, which follows
from Dedekind-finiteness ({forward}`VonNeumannAlgebra.IsFinite.of_isDedekindFiniteMonoid`) and hence
from any projection-faithful additive trace ({forward}`VonNeumannAlgebra.IsFinite.of_tracial`).

## References

* J. Peterson, _Notes on von Neumann Algebras_ (2013), §3.2.
* C. Anantharaman and S. Popa, _An Introduction to II₁ Factors_, §§2.1 and 6.1.
-/

public section

open scoped ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A *tracial state* on {lean}`M`: a linear functional satisfying {lean}`τ 1 = 1`,
$`0 \le \tau(\operatorname{star}(x) \cdot x)`, and $`\tau(x \cdot y) = \tau(y \cdot x)`. -/
structure IsTracialState (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop where
  /-- A tracial state is normalized at $`1`. -/
  map_one : τ 1 = 1
  /-- A tracial state is nonnegative on elements of the form {lean}`star x * x`. -/
  star_mul_self_nonneg : ∀ x, 0 ≤ τ (star x * x)
  /-- A tracial state vanishes on commutators ({lean}`τ (x * y) = τ (y * x)`). -/
  mul_comm : ∀ x y, τ (x * y) = τ (y * x)

theorem isTracialState_def (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) :
    M.IsTracialState τ ↔ τ 1 = 1 ∧ (∀ x, 0 ≤ τ (star x * x)) ∧ ∀ x y, τ (x * y) = τ (y * x) :=
  ⟨fun ⟨h1, hpos, htr⟩ => ⟨h1, hpos, htr⟩, fun ⟨h1, hpos, htr⟩ => ⟨h1, hpos, htr⟩⟩

/-- A von Neumann algebra {lean}`M` is *finite* when every isometry in {lean}`M` is unitary. -/
def IsFinite (M : VonNeumannAlgebra H) : Prop :=
  ∀ v ∈ M, star v * v = 1 → v * star v = 1

theorem isFinite_def (M : VonNeumannAlgebra H) :
    M.IsFinite ↔ ∀ v ∈ M, star v * v = 1 → v * star v = 1 :=
  Iff.rfl

/-- In a finite von Neumann algebra {lean}`M`, every isometry $`v \in M` ({lean}`star v * v = 1`) is
unitary ({lean}`v * star v = 1`). -/
theorem IsFinite.mul_star_self {M : VonNeumannAlgebra H} (hM : M.IsFinite) {v : H →L[ℂ] H}
    (hv : v ∈ M) (hvv : star v * v = 1) : v * star v = 1 :=
  hM v hv hvv

/-- Any von Neumann algebra whose underlying star subalgebra is Dedekind-finite is finite. -/
theorem IsFinite.of_isDedekindFiniteMonoid (M : VonNeumannAlgebra H)
    [IsDedekindFiniteMonoid M.toStarSubalgebra] : M.IsFinite := fun v hv hvv =>
  congr_arg Subtype.val
    (mul_eq_one_symm (a := (star ⟨v, hv⟩ : M.toStarSubalgebra)) (b := ⟨v, hv⟩) (Subtype.ext hvv))

/-- A von Neumann algebra carrying a projection-faithful additive trace on
{lean}`M.toStarSubalgebra` is finite. -/
theorem IsFinite.of_tracial (M : VonNeumannAlgebra H) {F G : Type*} [AddZero G]
    [FunLike F M.toStarSubalgebra G] [AddMonoidHomClass F M.toStarSubalgebra G] (τ : F)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hfaith : ∀ q : M.toStarSubalgebra, IsStarProjection q → τ q = 0 → q = 0) :
    M.IsFinite := by
  have := CStarAlgebra.isDedekindFiniteMonoid_of_tracial τ htr hfaith
  exact IsFinite.of_isDedekindFiniteMonoid M

end VonNeumannAlgebra
