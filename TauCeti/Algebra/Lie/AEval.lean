/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Polynomial.Module.AEval
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie algebras over $`R[X]` from an endomorphism commuting with inner derivations

Let $`L` be a Lie algebra over a commutative ring $`R` and $`\varphi \in \operatorname{End}_R(L)` an
endomorphism that commutes with every inner derivation, $`\varphi([x, y]) = [x, \varphi(y)]`. Then
every polynomial $`f(\varphi)` does too, so the bracket of $`L` is bilinear for the $`R[X]`-module
structure in which $`X` acts by $`\varphi`. That module is Mathlib's {name}`Module.AEval'` at
$`\varphi`; this file puts the Lie ring of $`L` on it and makes it a Lie algebra over $`R[X]`.

## Main definitions

* The {name}`LieRing` and {forward_lean}`LieAlgebra R` instances on {name}`Module.AEval'` at
  $`\varphi`, transported from $`L`.
* {forward}`TauCeti.Module.AEval'.lieAlgebra`: the {name}`LieAlgebra` $`R[X]` structure on
  {name}`Module.AEval'` at $`\varphi`, for $`\varphi` commuting with every inner derivation. It
  takes that hypothesis as an argument, so it is not an instance.

## Main results

* {forward}`TauCeti.Module.End.aeval_lie_right_of_lie_right`: if an endomorphism $`\varphi` of a Lie
  module $`M` over $`L` commutes with the action of every $`x : L`, so does every polynomial in
  $`\varphi`.
-/

public section

open Polynomial

namespace TauCeti

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- *Every polynomial in an endomorphism commuting with the action of {lean}`L` commutes with it*:
if an endomorphism {lean}`φ` of a Lie module {lean}`M` satisfies {lean}`φ ⁅x, m⁆ = ⁅x, φ m⁆` for all
$`x, m`, then $`f(\varphi)([x, m]) = [x, f(\varphi)(m)]` for every $`f \in R[X]`. For $`M = L` these
are the endomorphisms commuting with every inner derivation. -/
theorem Module.End.aeval_lie_right_of_lie_right [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] {φ : Module.End R M} (h : ∀ (x : L) (m : M), φ ⁅x, m⁆ = ⁅x, φ m⁆) (f : R[X])
    (x : L) (m : M) : aeval φ f ⁅x, m⁆ = ⁅x, aeval φ f m⁆ := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, lie_add]
  | monomial n c =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, lie_smul]
    congr 1
    induction n generalizing m with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

/-- The Lie ring of {lean}`L`, on its $`R[X]`-module {lean}`Module.AEval' φ`. -/
instance Module.AEval'.instLieRing (φ : Module.End R L) : LieRing (Module.AEval' φ) :=
  inferInstanceAs (LieRing L)

/-- The {lean}`R`-Lie algebra {lean}`L`, on its $`R[X]`-module {lean}`Module.AEval' φ`. -/
instance Module.AEval'.instLieAlgebra (φ : Module.End R L) : LieAlgebra R (Module.AEval' φ) :=
  inferInstanceAs (LieAlgebra R L)

/-- The bracket on {lean}`Module.AEval' φ` is the bracket of {lean}`L`. -/
@[simp]
theorem Module.AEval'.of_lie_of (φ : Module.End R L) (x y : L) :
    ⁅Module.AEval'.of φ x, Module.AEval'.of φ y⁆ = Module.AEval'.of φ ⁅x, y⁆ :=
  (rfl)

/-- *The Lie algebra over $`R[X]` attached to an endomorphism commuting with inner derivations*: if
{lean}`∀ x y : L, φ ⁅x, y⁆ = ⁅x, φ y⁆` for all $`x, y`, the bracket of {lean}`L` on
{lean}`Module.AEval' φ`, where {name}`X` acts by {lean}`φ` ({name}`Module.AEval'.X_smul_of`), is
$`R[X]`-bilinear, by {name}`TauCeti.Module.End.aeval_lie_right_of_lie_right`. -/
noncomputable abbrev Module.AEval'.lieAlgebra {φ : Module.End R L}
    (h : ∀ x y : L, φ ⁅x, y⁆ = ⁅x, φ y⁆) : LieAlgebra R[X] (Module.AEval' φ) where
  lie_smul f x y := by
    obtain ⟨x, rfl⟩ := (Module.AEval'.of φ).surjective x
    obtain ⟨y, rfl⟩ := (Module.AEval'.of φ).surjective y
    simp only [← Module.AEval.of_aeval_smul, Module.AEval'.of_lie_of, Module.End.smul_def,
      Module.End.aeval_lie_right_of_lie_right h]

end TauCeti
