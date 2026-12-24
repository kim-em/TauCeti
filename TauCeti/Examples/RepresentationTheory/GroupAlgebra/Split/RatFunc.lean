/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Split.Center
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.RingTheory.RootsOfUnity.Basic

set_option doc.verso true

/-!
# $`\mathbb{F}_2(T)` does not split $`C_3`

A field in which $`3` is invertible and which splits $`C_3` contains a primitive cube root of unity
({name}`TauCeti.exists_isPrimitiveRoot_exponent_of_scalarSchur`). The rational function field
$`\mathbb{F}_2(T)` contains none: a root of $`X^2 + X + 1` would be algebraic over $`\mathbb{F}_2`,
hence a constant ({name}`TauCeti.algebraicClosure_ratFunc`), and $`X^2 + X + 1` has no root in
$`\mathbb{F}_2`. So the infinite field $`\mathbb{F}_2(T)` does not split $`C_3`, although its
extension $`\mathbb{F}_4(T)` does: splitting passes up to extensions, not down to subfields.
-/

public section

open CategoryTheory

namespace TauCeti.GroupAlgebraBlockExamples

/-- $`X^2 + X + 1` has no root in $`\mathbb{F}_2(T)`. -/
theorem not_exists_sq_add_self_add_one_eq_zero_ratFunc_zmod_two :
    ¬ ∃ α : RatFunc (ZMod 2), α ^ 2 + α + 1 = 0 := by
  rintro ⟨α, hα⟩
  have halg : IsAlgebraic (ZMod 2) α :=
    ⟨Polynomial.X ^ 2 + Polynomial.X + 1, Polynomial.Monic.ne_zero (by monicity!),
      by simpa using hα⟩
  have hmem : α ∈ algebraicClosure (ZMod 2) (RatFunc (ZMod 2)) :=
    mem_algebraicClosure_iff.mpr halg
  rw [algebraicClosure_ratFunc, IntermediateField.mem_bot] at hmem
  obtain ⟨a, rfl⟩ := hmem
  have ha : a ^ 2 + a + 1 = 0 := by
    apply (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective
    simp only [map_add, map_pow, map_one, map_zero]
    exact hα
  have key : ∀ b : ZMod 2, b ^ 2 + b + 1 ≠ 0 := by decide
  exact key a ha

/-- *$`\mathbb{F}_2(T)` does not split {name}`C₃`*: some simple finite-dimensional representation of
{name}`C₃` over $`\mathbb{F}_2(T)` has an endomorphism space of dimension other than $`1`. -/
theorem not_scalarSchur_ratFunc_zmod_two_c₃ :
    ¬ ∀ V : FDRep (RatFunc (ZMod 2)) C₃, Simple V →
      Module.finrank (RatFunc (ZMod 2)) (V ⟶ V) = 1 := by
  intro hk
  have hG : IsUnit (Nat.card C₃ : RatFunc (ZMod 2)) := by
    have h3 : (3 : RatFunc (ZMod 2)) = 1 := by
      simpa only [map_ofNat, map_one] using
        congrArg (algebraMap (ZMod 2) (RatFunc (ZMod 2))) (by decide : (3 : ZMod 2) = 1)
    simp [Nat.card_eq_fintype_card, h3]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_exponent_of_scalarSchur hG hk
  have hexp : Monoid.exponent C₃ = 3 := by
    rw [Monoid.exponent_multiplicative, ZMod.exponent]
  rw [hexp] at hζ
  refine not_exists_sq_add_self_add_one_eq_zero_ratFunc_zmod_two ⟨ζ, ?_⟩
  linear_combination hζ.one_add_add_sq

end TauCeti.GroupAlgebraBlockExamples
