/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.Topology.Constructions.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Finsupp.Pi
import TauCeti.RepresentationTheory.FDRep.Basic

set_option doc.verso true

/-!
# Checks for recognition on a dense subset

Recognition on a dense subset has two hypotheses beyond agreement on the dense subset: its trace
form
({name (scope := "TauCeti.RepresentationTheory.Continuous.ContinuousRep.DenseRecognition")}`TauCeti.ContinuousRep.nonempty_equiv_semisimplification_baseChange_of_character_map_eq_of_dense`)
needs $`n!` invertible, and both the trace form and the characteristic-polynomial form need
continuity. These examples show that neither can be dropped.

* *The trace form needs $`n!` invertible.* Over $`\mathbb{F}_4`, let $`\omega` be a primitive cube
  root of unity and $`\chi : \mathbb{Z}/3 \to \mathbb{F}_4^\times` the faithful character
  $`a \mapsto \omega^a`. The representations $`1 \oplus 1` and $`\chi \oplus \chi` of
  $`\mathbb{Z}/3` on $`\mathbb{F}_4^2` are semisimple (Maschke, since $`3 \ne 0` in
  $`\mathbb{F}_4`), and both have trace $`0` everywhere ($`2 = 0` in $`\mathbb{F}_4`), but the
  generator has characteristic polynomials $`(X - 1)^2` and $`(X - \omega)^2`, so they are not
  equivalent. Here $`n = 2` and $`2! = 0` in $`\mathbb{F}_4`. Any topology on the finite group
  $`\mathbb{Z}/3` and on $`\mathbb{F}_4` that makes the actions continuous (the discrete ones do)
  turns this into a failure of the trace form of recognition.
* *Recognition needs continuity.* Let $`\Gamma = \prod_{i \in \mathbb{N}} \mathbb{Z}/2` with the
  product topology and $`D` the subgroup of finitely supported sequences, which is dense. The
  constant sequence $`1` is not in $`D`, so a linear functional on the $`\mathbb{F}_2`-vector space
  $`\Gamma` kills $`D` and is $`1` at $`1`; composing with $`\mathbb{F}_2 \to \mathbb{F}_3^\times`,
  $`a \mapsto (-1)^a`, gives an abstract character $`\psi : \Gamma \to \mathbb{F}_3^\times` trivial
  on $`D` with $`\psi(1) = -1`. The one-dimensional representation through $`\psi` agrees with the
  trivial one on $`D`, but they are not equivalent, and $`\psi` is not continuous.

The first example lets $`\mathbb{Z}/3` act on $`k^2` through a linear character, as the twist
{name}`Representation.charTwist` of the trivial representation, the second uses the line
{name}`Representation.ofLinearCharacter`.
-/

public section

noncomputable section

open Representation

namespace TauCeti.Examples.RepresentationTheory.DenseRecognition

/-! ## The trace form needs $`n!` invertible -/

section TraceForm

variable {k : Type*} [Field k] [CharP k 2] {ω : k}

/-- The character $`a \mapsto \omega^a` of $`\mathbb{Z}/3`, for $`\omega^3 = 1` (faithful when
$`\omega \ne 1`). -/
abbrev cubeChar (hω : ω ^ 3 = 1) : Multiplicative (ZMod 3) →* kˣ :=
  (AddChar.zmodChar 3 hω).toMonoidHom.toHomUnits

/-- $`\chi \oplus \chi`: the representation of $`\mathbb{Z}/3` on $`k^2` in which $`a` acts by
$`\omega^a`. -/
abbrev cubeRep (hω : ω ^ 3 = 1) : Representation k (Multiplicative (ZMod 3)) (Fin 2 → k) :=
  charTwist (cubeChar hω) (trivial k _ _)

/-- $`1 \oplus 1`: the trivial representation of $`\mathbb{Z}/3` on $`k^2`. -/
abbrev trivRep : Representation k (Multiplicative (ZMod 3)) (Fin 2 → k) :=
  trivial k _ _

/-- In characteristic $`2`, $`\chi \oplus \chi` and $`1 \oplus 1` are semisimple. -/
theorem isSemisimpleRepresentation_cubeRep_and_trivRep (hω : ω ^ 3 = 1) :
    (cubeRep hω).IsSemisimpleRepresentation ∧ (trivRep (k := k)).IsSemisimpleRepresentation := by
  -- Maschke's theorem, since `|ℤ/3| = 3` is invertible in characteristic `2`.
  have h3 : ((3 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k 2]
    decide
  have : NeZero (Nat.card (Multiplicative (ZMod 3)) : k) := ⟨by
    rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]⟩
  exact ⟨inferInstance, inferInstance⟩

/-- In characteristic $`2`, $`\chi \oplus \chi` and $`1 \oplus 1` have equal characters: both vanish
identically. -/
theorem character_cubeRep_eq_trivRep (hω : ω ^ 3 = 1) (a : Multiplicative (ZMod 3)) :
    (cubeRep hω).character a = (trivRep (k := k)).character a := by
  rw [char_charTwist, char_trivial, Module.finrank_fin_fun]
  simp [CharTwo.two_eq_zero]

/-- In characteristic $`2`, the factorial of the common dimension $`2` vanishes. -/
theorem factorial_two_eq_zero : ((Nat.factorial 2 : ℕ) : k) = 0 := by
  simp [Nat.factorial, CharTwo.two_eq_zero]

omit [CharP k 2] in
/-- For $`\omega \ne 1`, $`\chi \oplus \chi` and $`1 \oplus 1` are not equivalent: the generator
acts by {lean}`ω` on one and by $`1` on the other. -/
theorem isEmpty_equiv_cubeRep_trivRep (hω : ω ^ 3 = 1) (hω₁ : ω ≠ 1) :
    IsEmpty ((cubeRep hω).Equiv (trivRep (k := k))) :=
  isEmpty_equiv_charTwist_trivial (cubeChar hω) (g := .ofAdd 1) <| .of_ne_zero <|
    sub_ne_zero.2 fun h ↦ hω₁ <| by simpa [AddChar.zmodChar_apply, ZMod.val_one] using h

end TraceForm

/-- *The trace form of recognition needs `n!` invertible.* Over `𝔽₄` with a primitive cube root of
unity `ω`, the representations `χ ⊕ χ` and `1 ⊕ 1` of `ℤ/3` on `𝔽₄²` are semisimple of dimension
`2`, with `2! = 0` and equal characters, and are not equivalent. -/
example : ∃ (ω : GaloisField 2 2) (hω : ω ^ 3 = 1),
    ((cubeRep hω).IsSemisimpleRepresentation ∧
      (trivRep (k := GaloisField 2 2)).IsSemisimpleRepresentation) ∧
    ((Nat.factorial 2 : ℕ) : GaloisField 2 2) = 0 ∧
    (∀ a, (cubeRep hω).character a = (trivRep (k := GaloisField 2 2)).character a) ∧
    IsEmpty ((cubeRep hω).Equiv (trivRep (k := GaloisField 2 2))) := by
  have hF : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  obtain ⟨ω, h⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  have hω := pow_three_eq_one_of_sq_add_self_add_one_eq_zero h
  exact ⟨ω, hω, isSemisimpleRepresentation_cubeRep_and_trivRep hω, factorial_two_eq_zero,
    character_cubeRep_eq_trivRep hω, isEmpty_equiv_cubeRep_trivRep hω
      ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).1 h).2⟩

/-! ### Recognition needs continuity -/

section Continuity

/-- *An abstract character trivial on a dense subgroup.* There is an additive character
$`\psi : \prod_{i \in \mathbb{N}} \mathbb{Z}/2 \to \mathbb{F}_3^\times` that is trivial on the
finitely supported sequences and $`-1` at the constant sequence $`1`. -/
theorem exists_addChar_eq_one_of_support_finite :
    ∃ ψ : AddChar (ℕ → ZMod 2) (ZMod 3),
      (∀ x : ℕ → ZMod 2, x.support.Finite → ψ x = 1) ∧ ψ 1 = -1 := by
  -- The constant sequence `1` is not finitely supported.
  have h1 : (1 : ℕ → ZMod 2) ∉ LinearMap.range (Finsupp.lcoeFun (R := ZMod 2)) := by
    rw [Finsupp.mem_range_lcoeFun_iff, Function.support_one]
    exact Set.infinite_univ
  obtain ⟨ℓ, hℓ1, hℓ⟩ := Submodule.exists_le_ker_of_notMem h1
  have hsign : (-1 : ZMod 3) ^ 2 = 1 := by decide
  refine ⟨(AddChar.zmodChar 2 hsign).compAddMonoidHom ℓ.toAddMonoidHom, fun x hx ↦ ?_, ?_⟩
  · have : ℓ x = 0 := hℓ (Finsupp.mem_range_lcoeFun_iff.2 hx)
    simp [this]
  · have : ℓ 1 = 1 := by
      generalize ℓ 1 = c at hℓ1
      revert c
      decide
    simp [AddChar.zmodChar_apply, this, ZMod.val_one]

/-- A character trivial on the finitely supported sequences with {lean}`ψ 1 = -1` is not continuous.
-/
theorem not_continuous_of_eq_one_of_support_finite (ψ : AddChar (ℕ → ZMod 2) (ZMod 3))
    (hψ : ∀ x : ℕ → ZMod 2, x.support.Finite → ψ x = 1) (hψ1 : ψ 1 = -1) :
    ¬ Continuous ψ := by
  -- A continuous `ψ` would agree with the trivial character on the closure of the finitely
  -- supported sequences, which is everything.
  intro hc
  have h := hc.ext_on dense_setOf_support_finite continuous_const fun x hx ↦ hψ x hx
  have : (-1 : ZMod 3) = 1 := hψ1.symm.trans (congrFun h 1)
  exact absurd this (by decide)

/-- *Recognition needs continuity.* On the dense subgroup of finitely supported sequences of
`∏_{i ∈ ℕ} ℤ/2`, the one-dimensional representation through `ψ` agrees with the trivial one, but
the two are not equivalent, and `ψ` is not continuous. -/
example : ∃ ψ : AddChar (ℕ → ZMod 2) (ZMod 3),
    (∀ x : ℕ → ZMod 2, x.support.Finite →
      ofLinearCharacter ψ.toMonoidHom.toHomUnits (Multiplicative.ofAdd x) =
        trivial (ZMod 3) (Multiplicative (ℕ → ZMod 2)) (ZMod 3) (Multiplicative.ofAdd x)) ∧
    IsEmpty ((ofLinearCharacter ψ.toMonoidHom.toHomUnits).Equiv
      (trivial (ZMod 3) (Multiplicative (ℕ → ZMod 2)) (ZMod 3))) ∧
    ¬ Continuous ψ := by
  obtain ⟨ψ, hψ, hψ1⟩ := exists_addChar_eq_one_of_support_finite
  refine ⟨ψ, fun x hx ↦ ?_, ?_, not_continuous_of_eq_one_of_support_finite ψ hψ hψ1⟩
  · ext
    simp [hψ x hx]
  · rw [← charTwist_trivial]
    exact isEmpty_equiv_charTwist_trivial _ (g := .ofAdd 1) <| .of_ne_zero <| by
      rw [MonoidHom.coe_toHomUnits, AddChar.toMonoidHom_apply, toAdd_ofAdd, hψ1]
      decide

end Continuity

end TauCeti.Examples.RepresentationTheory.DenseRecognition
