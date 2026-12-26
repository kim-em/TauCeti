/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.CompletedGenericField.Derivation
public import TauCeti.RingTheory.Dagger.WeakCompletion.GenericFrobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak-completion derivations on the completed generic field

Let $`A` be a finitely generated $`O`-algebra, $`\varpi \in O` an element whose image $`\pi` in $`A`
generates a prime ideal, $`A^\dagger` the Monsky–Washnitzer weak completion of $`A` along $`\varpi`,
and {forward_lean}`Ô` the completed generic ring of $`A` at $`(\pi)`, with its canonical map
$`A^\dagger \to \hat{O}`. An $`O`-derivation $`D` of $`A^\dagger` restricts to an $`O`-derivation
{forward_lean}`A → Ô`, which extends uniquely to a derivation of {forward_lean}`Ô` and, when $`A` is
Noetherian and $`\pi` a nonzerodivisor, to a derivation of the completed generic field
$`E = \hat{O}[1/\pi]`, unique among those mapping the valuation ring into itself
({name (full := TauCeti.AdicCompletion.eq_completedGenericFieldDerivationLift)}`eq_completedGenericFieldDerivationLift`).
This extension is compatible with $`D` on all of $`A^\dagger`, not only on $`A`: the canonical maps
$`A^\dagger \to \hat{O} \to E` intertwine $`D` with the extended derivations.

For a smooth affine lift $`A` of a curve, with dagger algebra $`A^\dagger`, this compares the
derivation of $`A^\dagger` with its generic realisation on $`E`, which is what scalar extension of a
module with connection over $`A^\dagger` to the completed generic field requires. The Frobenius
counterpart is {name}`TauCeti.Dagger.weakCompletion.completedGenericFieldFrobenius`.

No continuity of $`D` is assumed: an $`O`-derivation commutes with multiplication by $`\varpi`,
every element of $`A^\dagger` is congruent to an element of $`A` modulo $`\varpi^n A^\dagger`, and
{forward_lean}`Ô` is $`\pi`-adically separated.

## Main definitions and results

* {forward}`TauCeti.Dagger.weakCompletion.affineDerivation`: the restriction of a derivation of
  $`A^\dagger` to $`A`, with values in {forward_lean}`Ô`.
* {forward}`TauCeti.Dagger.weakCompletion.completedGenericIntegersDerivationLift_toCompletedGenericIntegers`:
  the extended derivation of {forward_lean}`Ô` agrees with $`D` on the image of $`A^\dagger`. Since
  the derivation of $`E` restricts to that of {forward_lean}`Ô`
  ({name (full := TauCeti.AdicCompletion.completedGenericFieldDerivationLift_algebraMap_completedGenericIntegers)}`completedGenericFieldDerivationLift_algebraMap_completedGenericIntegers`),
  the same holds for $`E` by {tactic}`simp`.

## References

* [N. Tsuzuki, _Minimal slope conjecture of F-isocrystals_](https://arxiv.org/abs/1910.03871v3),
  §3.1.
-/

public section

namespace TauCeti.Dagger.weakCompletion

open TauCeti.AdicCompletion

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
  (ϖ : O) [Algebra.FiniteType O A] [(Ideal.span {algebraMap O A ϖ}).IsPrime]

local notation "π" => algebraMap O A ϖ
local notation "C" => completedGenericIntegers π
local notation "W" => Dagger.weakCompletion ϖ A

/-- The restriction of an {lean}`O`-derivation of the weak completion to the affine algebra, with
values in the completed generic ring through the canonical map. -/
noncomputable def affineDerivation (D : Derivation O W W) : Derivation O A C :=
  Derivation.mk' ((toCompletedGenericIntegers ϖ).toLinearMap ∘ₗ D.toLinearMap ∘ₗ
      (Dagger.weakCompletion.of ϖ A).toLinearMap) fun a b ↦ by
    simp [Algebra.smul_def]

/-- The affine restriction of {lean}`D` evaluates {lean}`D` on the weak completion. -/
@[simp]
theorem affineDerivation_apply (D : Derivation O W W) (a : A) :
    affineDerivation ϖ D a =
      toCompletedGenericIntegers ϖ (D (Dagger.weakCompletion.of ϖ A a)) :=
  (rfl)

/-- The extension to the completed generic ring of the affine restriction of a derivation {lean}`D`
of the weak completion agrees with {lean}`D` on the whole weak completion. -/
@[simp]
theorem completedGenericIntegersDerivationLift_toCompletedGenericIntegers
    (D : Derivation O W W) (z : W) :
    completedGenericIntegersDerivationLift π (affineDerivation ϖ D)
        (toCompletedGenericIntegers ϖ z) =
      toCompletedGenericIntegers ϖ (D z) := by
  let j := (toCompletedGenericIntegers ϖ (A := A)).toLinearMap
  -- the difference of the two sides is an `O`-linear map vanishing on `A`
  let Δ : W →ₗ[O] C :=
    (completedGenericIntegersDerivationLift π (affineDerivation ϖ D)).toLinearMap ∘ₗ j -
      j ∘ₗ D.toLinearMap
  have hΔ (a : A) : Δ (Dagger.weakCompletion.of ϖ A a) = 0 := by
    simp [Δ, j]
  suffices Δ z = 0 by simpa [Δ, j, sub_eq_zero] using this
  have := isAdicComplete_completedGenericIntegers π
  refine IsHausdorff.haus' (I := Ideal.span {algebraMap A C π}) _ fun n ↦ ?_
  -- write `z = a + ϖ ^ n * y` with `a ∈ A`
  obtain ⟨a, y, rfl⟩ := Dagger.weakCompletion.exists_eq_of_add_pow_mul ϖ z n
  -- `Δ` is `O`-linear and vanishes on `A`, so `Δ z = ϖ ^ n • Δ y`
  have hz : Δ (Dagger.weakCompletion.of ϖ A a + algebraMap O W ϖ ^ n * y) = ϖ ^ n • Δ y := by
    simp [hΔ, ← map_pow, ← Algebra.smul_def]
  rw [hz, SModEq.zero]
  simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply O A C] using
    Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
      (Submodule.mem_top (R := C) (x := Δ y))

end TauCeti.Dagger.weakCompletion
