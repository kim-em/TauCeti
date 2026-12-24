/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.Perm.Fin

set_option doc.verso true

/-!
# Conventions for crossed cocycles and gauge

These computations pin the side and the inverse in the gauge formula
$`(h \cdot c)(\gamma) = h \, c(\gamma) \, (\alpha(\gamma, h))^{-1}` of
{name}`TauCeti.CrossedCocycle`, and the conventions of the splitting
$`\gamma \mapsto (c \gamma, \gamma)` of the semidirect product.

* Let $`\mathbb{Z}` (written multiplicatively) act on $`\mathbb{Q}^x` with the generator acting by
  inversion. Gauge of the unit crossed cocycle by $`2` takes the value $`2 \cdot (2^{-1})^{-1} = 4`
  at the generator; the conventions $`h^{-1} \cdot c(\gamma) \cdot \alpha(\gamma, h)` or
  $`h \cdot c(\gamma) \cdot \alpha(\gamma, h)` would give $`1/4` or $`1`.
* For the same action, the inverse of the splitting value $`(4, 1)` is $`(4, -1)`, whereas for the
  trivial action the inverse of $`(4, 1)` is $`(1/4, -1)`: the action enters the first coordinate.
* A group acting on itself by conjugation has the crossed cocycle $`\gamma \mapsto \gamma^{-1}`
  ({name}`TauCeti.CrossedCocycle.conjInv`), which is not a homomorphism for the symmetric group
  $`S_3`; so crossed cocycles of a nontrivial action are not in general homomorphisms.
-/

public section

namespace TauCeti.Examples.CrossedCocycle

open TauCeti.CrossedCocycle Multiplicative SemidirectProduct

/-- The action of $`\mathbb{Z}`, written multiplicatively, on $`\mathbb{Q}^x` in which the generator
acts by inversion. -/
def inversion : Multiplicative ℤ →* MulAut ℚˣ :=
  zpowersHom _ (MulEquiv.inv ℚˣ)

/-- The unit $`2` of $`\mathbb{Q}`. -/
def two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- Gauge of the unit crossed cocycle by $`2`, for the inversion action, takes the value $`4` at
the generator. -/
theorem gauge_two_one_ofAdd_one :
    (((two • (1 : TauCeti.CrossedCocycle inversion)) (ofAdd 1) : ℚˣ) : ℚ) = 4 := by
  simp only [CrossedCocycle.smul_apply, CrossedCocycle.one_apply]
  simp [inversion, two]
  norm_num

/-- For the inversion action, the inverse of the splitting value $`(4, 1)` is $`(4, -1)`. -/
theorem inv_toSplitting_gauge_two :
    ((two • (1 : TauCeti.CrossedCocycle inversion)).toSplitting (ofAdd 1))⁻¹ =
      ⟨two * two, ofAdd (-1)⟩ := by
  ext
  · simp only [inv_left, left_toSplitting, right_splitting, CrossedCocycle.smul_apply,
      CrossedCocycle.one_apply]
    simp [inversion, two]
  · simp

/-- For the trivial action, the inverse of the splitting value $`(4, 1)` is $`(1/4, -1)`. -/
theorem inv_toSplitting_trivial :
    ((equivMonoidHom.symm (zpowersHom ℚˣ (two * two)) :
      TauCeti.CrossedCocycle (1 : Multiplicative ℤ →* MulAut ℚˣ)).toSplitting (ofAdd 1))⁻¹ =
      ⟨(two * two)⁻¹, ofAdd (-1)⟩ := by
  ext
  · simp
  · simp

/-- The crossed cocycle $`\gamma \mapsto \gamma^{-1}` of $`S_3` for the conjugation action is not a
homomorphism. -/
theorem not_forall_conjInv_mul :
    ¬ ∀ γ δ : Equiv.Perm (Fin 3),
      conjInv (Equiv.Perm (Fin 3)) (γ * δ) =
        conjInv (Equiv.Perm (Fin 3)) γ * conjInv (Equiv.Perm (Fin 3)) δ := by
  intro h
  have := h (Equiv.swap 0 1) (Equiv.swap 1 2)
  rw [conjInv_apply, conjInv_apply, conjInv_apply] at this
  revert this
  decide

end TauCeti.Examples.CrossedCocycle
