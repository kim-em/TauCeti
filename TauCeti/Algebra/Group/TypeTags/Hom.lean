/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.Units.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive homomorphisms as characters valued in a unit group

Mathlib's {name}`AddMonoidHom.toMultiplicative` reads an additive homomorphism from $`M` to $`N` as
a monoid homomorphism from $`\operatorname{Multiplicative}(M)` to
$`\operatorname{Multiplicative}(N)`. When $`N` is an additive group, the target
{forward_lean}`Multiplicative N` is a group, so it is its own group of units through
{name}`toUnits`, and the homomorphism becomes a character from $`\operatorname{Multiplicative}(M)`
to the units $`\operatorname{Multiplicative}(N)^\times`. This is the shape in which Mathlib's
duality theory for finite abelian groups states its results, with the characters of $`G` valued in
$`M^x` for a monoid $`M` with enough roots of unity.

## Main definitions

* {forward}`AddMonoidHom.toMultiplicativeUnits`: the equivalence between additive homomorphisms from
  $`M` to $`N` and monoid homomorphisms from $`\operatorname{Multiplicative}(M)` to the units
  $`\operatorname{Multiplicative}(N)^\times`, with the evaluation lemmas
  {forward}`AddMonoidHom.toMultiplicativeUnits_apply_apply` and
  {forward}`AddMonoidHom.toMultiplicativeUnits_symm_apply_apply`.

## Main results

* {forward}`AddMonoidHom.toMultiplicativeLeftAddEquiv_apply`: applying
  {name}`AddMonoidHom.toMultiplicativeLeftAddEquiv` evaluates to {name}`Additive.ofMul` of
  {name}`AddMonoidHom.toMultiplicativeLeft`.
* {forward}`AddMonoidHom.map_ofMul_conj`: an additive character of a group with values in a
  commutative monoid is invariant under conjugation.
* {forward}`AddMonoidHom.toMultiplicative_injective_iff`: reading an additive homomorphism
  multiplicatively preserves and reflects injectivity.
* {forward}`MonoidHom.toAdditive_surjective_iff`: a monoid homomorphism read additively, through
  {name}`MonoidHom.toAdditive`, is surjective exactly when the homomorphism is.
* {forward}`MonoidHom.toAdditive_comp`: viewing a composite of monoid homomorphisms additively gives
  the composite of their additive homomorphisms.
-/

public section

namespace AddMonoidHom

/-- An additive homomorphism read multiplicatively is injective exactly when it is injective
as an additive homomorphism. -/
theorem toMultiplicative_injective_iff {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (f : M →+ N) : Function.Injective f.toMultiplicative ↔ Function.Injective f := by
  rw [coe_toMultiplicative, Equiv.comp_injective, Equiv.injective_comp]

section

variable {M N : Type*} [AddZeroClass M] [AddGroup N]

/-- *Additive homomorphisms into an additive group are characters valued in its unit group*:
{lean}`M →+ N` read multiplicatively, through {name}`AddMonoidHom.toMultiplicative`, lands in the
group {lean}`Multiplicative N`, which is its own group of units through {name}`toUnits`. -/
def toMultiplicativeUnits : (M →+ N) ≃ (Multiplicative M →* (Multiplicative N)ˣ) :=
  AddMonoidHom.toMultiplicative.trans (MulEquiv.monoidHomCongrRightEquiv toUnits)

/-- The character attached to {lean}`f : M →+ N` sends {lean}`x` to the unit
$`\operatorname{ofAdd}(f(\operatorname{toAdd}(x)))`. -/
@[simp]
theorem toMultiplicativeUnits_apply_apply (f : M →+ N) (x : Multiplicative M) :
    toMultiplicativeUnits f x = toUnits (Multiplicative.ofAdd (f (Multiplicative.toAdd x))) :=
  (rfl)

/-- The additive homomorphism attached to a character {lean}`φ` sends {lean}`x` to the additive
reading of the underlying element of the unit $`\varphi(\operatorname{ofAdd}(x))`. -/
@[simp]
theorem toMultiplicativeUnits_symm_apply_apply (φ : Multiplicative M →* (Multiplicative N)ˣ)
    (x : M) :
    toMultiplicativeUnits.symm φ x =
      Multiplicative.toAdd (φ (Multiplicative.ofAdd x) : Multiplicative N) :=
  (rfl)

end

/-- Applying {name}`AddMonoidHom.toMultiplicativeLeftAddEquiv` is
{name}`AddMonoidHom.toMultiplicativeLeft` followed by {name}`Additive.ofMul`. -/
@[simp]
theorem toMultiplicativeLeftAddEquiv_apply {M N : Type*} [AddMonoid M] [CommMonoid N]
    (f : M →+ Additive N) :
    toMultiplicativeLeftAddEquiv f = Additive.ofMul (toMultiplicativeLeft f) :=
  (rfl)

/-- *Characters are invariant under conjugation*: an additive character {lean}`Additive G →+ A` of a
group {lean}`G` with values in a commutative monoid takes the same value at
$`g \cdot x \cdot g^{-1}` and at {lean}`x`. -/
theorem map_ofMul_conj {G A : Type*} [Group G] [AddCommMonoid A] (φ : Additive G →+ A)
    (g x : G) : φ (Additive.ofMul (g * x * g⁻¹)) = φ (Additive.ofMul x) := by
  -- `φ (g x g⁻¹) = φ g + φ x + φ g⁻¹ = φ x + φ (g g⁻¹)`
  rw [ofMul_mul, ofMul_mul, map_add, map_add, add_right_comm, ← map_add, ← ofMul_mul]
  simp

end AddMonoidHom

namespace MonoidHom

/-- A monoid homomorphism read additively, through {name}`MonoidHom.toAdditive`, is surjective
exactly when the homomorphism is. -/
theorem toAdditive_surjective_iff {α β : Type*} [MulOneClass α] [MulOneClass β] {f : α →* β} :
    Function.Surjective f.toAdditive ↔ Function.Surjective f := by
  rw [coe_toAdditive, Equiv.comp_surjective, Equiv.surjective_comp]

/-- Viewing a composite of monoid homomorphisms additively gives the composite of their additive
homomorphisms. -/
@[simp]
theorem toAdditive_comp {α β γ : Type*} [MulOneClass α] [MulOneClass β] [MulOneClass γ]
    (g : β →* γ) (f : α →* β) :
    (g.comp f).toAdditive = g.toAdditive.comp f.toAdditive :=
  AddMonoidHom.ext fun _ ↦ rfl

end MonoidHom
