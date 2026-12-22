/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of scalars for groups of linear automorphisms

Let $`M` be a module over two semirings $`R` and $`S`. If every $`S`-linear endomorphism of $`M`
commutes with the $`R`-scalars and every $`R`-linear endomorphism commutes with the $`S`-scalars
(Mathlib's {name}`LinearMap.CompatibleSMul` applied to $`M`, $`M`, $`R`, $`S` and
{name}`LinearMap.CompatibleSMul` applied to $`M`, $`M`, $`S`, $`R`), then $`M` has the same linear
automorphisms over $`R` as over $`S`, and {name}`LinearEquiv.restrictScalars` is an isomorphism
between the two groups.

Both hypotheses hold when every additive endomorphism of $`M` is linear over $`R` and over $`S`. For
$`R = \mathbb{Z}` and $`S = \operatorname{ZMod}(n)` they are Mathlib's
{name}`LinearMap.CompatibleSMul.intModule` and the instance
{name (scope := "TauCeti.Algebra.Module.ZMod.CompatibleSMul")}`LinearMap.CompatibleSMul.zmodModule`,
so a $`\operatorname{ZMod}(n)`-module $`V` has the multiplicative isomorphism
{forward}`LinearEquiv.restrictScalarsMulEquiv` (applied to $`\mathbb{Z}`, $`\operatorname{ZMod}(n)`
and $`V`) from the group of $`\operatorname{ZMod}(n)`-linear automorphisms of $`V` to the group of
its $`\mathbb{Z}`-linear automorphisms, which lets a group of additive automorphisms of $`V` be
handled without naming a modulus.

For a semiring module whose additive monoid is a group, restriction to ℤ embeds the linear
automorphisms into the additive automorphisms. Its image consists of those that commute
with every scalar.

## Main definitions

* {forward}`LinearEquiv.restrictScalarsMulEquiv`: the group isomorphism from the
  $`S`-linear automorphisms of $`M` to its $`R`-linear automorphisms.
* {forward}`TauCeti.linearToInt`: the embedding (a monoid homomorphism) from the $`K`-linear
  automorphisms of $`V` to its $`\mathbb{Z}`-linear automorphisms.
-/

public section

namespace LinearEquiv

variable (R S M : Type*) [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [Module S M]
  [LinearMap.CompatibleSMul M M R S] [LinearMap.CompatibleSMul M M S R]

/-- For a module {lean}`M` over semirings {lean}`R` and {lean}`S` such that every {lean}`S`-linear
endomorphism of {lean}`M` commutes with the {lean}`R`-scalars and every {lean}`R`-linear
endomorphism with the {lean}`S`-scalars, restriction of scalars is an isomorphism from the group of
{lean}`S`-linear automorphisms of {lean}`M` to the group of its {lean}`R`-linear automorphisms. It
is {lean}`(LinearEquiv.restrictScalars R : (M ≃ₗ[S] M) → (M ≃ₗ[R] M))` with inverse
{lean}`(LinearEquiv.restrictScalars S : (M ≃ₗ[R] M) → (M ≃ₗ[S] M))`, and does not change the
underlying function. -/
def restrictScalarsMulEquiv : (M ≃ₗ[S] M) ≃* (M ≃ₗ[R] M) where
  toFun := restrictScalars R
  invFun := restrictScalars S
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {R S M}

/-- The isomorphism {lean}`LinearEquiv.restrictScalarsMulEquiv R S M` sends an {lean}`S`-linear
automorphism to its restriction of scalars to {lean}`R`, which has the same underlying function. -/
@[simp]
theorem restrictScalarsMulEquiv_apply (e : M ≃ₗ[S] M) :
    restrictScalarsMulEquiv R S M e = e.restrictScalars R :=
  (rfl)

/-- The inverse of the isomorphism {lean}`LinearEquiv.restrictScalarsMulEquiv R S M` sends an
{lean}`R`-linear automorphism to its restriction of scalars to {lean}`S`, which has the same
underlying function. -/
@[simp]
theorem restrictScalarsMulEquiv_symm_apply (e : M ≃ₗ[R] M) :
    (restrictScalarsMulEquiv R S M).symm e = e.restrictScalars S :=
  (rfl)

end LinearEquiv

namespace TauCeti

variable (K : Type*) [Semiring K] (V : Type*) [AddCommGroup V] [Module K V]

/-- Forget the scalar structure of a linear automorphism. -/
def linearToInt : (V ≃ₗ[K] V) →* (V ≃ₗ[ℤ] V) where
  toFun := LinearEquiv.restrictScalars ℤ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restricting scalars leaves the underlying function unchanged. -/
@[simp] theorem linearToInt_apply (f : V ≃ₗ[K] V) (v : V) :
    linearToInt K V f v = f v := (rfl)

/-- Forgetting the scalar structure preserves distinct automorphisms. -/
theorem linearToInt_injective : Function.Injective (linearToInt K V) :=
  LinearEquiv.restrictScalars_injective ℤ

/-- An additive automorphism is linear precisely when it preserves scalar multiplication. -/
theorem mem_range_linearToInt_iff {f : V ≃ₗ[ℤ] V} :
    f ∈ (linearToInt K V).range ↔ ∀ (c : K) (v : V), f (c • v) = c • f v := by
  constructor
  · rintro ⟨g, rfl⟩ c v
    simp
  · intro h
    exact ⟨{ f.toAddEquiv with map_smul' := h }, rfl⟩

end TauCeti
