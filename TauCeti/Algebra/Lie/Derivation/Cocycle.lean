/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.RingTheory.Finiteness.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie derivations as 1-cocycles

A Lie derivation $`D : L \to M` into an $`L`-module $`M` is a 1-cocycle of $`L` with values in $`M`,
and it shears the action of $`L` on $`M \times R` to $`[x, (m, t)] = ([x, m] + t \cdot D(x), 0)`, an
extension of the trivial module $`R` by $`M`. This file supplies:

* {forward}`LieDerivation.d₁₂_eq_zero`: a Lie derivation is a 1-cocycle, $`d_{12} D = 0`;
* {forward}`LieDerivation.ofD₁₂EqZero`: conversely, a 1-cochain $`f` with $`d_{12} f = 0` as a Lie
  derivation;
* {forward}`LieDerivation.ShearedModule` applied to $`D`: the module $`M \times R` sheared by a Lie
  derivation $`D`, with its identification {forward}`LieDerivation.ShearedModule.ofProd` with
  $`M \times R`.

These let structure theorems about Lie modules, such as Weyl's theorem, be applied to the sheared
module, for instance to show that a Lie derivation is inner.

## Implementation notes

{forward}`LieDerivation.ShearedModule` applied to $`D` is a type synonym for $`M \times R`, so that
the action sheared by $`D` is a global instance on its own carrier rather than a local structure on
$`M \times R`. As with Mathlib's
{name (scope := "Mathlib.Algebra.Lie.Extension")}`LieAlgebra.ofProd`, all access goes through the
linear equivalence {forward}`LieDerivation.ShearedModule.ofProd`, which is the identity, and
{forward}`LieDerivation.ShearedModule.ofProd_symm_lie` restates the bracket field of the instance,
so it is proved by {name}`rfl`.
-/

public section

open LieModule.Cohomology

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

namespace LieDerivation

/-- A Lie derivation is a 1-cocycle. -/
@[simp]
lemma d₁₂_eq_zero (D : LieDerivation R L M) : d₁₂ R L M (D : L →ₗ[R] M) = 0 := by
  ext x y
  simp [D.apply_lie_eq_sub]

/-- A 1-cochain {lean}`f` with $`d_{12} f = 0` satisfies the Leibniz rule, so it is a Lie
derivation. -/
def ofD₁₂EqZero (f : oneCochain R L M) (hf : d₁₂ R L M f = 0) : LieDerivation R L M where
  toLinearMap := f
  leibniz' x y := by
    have h : d₁₂ R L M f x y = 0 := by simp [hf, ← twoCochain_val_apply]
    rw [d₁₂_apply_apply, sub_eq_zero] at h
    exact h.symm

@[simp]
lemma coe_ofD₁₂EqZero (f : oneCochain R L M) (hf : d₁₂ R L M f = 0) :
    ⇑(ofD₁₂EqZero f hf) = f := (rfl)

/-- The module $`M \times R` with the action of {lean}`L` sheared by a Lie derivation $`D`:
$`[x, (m, t)] = ([x, m] + t \cdot D(x), 0)`. Use {forward}`LieDerivation.ShearedModule.ofProd` to
pass between it and $`M \times R`. -/
@[expose] def ShearedModule (_D : LieDerivation R L M) : Type _ := M × R

namespace ShearedModule

variable (D : LieDerivation R L M)

instance : AddCommGroup D.ShearedModule := inferInstanceAs (AddCommGroup (M × R))

instance : Module R D.ShearedModule := inferInstanceAs (Module R (M × R))

/-- The identification of $`M \times R` with the module sheared by {lean}`D`, as a linear
equivalence. -/
def ofProd : (M × R) ≃ₗ[R] D.ShearedModule := LinearEquiv.refl R (M × R)

instance [Module.Finite R M] : Module.Finite R D.ShearedModule :=
  Module.Finite.equiv (ofProd D)

instance : LieRingModule L D.ShearedModule where
  bracket x v := ofProd D (⁅x, ((ofProd D).symm v).1⁆ + ((ofProd D).symm v).2 • D x, 0)
  add_lie x y v := (ofProd D).symm.injective <| by simp [smul_add]; abel
  lie_add x v w := (ofProd D).symm.injective <| by simp [add_smul]; abel
  leibniz_lie x y v := (ofProd D).symm.injective <| by simp [D.apply_lie_eq_sub, smul_sub]; abel

@[simp]
lemma ofProd_symm_lie (x : L) (v : D.ShearedModule) :
    (ofProd D).symm ⁅x, v⁆ = (⁅x, ((ofProd D).symm v).1⁆ + ((ofProd D).symm v).2 • D x, 0) :=
  (rfl)

instance : LieModule R L D.ShearedModule where
  smul_lie t x v := (ofProd D).symm.injective <| by simp [smul_add, smul_comm t]
  lie_smul t x v := (ofProd D).symm.injective <| by simp [smul_add, smul_smul, mul_comm t]

end ShearedModule

end LieDerivation
