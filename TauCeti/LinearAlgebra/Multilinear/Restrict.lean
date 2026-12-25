/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Multilinear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the linear maps produced by a multilinear map

A multilinear map $`f` whose values are linear maps from $`M` to $`M'` over $`R`, such as an
operation of an $`A_\infty` module or a component of a morphism of $`A_\infty` modules, restricts to
a multilinear map with values in the $`R`-linear maps from $`P` to $`P'` when every value of $`f`
sends the submodule $`P \subseteq M` into the submodule $`P' \subseteq M'`
({forward}`MultilinearMap.restrictLinearMap`). Each value is restricted with
{name}`LinearMap.restrict`.
-/

public section

namespace MultilinearMap

variable {R ι : Type*} [CommSemiring R] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (N i)] {M M' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] {P : Submodule R M} {P' : Submodule R M'}

/-- A multilinear map with values in {lean}`M →ₗ[R] M'` whose every value sends {lean}`P` into
{lean}`P'`, with each value restricted to a linear map {lean}`P →ₗ[R] P'`. -/
def restrictLinearMap (f : MultilinearMap (RingHom.id R) N (M →ₗ[R] M'))
    (hf : ∀ a, ∀ m ∈ P, f a m ∈ P') : MultilinearMap (RingHom.id R) N (P →ₗ[R] P') where
  toFun a := (f a).restrict (hf a)
  map_update_add' a l x y := LinearMap.ext fun m => Subtype.ext (by simp)
  map_update_smul' a l c x := LinearMap.ext fun m => Subtype.ext (by simp)

/-- The values of the restriction of {lean}`f` are those of {lean}`f`. -/
@[simp]
theorem coe_restrictLinearMap_apply (f : MultilinearMap (RingHom.id R) N (M →ₗ[R] M'))
    (hf : ∀ a, ∀ m ∈ P, f a m ∈ P') (a : ∀ i, N i) (m : P) :
    (f.restrictLinearMap hf a m : M') = f a m :=
  (rfl)

end MultilinearMap
