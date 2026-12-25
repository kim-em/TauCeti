/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Flipping a linear map with values in multilinear maps

A linear map $`f` from $`M` to the $`R`-multilinear maps $`\operatorname{MultilinearMap}(R, E, N)`
is the same as a multilinear map in the arguments $`E` with values in the linear maps from $`M` to
$`N` over $`R`. This file provides that flip, {forward}`LinearMap.flipMultilinear`, the algebraic
analogue of Mathlib's
{name (scope := "Mathlib.Analysis.Normed.Module.Multilinear.Basic")}`ContinuousLinearMap.flipMultilinear`.
Flipping twice, a linear map with values in multilinear maps with values in multilinear maps is a
multilinear map with values in multilinear maps with values in linear maps
({forward}`LinearMap.flipMultilinear₂`). The inverse flip, from multilinear maps with values in
linear maps back to linear maps with values in multilinear maps, is
{forward}`MultilinearMap.flipLinear`, the algebraic analogue of Mathlib's
{name (scope := "Mathlib.Analysis.Normed.Module.Multilinear.Basic")}`ContinuousMultilinearMap.flipLinear`.

## Main definitions

* {forward}`LinearMap.flipMultilinear`: the multilinear map $`m \mapsto (x \mapsto f x m)` with
  values in linear maps.
* {forward}`LinearMap.flipMultilinear₂`: the multilinear map
  $`m \mapsto (n \mapsto (x \mapsto f x m n))` with values in multilinear maps with values in linear
  maps.
* {forward}`MultilinearMap.flipLinear`: the linear map $`x \mapsto (m \mapsto f m x)` with values in
  multilinear maps, inverse to {forward}`LinearMap.flipMultilinear`.
-/

public section

namespace LinearMap

variable {R ι κ M N : Type*} {E : ι → Type*} {F : κ → Type*} [CommSemiring R]
  [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)] [∀ k, AddCommMonoid (F k)] [∀ k, Module R (F k)]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Flipping a linear map {lean}`f` with values in multilinear maps: the multilinear map sending the
arguments $`m` to the linear map $`x \mapsto f x m`. This is the algebraic analogue of
{name (scope := "Mathlib.Analysis.Normed.Module.Multilinear.Basic")}`ContinuousLinearMap.flipMultilinear`.
-/
def flipMultilinear (f : M →ₗ[R] MultilinearMap (RingHom.id R) E N) :
    MultilinearMap (RingHom.id R) E (M →ₗ[R] N) where
  toFun m :=
    { toFun x := f x m
      map_add' x y := by simp
      map_smul' c x := by simp }
  map_update_add' m i u v := LinearMap.ext fun x => (f x).map_update_add m i u v
  map_update_smul' m i c u := LinearMap.ext fun x => (f x).map_update_smul m i c u

@[simp]
theorem flipMultilinear_apply_apply (f : M →ₗ[R] MultilinearMap (RingHom.id R) E N)
    (m : ∀ i, E i) (x : M) : f.flipMultilinear m x = f x m :=
  (rfl)

/-- Flipping a linear map {lean}`f` with values in multilinear maps with values in multilinear maps:
the multilinear map sending the arguments $`m` to the multilinear map sending the arguments $`n` to
the linear map $`x \mapsto f x m n`. It flips {lean}`f` and then each of its values with
{name}`LinearMap.flipMultilinear`. -/
def flipMultilinear₂
    (f : M →ₗ[R] MultilinearMap (RingHom.id R) E (MultilinearMap (RingHom.id R) F N)) :
    MultilinearMap (RingHom.id R) E (MultilinearMap (RingHom.id R) F (M →ₗ[R] N)) where
  toFun m := (f.flipMultilinear m).flipMultilinear
  map_update_add' m i u v := by ext n x; simp
  map_update_smul' m i c u := by ext n x; simp

@[simp]
theorem flipMultilinear₂_apply_apply_apply
    (f : M →ₗ[R] MultilinearMap (RingHom.id R) E (MultilinearMap (RingHom.id R) F N))
    (m : ∀ i, E i) (n : ∀ k, F k) (x : M) : f.flipMultilinear₂ m n x = f x m n :=
  (rfl)

end LinearMap

namespace MultilinearMap

variable {R ι M N : Type*} {E : ι → Type*} [CommSemiring R] [∀ i, AddCommMonoid (E i)]
  [∀ i, Module R (E i)] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Flipping a multilinear map {lean}`f` with values in linear maps: the linear map sending $`x` to
the multilinear map $`m \mapsto f m x`. It is inverse to {name}`LinearMap.flipMultilinear`
({forward}`MultilinearMap.flipMultilinear_flipLinear`,
{forward}`LinearMap.flipLinear_flipMultilinear`). This is the algebraic analogue of
{name (scope := "Mathlib.Analysis.Normed.Module.Multilinear.Basic")}`ContinuousMultilinearMap.flipLinear`.
-/
def flipLinear (f : MultilinearMap (RingHom.id R) E (M →ₗ[R] N)) :
    M →ₗ[R] MultilinearMap (RingHom.id R) E N where
  toFun x :=
    { toFun m := f m x
      map_update_add' m i u v := by simp
      map_update_smul' m i c u := by simp }
  map_add' x y := by ext m; simp
  map_smul' c x := by ext m; simp

@[simp]
theorem flipLinear_apply_apply (f : MultilinearMap (RingHom.id R) E (M →ₗ[R] N)) (x : M)
    (m : ∀ i, E i) : f.flipLinear x m = f m x :=
  (rfl)

/-- Flipping a multilinear map with values in linear maps and flipping back recovers it. -/
@[simp]
theorem flipMultilinear_flipLinear (f : MultilinearMap (RingHom.id R) E (M →ₗ[R] N)) :
    f.flipLinear.flipMultilinear = f := by
  ext m x
  simp

end MultilinearMap

namespace LinearMap

variable {R ι M N : Type*} {E : ι → Type*} [CommSemiring R] [∀ i, AddCommMonoid (E i)]
  [∀ i, Module R (E i)] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Flipping a linear map with values in multilinear maps and flipping back recovers it. -/
@[simp]
theorem flipLinear_flipMultilinear (f : M →ₗ[R] MultilinearMap (RingHom.id R) E N) :
    f.flipMultilinear.flipLinear = f := by
  ext x m
  simp

end LinearMap
