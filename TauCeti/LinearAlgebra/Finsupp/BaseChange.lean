/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the coefficients of a linear map between free modules

Let $`f\colon (\iota \to_0 S) \to (\kappa \to_0 S)` be a linear map between free modules over a
semiring $`S`, given by the matrix of its values $`f(\operatorname{single}(i, 1))` on the basis, and
let $`\varphi\colon S \to T` be a ring homomorphism. Applying $`\varphi` to every entry of this
matrix gives the linear map
$`\operatorname{finsuppBaseChange}(f, \varphi)\colon (\iota \to_0 T) \to (\kappa \to_0 T)`
({forward}`LinearMap.finsuppBaseChange`), which sends the basis vector
$`\operatorname{single}(i, t)` to $`t \cdot \varphi(f(\operatorname{single}(i, 1)))`. It is the base
change of $`f` along $`\varphi`, read on the free modules $`\iota \to_0 T` rather than on the tensor
products $`(\iota \to_0 S) \otimes_S T`.

Reducing the coefficients of vectors along $`\varphi` ({name}`Finsupp.mapRange`) intertwines $`f`
with its base change ({forward}`LinearMap.finsuppBaseChange_mapRange`), and when $`\varphi` is
surjective this characterizes the base change
({forward}`LinearMap.eq_finsuppBaseChange_of_comp_mapRange`). Base change is functorial: it
preserves compositions ({forward}`LinearMap.finsuppBaseChange_comp`), so a square-zero endomorphism
has a square-zero base change ({forward}`LinearMap.finsuppBaseChange_comp_self_eq_zero`); along a
surjective $`\varphi`, any map intertwined with a square-zero endomorphism squares to zero
({forward}`LinearMap.comp_self_eq_zero_of_comp_mapRange`). Base changes along two ring homomorphisms
in turn are the base change along their composite
({forward}`LinearMap.finsuppBaseChange_finsuppBaseChange`).

The typical use is to change the coefficients of a differential on a free complex, for instance
from the group ring of a group to the group ring of a quotient, while keeping the generators.

## Main definitions

* {forward}`LinearMap.finsuppBaseChange`: the base change of a linear map between free modules along
  a ring homomorphism.

## Main results

* {forward}`LinearMap.finsuppBaseChange_mapRange`: reducing coefficients intertwines a linear map
  with its base change.
* {forward}`LinearMap.eq_finsuppBaseChange_of_comp_mapRange`: along a surjective ring homomorphism,
  the base change is the only linear map with this property.
* {forward}`LinearMap.comp_self_eq_zero_of_comp_mapRange`: along a surjective ring homomorphism, a
  map intertwined with a square-zero endomorphism squares to zero.
* {forward}`LinearMap.finsuppBaseChange_comp`, {forward}`LinearMap.finsuppBaseChange_id`,
  {forward}`LinearMap.finsuppBaseChange_finsuppBaseChange`,
  {forward}`LinearMap.finsuppBaseChange_ringHom_id`: functoriality.
-/

public section

open Finsupp

namespace LinearMap

variable {S T U ι κ μ : Type*} [Semiring S] [Semiring T] [Semiring U] (φ : S →+* T)

/-- The *base change* of a linear map {lean}`f` between the free modules {lean}`ι →₀ S` and
{lean}`κ →₀ S` along a ring homomorphism {lean}`φ : S →+* T`: the {lean}`T`-linear map between
{lean}`ι →₀ T` and {lean}`κ →₀ T` whose matrix is that of {lean}`f` with {lean}`φ` applied to its
entries, so that $`\operatorname{single}(i, t)` goes to
$`t \cdot \varphi(f(\operatorname{single}(i, 1)))`.
-/
noncomputable def finsuppBaseChange (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) : (ι →₀ T) →ₗ[T] (κ →₀ T) :=
  linearCombination T fun i ↦ mapRange φ (map_zero φ) (f (single i 1))

variable (f : (ι →₀ S) →ₗ[S] (κ →₀ S))

@[simp]
theorem finsuppBaseChange_single (i : ι) (t : T) :
    f.finsuppBaseChange φ (single i t) = t • mapRange φ (map_zero φ) (f (single i 1)) := by
  simp [finsuppBaseChange]

/-- *Reducing coefficients intertwines a linear map with its base change*: the base change of
{lean}`f` applied to the reduction of {lean}`x` along {lean}`φ` is the reduction of {lean}`f x`. -/
@[simp]
theorem finsuppBaseChange_mapRange (x : ι →₀ S) :
    f.finsuppBaseChange φ (mapRange φ (map_zero φ) x) = mapRange φ (map_zero φ) (f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mapRange_add (map_add φ), hx, hy]
  | single i s =>
    have hs : f (single i s) = s • f (single i 1) := by rw [← map_smul, smul_single_one]
    ext k
    simp [hs]

/-- The intertwining property {name}`LinearMap.finsuppBaseChange_mapRange` as an equality of
semilinear maps. -/
theorem finsuppBaseChange_comp_mapRange :
    f.finsuppBaseChange φ ∘ₛₗ mapRange.linearMap φ.toSemilinearMap =
      mapRange.linearMap φ.toSemilinearMap ∘ₛₗ f :=
  LinearMap.ext fun x ↦ finsuppBaseChange_mapRange φ f x

/-- *The base change is characterized by the intertwining property* along a surjective ring
homomorphism: a {lean}`T`-linear map {lean}`g` with $`g(\varphi(x)) = \varphi(f(x))` for every $`x`
is the base change of {lean}`f`.
-/
theorem eq_finsuppBaseChange_of_comp_mapRange (hφ : Function.Surjective φ)
    {g : (ι →₀ T) →ₗ[T] (κ →₀ T)}
    (hg : g ∘ₛₗ mapRange.linearMap φ.toSemilinearMap =
      mapRange.linearMap φ.toSemilinearMap ∘ₛₗ f) :
    g = f.finsuppBaseChange φ := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := mapRange_surjective φ (map_zero φ) hφ y
  exact congr($hg x).trans (finsuppBaseChange_mapRange φ f x).symm

/-- Base change preserves compositions. -/
theorem finsuppBaseChange_comp (g : (κ →₀ S) →ₗ[S] (μ →₀ S)) :
    (g ∘ₗ f).finsuppBaseChange φ = g.finsuppBaseChange φ ∘ₗ f.finsuppBaseChange φ := by
  refine Finsupp.lhom_ext fun i t ↦ ?_
  simp [map_smul]

@[simp]
theorem finsuppBaseChange_id :
    (LinearMap.id : (ι →₀ S) →ₗ[S] (ι →₀ S)).finsuppBaseChange φ = LinearMap.id := by
  refine Finsupp.lhom_ext fun i t ↦ ?_
  simp

@[simp]
theorem finsuppBaseChange_zero :
    (0 : (ι →₀ S) →ₗ[S] (κ →₀ S)).finsuppBaseChange φ = 0 := by
  refine Finsupp.lhom_ext fun i t ↦ ?_
  simp

/-- The base change of a square-zero endomorphism squares to zero. -/
theorem finsuppBaseChange_comp_self_eq_zero {d : (ι →₀ S) →ₗ[S] (ι →₀ S)} (hd : d ∘ₗ d = 0) :
    d.finsuppBaseChange φ ∘ₗ d.finsuppBaseChange φ = 0 := by
  rw [← finsuppBaseChange_comp, hd, finsuppBaseChange_zero]

/-- *Square-zero transfers along a surjective change of coefficients.* If {lean}`d` squares to zero
and reducing coefficients along a surjective {lean}`φ` intertwines {lean}`d` with {lean}`d'`, then
{lean}`d'` squares to zero: {lean}`d'` is the base change of {lean}`d`. -/
theorem comp_self_eq_zero_of_comp_mapRange (hφ : Function.Surjective φ)
    {d : (ι →₀ S) →ₗ[S] (ι →₀ S)} {d' : (ι →₀ T) →ₗ[T] (ι →₀ T)}
    (hd' : d' ∘ₛₗ mapRange.linearMap φ.toSemilinearMap =
      mapRange.linearMap φ.toSemilinearMap ∘ₛₗ d)
    (h : d ∘ₗ d = 0) : d' ∘ₗ d' = 0 := by
  rw [eq_finsuppBaseChange_of_comp_mapRange φ d hφ hd']
  exact finsuppBaseChange_comp_self_eq_zero φ h

/-- Base change along the identity does nothing. -/
@[simp]
theorem finsuppBaseChange_ringHom_id : f.finsuppBaseChange (RingHom.id S) = f := by
  refine Finsupp.lhom_ext fun i s ↦ ?_
  rw [finsuppBaseChange_single, ← smul_single_one i s, map_smul]
  congr 1
  ext k
  simp

/-- Base change along {lean}`φ` and then along {lean}`ψ` is base change along $`\psi \circ \varphi`.
-/
@[simp]
theorem finsuppBaseChange_finsuppBaseChange (ψ : T →+* U) :
    (f.finsuppBaseChange φ).finsuppBaseChange ψ = f.finsuppBaseChange (ψ.comp φ) := by
  refine Finsupp.lhom_ext fun i u ↦ ?_
  ext k
  simp

end LinearMap
