/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import TauCeti.Data.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinite adeles read in $`\mathbb{C}` at an infinite place

For an infinite place $`w` of a field $`K`, the component at $`w` of an infinite adele lies in the
completion $`K_w`, which embeds isometrically in $`\mathbb{C}`. This file names the resulting ring
homomorphism $`K_{\infty} \to \mathbb{C}` ({forward}`TauCeti.infiniteAdeleToComplex`). On the
diagonal copy of $`K` it is the embedding of $`w`, and when every infinite place is complex the
components read in $`\mathbb{C}` give a homeomorphism $`K_{\infty} \simeq \prod_w \mathbb{C}`
({forward}`TauCeti.infiniteAdeleHomeomorphPi`), the totally complex analogue of
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.Basic")}`NumberField.InfiniteAdeleRing.homeomorphMixedSpace`.
A real number $`a` gives the infinite adele with component $`a` at every infinite place
({forward}`TauCeti.infiniteAdeleOfReal`).

## Main definitions

* {forward}`TauCeti.infiniteAdeleToComplex` applied to $`K` and $`w`: the ring homomorphism
  $`K_{\infty} \to \mathbb{C}` at an infinite place $`w`.
* {forward}`TauCeti.infiniteAdeleHomeomorphPi` applied to $`K`: the homeomorphism
  $`K_{\infty} \simeq \prod_w \mathbb{C}` of a totally complex field.
* {forward}`TauCeti.infiniteAdeleOfReal` applied to $`K`: the ring homomorphism
  $`\mathbb{R} \to K_{\infty}` onto the real infinite adeles.

## Main results

* {forward}`TauCeti.infiniteAdeleToComplex_comp_algebraMap`: on $`K`, the map at $`w` is
  {name}`NumberField.InfinitePlace.embedding` of $`w`, with the pointwise form
  {forward}`NumberField.InfiniteAdeleRing.extensionEmbedding_algebraMap_apply`.
* {forward}`Matrix.ext_map_infiniteAdeleToComplex`: matrices over $`K_{\infty}` are determined by
  their images in $`\mathbb{C}` at the infinite places.
* {forward}`Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm`: the matrix over
  $`K_{\infty}` with prescribed complex matrices at the infinite places has those images.
-/

public section

noncomputable section

open NumberField Matrix

namespace TauCeti

section ToComplex

variable (K : Type*) [Field K]

/-- The ring homomorphism $`K_{\infty} \to \mathbb{C}` at an infinite place {lean}`w`: the component
at {lean}`w`, read in $`\mathbb{C}` through the embedding of {lean}`w`. -/
def infiniteAdeleToComplex (w : InfinitePlace K) : InfiniteAdeleRing K →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)

variable {K}

/-- {lean}`infiniteAdeleToComplex K w a` is the component {lean}`a w`, read in $`\mathbb{C}`. -/
@[simp]
theorem infiniteAdeleToComplex_apply (w : InfinitePlace K) (a : InfiniteAdeleRing K) :
    infiniteAdeleToComplex K w a = InfinitePlace.Completion.extensionEmbedding w (a w) :=
  (rfl)

/-- The map $`K_{\infty} \to \mathbb{C}` at an infinite place is continuous. -/
theorem continuous_infiniteAdeleToComplex (w : InfinitePlace K) :
    Continuous (infiniteAdeleToComplex K w) := by
  simp only [funext (infiniteAdeleToComplex_apply w)]
  exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
    (continuous_apply w)

/-- On the diagonal embedding of {lean}`K` in its infinite adeles, the map at {lean}`w` is
{lean}`w.embedding`. -/
theorem infiniteAdeleToComplex_comp_algebraMap (w : InfinitePlace K) :
    (infiniteAdeleToComplex K w).comp (algebraMap K (InfiniteAdeleRing K)) = w.embedding := by
  ext x
  rw [RingHom.comp_apply, infiniteAdeleToComplex_apply, InfiniteAdeleRing.algebraMap_apply,
    InfinitePlace.Completion.extensionEmbedding_coe, WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]

/-- Matrices over the infinite adeles are equal when their images in $`\mathbb{C}` at every infinite
place are. -/
theorem _root_.Matrix.ext_map_infiniteAdeleToComplex {m n : Type*}
    {M N : Matrix m n (InfiniteAdeleRing K)}
    (h : ∀ w, M.map (infiniteAdeleToComplex K w) = N.map (infiniteAdeleToComplex K w)) :
    M = N :=
  Matrix.ext_of_map_injective_family (fun w ↦ infiniteAdeleToComplex K w)
    (fun _ _ hab ↦ funext fun w ↦
      (InfinitePlace.Completion.isometry_extensionEmbedding w).injective (congr_fun hab w)) h

end ToComplex

section OfReal

variable (K : Type*) [Field K]

/-- The *real infinite adeles*: the ring homomorphism sending a real number $`a` to the infinite
adele with component $`a` at every infinite place. -/
def infiniteAdeleOfReal : ℝ →+* InfiniteAdeleRing K :=
  RingHom.pi fun w ↦ InfinitePlace.Completion.ofReal w

variable {K}

/-- The component of a real infinite adele at {lean}`w` is the image of the real number in $`K_w`.
-/
@[simp]
theorem infiniteAdeleOfReal_apply (a : ℝ) (w : InfinitePlace K) :
    infiniteAdeleOfReal K a w = InfinitePlace.Completion.ofReal w a :=
  -- `RingHom.pi` evaluates componentwise.
  (rfl)

/-- Read in $`\mathbb{C}` at any infinite place, the real infinite adele of {lean}`a` is {lean}`a`.
Not a simp lemma: {tactic}`simp` already proves it from {name}`infiniteAdeleToComplex_apply` and
{name}`infiniteAdeleOfReal_apply`. -/
theorem infiniteAdeleToComplex_infiniteAdeleOfReal (w : InfinitePlace K) (a : ℝ) :
    infiniteAdeleToComplex K w (infiniteAdeleOfReal K a) = a := by
  rw [infiniteAdeleToComplex_apply, infiniteAdeleOfReal_apply,
    InfinitePlace.Completion.extensionEmbedding_ofReal]

/-- *An infinite adele is the real infinite adele of {lean}`a`* exactly when each of its components,
read in $`\mathbb{C}`, is {lean}`a`. -/
theorem eq_infiniteAdeleOfReal_iff {z : InfiniteAdeleRing K} {a : ℝ} :
    z = infiniteAdeleOfReal K a ↔ ∀ w, infiniteAdeleToComplex K w z = a := by
  refine ⟨fun h w ↦ by rw [h, infiniteAdeleToComplex_infiniteAdeleOfReal],
    fun h ↦ funext fun w ↦ ?_⟩
  rw [infiniteAdeleOfReal_apply, InfinitePlace.Completion.eq_ofReal_iff,
    ← infiniteAdeleToComplex_apply, h]

/-- The real infinite adeles depend continuously on the real number. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleOfReal : Continuous (infiniteAdeleOfReal K) :=
  continuous_pi fun w ↦ InfinitePlace.Completion.continuous_ofReal w

end OfReal

section TotallyComplex

variable {K : Type*} [Field K] [IsTotallyComplex K]

variable (K) in
/-- The homeomorphism $`K_{\infty} \simeq \prod_w \mathbb{C}` of a totally complex field, given by
the components read in $`\mathbb{C}`. -/
def infiniteAdeleHomeomorphPi : InfiniteAdeleRing K ≃ₜ (InfinitePlace K → ℂ) :=
  Homeomorph.piCongrRight fun w ↦
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex w)).toHomeomorph

/-- The component at {lean}`w` of {lean}`infiniteAdeleHomeomorphPi K a` is the component
{lean}`a w`, read in $`\mathbb{C}`. -/
@[simp]
theorem infiniteAdeleHomeomorphPi_apply (a : InfiniteAdeleRing K) (w : InfinitePlace K) :
    infiniteAdeleHomeomorphPi K a w = InfinitePlace.Completion.extensionEmbedding w (a w) :=
  (rfl)

/-- The infinite adele {lean}`(infiniteAdeleHomeomorphPi K).symm x` has component {lean}`x w` at
{lean}`w`, read in $`\mathbb{C}`. -/
@[simp]
theorem extensionEmbedding_infiniteAdeleHomeomorphPi_symm_apply (x : InfinitePlace K → ℂ)
    (w : InfinitePlace K) :
    InfinitePlace.Completion.extensionEmbedding w ((infiniteAdeleHomeomorphPi K).symm x w) = x w :=
  congr_fun ((infiniteAdeleHomeomorphPi K).apply_symm_apply x) w

/-- The matrix over $`K_{\infty}` whose entries have components the $`(i, j)` entries of {lean}`M w`
at the infinite places {lean}`w` is {lean}`M w` when read in $`\mathbb{C}` at {lean}`w`. -/
@[simp]
theorem _root_.Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm {m n : Type*}
    (M : InfinitePlace K → Matrix m n ℂ) (w : InfinitePlace K) :
    (of fun i j ↦ (infiniteAdeleHomeomorphPi K).symm fun w ↦ M w i j).map
      (infiniteAdeleToComplex K w) = M w := by
  ext i j
  simp

end TotallyComplex

end TauCeti

namespace NumberField.InfiniteAdeleRing

/-- Pointwise form of {name}`TauCeti.infiniteAdeleToComplex_comp_algebraMap`: evaluating the
diagonal embedding of $`x : K` at an infinite place {lean}`w` and reading in $`\mathbb{C}` gives
{lean}`w.embedding x`. -/
theorem extensionEmbedding_algebraMap_apply {K : Type*} [Field K] (w : InfinitePlace K) (x : K) :
    InfinitePlace.Completion.extensionEmbedding w ((algebraMap K (InfiniteAdeleRing K) x) w) =
      w.embedding x := by
  rw [← TauCeti.infiniteAdeleToComplex_apply, ← RingHom.comp_apply,
    TauCeti.infiniteAdeleToComplex_comp_algebraMap]

end NumberField.InfiniteAdeleRing
