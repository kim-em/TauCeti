/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Unitary
public import TauCeti.RepresentationTheory.LieHom

set_option doc.verso true

/-!
# The conjugation action of the real orthogonal group on complex matrices

A real orthogonal matrix $`g \in O(n)` is a unitary complex matrix whose transpose is its inverse,
so $`O(n)` acts on $`\mathfrak{gl}_n(\mathbb{C})` by conjugation,
$`\operatorname{Ad}(g, M) = g M g^{-1} = g M g^{T}`, through Mathlib's
{name}`Unitary.conjStarAlgAut`, by Lie algebra automorphisms.

## Main definitions

* {forward}`TauCeti.orthogonalAd` $`n`: the conjugation action of $`O(n)` on
  $`\mathfrak{gl}_n(\mathbb{C})`.
-/

public section

noncomputable section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The conjugation action $`\operatorname{Ad}(g, M) = g M g^{-1} = g M g^{T}` of $`O(n)` on
$`\mathfrak{gl}_n(\mathbb{C})`. -/
def orthogonalAd : Representation ℂ (orthogonalGroup n ℝ) (Matrix n n ℂ) where
  toFun g :=
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (orthogonalComplexMatrix g)).toAlgEquiv.toLinearMap
  map_one' := by ext1; simp
  map_mul' _ _ := by ext1; simp

/-- $`\operatorname{Ad}(g, M) = g M g^{T}`. -/
@[simp]
theorem orthogonalAd_apply (g : orthogonalGroup n ℝ) (M : Matrix n n ℂ) :
    orthogonalAd n g M = (orthogonalComplexMatrix g : Matrix n n ℂ) * M *
      (orthogonalComplexMatrix g : Matrix n n ℂ)ᵀ := by
  have h : star (orthogonalComplexMatrix g : Matrix n n ℂ) =
      (orthogonalComplexMatrix g : Matrix n n ℂ)ᵀ := by
    ext i j
    simp
  simp [orthogonalAd, h]

/-- $`O(n)` acts on $`\mathfrak{gl}_n(\mathbb{C})` by Lie algebra automorphisms. -/
instance instIsLieActionOrthogonalAd : (orthogonalAd n).IsLieAction :=
  .of_lieEquiv (fun g ↦
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (orthogonalComplexMatrix g)).toAlgEquiv.toLieEquiv)
    fun _ _ ↦ by simp [orthogonalAd]

end TauCeti
