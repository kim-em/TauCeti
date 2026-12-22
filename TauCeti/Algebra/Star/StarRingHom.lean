/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import TauCeti.Algebra.Star.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Projections and inclusions of a product as star ring homomorphisms

For star rings $`R` and $`S`, the projections $`R \times S \to R`, $`R \times S \to S` and the
inclusions $`R \to R \times S`, $`S \to R \times S` are nonunital star ring homomorphisms. Mathlib
has them as nonunital ⋆-algebra homomorphisms over a scalar ring ({name}`NonUnitalStarAlgHom.fst`
and its siblings); these are the underlying star ring homomorphisms, the form taken by functors such
as the projection $`K_0`-group. The same holds for a dependent product $`\prod_{i} R(i)` of star
rings, with the evaluations $`\prod_{j} R(j) \to R(i)` and the single-coordinate inclusions
$`R(i) \to \prod_{j} R(j)`.

## Main definitions

* {forward}`TauCeti.NonUnitalStarRingHom.fst`, {forward}`TauCeti.NonUnitalStarRingHom.snd`: the
  projections.
* {forward}`TauCeti.NonUnitalStarRingHom.inl`, {forward}`TauCeti.NonUnitalStarRingHom.inr`: the
  inclusions.
* {forward}`TauCeti.NonUnitalStarRingHom.eval`, {forward}`TauCeti.NonUnitalStarRingHom.single`: the
  evaluations and the single-coordinate inclusions of a dependent product.

## Main statements

* {forward}`TauCeti.NonUnitalStarRingHom.fst_comp_inl` and
  {forward}`TauCeti.NonUnitalStarRingHom.snd_comp_inr`: a projection after the matching inclusion is
  the identity.
* {forward}`TauCeti.NonUnitalStarRingHom.fst_comp_inr` and
  {forward}`TauCeti.NonUnitalStarRingHom.snd_comp_inl`: a projection after the other inclusion is
  zero.
* {forward}`TauCeti.NonUnitalStarRingHom.eval_comp_single_self` and
  {forward}`TauCeti.NonUnitalStarRingHom.eval_comp_single_of_ne`: the same for a dependent product.
-/

public section

namespace TauCeti.NonUnitalStarRingHom

section Prod

variable (R S : Type*) [NonUnitalNonAssocSemiring R] [Star R] [NonUnitalNonAssocSemiring S] [Star S]

/-- The first projection $`R \times S \to R` as a star ring homomorphism. -/
def fst : R × S →⋆ₙ+* R :=
  NonUnitalStarRingHom.ofClass (NonUnitalStarAlgHom.fst ℕ R S)

/-- The second projection $`R \times S \to S` as a star ring homomorphism. -/
def snd : R × S →⋆ₙ+* S :=
  NonUnitalStarRingHom.ofClass (NonUnitalStarAlgHom.snd ℕ R S)

variable {R S}

/-- The first projection sends {lean}`x` to {lean}`x.1`. -/
@[simp]
theorem fst_apply (x : R × S) : fst R S x = x.1 :=
  (rfl)

/-- The second projection sends {lean}`x` to {lean}`x.2`. -/
@[simp]
theorem snd_apply (x : R × S) : snd R S x = x.2 :=
  (rfl)

end Prod

section InlInr

variable (R S : Type*) [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
  [NonUnitalNonAssocSemiring S] [StarAddMonoid S]

/-- The first inclusion $`R \to R \times S` as a star ring homomorphism. -/
def inl : R →⋆ₙ+* R × S :=
  NonUnitalStarRingHom.ofClass (NonUnitalStarAlgHom.inl ℕ R S)

/-- The second inclusion $`S \to R \times S` as a star ring homomorphism. -/
def inr : S →⋆ₙ+* R × S :=
  NonUnitalStarRingHom.ofClass (NonUnitalStarAlgHom.inr ℕ R S)

variable {R S}

/-- The first inclusion sends {lean}`r` to $`(r, 0)`. -/
@[simp]
theorem inl_apply (r : R) : inl R S r = (r, 0) :=
  (rfl)

/-- The second inclusion sends {lean}`s` to $`(0, s)`. -/
@[simp]
theorem inr_apply (s : S) : inr R S s = (0, s) :=
  (rfl)

variable (R S)

/-- The first projection after the first inclusion is the identity. -/
@[simp]
theorem fst_comp_inl : (fst R S).comp (inl R S) = NonUnitalStarRingHom.id R :=
  NonUnitalStarRingHom.ext fun _ ↦ rfl

/-- The second projection after the second inclusion is the identity. -/
@[simp]
theorem snd_comp_inr : (snd R S).comp (inr R S) = NonUnitalStarRingHom.id S :=
  NonUnitalStarRingHom.ext fun _ ↦ rfl

/-- The first projection after the second inclusion is zero. -/
@[simp]
theorem fst_comp_inr : (fst R S).comp (inr R S) = 0 :=
  NonUnitalStarRingHom.ext fun _ ↦ rfl

/-- The second projection after the first inclusion is zero. -/
@[simp]
theorem snd_comp_inl : (snd R S).comp (inl R S) = 0 :=
  NonUnitalStarRingHom.ext fun _ ↦ rfl

end InlInr

section Pi

variable {ι : Type*} (R : ι → Type*)

section Eval

variable [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, Star (R i)]

/-- The evaluation {lean}`(∀ i, R i) → R i` at a coordinate as a star ring homomorphism. -/
def eval (i : ι) : (∀ i, R i) →⋆ₙ+* R i :=
  NonUnitalStarRingHom.ofClass (Pi.evalNonUnitalStarAlgHom ℕ R i)

variable {R}

/-- The evaluation at {lean}`i` sends {lean}`x` to {lean}`x i`. -/
@[simp]
theorem eval_apply (i : ι) (x : ∀ i, R i) : eval R i x = x i :=
  (rfl)

end Eval

variable [DecidableEq ι] [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, StarAddMonoid (R i)]

/-- The inclusion {lean}`R i → ∀ i, R i` of a single coordinate as a star ring homomorphism. -/
def single (i : ι) : R i →⋆ₙ+* ∀ i, R i :=
  NonUnitalStarRingHom.ofClass (NonUnitalStarAlgHom.single ℕ R i)

variable {R}

/-- The inclusion of the coordinate {lean}`i` sends {lean}`r` to {lean}`Pi.single i r`. -/
@[simp]
theorem single_apply (i : ι) (r : R i) : single R i r = Pi.single i r :=
  NonUnitalStarAlgHom.single_apply (R := ℕ) i r

variable (R)

/-- The evaluation at {lean}`i` after the inclusion of the coordinate {lean}`i` is the identity. -/
@[simp]
theorem eval_comp_single_self (i : ι) : (eval R i).comp (single R i) = NonUnitalStarRingHom.id _ :=
  NonUnitalStarRingHom.ext fun _ ↦ by simp

/-- The evaluation at {lean}`j` after the inclusion of a different coordinate {lean}`i` is zero. -/
@[simp]
theorem eval_comp_single_of_ne {i j : ι} (h : j ≠ i) : (eval R j).comp (single R i) = 0 :=
  NonUnitalStarRingHom.ext fun _ ↦ by simp [Pi.single_eq_of_ne h]

end Pi

end TauCeti.NonUnitalStarRingHom
