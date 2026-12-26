/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Star.SelfAdjoint

import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# The idempotents cut out by a square root of one

Let $`A` be an algebra over a commutative ring $`R` in which $`2` is invertible, and let
$`\omega : A`. The element

$$`e_+ = \operatorname{halfOneAdd}_R(\omega) = \tfrac{1}{2}(1 + \omega)`

({forward}`TauCeti.halfOneAdd`) and its companion
$`e_- = \operatorname{halfOneAdd}_R(-\omega) = \tfrac{1}{2}(1 - \omega)` always add up to $`1`
({forward}`TauCeti.halfOneAdd_add_halfOneAdd_neg`) and always differ by $`\omega`
({forward}`TauCeti.halfOneAdd_sub_halfOneAdd_neg`). As soon as $`\omega \cdot \omega = 1` they are
moreover orthogonal ({forward}`TauCeti.halfOneAdd_mul_halfOneAdd_neg`) and therefore idempotent
({forward}`TauCeti.isIdempotentElem_halfOneAdd`): a square root of one always cuts out a
*complementary orthogonal pair* of idempotents. The right ideals $`e_+ A` and $`e_- A` are
two-sided, and the resulting decomposition is one of rings, only when the idempotents are central,
which is more than this file assumes. An element commutes with $`\omega` exactly when it commutes
with both idempotents ({forward}`TauCeti.commute_halfOneAdd_iff`), and elements written in the form
$`e_+ a + e_- b` then multiply componentwise ({forward}`TauCeti.halfOneAdd_mul_add_mul`).

Nothing here is specific to any one algebra:
{module -checked}`TauCeti.LinearAlgebra.CliffordAlgebra.OddSplitting` runs it on a central odd
square root of one in a Clifford algebra, where the two blocks turn out to be copies of the even
subalgebra.

Mathlib has {name}`IsIdempotentElem` and its complement API ({name}`IsIdempotentElem.of_mul_add`,
{name}`IsIdempotentElem.one_sub_mul_self`), which is what the proofs below consume, but not the
passage from a square root of one to the idempotent pair.

## Main definitions

* {forward}`TauCeti.halfOneAdd`: the element $`\tfrac{1}{2}(1 + \omega)`. No property of $`\omega`
  is built into it, so that the complementary idempotent is literally the same construction applied
  to $`-\omega`.

## Main results

* {forward}`TauCeti.halfOneAdd_add_halfOneAdd_neg`,
  {forward}`TauCeti.halfOneAdd_sub_halfOneAdd_neg`: the pair is complementary, and its difference
  recovers $`\omega`.
* {forward}`TauCeti.halfOneAdd_smul_add_halfOneAdd_neg_smul`: in every module, each vector is the
  sum of its images under the pair.
* {forward}`TauCeti.isUnit_two_of_invertible_two`: $`2` is a unit of every algebra over a ring in
  which $`2` is invertible.
* {forward}`TauCeti.halfOneAdd_smul_eq_self_iff`, {forward}`TauCeti.halfOneAdd_smul_eq_zero_iff`:
  for any $`\omega`, the fixed vectors of $`\tfrac{1}{2}(1 + \omega)` are the $`1`-eigenvectors of
  $`\omega` and its kernel is the $`-1`-eigenspace.
* {forward}`TauCeti.isSelfAdjoint_halfOneAdd`: $`\tfrac{1}{2}(1 + \omega)` is self-adjoint along
  with $`\omega`.
* {forward}`TauCeti.halfOneAdd_mul_halfOneAdd_neg`, {forward}`TauCeti.isIdempotentElem_halfOneAdd`:
  for a square root of one the pair is orthogonal and idempotent.
* {forward}`TauCeti.mul_halfOneAdd`, {forward}`TauCeti.mul_halfOneAdd_neg`: $`\omega` acts on the
  two idempotents by $`1` and $`-1`, so in every module they project onto the $`\pm1`-eigenvectors
  of $`\omega`.
* {forward}`TauCeti.commute_halfOneAdd_iff`, {forward}`TauCeti.centralizer_halfOneAdd`:
  $`\tfrac{1}{2}(1 + \omega)` commutes with the same elements as $`\omega`, so the two have the same
  centralizer.
* {forward}`TauCeti.mul_halfOneAdd_eq_halfOneAdd_neg_mul`: an element anticommuting with $`\omega`
  exchanges the two idempotents.
* {forward}`TauCeti.map_halfOneAdd`: algebra homomorphisms carry the pair of $`\omega` to the pair
  of its image.
* {forward}`TauCeti.halfOneAdd_mul_add_mul`: *the multiplication rule*
  $`(e_+ a + e_- b)(e_+ c + e_- d) = e_+ (a c) + e_- (b d)`, for $`a` and $`b` commuting with
  $`\omega`.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]

/-- The element $`\tfrac{1}{2}(1 + \omega)` of an {lean}`R`-algebra, for $`2` invertible in
{lean}`R`.

It is idempotent when $`\omega \cdot \omega = 1` ({forward}`TauCeti.isIdempotentElem_halfOneAdd`),
and then $`\operatorname{halfOneAdd}(R, -\omega) = \tfrac{1}{2}(1 - \omega)` is the complementary
idempotent. No property of {lean}`ω` is built into the definition, so that the two idempotents are
literally the same construction applied to {lean}`ω` and to $`-\omega`. -/
noncomputable def halfOneAdd (ω : A) : A := (⅟2 : R) • (1 + ω)

/-- The defining formula for {name}`TauCeti.halfOneAdd`. -/
theorem halfOneAdd_def (ω : A) : halfOneAdd R ω = (⅟2 : R) • (1 + ω) := (rfl)

/-- An algebra homomorphism carries $`\tfrac{1}{2}(1 + \omega)` to $`\tfrac{1}{2}(1 + f(\omega))`.
-/
theorem map_halfOneAdd {B F : Type*} [Ring B] [Algebra R B] [FunLike F A B] [AlgHomClass F R A B]
    (f : F) (ω : A) : f (halfOneAdd R ω) = halfOneAdd R (f ω) := by
  rw [halfOneAdd_def, halfOneAdd_def, map_smul, map_add, map_one]

/-- *The pair is complementary*: $`\tfrac{1}{2}(1 + \omega) + \tfrac{1}{2}(1 - \omega) = 1`. -/
@[simp]
theorem halfOneAdd_add_halfOneAdd_neg (ω : A) : halfOneAdd R ω + halfOneAdd R (-ω) = 1 := by
  rw [halfOneAdd_def, halfOneAdd_def, ← smul_add]
  have h : (1 + ω) + (1 + -ω) = (2 : R) • (1 : A) := by rw [two_smul]; abel
  rw [h, invOf_smul_smul]

/-- *The difference of the pair is {lean}`ω`*:
$`\tfrac{1}{2}(1 + \omega) - \tfrac{1}{2}(1 - \omega) = \omega`. This is what makes {lean}`ω`
recoverable from the splitting it induces. -/
@[simp]
theorem halfOneAdd_sub_halfOneAdd_neg (ω : A) : halfOneAdd R ω - halfOneAdd R (-ω) = ω := by
  rw [halfOneAdd_def, halfOneAdd_def, ← smul_sub]
  have h : (1 + ω) - (1 + -ω) = (2 : R) • ω := by rw [two_smul]; abel
  rw [h, invOf_smul_smul]

/-- The companion element is the complement $`1 - \tfrac{1}{2}(1 + \omega)`, the form in which
Mathlib's {name}`IsIdempotentElem` API talks about it. -/
theorem halfOneAdd_neg_eq_one_sub (ω : A) : halfOneAdd R (-ω) = 1 - halfOneAdd R ω :=
  eq_sub_of_add_eq' (halfOneAdd_add_halfOneAdd_neg R ω)

/-- *Every vector splits along the pair*: in any {lean}`A`-module,
$`\tfrac{1}{2}(1 + \omega) m + \tfrac{1}{2}(1 - \omega) m = m`.
-/
theorem halfOneAdd_smul_add_halfOneAdd_neg_smul {M : Type*} [AddCommGroup M] [Module A M] (ω : A)
    (m : M) : halfOneAdd R ω • m + halfOneAdd R (-ω) • m = m := by
  rw [← add_smul, halfOneAdd_add_halfOneAdd_neg, one_smul]

/-- Doubling $`\tfrac{1}{2}(1 + \omega)` gives back $`1 + \omega`. -/
theorem two_mul_halfOneAdd (ω : A) : (2 : A) * halfOneAdd R ω = 1 + ω := by
  rw [halfOneAdd_def, mul_smul_comm, two_mul, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

variable {ω : A}

include R in
/-- $`2` is a unit of every algebra over a ring in which $`2` is invertible. -/
theorem isUnit_two_of_invertible_two : IsUnit (2 : A) := by
  simpa only [map_ofNat] using (isUnit_of_invertible (2 : R)).map (algebraMap R A)

/-- *The fixed vectors of $`\tfrac{1}{2}(1 + \omega)` are the $`1`-eigenvectors of {lean}`ω`*: in
any {lean}`A`-module, $`\tfrac{1}{2}(1 + \omega) m = m` exactly when $`\omega m = m`. No property of
{lean}`ω` is needed. -/
theorem halfOneAdd_smul_eq_self_iff {M : Type*} [AddCommGroup M] [Module A M] {m : M} :
    halfOneAdd R ω • m = m ↔ ω • m = m := by
  rw [← (isUnit_two_of_invertible_two R (A := A)).smul_left_cancel, ← mul_smul,
    two_mul_halfOneAdd, add_smul, one_smul, two_smul, add_right_inj]

/-- *The kernel of $`\tfrac{1}{2}(1 + \omega)` is the $`-1`-eigenspace of {lean}`ω`*: in any
{lean}`A`-module, $`\tfrac{1}{2}(1 + \omega) m = 0` exactly when $`\omega m = -m`. No property of
{lean}`ω` is needed. -/
theorem halfOneAdd_smul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module A M] {m : M} :
    halfOneAdd R ω • m = 0 ↔ ω • m = -m := by
  rw [← (isUnit_two_of_invertible_two R (A := A)).smul_left_cancel, smul_zero, ← mul_smul,
    two_mul_halfOneAdd, add_smul, one_smul, add_eq_zero_iff_eq_neg']

/-- *$`\tfrac{1}{2}(1 + \omega)` is self-adjoint along with {lean}`ω`*, in a star algebra over a
star ring. -/
theorem isSelfAdjoint_halfOneAdd [StarRing R] [StarRing A] [StarModule R A]
    (h : IsSelfAdjoint ω) : IsSelfAdjoint (halfOneAdd R ω) := by
  have h2 : IsSelfAdjoint (⅟2 : R) := by
    rw [isSelfAdjoint_iff, star_invOf]
    exact invOf_eq_right_inv (by rw [star_ofNat, mul_invOf_self])
  rw [halfOneAdd_def]
  exact h2.smul ((IsSelfAdjoint.one A).add h)

/-- *The pair is orthogonal* when {lean}`ω` squares to $`1`:
$`\tfrac{1}{2}(1 + \omega) \cdot \tfrac{1}{2}(1 - \omega) = 0`. -/
theorem halfOneAdd_mul_halfOneAdd_neg (hsq : ω * ω = 1) :
    halfOneAdd R ω * halfOneAdd R (-ω) = 0 := by
  have h : (1 + ω) * (1 + -ω) = 0 := by
    rw [add_mul, one_mul, mul_add, mul_one, mul_neg, hsq]
    abel
  rw [halfOneAdd_def, halfOneAdd_def, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]

/-- *$`\tfrac{1}{2}(1 + \omega)` is idempotent* when {lean}`ω` squares to $`1`. -/
theorem isIdempotentElem_halfOneAdd (hsq : ω * ω = 1) : IsIdempotentElem (halfOneAdd R ω) :=
  (IsIdempotentElem.of_mul_add (halfOneAdd_mul_halfOneAdd_neg R hsq)
    (halfOneAdd_add_halfOneAdd_neg R ω)).1

/-- *$`\tfrac{1}{2}(1 - \omega)` is idempotent* when {lean}`ω` squares to $`1`; it is the
complementary idempotent.
-/
theorem isIdempotentElem_halfOneAdd_neg (hsq : ω * ω = 1) :
    IsIdempotentElem (halfOneAdd R (-ω)) :=
  (IsIdempotentElem.of_mul_add (halfOneAdd_mul_halfOneAdd_neg R hsq)
    (halfOneAdd_add_halfOneAdd_neg R ω)).2

/-- The reverse orthogonality $`\tfrac{1}{2}(1 - \omega) \cdot \tfrac{1}{2}(1 + \omega) = 0`, read
off the complement. -/
theorem halfOneAdd_neg_mul_halfOneAdd (hsq : ω * ω = 1) :
    halfOneAdd R (-ω) * halfOneAdd R ω = 0 := by
  rw [halfOneAdd_neg_eq_one_sub]
  exact (isIdempotentElem_halfOneAdd R hsq).one_sub_mul_self

/-- *$`\tfrac{1}{2}(1 + \omega)` cuts out the $`1`-eigenvectors of {lean}`ω`*:
$`\omega \cdot \tfrac{1}{2}(1 + \omega) = \tfrac{1}{2}(1 + \omega)` when {lean}`ω` squares to $`1`.
-/
theorem mul_halfOneAdd (hsq : ω * ω = 1) : ω * halfOneAdd R ω = halfOneAdd R ω := by
  rw [halfOneAdd_def, mul_smul_comm, mul_add, mul_one, hsq, add_comm]

/-- *$`\tfrac{1}{2}(1 - \omega)` cuts out the $`-1`-eigenvectors of {lean}`ω`*:
$`\omega \cdot \tfrac{1}{2}(1 - \omega) = -\tfrac{1}{2}(1 - \omega)` when {lean}`ω` squares to $`1`.
-/
theorem mul_halfOneAdd_neg (hsq : ω * ω = 1) : ω * halfOneAdd R (-ω) = -halfOneAdd R (-ω) := by
  rw [halfOneAdd_def, mul_smul_comm, ← smul_neg, mul_add, mul_one, mul_neg, hsq, neg_add, neg_neg,
    add_comm]

/-- *The pair inherits commutation from {lean}`ω`.* Only commutation with the element at hand is
needed, so a central {lean}`ω` gives a central pair. -/
theorem commute_halfOneAdd {x : A} (h : Commute ω x) : Commute (halfOneAdd R ω) x := by
  rw [halfOneAdd_def]
  exact Commute.smul_left ((Commute.one_left x).add_left h) _

/-- *$`\tfrac{1}{2}(1 + \omega)` commutes with the same elements as {lean}`ω`*: the converse of
{name}`TauCeti.commute_halfOneAdd` holds because {lean}`ω` is the difference
$`\tfrac{1}{2}(1 + \omega) - \tfrac{1}{2}(1 - \omega)` and the companion is
$`1 - \tfrac{1}{2}(1 + \omega)`. -/
@[simp]
theorem commute_halfOneAdd_iff {x : A} : Commute (halfOneAdd R ω) x ↔ Commute ω x := by
  refine ⟨fun h ↦ ?_, commute_halfOneAdd R⟩
  rw [← halfOneAdd_sub_halfOneAdd_neg R ω, halfOneAdd_neg_eq_one_sub]
  exact h.sub_left ((Commute.one_left x).sub_left h)

/-- *$`\tfrac{1}{2}(1 + \omega)` and {lean}`ω` have the same centralizer.* -/
@[simp]
theorem centralizer_halfOneAdd :
    Subalgebra.centralizer R {halfOneAdd R ω} = Subalgebra.centralizer R {ω} := by
  ext x
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact commute_halfOneAdd_iff R

/-- *An element anticommuting with {lean}`ω` exchanges the pair*: if $`\omega x = -(x \omega)`, then
$`x \cdot \tfrac{1}{2}(1 + \omega) = \tfrac{1}{2}(1 - \omega) \cdot x`, so in every module {lean}`x`
carries the $`1`-eigenvectors of {lean}`ω` to its $`-1`-eigenvectors. -/
theorem mul_halfOneAdd_eq_halfOneAdd_neg_mul {x : A} (h : ω * x = -(x * ω)) :
    x * halfOneAdd R ω = halfOneAdd R (-ω) * x := by
  rw [halfOneAdd_def, halfOneAdd_def, mul_smul_comm, smul_mul_assoc, mul_add, mul_one, add_mul,
    one_mul, neg_mul, h, neg_neg]

/-- *The multiplication rule a splitting rests on*: the pair being orthogonal, idempotent and
commuting with {lean}`a` and {lean}`b`, elements of the form $`e_+ a + e_- b` multiply
componentwise. -/
theorem halfOneAdd_mul_add_mul (hsq : ω * ω = 1) {a b : A} (ha : Commute ω a) (hb : Commute ω b)
    (c d : A) :
    (halfOneAdd R ω * a + halfOneAdd R (-ω) * b) *
        (halfOneAdd R ω * c + halfOneAdd R (-ω) * d)
      = halfOneAdd R ω * (a * c) + halfOneAdd R (-ω) * (b * d) := by
  have hee := (isIdempotentElem_halfOneAdd R hsq).eq
  have hff := (isIdempotentElem_halfOneAdd_neg R hsq).eq
  have hef := halfOneAdd_mul_halfOneAdd_neg R hsq
  have hfe := halfOneAdd_neg_mul_halfOneAdd R hsq
  have hae : Commute a (halfOneAdd R ω) := (commute_halfOneAdd R ha).symm
  have haf : Commute a (halfOneAdd R (-ω)) := (commute_halfOneAdd R ha.neg_left).symm
  have hbe : Commute b (halfOneAdd R ω) := (commute_halfOneAdd R hb).symm
  have hbf : Commute b (halfOneAdd R (-ω)) := (commute_halfOneAdd R hb.neg_left).symm
  calc (halfOneAdd R ω * a + halfOneAdd R (-ω) * b) *
        (halfOneAdd R ω * c + halfOneAdd R (-ω) * d)
      = halfOneAdd R ω * a * (halfOneAdd R ω * c)
          + halfOneAdd R ω * a * (halfOneAdd R (-ω) * d)
          + (halfOneAdd R (-ω) * b * (halfOneAdd R ω * c)
            + halfOneAdd R (-ω) * b * (halfOneAdd R (-ω) * d)) := by
        rw [add_mul, mul_add, mul_add]
    _ = halfOneAdd R ω * halfOneAdd R ω * (a * c)
          + halfOneAdd R ω * halfOneAdd R (-ω) * (a * d)
          + (halfOneAdd R (-ω) * halfOneAdd R ω * (b * c)
            + halfOneAdd R (-ω) * halfOneAdd R (-ω) * (b * d)) := by
        rw [hae.mul_mul_mul_comm _ c, haf.mul_mul_mul_comm _ d, hbe.mul_mul_mul_comm _ c,
          hbf.mul_mul_mul_comm _ d]
    _ = halfOneAdd R ω * (a * c) + halfOneAdd R (-ω) * (b * d) := by
        rw [hee, hff, hef, hfe, zero_mul, zero_mul, add_zero, zero_add]

end TauCeti
