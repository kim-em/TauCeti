/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Set.Finite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Idempotents

Passing to or from the multiplicative opposite preserves idempotents.

An injective multiplicative map reflects idempotents ({forward}`IsIdempotentElem.map_iff`), and a
pair of idempotents is an idempotent of the product ({forward}`IsIdempotentElem.prodMk`). A pair is
idempotent exactly when both coordinates are idempotent ({forward}`Prod.isIdempotentElem_iff`).

If $`b \cdot a = 1` in a monoid, then $`a \cdot e \cdot b` is idempotent whenever $`e` is. In
particular, conjugating an idempotent by a unit gives an idempotent, as does conjugating by a
one-sided inverse pair such as $`1 + N` and $`1 - N` for a square-zero element $`N` of a ring.

In a semigroup, an element $`s` commuting with an idempotent $`p` gives the element $`s \cdot p` of
the corner $`p \cdot M \cdot p` ({forward}`IsIdempotentElem.mul_mul_mul_of_commute`), and
$`p \cdot (s \cdot p) = s \cdot p` ({forward}`IsIdempotentElem.mul_mul_eq_mul_of_commute`). If
$`m \cdot v = u`, $`u \cdot v = v` and $`u` commutes with $`v`, then $`u` is idempotent
({forward}`IsIdempotentElem.of_mul_eq_of_mul_eq`); in a commutative semigroup, $`u` and $`v` are
then determined by $`m` and $`u \cdot m = m` ({forward}`TauCeti.eq_and_eq_of_mul_eq_of_mul_eq`).

If $`x^n = x` in a monoid, then $`x^{n - 1}` is idempotent
({forward}`TauCeti.isIdempotentElem_pow_sub_one_of_pow_eq_self`).

If the families $`f` and $`g` differ from a family of idempotents $`e` at finitely many places, so
does their product $`f \cdot g` ({forward}`Set.Finite.mul_ne_of_isIdempotentElem`).
-/

public section

namespace IsIdempotentElem

/-- An idempotent remains idempotent in the multiplicative opposite. -/
protected theorem op {M : Type*} [Mul M] {e : M} (he : IsIdempotentElem e) :
    IsIdempotentElem (MulOpposite.op e) := by
  rw [IsIdempotentElem, ← MulOpposite.op_mul, he.eq]

/-- An idempotent of the multiplicative opposite gives an idempotent of the original type. -/
protected theorem unop {M : Type*} [Mul M] {e : Mᵐᵒᵖ} (he : IsIdempotentElem e) :
    IsIdempotentElem (MulOpposite.unop e) := by
  rw [IsIdempotentElem, ← MulOpposite.unop_mul, he.eq]

section Semigroup

variable {M : Type*} [Semigroup M] {p s : M}

/-- If {lean}`s` commutes with an idempotent {lean}`p`, then $`s \cdot p` lies in the corner
$`p \cdot M \cdot p`. -/
theorem mul_mul_mul_of_commute (hp : IsIdempotentElem p) (hsp : Commute s p) :
    p * (s * p) * p = s * p := by
  simp only [mul_assoc, hsp.symm.left_comm, hp.eq]

/-- If {lean}`s` commutes with an idempotent {lean}`p`, then $`p \cdot (s \cdot p) = s \cdot p`. -/
theorem mul_mul_eq_mul_of_commute (hp : IsIdempotentElem p) (hsp : Commute s p) :
    p * (s * p) = s * p := by
  rw [← mul_assoc, ← hsp.eq, mul_assoc, hp.eq]

/-- If $`m \cdot v = u`, $`u \cdot v = v` and {lean}`u` commutes with {lean}`v`, then {lean}`u` is
idempotent. -/
theorem of_mul_eq_of_mul_eq {m u v : M} (hmv : m * v = u) (huv : u * v = v) (h : Commute u v) :
    IsIdempotentElem u := by
  calc u * u = m * (v * u) := by rw [← mul_assoc, hmv]
    _ = u := by rw [← h.eq, huv, hmv]

end Semigroup

variable {M : Type*} [Monoid M] {e a b : M}

/-- If $`b \cdot a = 1`, then $`a \cdot e \cdot b` is idempotent whenever {lean}`e` is. -/
theorem mul_mul_of_mul_eq_one (he : IsIdempotentElem e) (h : b * a = 1) :
    IsIdempotentElem (a * e * b) := by
  calc a * e * b * (a * e * b) = a * e * (b * a) * e * b := by simp only [mul_assoc]
    _ = a * e * b := by rw [h, mul_one, he.mul_mul_self]

/-- Idempotency is reflected by an injective multiplicative map. -/
theorem map_iff {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] {f : F}
    (hf : Function.Injective f) {e : M} : IsIdempotentElem (f e) ↔ IsIdempotentElem e :=
  ⟨fun h ↦ hf (by rw [map_mul]; exact h.eq), fun h ↦ h.map f⟩

/-- A pair of idempotents is an idempotent of the product. -/
theorem prodMk {M N : Type*} [Mul M] [Mul N] {a : M} {b : N} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) : IsIdempotentElem (a, b) :=
  Prod.ext ha.eq hb.eq

end IsIdempotentElem

/-- A pair is idempotent exactly when both coordinates are idempotent. -/
@[simp]
theorem Prod.isIdempotentElem_iff {M N : Type*} [Mul M] [Mul N] (x : M × N) :
    IsIdempotentElem x ↔ IsIdempotentElem x.1 ∧ IsIdempotentElem x.2 := by
  simp only [_root_.isIdempotentElem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]

/-- If {lean}`f` and {lean}`g` differ from a family {lean}`e` of idempotents at finitely many
places, so does $`f \cdot g`. -/
theorem Set.Finite.mul_ne_of_isIdempotentElem {ι : Type*} {A : ι → Type*} [∀ i, Mul (A i)]
    {e f g : ∀ i, A i} (hf : {i | f i ≠ e i}.Finite) (hg : {i | g i ≠ e i}.Finite)
    (he : ∀ i, IsIdempotentElem (e i)) : {i | (f * g) i ≠ e i}.Finite :=
  (hf.union hg).subset fun i hi ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [Pi.mul_apply, h.1, h.2, (he i).eq])

namespace TauCeti

/-- If $`x^n = x` in a monoid, then $`x^{n - 1}` is idempotent. For $`n \le 1` it is $`1`. -/
theorem isIdempotentElem_pow_sub_one_of_pow_eq_self {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (h : x ^ n = x) : IsIdempotentElem (x ^ (n - 1)) := by
  obtain _ | _ | k := n
  · simpa using IsIdempotentElem.one
  · simpa using IsIdempotentElem.one
  · rw [IsIdempotentElem, ← pow_add, Nat.add_sub_cancel,
      show k + 1 + (k + 1) = k + 2 + k by omega, pow_add, h, ← pow_succ']

section CommSemigroup

variable {M : Type*} [CommSemigroup M] {m u v u' v' : M}

/-- In a commutative semigroup, the elements {lean}`u` and {lean}`v` with $`m \cdot v = u`,
$`u \cdot v = v` and $`u \cdot m = m` are determined by {lean}`m`: two such {lean}`u` absorb each
other, and then $`v = m \cdot v' \cdot v = m \cdot v \cdot v' = v'`. -/
theorem eq_and_eq_of_mul_eq_of_mul_eq (hmv : m * v = u) (huv : u * v = v) (hum : u * m = m)
    (hmv' : m * v' = u') (huv' : u' * v' = v') (hum' : u' * m = m) : u = u' ∧ v = v' := by
  have h (u u' v' : M) (hmv' : m * v' = u') (hum : u * m = m) : u * u' = u' := by
    rw [← hmv', ← mul_assoc, hum]
  have hu : u = u' := by rw [← h u' u v hmv hum', mul_comm, h u u' v' hmv' hum]
  subst hu
  refine ⟨rfl, ?_⟩
  calc v = m * v' * v := by rw [hmv', huv]
    _ = m * v * v' := mul_right_comm _ _ _
    _ = v' := by rw [hmv, huv']

end CommSemigroup

end TauCeti
