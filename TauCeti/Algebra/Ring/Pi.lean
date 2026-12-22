/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Commute
import scripts.DocRoles

set_option doc.verso true

/-!
# Factors of a product of rings

For a family of non-unital semirings $`R(i)`, the function {name}`Pi.single` $`i`, of type
$`R(i) \to \prod_j R(j)` and supported at $`i`, is additive and multiplicative.
This file packages it as a non-unital ring homomorphism
{forward}`NonUnitalRingHom.single` applied to $`R` and $`i`, the non-unital companion of Mathlib's
{name}`MulHom.single` and {name}`AddMonoidHom.single`. It is a right inverse of the evaluation
{name}`Pi.evalNonUnitalRingHom` applied to $`R` and $`i`, whose coercion
{forward}`Pi.coe_evalNonUnitalRingHom` puts in simp normal form, and it is not unital as soon as
another factor is nonzero. Applied entrywise, it shows that a matrix over $`R(i)` placed in the
factor $`i` keeps properties such as idempotence. It describes the objects of a finite product of
rings that are supported in a single factor, for instance idempotent matrices.

A product $`\prod_i A(i)` of rings is also isomorphic to the product of its nonzero factors, since a
zero factor contributes nothing. The isomorphism {forward}`RingEquiv.piNontrivial` splits the
product along the predicate {name}`Nontrivial` $`(A(i))` ({name}`RingEquiv.piEquivPiSubtypeProd`)
and absorbs the product of the zero factors, itself a zero ring ({name}`RingEquiv.prodZeroRing`).

## Main definitions

* {forward}`NonUnitalRingHom.single` $`R` $`i`, a non-unital ring homomorphism
  $`R(i) \to_{\mathrm{n}+*} \prod_j R(j)`: the inclusion of the factor $`i`.
* {forward}`RingEquiv.piNontrivial` $`A`, a ring isomorphism
  $`\prod_i A(i) \simeq_{+*} \prod_{j : \{i \mid \operatorname{Nontrivial}(A(i))\}} A(j)`:
  restriction to the nonzero factors; its inverse fills the zero factors with $`0`.
* {forward}`RingEquiv.sumPiEquivProdPi` $`R`, a ring isomorphism
  $`\prod_i R(i) \simeq_{+*} \prod_i R(\operatorname{inl}(i)) \times \prod_{i'} R(\operatorname{inr}(i'))`:
  a product indexed by a sum $`\iota \oplus \iota'` as a product of two products.

## Main results

* {forward}`Pi.exists_mul_self_eq_one_and_eq_mul_iff`: in a product of rings without zero divisors,
  $`u` is $`\varepsilon \cdot v` for a square root $`\varepsilon` of $`1` exactly when
  $`u i = \pm v i` in each factor, the sign possibly depending on the factor.
-/

public section

/-- The evaluation {lean}`Pi.evalNonUnitalRingHom R i` is the function $`f \mapsto f i`. -/
@[simp]
theorem Pi.coe_evalNonUnitalRingHom {ι : Type*} (R : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (R i)] (i : ι) :
    ⇑(Pi.evalNonUnitalRingHom R i) = fun f ↦ f i :=
  (rfl)

namespace NonUnitalRingHom

variable {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, NonUnitalNonAssocSemiring (R i)]

/-- *The inclusion of a factor* {lean}`R i →ₙ+* Π j, R j`, as the elements supported at {lean}`i`:
this is {lean}`(Pi.single i : R i → ∀ j, R j)` as a non-unital ring homomorphism. -/
def single (i : ι) : R i →ₙ+* ∀ j, R j :=
  { MulHom.single i, AddMonoidHom.single R i with }

/-- {lean}`NonUnitalRingHom.single R i` is {lean}`(Pi.single i : R i → ∀ j, R j)`. -/
@[simp]
theorem coe_single (i : ι) : ⇑(single R i) = Pi.single i :=
  (rfl)

end NonUnitalRingHom

namespace RingEquiv

variable {ι : Type*} (A : ι → Type*) [∀ i, NonAssocSemiring (A i)]

open Classical in
/-- A product of rings is isomorphic to the product of its nonzero factors: restriction to the
indices $`i` with {name}`Nontrivial` $`(A(i))` is a ring isomorphism, whose inverse fills the
remaining, zero, factors with $`0`. -/
noncomputable def piNontrivial : (∀ i, A i) ≃+* ∀ j : {i // Nontrivial (A i)}, A j :=
  haveI (i : {i // ¬Nontrivial (A i)}) : Subsingleton (A i) :=
    not_nontrivial_iff_subsingleton.mp i.property
  (piEquivPiSubtypeProd (fun i ↦ Nontrivial (A i)) A).trans
    (prodZeroRing (∀ j : {i // Nontrivial (A i)}, A j) (∀ j : {i // ¬Nontrivial (A i)}, A j)).symm

@[simp]
theorem piNontrivial_apply (x : ∀ i, A i) (j : {i // Nontrivial (A i)}) :
    piNontrivial A x j = x j :=
  (rfl)

open Classical in
theorem piNontrivial_symm_apply (y : ∀ j : {i // Nontrivial (A i)}, A j) (i : ι) :
    (piNontrivial A).symm y i = if h : Nontrivial (A i) then y ⟨i, h⟩ else 0 :=
  (rfl)

/-- On a nonzero factor, the inverse of {name}`RingEquiv.piNontrivial` is the given coordinate. -/
@[simp]
theorem piNontrivial_symm_apply_coe (y : ∀ j : {i // Nontrivial (A i)}, A j)
    (j : {i // Nontrivial (A i)}) : (piNontrivial A).symm y j = y j := by
  classical
  rw [piNontrivial_symm_apply, dite_eq_left_of_eq_true (eq_true j.property)]

/-- A product of rings indexed by a sum $`\iota \oplus \iota'` is the product of the subproducts
indexed by {lean}`ι` and by {lean}`ι'`. This is {name}`Equiv.sumPiEquivProdPi` as a
{name}`RingEquiv`. -/
def sumPiEquivProdPi {ι ι' : Type*} (R : ι ⊕ ι' → Type*) [∀ i, NonUnitalNonAssocSemiring (R i)] :
    (∀ i, R i) ≃+* (∀ i, R (.inl i)) × (∀ i', R (.inr i')) where
  toEquiv := Equiv.sumPiEquivProdPi R
  map_mul' _ _ := (rfl)
  map_add' _ _ := (rfl)

@[simp]
theorem sumPiEquivProdPi_apply {ι ι' : Type*} (R : ι ⊕ ι' → Type*)
    [∀ i, NonUnitalNonAssocSemiring (R i)] (x : ∀ i, R i) :
    sumPiEquivProdPi R x = (fun i ↦ x (.inl i), fun i' ↦ x (.inr i')) :=
  (rfl)

@[simp]
theorem sumPiEquivProdPi_symm_apply {ι ι' : Type*} (R : ι ⊕ ι' → Type*)
    [∀ i, NonUnitalNonAssocSemiring (R i)] (y : (∀ i, R (.inl i)) × (∀ i', R (.inr i'))) :
    (sumPiEquivProdPi R).symm y = Sum.rec y.1 y.2 :=
  (rfl)

end RingEquiv

namespace Pi

/-- *Agreement up to a square root of $`1` in a product of domains.* In a product of rings without
zero divisors, a square root of $`1` is a sign in each factor, so $`u = \varepsilon \cdot v` for
some $`\varepsilon` with $`\varepsilon \cdot \varepsilon = 1` exactly when $`u(i) = v(i)` or
$`u(i) = -v(i)` in each factor $`i`. -/
theorem exists_mul_self_eq_one_and_eq_mul_iff {ι : Type*} {R : ι → Type*}
    [∀ i, NonAssocRing (R i)] [∀ i, NoZeroDivisors (R i)] {u v : ∀ i, R i} :
    (∃ ε : ∀ i, R i, ε * ε = 1 ∧ u = ε * v) ↔ ∀ i, u i = v i ∨ u i = -v i := by
  classical
  constructor
  · rintro ⟨ε, hε, rfl⟩ i
    have hεi : ε i * ε i = 1 := by simpa only [Pi.mul_apply, Pi.one_apply] using congr_fun hε i
    rcases mul_self_eq_one_iff.1 hεi with h | h <;> simp [h]
  · intro h
    refine ⟨fun i ↦ if u i = v i then 1 else -1, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [Pi.mul_apply, Pi.one_apply]
      split_ifs <;> simp
    · simp only [Pi.mul_apply]
      split_ifs with hi
      · simp [hi]
      · simp [(h i).resolve_left hi]

end Pi
