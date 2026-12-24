/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.CupNorm
public import TauCeti.FieldTheory.QuadraticForm.StiefelWhitney.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Chain.Induction
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# The Stiefel–Whitney classes of an isometry class of regular forms

Let $`K` be a field in which $`2` is invertible. The Stiefel–Whitney classes $`w_1 = \sum_i (a_i)`
and $`w_2 = \sum_{i<j} (a_i) \cup (a_j)` of a diagonal form $`\langle a_1, \ldots, a_n\rangle`
({name}`TauCeti.sw1`, {name}`TauCeti.sw2`) depend only on the isometry class of the form. In rank at
least two, Witt's chain theorem reduces this to invariance under the two elementary steps of a
diagonal chain; in rank one, where there is no binary step, it instead requires invariance when the
single coefficient is multiplied by a square. The latter holds for $`w_1` because the Kummer class
only depends on the square class, and for $`w_2` because it vanishes in rank one. Both classes are
unchanged by permuting the coefficients. A binary step replaces two coefficients $`a, b` by the
coefficients $`c, d` of an isometric binary form $`\langle c, d\rangle \cong \langle a, b\rangle`;
it leaves $`w_1` unchanged because the discriminants agree modulo squares, and it leaves $`w_2`
unchanged because of the binary cup identity $`(a) \cup (b) = (c) \cup (d)`
({name}`TauCeti.cup_kummerClass_congr`): under the comparison of $`H^2(G_K, \mathbb{F}_2)` with the
Brauer group both sides are quaternion symbols, and isometric binary forms have equal quaternion
symbols.

From these three invariance properties, the descent principle
{name}`TauCeti.RegularFormClass.liftDiagonal` produces functions {forward}`TauCeti.sw1Class` and
{forward}`TauCeti.sw2Class` on {name}`TauCeti.RegularFormClass` $`K`, which agree with the
tuple-level classes on every diagonal presentation. Composed with {name}`TauCeti.formClass`, they
are the Stiefel–Whitney classes $`w_1(q)` and $`w_2(q)` of a regular quadratic form $`q`, and
isometric regular forms have the same classes.

On these classes the two low-degree identities hold: $`w_1(q) = (d(q))` for the plain discriminant
$`d`, so $`w_1` is additive over orthogonal sums, and
$`w_2(q \bot r) = w_2(q) + w_2(r) + w_1(q) \cup w_1(r)`, the degree-two part of the product formula
for Delzant's total class.

The binary cup identity rests on the comparison of the Brauer group with Galois cohomology. Both
classes are defined for fields in any universe.

## Main definitions

* {forward}`TauCeti.sw1Class`: the first Stiefel–Whitney class of an isometry class of regular
  forms.
* {forward}`TauCeti.sw2Class`: the second Stiefel–Whitney class of an isometry class of regular
  forms.
* {forward}`TauCeti.sw1ClassHom`: the first class as an additive homomorphism for the orthogonal
  sum.

## Main results

* {forward}`TauCeti.BinaryStep.sw2_eq`: $`w_2` is invariant under a binary step of a diagonal chain.
* {forward}`TauCeti.sw2_eq_of_equivalent`: isometric diagonal forms have the same $`w_2`.
* {forward}`TauCeti.sw1Class_mk` and {forward}`TauCeti.sw2Class_mk`: the classes of
  $`\langle a_1, \ldots, a_n\rangle` are computed on that presentation.
* {forward}`TauCeti.sw1Class_formClass` and {forward}`TauCeti.sw2Class_formClass`: the classes of a
  regular form are computed on any of its diagonalizations.
* {forward}`TauCeti.sw1Class_eq_kummerSquareClassEquiv_discr`: $`w_1(q) = (d(q))`.
* {forward}`TauCeti.sw1Class_add` and {forward}`TauCeti.sw2Class_add`:
  $`w_1(q \bot r) = w_1(q) + w_1(r)` and $`w_2(q \bot r) = w_2(q) + w_2(r) + w_1(q) \cup w_1(r)`.
* {forward}`TauCeti.sw1Class_mk_rankOne_mul`:
  $`w_1(\langle c\rangle \otimes q) = n \cdot (c) + w_1(q)` for $`q` of rank $`n`.
* {forward}`TauCeti.sw1Class_formClass_congr` and {forward}`TauCeti.sw2Class_formClass_congr`:
  isometric regular forms have the same classes.
* {forward}`TauCeti.sw1Class_zero`, {forward}`TauCeti.sw2Class_zero`,
  {forward}`TauCeti.sw1Class_one`, {forward}`TauCeti.sw2Class_one`,
  {forward}`TauCeti.sw2Class_eq_zero_of_rank_le_one`, {forward}`TauCeti.sw1Class_mk_rankOne`,
  {forward}`TauCeti.sw2Class_mk_binary`, {forward}`TauCeti.sw1Class_hyperbolicClass` and
  {forward}`TauCeti.sw2Class_hyperbolicClass`: the values in rank at most two, on the unit form and
  on the hyperbolic plane.

## References

* J. Milnor, _Algebraic K-theory and quadratic forms_, Invent. Math. 9 (1970), §3.
* T. Y. Lam, _Introduction to Quadratic Forms over Fields_, Graduate Studies in Mathematics 67,
  American Mathematical Society (2005), Chapter I, Theorem 5.2, and Chapter V, Proposition 3.18.
-/

public section

noncomputable section

open Finset ContinuousCohomology QuadraticMap

namespace TauCeti

universe u

/-! ### The first class -/

section FirstClass

variable {K : Type u} [Field K] [Invertible (2 : K)]

private theorem sw1_rankOne_eq {a b : Kˣ} (h : IsSquare (a * b)) :
    sw1 (fun _ : Fin 1 => a) = sw1 (fun _ : Fin 1 => b) := by
  rw [sw1_fin_one, sw1_fin_one, ← kummerSquareClassEquiv_squareClass,
    ← kummerSquareClassEquiv_squareClass, (squareClass_eq_iff_isSquare_mul a b).2 h]

/-- *The first Stiefel–Whitney class of an isometry class of regular forms*: for a diagonal
presentation $`\langle a_1, \ldots, a_n\rangle` of the class, the sum $`w_1 = \sum_i (a_i)` of the
Kummer classes of its coefficients. It does not depend on the presentation. -/
def sw1Class : RegularFormClass K → continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup K)) :=
  RegularFormClass.liftDiagonal (fun p => sw1 p.2) PermutationStep.sw1_eq BinaryStep.sw1_eq
    fun _ _ => sw1_rankOne_eq

/-- $`w_1` of the class of a diagonal presentation $`\langle a_1, \ldots, a_n\rangle` is
$`\sum_i (a_i)`.
-/
@[simp]
theorem sw1Class_mk (p : RegularFormPresentation K) :
    sw1Class (Quotient.mk (regularFormSetoid K) p) = sw1 p.2 :=
  RegularFormClass.liftDiagonal_mk _ PermutationStep.sw1_eq BinaryStep.sw1_eq
    (fun _ _ => sw1_rankOne_eq) p

/-- $`w_1` of a regular form isometric to $`\langle a_1, \ldots, a_n\rangle` is $`\sum_i (a_i)`. -/
theorem sw1Class_formClass {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {n : ℕ} (w : Fin n → Kˣ)
    (h : Q.Equivalent (weightedSumSquares K fun i => (w i : K))) :
    sw1Class (formClass Q hQ) = sw1 w := by
  rw [formClass_mk Q hQ ⟨n, w⟩ (by rwa [presentedForm_eq_weightedSumSquares_coe]), sw1Class_mk]

/-- *$`w_1` is an isometry invariant of regular forms*: isometric regular forms have the same first
Stiefel–Whitney class. -/
theorem sw1Class_formClass_congr {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {R : QuadraticForm K W} (hR : R.Nondegenerate)
    (h : Q.Equivalent R) : sw1Class (formClass Q hQ) = sw1Class (formClass R hR) := by
  rw [(formClass_eq_iff Q hQ R hR).2 h]

/-- The zero class has trivial $`w_1`. -/
@[simp]
theorem sw1Class_zero : sw1Class (0 : RegularFormClass K) = 0 := by
  rw [RegularFormClass.zero_def, sw1Class_mk, sw1_fin_zero]

/-- *$`w_1` is the Kummer class of the discriminant*: $`w_1(q) = (d(q))`, with the plain
discriminant $`d` and not the signed discriminant. -/
theorem sw1Class_eq_kummerSquareClassEquiv_discr (x : RegularFormClass K) :
    sw1Class x = kummerSquareClassEquiv K (RegularFormClass.discr x) := by
  induction x using Quotient.inductionOn with
  | h p => rw [sw1Class_mk, RegularFormClass.discr_mk, sw1_eq_kummerSquareClassEquiv]

/-- *$`w_1` is additive over orthogonal sums*: $`w_1(q \bot r) = w_1(q) + w_1(r)`. -/
@[simp]
theorem sw1Class_add (x y : RegularFormClass K) : sw1Class (x + y) = sw1Class x + sw1Class y := by
  simp only [sw1Class_eq_kummerSquareClassEquiv_discr, RegularFormClass.discr_add, map_add]

/-- $`w_1` as an additive homomorphism for the orthogonal sum. -/
def sw1ClassHom :
    RegularFormClass K →+ continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup K)) :=
  (kummerSquareClassEquiv K).toAddMonoidHom.comp RegularFormClass.discrHom

/-- The additive homomorphism {name}`TauCeti.sw1ClassHom` is {name}`TauCeti.sw1Class`. -/
@[simp]
theorem sw1ClassHom_apply (x : RegularFormClass K) : sw1ClassHom x = sw1Class x := by
  simp [sw1ClassHom, sw1Class_eq_kummerSquareClassEquiv_discr]

/-- $`w_1\langle a\rangle = (a)`. -/
theorem sw1Class_mk_rankOne (a : Kˣ) :
    sw1Class (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩) = kummerClass a := by
  rw [sw1Class_mk, sw1_fin_one]

/-- *Scaling formula for $`w_1`*: $`w_1(\langle c\rangle \otimes q) = n \cdot (c) + w_1(q)` for $`q`
of rank $`n`. -/
theorem sw1Class_mk_rankOne_mul (c : Kˣ) (x : RegularFormClass K) :
    sw1Class (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => c⟩ * x) =
      x.rank • kummerClass c + sw1Class x := by
  rw [sw1Class_eq_kummerSquareClassEquiv_discr, sw1Class_eq_kummerSquareClassEquiv_discr,
    RegularFormClass.discr_mk_rankOne_mul, map_add, map_nsmul, kummerSquareClassEquiv_squareClass]

/-- The unit class $`\langle1\rangle` has trivial $`w_1`. -/
@[simp]
theorem sw1Class_one : sw1Class (1 : RegularFormClass K) = 0 := by
  rw [← RegularFormClass.mk_rankOne_one, sw1Class_mk_rankOne, kummerClass_one]

/-- $`w_1` of the hyperbolic plane $`\langle1, -1\rangle` is $`(-1)`. -/
@[simp]
theorem sw1Class_hyperbolicClass : sw1Class (hyperbolicClass K) = kummerClass (-1) := by
  rw [hyperbolicClass_def, sw1Class_mk, sw1_fin_two]
  simp

end FirstClass

/-! ### The second class -/

section SecondClass

variable {K : Type u} [Field K] [Invertible (2 : K)] {n : ℕ}

/-- *A binary step of a diagonal chain does not change $`w_2`*: replacing two coefficients of a
diagonal form by the coefficients of an isometric binary form leaves $`\sum_{i<j} (a_i) \cup (a_j)`
unchanged. -/
theorem BinaryStep.sw2_eq {w w' : Fin n → Kˣ} (h : BinaryStep w w') : sw2 w = sw2 w' := by
  have key := h.prod_prod_Ioi_eq
    (F := fun a b => Multiplicative.ofAdd (kummerCup K (squareClass a) (squareClass b)))
    (fun a b c => by rw [squareClass_mul, map_add, AddMonoidHom.add_apply, ofAdd_add])
    (fun a b c d hab => by
      simp only [kummerCup_squareClass_squareClass, cup_kummerClass_congr hab])
  simpa only [sw2_def, ← ofAdd_sum, EmbeddingLike.apply_eq_iff_eq] using key

/-- *The second Stiefel–Whitney class of an isometry class of regular forms*: for a diagonal
presentation $`\langle a_1, \ldots, a_n\rangle` of the class, the sum
$`w_2 = \sum_{i<j} (a_i) \cup (a_j)` of the cup products of the Kummer classes of pairs of distinct
coefficients. It does not depend on the presentation. -/
def sw2Class : RegularFormClass K → continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K)) :=
  RegularFormClass.liftDiagonal (fun p => sw2 p.2) PermutationStep.sw2_eq BinaryStep.sw2_eq
    fun _ _ _ => by rw [sw2_fin_one, sw2_fin_one]

/-- $`w_2` of the class of a diagonal presentation $`\langle a_1, \ldots, a_n\rangle` is
$`\sum_{i<j} (a_i) \cup (a_j)`. -/
@[simp]
theorem sw2Class_mk (p : RegularFormPresentation K) :
    sw2Class (Quotient.mk (regularFormSetoid K) p) = sw2 p.2 :=
  RegularFormClass.liftDiagonal_mk _ PermutationStep.sw2_eq BinaryStep.sw2_eq
    (fun _ _ _ => by rw [sw2_fin_one, sw2_fin_one]) p

/-- *$`w_2` is an isometry invariant of diagonal forms*: isometric diagonal forms
$`\langle a_1, \ldots, a_n\rangle \cong \langle b_1, \ldots, b_n\rangle` have the same second
Stiefel–Whitney class. -/
theorem sw2_eq_of_equivalent {p q : RegularFormPresentation K}
    (h : (presentedForm p).Equivalent (presentedForm q)) : sw2 p.2 = sw2 q.2 := by
  rw [← sw2Class_mk, ← sw2Class_mk, RegularFormClass.mk_eq_mk_iff.2 h]

/-- $`w_2` of a regular form isometric to $`\langle a_1, \ldots, a_n\rangle` is
$`\sum_{i<j} (a_i) \cup (a_j)`. -/
theorem sw2Class_formClass {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (w : Fin n → Kˣ)
    (h : Q.Equivalent (weightedSumSquares K fun i => (w i : K))) :
    sw2Class (formClass Q hQ) = sw2 w := by
  rw [formClass_mk Q hQ ⟨n, w⟩ (by rwa [presentedForm_eq_weightedSumSquares_coe]), sw2Class_mk]

/-- *$`w_2` is an isometry invariant of regular forms*: isometric regular forms have the same
second Stiefel–Whitney class. -/
theorem sw2Class_formClass_congr {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {R : QuadraticForm K W} (hR : R.Nondegenerate)
    (h : Q.Equivalent R) : sw2Class (formClass Q hQ) = sw2Class (formClass R hR) := by
  rw [(formClass_eq_iff Q hQ R hR).2 h]

/-- *The orthogonal-sum formula for $`w_2`*:
$`w_2(q \bot r) = w_2(q) + w_2(r) + w_1(q) \cup w_1(r)`. The second Stiefel–Whitney class is not
additive, and the defect is the cup product of the first classes. -/
@[simp]
theorem sw2Class_add (x y : RegularFormClass K) :
    sw2Class (x + y) = sw2Class x + sw2Class y +
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (sw1Class x) (sw1Class y) := by
  induction x using Quotient.inductionOn with
  | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
      rw [RegularFormClass.mk_add_mk, RegularFormPresentation.append_def, sw2Class_mk,
        sw2Class_mk, sw2Class_mk, sw1Class_mk, sw1Class_mk]
      exact sw2_append p.2 q.2

/-- $`w_2` vanishes in ranks $`0` and $`1`, in particular on $`0`, on $`1` and on every
$`\langle a\rangle`. -/
theorem sw2Class_eq_zero_of_rank_le_one {x : RegularFormClass K} (hx : x.rank ≤ 1) :
    sw2Class x = 0 := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [RegularFormClass.rank_mk] at hx
    rw [sw2Class_mk, sw2_eq_zero_of_le_one hx]

/-- The zero class has trivial $`w_2`. -/
@[simp]
theorem sw2Class_zero : sw2Class (0 : RegularFormClass K) = 0 :=
  sw2Class_eq_zero_of_rank_le_one (by simp)

/-- The unit class $`\langle1\rangle` has trivial $`w_2`. -/
@[simp]
theorem sw2Class_one : sw2Class (1 : RegularFormClass K) = 0 :=
  sw2Class_eq_zero_of_rank_le_one RegularFormClass.rank_one.le

/-- *$`w_2\langle a, b\rangle = (a) \cup (b)`*. -/
theorem sw2Class_mk_binary (a b : Kˣ) :
    sw2Class (Quotient.mk (regularFormSetoid K) ⟨2, ![a, b]⟩) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) := by
  simp [sw2Class_mk]

/-- The hyperbolic plane $`\langle1, -1\rangle` has trivial $`w_2`. -/
@[simp]
theorem sw2Class_hyperbolicClass : sw2Class (hyperbolicClass K) = 0 := by
  rw [hyperbolicClass_def, sw2Class_mk_binary, kummerClass_one, map_zero,
    LinearMap.zero_apply]

end SecondClass

end TauCeti
