/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Cup
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Chain.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The Stiefel–Whitney classes of a diagonal form in degrees one and two

Let $`K` be a field in which $`2` is invertible, and write $`(a) \in H^1(G_K, \mathbb{F}_2)` for the
Kummer class of a unit $`a` ({name}`TauCeti.kummerClass`). The *Stiefel–Whitney classes* of a
diagonal quadratic form $`\langle a_1, \ldots, a_n\rangle` in degrees one and two are

```
w₁⟨a₁, …, aₙ⟩ = ∑ᵢ (aᵢ) ∈ H¹(G_K, 𝔽₂),     w₂⟨a₁, …, aₙ⟩ = ∑_{i<j} (aᵢ) ∪ (aⱼ) ∈ H²(G_K, 𝔽₂),
```

the degree-one and degree-two parts of Delzant's total class $`\prod_i (1 + (a_i))`. The cup product
is the mod-two Kummer cup pairing {name}`TauCeti.kummerCup` on square classes, so $`w_2` is visibly
a function of the square classes of the coefficients.

This file defines both classes on tuples of units, computes them in low rank and on squares, and
expands them on a concatenation of tuples, that is on an orthogonal sum of diagonal forms. Both
classes are unchanged by permuting the coefficients, $`w_2` because the cup pairing is symmetric
({name}`TauCeti.kummerCup_comm`). The class $`w_1` is the Kummer class of the plain discriminant
$`a_1 \cdots a_n`, so it is an invariant of the isometry class of the diagonal form. The invariance
of $`w_2` under isometry, which needs the cup-norm theorem, and the descent of both classes to
isometry classes of regular forms are in
{module -checked}`TauCeti.FieldTheory.QuadraticForm.StiefelWhitney.Class`.

## Main definitions

* {forward}`TauCeti.sw1`: the first Stiefel–Whitney class $`\sum_i (a_i)` of a tuple of units.
* {forward}`TauCeti.sw2`: the second Stiefel–Whitney class $`\sum_{i<j} (a_i) \cup (a_j)` of a tuple
  of units.

## Main results

* {forward}`TauCeti.sw1_eq_kummerClass_prod`:
  $`w_1\langle a_1, \ldots, a_n\rangle = (a_1 \cdots a_n)`, the Kummer class of the (unsigned)
  discriminant.
* {forward}`TauCeti.sw1_eq_of_equivalent`: isometric diagonal forms have the same $`w_1`.
* {forward}`TauCeti.sw1_comp_perm`, {forward}`TauCeti.sw2_comp_perm`,
  {forward}`TauCeti.PermutationStep.sw1_eq` and {forward}`TauCeti.PermutationStep.sw2_eq`: both
  classes are invariant under permuting the coefficients.
* {forward}`TauCeti.BinaryStep.sw1_eq`: $`w_1` is invariant under a binary step of a diagonal chain.
* {forward}`TauCeti.sw1_fin_zero`, {forward}`TauCeti.sw1_fin_one`,
  {forward}`TauCeti.sw2_eq_zero_of_le_one`, {forward}`TauCeti.sw1_fin_two` and
  {forward}`TauCeti.sw2_fin_two`: both classes vanish in rank $`0`, $`w_1\langle a\rangle = (a)`,
  $`w_2` vanishes in rank $`1`, $`w_1\langle a, b\rangle = (a) + (b)` and
  $`w_2\langle a, b\rangle = (a) \cup (b)`.
* {forward}`TauCeti.sw1_append` and {forward}`TauCeti.sw2_append`: on an orthogonal sum, $`w_1` is
  additive and $`w_2(q \bot r) = w_2(q) + w_2(r) + w_1(q) \cup w_1(r)`.
* {forward}`TauCeti.sw1_eq_zero_of_isSquare` and {forward}`TauCeti.sw2_eq_zero_of_isSquare`: both
  classes vanish on a tuple of squares, in particular on $`\langle1, \ldots, 1\rangle`.

## References

* J. Milnor, _Algebraic K-theory and quadratic forms_, Invent. Math. 9 (1970), §3.
* A. Delzant, *Définition des classes de Stiefel-Whitney d'un module quadratique sur un corps de
  caractéristique différente de 2*, C. R. Acad. Sci. Paris 255 (1962), 1366–1368.
-/

public section

noncomputable section

namespace TauCeti

open Finset _root_.ContinuousCohomology

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)] {n : ℕ}

/-- *The first Stiefel–Whitney class* of the diagonal form $`\langle a_1, \ldots, a_n\rangle`: the
sum $`w_1 = \sum_i (a_i)` of the Kummer classes of its coefficients, in $`H^1(G_K, \mathbb{F}_2)`.
-/
def sw1 (w : Fin n → Kˣ) : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup K)) :=
  ∑ i, kummerClass (w i)

/-- *The second Stiefel–Whitney class* of the diagonal form $`\langle a_1, \ldots, a_n\rangle`: the
sum $`w_2 = \sum_{i<j} (a_i) \cup (a_j)` of the cup products of the Kummer classes of pairs of
distinct coefficients, in $`H^2(G_K, \mathbb{F}_2)`. -/
def sw2 (w : Fin n → Kˣ) : continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K)) :=
  ∑ i, ∑ j ∈ Ioi i, kummerCup K (squareClass (w i)) (squareClass (w j))

/-- Unfolding rule for {name}`TauCeti.sw1`. -/
theorem sw1_def (w : Fin n → Kˣ) : sw1 w = ∑ i, kummerClass (w i) :=
  (rfl)

/-- Unfolding rule for {name}`TauCeti.sw2`. -/
theorem sw2_def (w : Fin n → Kˣ) :
    sw2 w = ∑ i, ∑ j ∈ Ioi i, kummerCup K (squareClass (w i)) (squareClass (w j)) :=
  (rfl)

/-! ### The first class is the Kummer class of the discriminant -/

/-- $`w_1` read through the Kummer isomorphism on square classes: it is the image of the square
class of the discriminant $`a_1 \cdots a_n`. -/
theorem sw1_eq_kummerSquareClassEquiv (w : Fin n → Kˣ) :
    sw1 w = kummerSquareClassEquiv K (squareClass (∏ i, w i)) := by
  simp only [sw1_def, squareClass_prod, map_sum, kummerSquareClassEquiv_squareClass]

/-- *$`w_1` is the Kummer class of the discriminant*:
$`w_1\langle a_1, \ldots, a_n\rangle = (a_1 \cdots a_n)`, with the plain discriminant
$`a_1 \cdots a_n` rather than the signed one. -/
theorem sw1_eq_kummerClass_prod (w : Fin n → Kˣ) : sw1 w = kummerClass (∏ i, w i) := by
  rw [sw1_eq_kummerSquareClassEquiv, kummerSquareClassEquiv_squareClass]

/-- *$`w_1` is an isometry invariant*: isometric diagonal forms
$`\langle a_1, \ldots, a_n\rangle \cong \langle b_1, \ldots, b_m\rangle` have the same first
Stiefel–Whitney class, because their discriminants agree modulo squares. -/
theorem sw1_eq_of_equivalent {p q : RegularFormPresentation K}
    (h : (presentedForm p).Equivalent (presentedForm q)) : sw1 p.2 = sw1 q.2 := by
  rw [sw1_eq_kummerSquareClassEquiv, sw1_eq_kummerSquareClassEquiv,
    squareClass_prod_eq_of_equivalent h]

/-! ### Invariance under permuting the coefficients -/

/-- $`w_1` does not depend on the order of the coefficients. -/
@[simp]
theorem sw1_comp_perm (w : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) : sw1 (w ∘ σ) = sw1 w := by
  rw [sw1_def, sw1_def]
  exact Equiv.sum_comp σ fun i => kummerClass (w i)

/-- $`w_2` does not depend on the order of the coefficients, because the cup pairing is
symmetric. -/
@[simp]
theorem sw2_comp_perm (w : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) : sw2 (w ∘ σ) = sw2 w := by
  rw [sw2_def, sw2_def]
  exact sum_sum_Ioi_comp_perm
    (fun i j => kummerCup K (squareClass (w i)) (squareClass (w j))) σ
      fun _ _ => kummerCup_comm K _ _

/-- A permutation step of a diagonal chain does not change $`w_1`. -/
theorem PermutationStep.sw1_eq {w w' : Fin n → Kˣ} (h : PermutationStep w w') :
    sw1 w = sw1 w' := by
  obtain ⟨σ, hσ⟩ := h.exists_perm
  rw [funext hσ]
  exact (sw1_comp_perm w σ).symm

/-- A permutation step of a diagonal chain does not change $`w_2`. -/
theorem PermutationStep.sw2_eq {w w' : Fin n → Kˣ} (h : PermutationStep w w') :
    sw2 w = sw2 w' := by
  obtain ⟨σ, hσ⟩ := h.exists_perm
  rw [funext hσ]
  exact (sw2_comp_perm w σ).symm

/-- A binary step of a diagonal chain does not change $`w_1`, since its endpoints are isometric. -/
theorem BinaryStep.sw1_eq {w w' : Fin n → Kˣ} (h : BinaryStep w w') : sw1 w = sw1 w' :=
  sw1_eq_of_equivalent (p := ⟨n, w⟩) (q := ⟨n, w'⟩) (by
    simpa only [presentedForm_eq_weightedSumSquares_coe] using h.equivalent)

/-! ### Low rank -/

/-- The first Stiefel–Whitney class of the rank-zero form vanishes. -/
@[simp]
theorem sw1_fin_zero (w : Fin 0 → Kˣ) : sw1 w = 0 := by
  simp [sw1_def]

/-- The second Stiefel–Whitney class of the rank-zero form vanishes. -/
@[simp]
theorem sw2_fin_zero (w : Fin 0 → Kˣ) : sw2 w = 0 := by
  simp [sw2_def]

/-- *$`w_2` vanishes in ranks $`0` and $`1`*: there are no pairs of distinct coefficients. -/
theorem sw2_eq_zero_of_le_one (hn : n ≤ 1) (w : Fin n → Kˣ) : sw2 w = 0 := by
  rw [sw2_def]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j hj => by
    have := Fin.lt_def.mp (mem_Ioi.mp hj)
    omega

/-- $`w_1\langle a\rangle = (a)`. -/
@[simp]
theorem sw1_fin_one (w : Fin 1 → Kˣ) : sw1 w = kummerClass (w 0) := by
  simp [sw1_def]

/-- $`w_2\langle a\rangle = 0`. -/
@[simp]
theorem sw2_fin_one (w : Fin 1 → Kˣ) : sw2 w = 0 :=
  sw2_eq_zero_of_le_one le_rfl w

/-- $`w_1\langle a, b\rangle = (a) + (b)`. -/
@[simp]
theorem sw1_fin_two (w : Fin 2 → Kˣ) : sw1 w = kummerClass (w 0) + kummerClass (w 1) := by
  simp [sw1_def, Fin.sum_univ_two]

/-- *$`w_2\langle a, b\rangle = (a) \cup (b)`*: the second Stiefel–Whitney class of a binary form is
the cup product of the Kummer classes of its two coefficients. -/
@[simp]
theorem sw2_fin_two (w : Fin 2 → Kˣ) :
    sw2 w = (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1
      (kummerClass (w 0)) (kummerClass (w 1)) := by
  have hIoi : Ioi (1 : Fin 2) = ∅ := by decide
  simp [sw2_def, Fin.sum_univ_two, hIoi]

/-! ### Orthogonal sums -/

/-- *$`w_1` is additive over orthogonal sums*:
$`w_1\langle a_1, \ldots, a_m, b_1, \ldots, b_n\rangle = w_1\langle a_1, \ldots, a_m\rangle + w_1\langle b_1, \ldots, b_n\rangle`.
-/
@[simp]
theorem sw1_append {m : ℕ} (v : Fin m → Kˣ) (w : Fin n → Kˣ) :
    sw1 (Fin.append v w) = sw1 v + sw1 w := by
  simp [sw1_def, Fin.sum_univ_add]

/-- *The orthogonal-sum formula for $`w_2`*: $`w_2(q \bot r) = w_2(q) + w_2(r) + w_1(q) \cup w_1(r)`
for the diagonal forms $`q = \langle a_1, \ldots, a_m\rangle` and
$`r = \langle b_1, \ldots, b_n\rangle`. The cross term collects the cups $`(a_i) \cup (b_j)` of the
pairs with one coefficient in each form. -/
@[simp]
theorem sw2_append {m : ℕ} (v : Fin m → Kˣ) (w : Fin n → Kˣ) :
    sw2 (Fin.append v w) = sw2 v + sw2 w +
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (sw1 v) (sw1 w) := by
  rw [sw2_def, sw2_def, sw2_def, sum_sum_Ioi_append_of_mul
    (fun a b : Kˣ => kummerCup K (squareClass a) (squareClass b))
    (fun b => by rw [squareClass_one, map_zero, AddMonoidHom.zero_apply])
    (fun a => by rw [squareClass_one, map_zero])
    (fun a b c => by rw [squareClass_mul, map_add, AddMonoidHom.add_apply])
    (fun a b c => by rw [squareClass_mul, map_add]) v w,
    sw1_eq_kummerClass_prod, sw1_eq_kummerClass_prod, kummerCup_squareClass_squareClass]

/-! ### Tuples of squares -/

/-- $`w_1` vanishes on a tuple of squares. -/
theorem sw1_eq_zero_of_isSquare {w : Fin n → Kˣ} (hw : ∀ i, IsSquare (w i)) : sw1 w = 0 := by
  rw [sw1_def]
  exact sum_eq_zero fun i _ =>
    (kummerClass_eq_zero_iff_square K).mpr (Subgroup.mem_square.mpr (hw i))

/-- $`w_2` vanishes on a tuple of squares. -/
theorem sw2_eq_zero_of_isSquare {w : Fin n → Kˣ} (hw : ∀ i, IsSquare (w i)) : sw2 w = 0 := by
  rw [sw2_def]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    rw [(squareClass_eq_zero_iff _).mpr (hw i), map_zero, AddMonoidHom.zero_apply]

/-- $`w_1\langle1, \ldots, 1\rangle = 0`. -/
@[simp]
theorem sw1_one : sw1 (1 : Fin n → Kˣ) = 0 :=
  sw1_eq_zero_of_isSquare fun _ => IsSquare.one

/-- $`w_2\langle1, \ldots, 1\rangle = 0`. -/
@[simp]
theorem sw2_one : sw2 (1 : Fin n → Kˣ) = 0 :=
  sw2_eq_zero_of_isSquare fun _ => IsSquare.one

end TauCeti
