/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.Combinatorics.Design.ProjectivePlane

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.GramIdentity
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round
import TauCeti.NumberTheory.LegendreEquation
import TauCeti.NumberTheory.SumTwoSquares
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bruck–Ryser–Chowla theorem for odd $`v` and the Bruck–Ryser theorem

Let $`N` be the incidence matrix of a symmetric $`2`-$`(v, k, \mathcal{l})` design and
$`m = k - \mathcal{l}`. The Gram identity $`N N^T = m I + \mathcal{l} J` says that $`N` carries the
sum of squares $`\langle1, \ldots, 1\rangle` of rank $`v` to the form
$`m |x|^2 + \mathcal{l} (\sum_i x_i)^2` over $`\mathbb{Q}`. Splitting off the all-ones vector, on
which this form takes the value $`v (m + v \mathcal{l}) = v k^2`, and adjoining one more coordinate
turns this into the congruence
$`\langle1, \ldots, 1, m v\rangle \cong \langle m, \ldots, m, v\rangle` of diagonal forms of rank
$`v + 1` ({forward}`TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`).

The congruence holds for every square matrix $`N` over a field with $`N N^T = m I + \mathcal{l} J`,
where $`m \ne 0`, $`n \ne 0` and $`m + n \mathcal{l}` is a nonzero square $`k^2`
({name}`TauCeti.equivalent_weightedSumSquares_of_mul_transpose_eq`); this file applies it to the
square incidence matrix of the design.

For odd $`v` the congruence yields the Bruck–Ryser–Chowla condition: the equation
$`x^2 = m y^2 + (-1)^{(v - 1) / 2} \mathcal{l} z^2` has an integer solution other than $`0`
({forward}`TauCeti.Design.IsSymmetricDesign.exists_brc_solution`). The natural number $`m` is a sum
of four squares, so $`\langle m, m, m, m\rangle \cong \langle1, 1, 1, 1\rangle`
({name}`TauCeti.RegularFormClass.four_nsmul_mk_eq_of_eq_natCast`), and Witt cancellation in
{lean}`TauCeti.RegularFormClass ℚ` removes these blocks from the congruence. For
$`v \equiv 1 (\operatorname{mod}(4))` this leaves $`\langle1, m v\rangle \cong \langle m, v\rangle`,
so $`m a^2 + v b^2 = 1` for some rationals $`a`, $`b`; for $`v \equiv 3 (\operatorname{mod}(4))`
adjoining one more $`\langle m\rangle` leaves $`\langle m, m v\rangle \cong \langle1, v\rangle`, so
$`a^2 + v b^2 = m`. Unless $`b = 0`, in which case $`m` is a square, this exhibits
$`(-1)^{(v - 1) / 2} v` as a value $`X^2 - m Y^2` of the norm form of $`\mathbb{Q}(\sqrt{m})`. So is
$`\mathcal{l} v = k^2 - m`, and the product of the two values, divided by $`v^2`, is a value
$`(-1)^{(v - 1) / 2} \mathcal{l} = x^2 - m y^2`. Clearing denominators
({name}`TauCeti.exists_int_sq_eq_mul_sq_add_mul_sq_of_rat`) gives the integer solution.

For $`\mathcal{l} = 1` and $`v \equiv 3 (\operatorname{mod}(4))` the equation reads
$`x^2 + z^2 = (k - 1) y^2`; a solution other than $`0` has $`y \ne 0`, so $`k - 1` is a sum of two
rational squares, hence of two natural squares ({name}`Nat.eq_sq_add_sq_iff_rat`). A projective
plane of order $`q` is a symmetric $`2`-$`(q^2 + q + 1, q + 1, 1)` design, and
$`q^2 + q + 1 \equiv 3 (\operatorname{mod}(4))` exactly when $`q \equiv 1` or
$`2 (\operatorname{mod}(4))`: this is the Bruck–Ryser theorem, and in particular there is no
projective plane of order $`6`.

## Main results

* {forward}`TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`: for a symmetric
  $`2`-$`(v, k, \mathcal{l})` design,
  $`\langle1, \ldots, 1, (k - \mathcal{l}) v\rangle \cong \langle k - \mathcal{l}, \ldots, k - \mathcal{l}, v\rangle`
  over $`\mathbb{Q}`.
* {forward}`TauCeti.Design.IsSymmetricDesign.exists_brc_solution`: *the Bruck–Ryser–Chowla theorem*
  for odd $`v`.
* {forward}`TauCeti.Design.IsSymmetricDesign.exists_eq_sq_add_sq`: for a symmetric $`2`-$`(v, k, 1)`
  design with $`v \equiv 3 (\operatorname{mod}(4))`, $`k - 1` is a sum of two squares.
* {forward}`TauCeti.Design.exists_eq_sq_add_sq_of_projectivePlane`: *the Bruck–Ryser theorem*.
* {forward}`TauCeti.Design.projectivePlane_order_ne_six`: no projective plane of order $`6`.

## References

* A. E. Brouwer and H. Van Maldeghem, _Strongly Regular Graphs_, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, §8.3.1 and Theorem 8.3.1, p. 201.
* R. H. Bruck and H. J. Ryser, _The nonexistence of certain finite projective planes_, Canadian
  Journal of Mathematics 1 (1949), 88–93.
* S. Chowla and H. J. Ryser, _Combinatorial problems_, Canadian Journal of Mathematics 2 (1950),
  93–99.

The proof of
{forward (full := TauCeti.Design.projectivePlane_order_ne_six)}`projectivePlane_order_ne_six` is
adapted from B. Braams, [lean-ASGT](https://github.com/bjbraams/lean-ASGT),
ASGT/StronglyRegularGraphsAndDesigns/BruckRyserChowla.lean
({forward (full := TauCeti.Design.projectivePlane_order_ne_six)}`projectivePlane_order_ne_six`),
{url}`https://github.com/bjbraams/lean-ASGT`.
-/

public section

open Matrix QuadraticMap TauCeti

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-- The parameter relation $`k + \mathcal{l} (v - 1) = k^2` of a symmetric design, cast to
$`\mathbb{Q}` as $`k^2 - (k - \mathcal{l}) = \mathcal{l} v`. -/
private theorem IsSymmetricDesign.cast_sq_sub_eq (h : IsSymmetricDesign inc v k ℓ) :
    (k : ℚ) ^ 2 - (k - ℓ) = ℓ * v := by
  have hsq : ((k + ℓ * (v - 1) : ℕ) : ℚ) = ((k ^ 2 : ℕ) : ℚ) := by
    rw [h.add_mul_sub_one_eq_sq]
  push_cast [Nat.cast_sub (show 1 ≤ v by have := h.lt_card; omega)] at hsq
  linear_combination -hsq

/-- *The rational congruence of a symmetric design.* For a symmetric $`2`-$`(v, k, \mathcal{l})`
design, with $`m = k - \mathcal{l}`, the diagonal forms $`\langle1, \ldots, 1, m v\rangle` and
$`\langle m, \ldots, m, v\rangle` of rank $`v + 1` are equivalent over $`\mathbb{Q}`. -/
theorem IsSymmetricDesign.equivalent_weightedSumSquares (h : IsSymmetricDesign inc v k ℓ) :
    (weightedSumSquares ℚ fun i : Fin (v + 1) ↦
        if (i : ℕ) < v then (1 : ℚ) else ((k : ℚ) - ℓ) * v).Equivalent
      (weightedSumSquares ℚ fun i : Fin (v + 1) ↦
        if (i : ℕ) < v then (k : ℚ) - ℓ else (v : ℚ)) := by
  have := h.finite_points
  have := h.finite_blocks
  let := Fintype.ofFinite P
  let := Fintype.ofFinite L
  classical
  have hP : Fintype.card P = v := by rw [← Nat.card_eq_fintype_card, h.card_points]
  have hL : Fintype.card L = v := by rw [← Nat.card_eq_fintype_card, h.card_blocks_eq]
  -- Order the points and the blocks by `Fin v`, making `N` a square matrix.
  let eP : Fin v ≃ P := (Fintype.equivFinOfCardEq hP).symm
  let eL : Fin v ≃ L := (Fintype.equivFinOfCardEq hL).symm
  have hℓk : ℓ < k := h.lt
  have hv : 1 ≤ v := by have := h.lt_card; omega
  refine equivalent_weightedSumSquares_of_mul_transpose_eq
    (N := (incMatrix ℚ inc).submatrix eP eL) (ℓ := ℓ) (k := k) ?_ ?_ ?_ ?_ ?_
  · exact h.submatrix_mul_transpose eP eL
  · exact sub_ne_zero.2 (by exact_mod_cast hℓk.ne')
  · exact Nat.cast_ne_zero.2 (by have := h.two_le; omega)
  · exact Nat.cast_ne_zero.2 (by omega)
  · linear_combination -h.cast_sq_sub_eq

/-! ### The odd case -/

/-- Splitting $`(4 q + r) \cdot x` as $`q \cdot (4 \cdot x) + r \cdot x`, the form in which
$`4 \cdot b = 4 \cdot a` applies. -/
private theorem four_mul_add_nsmul {M : Type*} [AddCommMonoid M] (q r : ℕ) (x : M) :
    (4 * q + r) • x = q • (4 • x) + r • x := by
  rw [add_nsmul, mul_nsmul]

/-- Cancellation of $`4 \cdot b = 4 \cdot a` from $`v \cdot a + c = v \cdot b + d` when
$`v \equiv 1 (\operatorname{mod}(4))`. -/
private theorem add_eq_add_of_mod_four_eq_one {M : Type*} [AddCommMonoid M] [IsLeftCancelAdd M]
    {a b c d : M} {v : ℕ} (hv : v % 4 = 1) (h4 : 4 • b = 4 • a)
    (h : v • a + c = v • b + d) : a + c = b + d := by
  obtain ⟨q, rfl⟩ : ∃ q, v = 4 * q + 1 := ⟨v / 4, by omega⟩
  simp only [four_mul_add_nsmul, one_nsmul, h4, add_assoc] at h
  exact add_left_cancel h

/-- Cancellation of $`4 \cdot b = 4 \cdot a` from $`v \cdot a + c = v \cdot b + d` when
$`v \equiv 3 (\operatorname{mod}(4))`: adding {lean}`b` to both sides turns $`v \cdot b + b` into
$`(v + 1) \cdot a`. -/
private theorem add_eq_add_of_mod_four_eq_three {M : Type*} [AddCommMonoid M]
    [IsLeftCancelAdd M] {a b c d : M} {v : ℕ} (hv : v % 4 = 3) (h4 : 4 • b = 4 • a)
    (h : v • a + c = v • b + d) : b + c = a + d := by
  have hb : v • b + b = v • a + a := by
    rw [← succ_nsmul, ← succ_nsmul, show v + 1 = 4 * ((v + 1) / 4) by omega, mul_nsmul,
      mul_nsmul, h4]
  apply add_left_cancel (a := v • a)
  calc v • a + (b + c) = (v • a + c) + b := by abel
    _ = (v • b + b) + d := by rw [h]; abel
    _ = v • a + (a + d) := by rw [hb]; abel

/-- The last step of the odd case: if $`X^2 - m Y^2 = \varepsilon v`, then
$`x^2 = m y^2 + \varepsilon \mathcal{l} z^2` has a rational solution with $`z = 1`. Here
$`m = k - \mathcal{l}` and $`k^2 - m = \mathcal{l} v`, so this is the product of two values
$`X^2 - m Y^2` and $`k^2 - m \cdot 1^2` of the norm form of $`\mathbb{Q}(\sqrt{m})`, divided by
$`v^2`. -/
private theorem exists_brc_solution_of_sq_sub_mul_sq {k ℓ v ε X Y : ℚ} (hv : v ≠ 0)
    (hrel : k ^ 2 - (k - ℓ) = ℓ * v) (h : X ^ 2 - (k - ℓ) * Y ^ 2 = ε * v) :
    ∃ x y z : ℚ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = (k - ℓ) * y ^ 2 + ε * ℓ * z ^ 2 := by
  refine ⟨(X * k + (k - ℓ) * Y) / v, (X + Y * k) / v, 1, by simp, ?_⟩
  field_simp
  linear_combination (k ^ 2 - (k - ℓ)) * h + ε * v * hrel

/-- The case $`v \equiv 1 (\operatorname{mod}(4))` of the odd case: if $`m a^2 + v b^2 = 1`, then
$`x^2 = m y^2 + \mathcal{l} z^2` has a nonzero rational solution. -/
private theorem exists_brc_solution_of_add_eq_one {k ℓ v a b : ℚ} (hv : v ≠ 0)
    (hrel : k ^ 2 - (k - ℓ) = ℓ * v) (hab : (k - ℓ) * a ^ 2 + v * b ^ 2 = 1) :
    ∃ x y z : ℚ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = (k - ℓ) * y ^ 2 + 1 * ℓ * z ^ 2 := by
  by_cases hb : b = 0
  · refine ⟨1, a, 0, by simp, ?_⟩
    rw [hb] at hab
    linear_combination -hab
  · -- `(1/b)² - m (a/b)² = v`.
    refine exists_brc_solution_of_sq_sub_mul_sq (X := 1 / b) (Y := a / b) hv hrel ?_
    field_simp
    linear_combination -hab

/-- The case $`v \equiv 3 (\operatorname{mod}(4))` of the odd case: if $`a^2 + v b^2 = m`, then
$`x^2 = m y^2 - \mathcal{l} z^2` has a nonzero rational solution. -/
private theorem exists_brc_solution_of_add_eq_sub {k ℓ v a b : ℚ} (hv : v ≠ 0)
    (hrel : k ^ 2 - (k - ℓ) = ℓ * v) (hab : a ^ 2 + v * b ^ 2 = k - ℓ) :
    ∃ x y z : ℚ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = (k - ℓ) * y ^ 2 + -1 * ℓ * z ^ 2 := by
  by_cases hb : b = 0
  · refine ⟨a, 1, 0, by simp, ?_⟩
    rw [hb] at hab
    linear_combination hab
  · -- `(a/b)² - m (1/b)² = -v`.
    refine exists_brc_solution_of_sq_sub_mul_sq (X := a / b) (Y := 1 / b) hv hrel ?_
    field_simp
    linear_combination hab

/-- The weights of $`\langle a, \ldots, a, b\rangle`, with {lean}`v` copies of {lean}`a`, as an
{tactic}`if` on the index. -/
private theorem coe_snoc_const (a b : ℚˣ) :
    (fun i : Fin (v + 1) ↦ (Fin.snoc (α := fun _ ↦ ℚˣ) (fun _ : Fin v ↦ a) b i : ℚ)) =
      fun i : Fin (v + 1) ↦ if (i : ℕ) < v then (a : ℚ) else b := by
  funext i
  induction i using Fin.lastCases <;> simp

/-- The rational congruence of a symmetric design as an equation of isometry classes:
$`v \cdot \langle1\rangle + \langle m v\rangle = v \cdot \langle m\rangle + \langle v\rangle`, for
units $`m = k - \mathcal{l}` and {lean}`v`. -/
private theorem IsSymmetricDesign.nsmul_add_eq (h : IsSymmetricDesign inc v k ℓ) {m w : ℚˣ}
    (hm : (m : ℚ) = k - ℓ) (hw : (w : ℚ) = v) :
    v • Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ 1⟩ +
        Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ m * w⟩ =
      v • Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ m⟩ +
        Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ w⟩ := by
  rw [← RegularFormClass.mk_snoc_const, ← RegularFormClass.mk_snoc_const,
    RegularFormClass.mk_eq_mk_iff, presentedForm_eq_weightedSumSquares_coe,
    presentedForm_eq_weightedSumSquares_coe, coe_snoc_const, coe_snoc_const]
  simpa only [Units.val_one, Units.val_mul, hm, hw] using h.equivalent_weightedSumSquares

/-- *The Bruck–Ryser–Chowla theorem, odd case.* If a symmetric $`2`-$`(v, k, \mathcal{l})` design
exists and {lean}`v` is odd, then
$`x^2 = (k - \mathcal{l}) y^2 + (-1)^{(v - 1) / 2} \mathcal{l} z^2` has an integer solution with
$`x`, $`y`, $`z` not all zero. -/
theorem IsSymmetricDesign.exists_brc_solution (h : IsSymmetricDesign inc v k ℓ) (hv : Odd v) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      x ^ 2 = ((k : ℤ) - ℓ) * y ^ 2 + (-1) ^ ((v - 1) / 2) * ℓ * z ^ 2 := by
  have hℓk : ℓ < k := h.lt
  have hm0 : (k : ℚ) - ℓ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hℓk.ne')
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.lt_card; omega)
  have hrel := h.cast_sq_sub_eq
  -- The rational congruence, and `⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`, in `RegularFormClass ℚ`.
  have hcong := h.nsmul_add_eq (m := Units.mk0 _ hm0) (w := Units.mk0 _ hv0) rfl rfl
  have h4 := RegularFormClass.four_nsmul_mk_eq_of_eq_natCast (m := Units.mk0 _ hm0) (n := k - ℓ)
    (by simp [hℓk.le])
  obtain ⟨s, hvs⟩ := hv
  rw [show (v - 1) / 2 = s by omega]
  apply exists_int_sq_eq_mul_sq_add_mul_sq_of_rat
  push_cast
  rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · -- `v ≡ 1 (mod 4)`: Witt cancellation leaves `⟨1, m v⟩ ≅ ⟨m, v⟩`, so `⟨m, v⟩` represents `1`.
    obtain ⟨u, hu⟩ := (QuadraticMap.represents_iff _ _).1 <| mem_unitValueSet.1 <|
      RegularFormClass.mem_unitValueSet_of_mk_add_mk_eq <|
        add_eq_add_of_mod_four_eq_one (by omega) h4 hcong
    rw [Even.neg_one_pow ⟨t, rfl⟩]
    exact exists_brc_solution_of_add_eq_one hv0 hrel (a := u 0) (b := u 1)
      (by simpa [weightedSumSquares_apply, Fin.sum_univ_two, pow_two] using hu)
  · -- `v ≡ 3 (mod 4)`: Witt cancellation leaves `⟨m, m v⟩ ≅ ⟨1, v⟩`, so `⟨1, v⟩` represents `m`.
    obtain ⟨u, hu⟩ := (QuadraticMap.represents_iff _ _).1 <| mem_unitValueSet.1 <|
      RegularFormClass.mem_unitValueSet_of_mk_add_mk_eq <|
        add_eq_add_of_mod_four_eq_three (by omega) h4 hcong
    rw [Odd.neg_one_pow ⟨t, rfl⟩]
    exact exists_brc_solution_of_add_eq_sub hv0 hrel (a := u 0) (b := u 1)
      (by simpa [weightedSumSquares_apply, Fin.sum_univ_two, pow_two] using hu)

section BruckRyser

/-- *The Bruck–Ryser condition for $`\mathcal{l} = 1`.* If a symmetric $`2`-$`(v, k, 1)` design
exists and $`v \equiv 3 (\operatorname{mod}(4))`, then $`k - 1` is a sum of two squares. -/
theorem IsSymmetricDesign.exists_eq_sq_add_sq (h : IsSymmetricDesign inc v k 1) (hv : v % 4 = 3) :
    ∃ a b : ℕ, k - 1 = a ^ 2 + b ^ 2 := by
  have hk : 1 < k := h.lt
  obtain ⟨x, y, z, hne, hxyz⟩ := h.exists_brc_solution (Nat.odd_iff.2 (by omega))
  rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at hxyz
  have hsum : x ^ 2 + z ^ 2 = ((k : ℤ) - 1) * y ^ 2 := by linear_combination hxyz
  -- `y = 0` would force `x² + z² = 0`, so `x = z = 0`.
  have hy : y ≠ 0 := by
    rintro rfl
    exact hne ⟨by nlinarith [sq_nonneg z], rfl, by nlinarith [sq_nonneg x]⟩
  refine Nat.eq_sq_add_sq_iff_rat.2 ⟨x / y, z / y, ?_⟩
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hq : (x : ℚ) ^ 2 + (z : ℚ) ^ 2 = ((k - 1 : ℕ) : ℚ) * (y : ℚ) ^ 2 := by
    push_cast [Nat.cast_sub hk.le]
    exact_mod_cast hsum
  field_simp
  linear_combination -hq

variable [Membership P L]

/-- *The Bruck–Ryser theorem.* If a projective plane with finitely many points has order
$`q \equiv 1` or $`2 (\operatorname{mod}(4))`, then $`q` is a sum of two squares. -/
theorem exists_eq_sq_add_sq_of_projectivePlane [Finite P] [Configuration.ProjectivePlane P L]
    (hq : Configuration.ProjectivePlane.order P L % 4 = 1 ∨
      Configuration.ProjectivePlane.order P L % 4 = 2) :
    ∃ a b : ℕ, Configuration.ProjectivePlane.order P L = a ^ 2 + b ^ 2 := by
  set q := Configuration.ProjectivePlane.order P L
  have hv : (q ^ 2 + q + 1) % 4 = 3 := by
    rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod]
    rcases hq with hq | hq <;> rw [hq]
  simpa using (isSymmetricDesign_of_projectivePlane (P := P) (L := L)).exists_eq_sq_add_sq hv

/-- *There is no projective plane of order $`6`*: $`6 \equiv 2 (\operatorname{mod}(4))` is not a sum
of two squares. -/
theorem projectivePlane_order_ne_six [Finite P] [Configuration.ProjectivePlane P L] :
    Configuration.ProjectivePlane.order P L ≠ 6 := by
  intro h6
  obtain ⟨a, b, hab⟩ := exists_eq_sq_add_sq_of_projectivePlane (P := P) (L := L) (by omega)
  rw [h6] at hab
  have ha : a ≤ 2 := by nlinarith
  have hb : b ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

end BruckRyser

end TauCeti.Design
