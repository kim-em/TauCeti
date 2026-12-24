/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.QuadraticForm.StiefelWhitney.Hasse
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Stiefel–Whitney classes of Pfister forms

Let $`K` be a field in which $`2` is invertible, and write
$`\langle\langle a_1, \ldots, a_n\rangle\rangle` for the $`n`-fold Pfister form
$`\langle1, -a_1\rangle \otimes \cdots \otimes \langle1, -a_n\rangle`
({name}`TauCeti.pfisterFormClass`). This file computes its first and second Stiefel–Whitney classes
in every fold:

* $`w_1\langle\langle a\rangle\rangle = (-a)` and $`w_2\langle\langle a\rangle\rangle = 0`;
* $`w_1\langle\langle a, b\rangle\rangle = 0` and
  $`w_2\langle\langle a, b\rangle\rangle = (a) \cup (b) + (-1) \cup (-1)`;
* $`w_1` and $`w_2` vanish on every Pfister form of fold at least three.

The vanishing of $`w_1` from fold two on is the triviality of the discriminant
({name}`TauCeti.discr_pfisterFormClass`). For $`w_2`, the two-fold value comes from the general
formula {name}`TauCeti.sw2Class_add_mk_rankOne_mul`: for a form $`q` of rank $`n`,

$`w_2(q \bot \langle c\rangle \otimes q) = C(n, 2) \cdot (c) \cup (-1) + (c) \cup w_1(q) + w_1(q) \cup (-1)`,

applied to
$`\langle\langle a, b\rangle\rangle = \langle1, -a\rangle \otimes \langle\langle b\rangle\rangle`.
It is consistent with the Clifford invariant: Lam's comparison
{name (scope := "TauCeti.FieldTheory.QuadraticForm.StiefelWhitney.Clifford")}`TauCeti.brauer2EquivH2_cliffordInvariant`
in rank $`4` and trivial discriminant reads $`\iota(c(q)) = w_2(q) + (-1) \cup (-1)`, and
$`c\langle\langle a, b\rangle\rangle = [(a, b)]`.

Multiplying a Pfister form of fold at least two by a scalar does not change its $`w_2`
({forward}`TauCeti.sw2Class_mk_rankOne_mul_pfisterFormClass`, a case of
{name}`TauCeti.sw2Class_mk_rankOne_mul_of_four_dvd`). Writing
$`\langle\langle a_1, \ldots, a_n\rangle\rangle = q \bot \langle-a_1\rangle \otimes q` with
$`q = \langle\langle a_2, \ldots, a_n\rangle\rangle`, this gives
$`w_2\langle\langle a_1, \ldots, a_n\rangle\rangle = w_2(q) + w_2(q) = 0` from fold three on. So the
two-fold value and the vanishing from fold three on hold on every form similar to such a Pfister
form. In fold one scaling invariance fails:
$`w_2(\langle c\rangle \otimes \langle\langle a\rangle\rangle) = (c) \cup (-ca)` need not vanish.

## Main results

* {forward}`TauCeti.sw1Class_pfisterFormClass_one` and
  {forward}`TauCeti.sw2Class_pfisterFormClass_one`: the one-fold values.
* {forward}`TauCeti.sw1Class_pfisterFormClass`: $`w_1` vanishes from fold two on.
* {forward}`TauCeti.sw2Class_pfisterFormClass_two`:
  $`w_2\langle\langle a, b\rangle\rangle = (a) \cup (b) + (-1) \cup (-1)`.
* {forward}`TauCeti.sw2Class_pfisterFormClass_of_three_le`: $`w_2` vanishes from fold three on.
* {forward}`TauCeti.sw2Class_mk_rankOne_mul_pfisterFormClass`: scaling invariance from fold two on.

## References

* J. Milnor, _Algebraic K-theory and quadratic forms_, Invent. Math. 9 (1970), §3.
* T. Y. Lam, _Introduction to Quadratic Forms over Fields_, GSM 67 (2005), Chapter V, §3, and
  Chapter X, §1.
-/

public section

noncomputable section

namespace TauCeti

open _root_.ContinuousCohomology

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-! ### The first class -/

/-- *$`w_1\langle\langle a\rangle\rangle = (-a)`*: the first Stiefel–Whitney class of the one-fold
Pfister form $`\langle1, -a\rangle`. -/
theorem sw1Class_pfisterFormClass_one (a : Fin 1 → Kˣ) :
    sw1Class (pfisterFormClass a) = kummerClass (-(a 0)) := by
  rw [pfisterFormClass_one, sw1Class_mk, sw1_fin_two]
  simp

/-- *$`w_1` vanishes on Pfister forms of fold at least two*, because their discriminant is
trivial. -/
@[simp]
theorem sw1Class_pfisterFormClass {n : ℕ} (a : Fin n → Kˣ) (hn : 2 ≤ n) :
    sw1Class (pfisterFormClass a) = 0 := by
  rw [sw1Class_eq_kummerSquareClassEquiv_discr, discr_pfisterFormClass a hn, map_zero]

/-! ### The second class -/

/-- *$`w_2\langle\langle a\rangle\rangle = 0`*: the one-fold Pfister form $`\langle1, -a\rangle` has
trivial second class. -/
theorem sw2Class_pfisterFormClass_one (a : Fin 1 → Kˣ) : sw2Class (pfisterFormClass a) = 0 := by
  rw [pfisterFormClass_one, sw2Class_mk_binary]
  simp

/-- *$`w_2\langle\langle a, b\rangle\rangle = (a) \cup (b) + (-1) \cup (-1)`*: the second
Stiefel–Whitney class of the two-fold Pfister form $`\langle1, -a, -b, ab\rangle`. -/
theorem sw2Class_pfisterFormClass_two (a b : Kˣ) :
    sw2Class (pfisterFormClass ![a, b]) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b) +
        (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1
          (kummerClass (-1)) (kummerClass (-1)) := by
  rw [← Fin.cons_self_tail ![a, b], pfisterFormClass_cons, add_mul, one_mul,
    sw2Class_add_mk_rankOne_mul, sw1Class_pfisterFormClass_one, rank_pfisterFormClass]
  simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    pow_one, Nat.choose_self, one_smul]
  rw [← neg_one_mul a, ← neg_one_mul b]
  simp only [kummerClass_mul, map_add, LinearMap.add_apply]
  rw [trivialF2TopPairing_cup_one_one_comm _ (kummerClass (-1)) (kummerClass b)]
  set N := (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1
    (kummerClass (-1)) (kummerClass (-1))
  set A := (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass (-1))
  set B := (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass b) (kummerClass (-1))
  set C := (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass a) (kummerClass b)
  calc _ = C + N + (N + N) + (A + A) + (B + B) := by abel
    _ = _ := by simp only [ZModModule.add_self, add_zero]

/-- *Scaling a Pfister form of fold at least two does not change its second class*:
$`w_2(\langle c\rangle \otimes \langle\langle a_1, \ldots, a_n\rangle\rangle) = w_2\langle\langle a_1, \ldots, a_n\rangle\rangle`
for $`n \ge 2`. -/
@[simp]
theorem sw2Class_mk_rankOne_mul_pfisterFormClass (c : Kˣ) {n : ℕ} (a : Fin n → Kˣ)
    (hn : 2 ≤ n) :
    sw2Class (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => c⟩ * pfisterFormClass a) =
      sw2Class (pfisterFormClass a) :=
  sw2Class_mk_rankOne_mul_of_four_dvd c
    (by rw [rank_pfisterFormClass]; exact pow_dvd_pow 2 hn) (sw1Class_pfisterFormClass a hn)

/-- *$`w_2` vanishes on Pfister forms of fold at least three*: writing
$`\langle\langle a_1, \ldots, a_n\rangle\rangle = q \bot \langle-a_1\rangle \otimes q` with
$`q = \langle\langle a_2, \ldots, a_n\rangle\rangle`, scaling invariance gives
$`w_2 = w_2(q) + w_2(q) = 0`. -/
@[simp]
theorem sw2Class_pfisterFormClass_of_three_le {n : ℕ} (a : Fin n → Kˣ) (hn : 3 ≤ n) :
    sw2Class (pfisterFormClass a) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm : 2 ≤ m := by omega
  rw [← Fin.cons_self_tail a, pfisterFormClass_cons, add_mul, one_mul, sw2Class_add,
    sw2Class_mk_rankOne_mul_pfisterFormClass _ _ hm, sw1Class_pfisterFormClass _ hm, map_zero,
    LinearMap.zero_apply, add_zero, ZModModule.add_self]

end TauCeti
