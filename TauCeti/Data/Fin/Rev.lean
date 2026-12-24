/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# Reversal on {name}`Fin`

On {lean}`Fin 2` the reversal {name}`Fin.rev` exchanges the two elements, so every index is either a
given index or its reverse: {forward}`Fin.fin_two_eq_or_eq_rev`. This is how the two branches of an
edge of a graph, indexed by {lean}`Fin 2`, are told apart.

On {forward_lean}`Fin (n + 1)` the reversal is $`j \mapsto n - j`, so a condition on the indices
$`j` and $`n - j` can be restated over the natural numbers $`m \le n` with $`m = n - j`:
{forward}`Fin.forall_imp_sub_iff_forall_le`.

Cast into an additive commutative group with one, the reversal of
{forward_lean (ns := Fin)}`(i : Fin n)` is $`n - 1 - i`: {forward}`Fin.natCast_val_rev`.

The transposition of an index $`a` and its reverse commutes with the reversal:
{forward}`Fin.rev_swap_rev_apply`.

The reversal of {forward_lean}`Fin (p + q)` exchanges its two blocks, each reversed:
{forward}`Fin.rev_castAdd_eq_cast_natAdd`, {forward}`Fin.rev_natAdd_eq_cast_castAdd`. On values,
{forward_lean (ns := Fin)}`rev k` is at least $`q` exactly when $`k` is less than $`p`
({forward}`Fin.le_val_rev_iff`), and less than $`q` exactly when $`k` is at least $`p`
({forward}`Fin.val_rev_lt_iff`).

{forward}`Fin.neg_one_pow_rev_add_rev_add_one` shows that reversing both indices preserves the sign
$`(-1)^{i + j + 1}`. This is the parity identity used by signed graph automorphisms.
{forward}`Fin.neg_one_pow_val_rev_mul` compares the signs $`(-1)^j` and $`(-1)^{n - j}` with the
reversal signs $`(-1)^{\binom{n}{2}}` and {forward_lean}`(-1) ^ (n + 1).choose 2`, as needed to
commute a reversal of vertices with a simplicial differential.

{forward}`Fin.eq_of_eq_rev_of_eq_rev` records that {name}`Fin.rev` has at most one fixed point in
{forward_lean}`Fin n`, {forward}`Fin.ne_rev_of_even` rules out fixed points in {forward_lean}`Fin n`
when $`n` is even, and {forward}`Fin.rev_mid` and {forward}`Fin.rev_eq_self_iff_eq_mid` characterize
the unique fixed point in {forward_lean}`Fin (2 * ϱ + 1)`.

Reading a tuple reversed, through a map $`f`, turns the update of an entry $`k` into the update of
the entry {forward_lean (ns := Fin)}`rev k`: {forward}`Fin.comp_update_comp_rev`.
-/

public section

namespace Fin

/-- An index of {lean}`Fin 2` is either a given index or its reverse. -/
theorem fin_two_eq_or_eq_rev (i j : Fin 2) : j = i ∨ j = i.rev := by
  revert i j
  decide

/-- Reindex a condition on the indices {forward_lean}`(j : Fin (n + 1))` and their reversals
$`n - j` by the natural numbers $`m = n - j \le n`. -/
theorem forall_imp_sub_iff_forall_le {n : ℕ} {p q : ℕ → Prop} :
    (∀ j : Fin (n + 1), p j → q (n - j)) ↔ ∀ m ≤ n, p (n - m) → q m := by
  refine ⟨fun h m hm hp ↦ ?_, fun h j hp ↦ h _ (Nat.sub_le n j) ?_⟩
  · simpa [Nat.sub_sub_self hm] using h ⟨n - m, by omega⟩ hp
  · rwa [Nat.sub_sub_self (Nat.lt_succ_iff.1 j.isLt)]

/-- Cast to an additive commutative group with one, the reversal of {lean}`i : Fin n` is
$`n - 1 - i`, without the truncated subtraction of {name}`Fin.val_rev`. -/
theorem natCast_val_rev {R : Type*} [AddCommGroupWithOne R] {n : ℕ} (i : Fin n) :
    ((i.rev : ℕ) : R) = n - 1 - i := by
  rw [Fin.val_rev, Nat.cast_sub i.isLt]
  push_cast
  abel

/-- An index is at most its reversal exactly when it lies in the first $`(n + 1) / 2` indices,
including the middle index when {lean}`n` is odd. -/
theorem le_rev_iff_val_lt {n : ℕ} (i : Fin n) : i ≤ i.rev ↔ (i : ℕ) < (n + 1) / 2 := by
  simp only [le_iff_val_le_val, val_rev]
  omega

/-- The transposition of {lean}`a` and {lean}`rev a` commutes with {name}`rev`. -/
theorem rev_swap_rev_apply {n : ℕ} (a i : Fin n) :
    (Equiv.swap a a.rev i).rev = Equiv.swap a a.rev i.rev := by
  rw [rev_injective.map_swap, rev_rev, Equiv.swap_comm]

/-- Reversing both indices of a pair in {lean}`Fin n` preserves the parity of their sum, so the sign
$`(-1)^{i + j + 1}` attached to a root $`\varepsilon_i - \varepsilon_j` is unchanged by the
reversal. -/
theorem neg_one_pow_rev_add_rev_add_one {M : Type*} [Monoid M] [HasDistribNeg M] {n : ℕ}
    (i j : Fin n) :
    (-1 : M) ^ ((j.rev : ℕ) + (i.rev : ℕ) + 1) = (-1) ^ ((i : ℕ) + (j : ℕ) + 1) :=
  neg_one_pow_congr (by simp only [Nat.even_iff, Fin.val_rev]; omega)

/-- The sign $`(-1)^j` of the coface {lean}`j` of $`n + 1` vertices, times the sign of the reversal
of $`n + 1` vertices, is the sign of the coface {lean}`rev j` times the sign of the reversal of
{lean}`n` vertices. -/
theorem neg_one_pow_val_rev_mul {M : Type*} [Monoid M] [HasDistribNeg M] {n : ℕ}
    (j : Fin (n + 1)) :
    (-1 : M) ^ (j.rev : ℕ) * (-1) ^ n.choose 2 = (-1) ^ (n + 1).choose 2 * (-1) ^ (j : ℕ) := by
  rw [← pow_add, ← pow_add, Nat.choose_succ_succ', Nat.choose_one_right]
  exact neg_one_pow_congr (by
    have := j.isLt
    simp only [Nat.reduceAdd, Nat.even_iff, Fin.val_rev]
    omega)

/-- Reversed, the first {lean}`p` indices of {lean}`Fin (p + q)` are the last {lean}`p` indices of
{lean}`Fin (q + p)`, each reversed. -/
theorem rev_castAdd_eq_cast_natAdd {p q : ℕ} (i : Fin p) :
    (castAdd q i).rev = Fin.cast (Nat.add_comm q p) (natAdd q i.rev) := by
  ext
  simp only [val_rev, val_castAdd, val_cast, val_natAdd]
  omega

/-- Reversed, the last {lean}`q` indices of {lean}`Fin (p + q)` are the first {lean}`q` indices of
{lean}`Fin (q + p)`, each reversed. -/
theorem rev_natAdd_eq_cast_castAdd {p q : ℕ} (j : Fin q) :
    (natAdd p j).rev = Fin.cast (Nat.add_comm q p) (castAdd p j.rev) := by
  ext
  simp only [val_rev, val_natAdd, val_cast, val_castAdd]
  omega

/-- Reversal sends the first {lean}`p` indices of {lean}`Fin (p + q)` to its last {lean}`p` indices:
{lean}`rev k` is at least {lean}`q` exactly when {lean}`k` is less than {lean}`p`. -/
theorem le_val_rev_iff {p q : ℕ} (k : Fin (p + q)) : q ≤ (k.rev : ℕ) ↔ (k : ℕ) < p := by
  rw [val_rev]
  omega

/-- Reversal sends the last {lean}`q` indices of {lean}`Fin (p + q)` to its first {lean}`q` indices:
{lean}`rev k` is less than {lean}`q` exactly when {lean}`k` is at least {lean}`p`. -/
theorem val_rev_lt_iff {p q : ℕ} (k : Fin (p + q)) : (k.rev : ℕ) < q ↔ p ≤ (k : ℕ) := by
  rw [val_rev]
  omega

/-- At most one index in {lean}`Fin n` is fixed by {name}`Fin.rev`. -/
theorem eq_of_eq_rev_of_eq_rev {n : ℕ} {a b : Fin n} (ha : a = a.rev) (hb : b = b.rev) :
    a = b :=
  Fin.ext (by grind)

/-- On an even-sized index set, reversal exchanges even and odd indices. -/
theorem even_val_rev_iff_of_even {n : ℕ} (i : Fin n) (hn : Even n) :
    Even i.rev.val ↔ ¬ Even i.val := by
  have hi := i.isLt
  simp only [Nat.even_iff, val_rev] at hn ⊢
  omega

/-- When {lean}`n` is even, reversal fixes no index of {lean}`Fin n`. -/
theorem ne_rev_of_even {n : ℕ} (p : Fin n) (hn : Even n) : p ≠ p.rev := by
  intro heq
  have hval : p.val = n - (p.val + 1) := (congrArg Fin.val heq).trans (Fin.val_rev p)
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  omega

/-- Reading a tuple reversed through a map {lean}`f` turns the update of the entry {lean}`k` into
the update of the entry {lean}`rev k`. -/
theorem comp_update_comp_rev {α β : Sort*} {n : ℕ} [DecidableEq (Fin n)] (f : α → β)
    (c : Fin n → α) (k : Fin n) (z : α) :
    (fun l => f (Function.update c k z l.rev)) =
      Function.update (fun l => f (c l.rev)) k.rev (f z) := by
  funext l
  simp only [Function.update_apply, rev_eq_iff, apply_ite f]

/-- The middle index {lean}`ϱ` of {lean}`Fin (2 * ϱ + 1)` is fixed by reversal. -/
@[simp] theorem rev_mid {ϱ : ℕ} : (⟨ϱ, by omega⟩ : Fin (2 * ϱ + 1)).rev = ⟨ϱ, by omega⟩ :=
  Fin.ext (by simp [Fin.val_rev]; omega)

/-- On an odd-sized index set {lean}`Fin (2 * ϱ + 1)`, reversal fixes an index if and only if it is
the middle index {lean}`ϱ`. -/
theorem rev_eq_self_iff_eq_mid {ϱ : ℕ} (b : Fin (2 * ϱ + 1)) :
    b.rev = b ↔ b = ⟨ϱ, by omega⟩ :=
  ⟨fun h ↦ eq_of_eq_rev_of_eq_rev h.symm rev_mid.symm, fun h ↦ by rw [h, rev_mid]⟩

end Fin
