/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
import Mathlib.Algebra.Ring.Int.Defs
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.KnotTheory.Grid.CyclicInterval.Subdivision
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclic rotation, reversal, and positions for cyclic intervals

This file records how the clockwise cyclic intervals {name}`TauCeti.Grid.cIoo` and
{name}`TauCeti.Grid.cIco` on {forward_lean}`Fin n` behave under orientation reversal
({name}`Fin.rev`) and cyclic rotation ({forward_lean}`finRotate n` and its powers), including
shifted-arc crossing counts, adjacent-endpoint / singleton-arc lemmas, and the clockwise position
{forward}`TauCeti.Grid.cyclicPosition` measured from a basepoint.

## Main definitions

* {forward}`TauCeti.Grid.cyclicPosition`: the position of a point on the cycle read clockwise from
  the successor of a basepoint.

## Main results

* {forward}`TauCeti.Grid.cIoo_image_rev`: reversing a clockwise open arc by {name}`Fin.rev` gives
  the clockwise open arc with reversed, exchanged endpoints.
* {forward}`TauCeti.Grid.mem_cIoo_finRotate_finRotate`,
  {forward}`TauCeti.Grid.mem_cIco_finRotate_finRotate`: the cyclic permutation
  {forward_lean}`finRotate n` preserves the open and half-open arcs, as do its powers
  ({forward}`TauCeti.Grid.mem_cIoo_finRotate_pow_finRotate_pow`,
  {forward}`TauCeti.Grid.mem_cIco_finRotate_pow_finRotate_pow`).
* {forward}`TauCeti.Grid.mem_cIoo_finRotate_rev`,
  {forward}`TauCeti.Grid.rev_mem_cIco_finRotate_rev`: the half-turn
  {forward_lean}`fun x : Fin n ↦ finRotate n x.rev` of the grid points reverses the open arcs of
  points, and acts on the half-open arcs of squares as {name}`Fin.rev`.
* {forward}`TauCeti.Grid.mem_cIco_finRotate_iff_mem_insert_cIoo`: the half-open arc between cyclic
  successors is the open arc with its terminal endpoint restored.
* {forward}`TauCeti.Grid.ite_mem_cIco_finRotate_sub_ite_mem_cIco_finRotate`: moving from $`p` to
  $`q` enters the arc from {forward_lean}`finRotate n α` to {forward_lean}`finRotate n β` when
  passing $`\alpha` and leaves it when passing $`\beta`.
* {forward}`TauCeti.Grid.ite_mem_cIco_finRotate_eq`: the arc from {forward_lean}`finRotate n α` to
  {forward_lean}`finRotate n β` is the complement of $`\alpha` and of the open arc from $`\beta` to
  $`\alpha`.
* {forward}`TauCeti.Grid.ite_mem_cIco_finRotate_sub_ite_mem_cIco`,
  {forward}`TauCeti.Grid.ite_mem_cIco_finRotate_add_ite_mem_cIco`: a step from $`s` to its cyclic
  successor enters a half-open arc at its initial endpoint and leaves it at its terminal endpoint,
  and the two indicators of the step add up to twice that of the open arc plus those of the
  endpoints.
* {forward}`TauCeti.Grid.ite_mem_cIco_finRotate_sub_one_add_two_mul_eq`: the crossing count for a
  shifted arc after cutting a half-open arc at an interior point.
* {forward}`TauCeti.Grid.finRotate_ne_self`: on a cycle of length at least two, the cyclic successor
  has no fixed point.
* {forward}`TauCeti.Grid.cIoo_finRotate_eq_empty`, {forward}`TauCeti.Grid.cIco_eq_singleton_iff`:
  the arcs from a point to its cyclic successor are empty and a single point, and these are the only
  one-point half-open arcs; {forward}`TauCeti.Grid.cIoo_castSucc_succ` is the
  case of {forward_lean}`(r : Fin n).castSucc` and {forward_lean}`(r : Fin n).succ`.
* {forward}`TauCeti.Grid.ne_finRotate_of_mem_cIoo`: an open arc containing a point does not end at
  the cyclic successor of its initial endpoint.
* {forward}`TauCeti.Grid.notMem_cIco_finRotate_left`: a point is never in the half-open arc starting
  at its own cyclic successor.
* {forward}`TauCeti.Grid.self_mem_cIco_finRotate`: a point always lies in a nondegenerate half-open
  arc ending at its own cyclic successor.
* {forward}`TauCeti.Grid.notMem_cIco_of_mem_cIoo_finRotate`: a point and its cyclic successor both
  miss the half-open arc ending strictly before the successor.
* {forward}`TauCeti.Grid.cyclicPosition_lt_of_notMem_cIco`: two distinct points whose half-open arc
  avoids the basepoint come in increasing order of cyclic position.
-/

public section

namespace TauCeti

namespace Grid

variable {n : ℕ}

/-- A clockwise open cyclic interval reversed by {name}`Fin.rev` is the clockwise open cyclic
interval with the two endpoints reversed and exchanged.

Coordinate reversal reverses the cyclic order, so it turns the clockwise arc from {lean}`a` to
{lean}`b` into the clockwise arc from $`b^o` to $`a^o`. -/
theorem cIoo_image_rev (a b : Fin n) : (cIoo a b).image Fin.rev = cIoo b.rev a.rev := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_cIoo] at hx ⊢
    obtain ⟨hne, hc⟩ := hx
    refine ⟨fun h => hne (Fin.rev_injective h).symm, ?_⟩
    have ha := a.isLt; have hb := b.isLt; have hx' := x.isLt
    simp only [Fin.val_rev]
    split_ifs at hc ⊢ <;> omega
  · intro hy
    refine ⟨Fin.rev y, ?_, Fin.rev_rev y⟩
    rw [mem_cIoo] at hy ⊢
    obtain ⟨hne, hc⟩ := hy
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    have ha := a.isLt; have hb := b.isLt; have hy' := y.isLt
    simp only [Fin.val_rev] at hc ⊢
    split_ifs at hc ⊢ <;> omega

/-- Membership in a clockwise open arc with both endpoints and the queried point reversed by
{name}`Fin.rev`. Since coordinate reversal reverses the cyclic order, the reversed point lies in the
reversed arc exactly when the original point lies in the opposite arc. -/
theorem mem_cIoo_rev_rev (a b x : Fin n) :
    x.rev ∈ cIoo a.rev b.rev ↔ x ∈ cIoo b a := by
  rw [← cIoo_image_rev b a, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← Fin.rev_injective hyx]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The cyclic permutation {lean}`finRotate n` preserves and reflects membership in open cyclic
intervals. -/
theorem mem_cIoo_finRotate_finRotate (a b x : Fin n) :
    finRotate n x ∈ cIoo (finRotate n a) (finRotate n b) ↔ x ∈ cIoo a b := by
  cases n with
  | zero => exact x.elim0
  | succ n =>
    rw [mem_cIoo, mem_cIoo, (finRotate _).injective.ne_iff]
    simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
    have := a.isLt; have := b.isLt; have := x.isLt
    split_ifs <;> omega

/-- The cyclic permutation {lean}`finRotate n` preserves and reflects membership in half-open cyclic
intervals. -/
theorem mem_cIco_finRotate_finRotate (a b x : Fin n) :
    finRotate n x ∈ cIco (finRotate n a) (finRotate n b) ↔ x ∈ cIco a b := by
  by_cases hab : a = b
  · subst b
    simp
  · rw [cIco_of_ne ((finRotate n).injective.ne hab), cIco_of_ne hab,
      Finset.mem_insert, Finset.mem_insert, (finRotate n).injective.eq_iff,
      mem_cIoo_finRotate_finRotate]

/-- The half-turn {lean}`fun x : Fin n ↦ finRotate n x.rev` of the cycle, which is negation
modulo {lean}`n`, reverses the cyclic order: it carries the clockwise open arc from {lean}`a` to
{lean}`b` onto the clockwise open arc between the images of {lean}`b` and {lean}`a`. -/
theorem mem_cIoo_finRotate_rev (a b x : Fin n) :
    finRotate n x.rev ∈ cIoo (finRotate n b.rev) (finRotate n a.rev) ↔ x ∈ cIoo a b := by
  rw [mem_cIoo_finRotate_finRotate, mem_cIoo_rev_rev]

/-- On squares named by their lower-left grid points, the half-turn
{lean}`fun x : Fin n ↦ finRotate n x.rev` of the grid points acts as {name}`Fin.rev`: it carries
the clockwise half-open arc of squares from {lean}`a` to {lean}`b` onto the one between the images
of {lean}`b` and {lean}`a` under the half-turn of the grid points. -/
theorem rev_mem_cIco_finRotate_rev (a b x : Fin n) :
    x.rev ∈ cIco (finRotate n b.rev) (finRotate n a.rev) ↔ x ∈ cIco a b := by
  cases n with
  | zero => exact x.elim0
  | succ n =>
    have := a.isLt; have := b.isLt; have := x.isLt
    simp only [mem_cIco, ne_eq, coe_finRotate, Fin.ext_iff, Fin.val_last, Fin.val_rev,
      Nat.succ_eq_add_one]
    split_ifs <;>
      (try simp only [not_false_eq_true, not_true_eq_false, true_and, false_and, false_iff]) <;>
      omega

/-- Powers of the cyclic permutation {lean}`finRotate n` preserve and reflect membership in open
cyclic intervals. -/
theorem mem_cIoo_finRotate_pow_finRotate_pow (k : ℕ) (a b x : Fin n) :
    (finRotate n ^ k) x ∈ cIoo ((finRotate n ^ k) a) ((finRotate n ^ k) b) ↔ x ∈ cIoo a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      mem_cIoo_finRotate_finRotate, ih]

/-- Powers of the cyclic permutation {lean}`finRotate n` preserve and reflect membership in
half-open cyclic intervals. -/
theorem mem_cIco_finRotate_pow_finRotate_pow (k : ℕ) (a b x : Fin n) :
    (finRotate n ^ k) x ∈ cIco ((finRotate n ^ k) a) ((finRotate n ^ k) b) ↔ x ∈ cIco a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      mem_cIco_finRotate_finRotate, ih]

/-- Replacing a point by its cyclic successor preserves membership in a half-open cyclic interval
when the successor is not an endpoint. -/
theorem mem_cIco_finRotate_iff_of_ne {a b c : Fin n}
    (ha : a ≠ finRotate n c) (hb : b ≠ finRotate n c) :
    finRotate n c ∈ cIco a b ↔ c ∈ cIco a b := by
  cases n with
  | zero => exact c.elim0
  | succ n =>
    rw [mem_cIco, mem_cIco]
    have ha' := a.isLt
    have hb' := b.isLt
    have haVal : a.val ≠ (finRotate (n + 1) c).val := fun h => ha (Fin.ext h)
    have hbVal : b.val ≠ (finRotate (n + 1) c).val := fun h => hb (Fin.ext h)
    by_cases hlast : c = Fin.last n
    · have hrot : (finRotate (n + 1) c).val = 0 := by simp [hlast]
      have hlastVal : c.val = n := by simp [hlast]
      rw [hrot] at haVal hbVal ⊢
      split_ifs <;> omega
    · have hrot : (finRotate (n + 1) c).val = c.val + 1 :=
        coe_finRotate_of_ne_last hlast
      rw [hrot] at haVal hbVal ⊢
      split_ifs <;> omega

/-- The value of the cyclic successor, split into the wrapping and the non-wrapping case. -/
theorem val_finRotate_cases {m : ℕ} (i : Fin (m + 1)) :
    (i.val = m ∧ (finRotate (m + 1) i).val = 0) ∨
      (i.val < m ∧ (finRotate (m + 1) i).val = i.val + 1) := by
  rw [coe_finRotate]
  have := i.isLt
  split_ifs with h
  · exact Or.inl ⟨by simpa [Fin.ext_iff] using h, rfl⟩
  · exact Or.inr ⟨by rw [Fin.ext_iff, Fin.val_last] at h; omega, rfl⟩

/-- Between distinct endpoints, the half-open cyclic interval between the cyclic successors of
{lean}`a` and {lean}`b` is the open interval from {lean}`a` to {lean}`b` with its terminal endpoint
{lean}`b` restored. On a grid, with {lean}`a` and {lean}`b` naming rows of squares, these are the
lines $`a + 1, \ldots, b`. -/
theorem mem_cIco_finRotate_iff_mem_insert_cIoo {a b x : Fin n} (h : a ≠ b) :
    x ∈ cIco (finRotate n a) (finRotate n b) ↔ x ∈ insert b (cIoo a b) := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    have ha := val_finRotate_cases a
    have hb := val_finRotate_cases b
    have := x.isLt
    simp only [Finset.mem_insert, mem_cIco, mem_cIoo, ne_eq, Fin.ext_iff] at h ⊢
    split_ifs <;> omega

/-- *Crossing count for a shifted arc.* Going from {lean}`p` to {lean}`q` enters the half-open arc
from {lean}`finRotate n α` to {lean}`finRotate n β` once if the arc from {lean}`p` to {lean}`q`
passes {lean}`α`, and leaves it once if it passes {lean}`β`. On a grid, with {lean}`α` and {lean}`β`
naming rows of squares and {lean}`p`, {lean}`q` horizontal grid lines, the shifted arc is the band
of lines $`\alpha + 1, \ldots, \beta` strictly above the centre of square row {lean}`α` and below
the centre of square row {lean}`β`. -/
theorem ite_mem_cIco_finRotate_sub_ite_mem_cIco_finRotate {p q α β : Fin n} :
    ((if q ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0 : ℤ) -
        if p ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0) =
      (if α ∈ cIco p q then 1 else 0 : ℤ) - if β ∈ cIco p q then 1 else 0 := by
  cases n with
  | zero => exact p.elim0
  | succ m =>
    have hα := val_finRotate_cases α
    have hβ := val_finRotate_cases β
    simp only [mem_cIco, ne_eq, Fin.ext_iff, ite_prop_iff_or]
    have := p.isLt
    have := q.isLt
    split_ifs <;> omega

/-- For distinct {lean}`α` and {lean}`β`, a point {lean}`s` lies on the half-open arc from
{lean}`finRotate n α` to {lean}`finRotate n β` unless it is {lean}`α` or lies strictly between
{lean}`β` and {lean}`α`. On a grid, with {lean}`α` and {lean}`β` naming rows of squares, the band of
lines $`\alpha + 1, \ldots, \beta` is the complement of the lines $`\beta + 1, \ldots, \alpha`. -/
theorem ite_mem_cIco_finRotate_eq {s α β : Fin n} (hαβ : α ≠ β) :
    (if s ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0 : ℤ) =
      1 - (if α = s then 1 else 0) - if s ∈ cIoo β α then 1 else 0 := by
  have hband := mem_cIco_finRotate_iff_mem_insert_cIoo (x := s) hαβ
  have hαα : α ∉ cIoo β α := right_notMem_cIoo β α
  have hα : α ∉ insert β (cIoo α β) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hαβ, left_notMem_cIoo α β⟩
  by_cases hsα : α = s
  · subst hsα
    simp only [mt hband.mp hα, hαα, ite_true, ite_false]
    omega
  by_cases hs : s ∈ cIoo β α
  · have hs' : s ∉ insert β (cIoo α β) := by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact left_notMem_cIoo _ _ hs
      · exact Finset.disjoint_left.mp (disjoint_cIoo_swap α β) h hs
    simp only [mt hband.mp hs', hsα, hs, ite_true, ite_false]
    omega
  · have hs' : s ∈ insert β (cIoo α β) := by
      rcases (not_mem_cIoo_iff hαβ.symm).mp hs with h | h | h
      · exact h ▸ Finset.mem_insert_self _ _
      · exact absurd h.symm hsα
      · exact Finset.mem_insert_of_mem h
    simp only [hband.mpr hs', hsα, hs, ite_true, ite_false]
    omega

/-- *Stepping across a half-open arc.* For distinct endpoints, moving from {lean}`s` to its cyclic
successor enters the half-open arc from {lean}`a` to {lean}`b` exactly when the successor is
{lean}`a`, and leaves it exactly when the successor is {lean}`b`; for $`a = b` the arc is empty and
both sides vanish. On a grid, with {lean}`a` and {lean}`b` naming rows of squares and {lean}`s` a
row of squares, the step is the horizontal grid line between the rows {lean}`s` and
{lean}`finRotate n s`. -/
theorem ite_mem_cIco_finRotate_sub_ite_mem_cIco (a b s : Fin n) :
    ((if finRotate n s ∈ cIco a b then 1 else 0 : ℤ) - if s ∈ cIco a b then 1 else 0) =
      (if finRotate n s = a then 1 else 0 : ℤ) - if finRotate n s = b then 1 else 0 := by
  cases n with
  | zero => exact s.elim0
  | succ m =>
    have hs := val_finRotate_cases s
    have := a.isLt
    have := b.isLt
    simp only [mem_cIco, ne_eq, Fin.ext_iff, ite_prop_iff_or]
    split_ifs <;> omega

/-- *The two sides of a step across a half-open arc.* For distinct endpoints, a row of squares
{lean}`s` and its cyclic successor both lie on the half-open arc from {lean}`a` to {lean}`b` when
the successor lies on the open arc, exactly one of them does when the successor is an endpoint, and
neither does otherwise. On a grid this counts the squares of a band of rows meeting a horizontal
grid line. -/
theorem ite_mem_cIco_finRotate_add_ite_mem_cIco {a b : Fin n} (hab : a ≠ b) (s : Fin n) :
    ((if finRotate n s ∈ cIco a b then 1 else 0 : ℤ) + if s ∈ cIco a b then 1 else 0) =
      2 * (if finRotate n s ∈ cIoo a b then 1 else 0 : ℤ) + (if finRotate n s = a then 1 else 0) +
        if finRotate n s = b then 1 else 0 := by
  cases n with
  | zero => exact s.elim0
  | succ m =>
    have hs := val_finRotate_cases s
    have := a.isLt
    have := b.isLt
    simp only [mem_cIco, mem_cIoo, ne_eq, Fin.ext_iff, ite_prop_iff_or] at hab ⊢
    split_ifs <;> omega

/-- *Cutting a half-open arc at an interior point.* Let {lean}`s` lie on the half-open arc from
{lean}`B` to {lean}`T` and let $`\alpha \ne \beta`. The crossing count of {lean}`T` for the arc from
{lean}`finRotate n α` to {lean}`finRotate n β`, corrected by the positions of {lean}`α` and
{lean}`β` relative to the cut at {lean}`s`, vanishes unless {lean}`s` lies strictly between
{lean}`β` and {lean}`α`. On a grid this is the bookkeeping of a pentagon at the replaced grid line:
its terminal side runs from row {lean}`B` up to row {lean}`T` through the turn row {lean}`s`, and
{lean}`α`, {lean}`β` are the square rows of two markings next to the line. The total also vanishes
when {lean}`α` and {lean}`β` lie in the two bigons below and above the turn of a column commutation.
-/
theorem ite_mem_cIco_finRotate_sub_one_add_two_mul_eq {B T s α β : Fin n} (hs : s ∈ cIco B T)
    (hαβ : α ≠ β) :
    (if T ∈ cIco (finRotate n α) (finRotate n β) then 1 else -1 : ℤ) - 1 +
      2 * ((if β ∈ cIco B T then 1 else 0) - (if α ∈ cIoo s T then 1 else 0) -
        (if β ∈ cIco B s then 1 else 0)) =
      -2 * if s ∈ cIoo β α then 1 else 0 := by
  have hsT : s ≠ T := fun h => right_notMem_cIco B T (h ▸ hs)
  have hcross :=
    ite_mem_cIco_finRotate_sub_ite_mem_cIco_finRotate (p := s) (q := T) (α := α) (β := β)
  have hline := ite_mem_cIco_finRotate_eq (s := s) hαβ
  have hα₁ := congrArg (Nat.cast : ℕ → ℤ) (ite_mem_cIco_eq_add_add (left_mem_cIco hsT) α)
  have hβ₁ := congrArg (Nat.cast : ℕ → ℤ) (ite_mem_cIco_eq_add_add (left_mem_cIco hsT) β)
  have hβ₂ := congrArg (Nat.cast : ℕ → ℤ) (ite_mem_cIco_eq_add_add hs β)
  simp only [cIco_self, Finset.notMem_empty, ite_false, Nat.cast_add, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, zero_add] at hα₁ hβ₁ hβ₂
  have hT : (if T ∈ cIco (finRotate n α) (finRotate n β) then 1 else -1 : ℤ) =
      2 * (if T ∈ cIco (finRotate n α) (finRotate n β) then 1 else 0) - 1 := by
    split_ifs <;> omega
  rw [hT]
  omega

/-- On a cycle of length at least two, no point is fixed by the cyclic successor
{lean}`finRotate n`. -/
theorem finRotate_ne_self (hn : 1 < n) (a : Fin n) : finRotate n a ≠ a := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    rw [Ne, Fin.ext_iff, coe_finRotate]
    have := a.isLt
    split_ifs with h <;> simp only [Fin.ext_iff, Fin.val_last] at h <;> omega

/-- The open cyclic interval from a point to its cyclic successor is empty. -/
theorem cIoo_finRotate_eq_empty (a : Fin n) : cIoo a (finRotate n a) = ∅ := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    ext x
    simp only [mem_cIoo, ne_eq, Finset.notMem_empty, iff_false, not_and]
    intro _
    have := a.isLt; have := x.isLt
    rw [coe_finRotate]
    split_ifs with h₁ h₂ <;> simp only [Fin.ext_iff, Fin.val_last] at h₁ <;> omega

/-- An open cyclic interval containing a point does not end at the cyclic successor of its
initial endpoint. -/
theorem ne_finRotate_of_mem_cIoo {a b x : Fin n} (h : x ∈ cIoo a b) : b ≠ finRotate n a := by
  rintro rfl
  rw [cIoo_finRotate_eq_empty] at h
  exact Finset.notMem_empty x h

/-- The open cyclic interval between consecutive rows {lean}`r.castSucc` and {lean}`r.succ` of a
grid with one more row is empty. -/
theorem cIoo_castSucc_succ (r : Fin n) : cIoo r.castSucc r.succ = ∅ := by
  rw [← Fin.finRotate_castSucc, cIoo_finRotate_eq_empty]

/-- Moving from a point {lean}`x` to its cyclic successor does not cross the endpoints of an open
cyclic interval that starts away from {lean}`x` and ends away from its successor. -/
theorem finRotate_mem_cIoo_iff {a b x : Fin n} (ha : a ≠ x) (hb : b ≠ finRotate n x) :
    finRotate n x ∈ cIoo a b ↔ x ∈ cIoo a b := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    have hx := val_finRotate_cases x
    simp only [mem_cIoo, ne_eq, Fin.ext_iff] at ha hb ⊢
    have := a.isLt; have := b.isLt
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hb ⊢ <;> split_ifs <;> omega

/-- The open cyclic interval from the cyclic successor of {lean}`a` back to {lean}`a` contains every
point except these two. -/
theorem mem_cIoo_finRotate_left_iff {a x : Fin n} :
    x ∈ cIoo (finRotate n a) a ↔ x ≠ a ∧ x ≠ finRotate n a := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    have ha := val_finRotate_cases a
    have := a.isLt; have := x.isLt
    simp only [mem_cIoo, ne_eq, Fin.ext_iff]
    rcases ha with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> split_ifs <;> omega

/-- A half-open cyclic interval is a single point exactly when that point is its initial endpoint
and its terminal endpoint is the distinct cyclic successor of that point. -/
theorem cIco_eq_singleton_iff {a b c : Fin n} :
    cIco a b = {c} ↔ a = c ∧ b = finRotate n c ∧ a ≠ b := by
  constructor
  · intro h
    have hab : a ≠ b := by
      rintro rfl
      simp at h
      exact (Finset.singleton_nonempty c).ne_empty h.symm
    have hac : a = c := Finset.mem_singleton.mp (h ▸ left_mem_cIco hab)
    subst c
    refine ⟨rfl, ?_, hab⟩
    have hcard := congrArg Finset.card h
    simp only [card_cIco, Finset.card_singleton, hab, ↓reduceIte] at hcard
    cases n with
    | zero => exact a.elim0
    | succ n =>
      have := a.isLt; have := b.isLt
      rw [Fin.ext_iff, coe_finRotate]
      by_cases hlast : a = Fin.last n
      · simp only [hlast, ↓reduceIte] at hcard ⊢
        simp only [Fin.val_last] at hcard ⊢
        split_ifs at hcard <;> omega
      · simp only [hlast, ↓reduceIte]
        rw [Fin.ext_iff, Fin.val_last] at hlast
        split_ifs at hcard <;> omega
  · rintro ⟨rfl, rfl, hab⟩
    rw [cIco_of_ne hab, cIoo_finRotate_eq_empty]
    rfl

/-- A point is never in the half-open cyclic interval starting at its own successor. Going clockwise
from $`c + 1`, the point {lean}`c` is the last point reached — only after a full cycle. The
half-open arc $`\operatorname{cIco}(c + 1, r)` stops before {lean}`r`, hence before completing the
cycle, so it never reaches {lean}`c`. Stated with $`c + 1` rather than {lean}`finRotate n c` so the
left-hand side is already in simp normal form ({name}`finRotate_apply` would otherwise rewrite it).
The {lean}`NeZero n` instance needed for $`c + 1` is supplied locally from {lean}`c` itself (as in
{name}`finRotate_apply`), so no typeclass hypothesis is required. -/
@[simp high]
theorem notMem_cIco_finRotate_left (c r : Fin n) :
    haveI := c.neZero; c ∉ cIco (c + 1) r := by
  match n with
  | 0 => exact c.elim0
  | n + 1 =>
    have h : c + 1 = finRotate (n + 1) c := (finRotate_apply c).symm
    rw [h, mem_cIco]
    rintro ⟨hne, hmem⟩
    have hc := c.isLt
    have hr := r.isLt
    have hne' : (finRotate (n + 1) c).val ≠ r.val := fun h => hne (Fin.ext h)
    by_cases hlast : c = Fin.last n
    · -- `c` is last: `finRotate` wraps to 0
      have hrot : (finRotate (n + 1) c).val = 0 := by
        rw [coe_finRotate]
        simp [hlast]
      have hcval : c.val = n := by simp [hlast]
      rw [hrot] at hmem hne'
      split_ifs at hmem with h <;> omega
    · -- `c` is not last: `finRotate` increments by 1
      have hrot : (finRotate (n + 1) c).val = c.val + 1 :=
        coe_finRotate_of_ne_last hlast
      rw [hrot] at hmem hne'
      split_ifs at hmem with h <;> omega

/-- A point lies in every nondegenerate half-open cyclic interval ending at its own cyclic
successor: going clockwise, {lean}`a` is the last point reached before {lean}`finRotate n a`, so any
arc that stops there and does not start there has already passed through {lean}`a`. -/
theorem self_mem_cIco_finRotate {a c : Fin n} (h : c ≠ finRotate n a) :
    a ∈ cIco c (finRotate n a) := by
  have hmem : a ∈ cIco c (finRotate n a) ∪ cIco (finRotate n a) c := by
    rw [cIco_union_swap h]
    exact Finset.mem_univ a
  -- The complementary arc starts at the cyclic successor of `a`, so it misses `a`: that is
  -- `notMem_cIco_finRotate_left`, which `simp` applies once `finRotate n a` is normalized.
  exact (Finset.mem_union.mp hmem).resolve_right (by simp)

/-- If {lean}`m` lies strictly between {lean}`l` and the cyclic successor of {lean}`a`, then neither
{lean}`a` nor its successor lies in the half-open arc from {lean}`l` to {lean}`m`. -/
theorem notMem_cIco_of_mem_cIoo_finRotate {l m a : Fin n} (h : m ∈ cIoo l (finRotate n a)) :
    a ∉ cIco l m ∧ finRotate n a ∉ cIco l m :=
  ⟨fun ha => Finset.disjoint_left.mp (disjoint_cIco_cIco_of_mem_cIoo h) ha
      (self_mem_cIco_finRotate (ne_right_of_mem_cIoo h)),
    fun hb => right_notMem_cIco l (finRotate n a) (mem_cIco_of_mem_cIco_of_mem_cIoo hb h)⟩

/-! # Positions on the cycle -/

/-- The position of {lean}`r` on the cycle {lean}`Fin n` read clockwise from the cyclic successor of
{lean}`p`: the length of the half-open arc from {lean}`finRotate n p` to {lean}`r`. The successor of
{lean}`p` has position $`0` and {lean}`p` itself comes last. -/
noncomputable def cyclicPosition (p r : Fin n) : ℕ :=
  (cIco (finRotate n p) r).card

/-- The cyclic successor $`p + 1` of {lean}`p` (that is, {lean}`finRotate n p`) comes first, in
position $`0`. -/
@[simp]
theorem cyclicPosition_add_one_self (p : Fin n) :
    haveI := p.neZero; cyclicPosition p (p + 1) = 0 := by
  cases n with
  | zero => exact p.elim0
  | succ n => simp [cyclicPosition, cIco_self]

/-- The point {lean}`p` itself comes last, in position $`n - 1`. -/
@[simp]
theorem cyclicPosition_self (p : Fin n) : cyclicPosition p p = n - 1 := by
  cases n with
  | zero => exact p.elim0
  | succ n =>
    have := p.isLt
    simp only [cyclicPosition, card_cIco, ← Fin.val_inj, coe_finRotate, Fin.val_last]
    split_ifs <;> omega

/-- Two distinct points whose half-open arc avoids {lean}`p` come in strictly increasing order of
position read from the cyclic successor of {lean}`p`. -/
theorem cyclicPosition_lt_of_notMem_cIco {p a b : Fin n} (hab : a ≠ b) (h : p ∉ cIco a b) :
    cyclicPosition p a < cyclicPosition p b := by
  cases n with
  | zero => exact p.elim0
  | succ n =>
    have := p.isLt; have := a.isLt; have := b.isLt
    have hab' : a.val ≠ b.val := fun e ↦ hab (Fin.ext e)
    simp only [cyclicPosition, card_cIco, mem_cIco, ne_eq, ← Fin.val_inj, coe_finRotate,
      Fin.val_last] at h ⊢
    split_ifs at h ⊢ <;> omega

end Grid

end TauCeti
