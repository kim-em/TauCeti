/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterates of self-maps

This file records {forward}`Function.iterate_two`, which writes the second iterate
{forward_lean}`f^[2]` as $`f \circ f`, and a criterion for simulating the iterates of one function
by another, and {forward}`Function.LeftInverse.iterate_iterate_of_le` and
{forward}`Function.LeftInverse.iterate_iterate_of_ge`, which cancel $`j` steps of a left inverse
against $`n \ge j` steps of the map it inverts, and $`j` steps of a map against $`n \ge j` steps of
its left inverse, and {forward}`Function.iterate_comp_right_apply`, which computes the iterates of
precomposition with a map, and {forward}`Function.setOf_mem_and_apply_eq_of_iterate`, which reads a
unique fixed point of $`f` off a unique fixed point of $`f^n`, and
{forward}`Function.setOf_mem_and_iterate_mul_eq`, which identifies the fixed points of
{forward_lean}`f^[k * n]` in a set with those of $`f^n` when the former are fixed by $`f^n`. For a
self-equivalence $`e`, {forward}`Equiv.iterate_apply_iterate_symm_apply` and
{forward}`Equiv.iterate_symm_apply_iterate_apply` cancel $`n` steps of $`e` against $`n` steps of
$`e^{-1}`.

Read $`f : \alpha \to \alpha` and $`g : \beta \to \beta` as the one-step transitions of two
discrete-time systems and $`\Phi : \alpha \to \beta` as a translation of the states of the first
into states of the second. Say that $`g` _simulates_ $`f` along $`\Phi` when every single step of
$`f` is matched by finitely many steps of $`g` on the translated states.
{forward}`TauCeti.exists_iterate_of_forall_exists_iterate` says that a simulation of the single
steps is automatically a simulation of all the iterates, so a run of $`f` of any length may be
replayed as a run of $`g`.

This is the form in which a coarse system is compared with a finer one that refines each of its
steps into a finite stretch of its own, of a length that may vary from state to state: only the
single steps have to be inspected, and the lengths of the stretches never have to be tracked.

## Main results

* {forward}`TauCeti.exists_iterate_of_forall_exists_iterate`: a simulation of single steps is a
  simulation of iterates.
* {forward}`Function.iterate_two`: the second iterate of a self-map is its composite with itself.
* {forward}`Function.LeftInverse.iterate_iterate_of_le`:
  {forward_lean}`f^[j] (g^[n] x) = g^[n - j] x` for $`j \le n` when $`f` is a left inverse of $`g`.
* {forward}`Function.LeftInverse.iterate_iterate_of_ge`:
  {forward_lean}`f^[n] (g^[j] x) = f^[n - j] x` for $`j \le n` when $`f` is a left inverse of $`g`.
* {forward}`Function.iterate_comp_right_apply`: the iterates of precomposition with $`f` are
  precomposition with the iterates of $`f`.
* {forward}`Function.setOf_mem_and_apply_eq_of_iterate`: a fixed point of $`f` that is the only
  point of $`s` fixed by $`f^n` is the only point of $`s` fixed by $`f`.
* {forward}`Function.setOf_mem_and_iterate_mul_eq`: if the points of $`s` fixed by
  {forward_lean}`f^[k * n]` are fixed by $`f^n`, the two iterates have the same fixed points in
  $`s`.
* {forward}`Equiv.iterate_apply_iterate_symm_apply`,
  {forward}`Equiv.iterate_symm_apply_iterate_apply`: the iterates of a self-equivalence and of its
  inverse cancel.
-/

public section

namespace TauCeti

/-- If every step of {lean}`f` is simulated by finitely many steps of {lean}`g` along {lean}`Φ`,
then so is every iterate of {lean}`f`. -/
theorem exists_iterate_of_forall_exists_iterate {α β : Type*} {f : α → α} {g : β → β}
    {Φ : α → β} (h : ∀ a, ∃ m, g^[m] (Φ a) = Φ (f a)) (n : ℕ) (a : α) :
    ∃ m, g^[m] (Φ a) = Φ (f^[n] a) := by
  induction n generalizing a with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m₁, h₁⟩ := h a
    obtain ⟨m₂, h₂⟩ := ih (f a)
    exact ⟨m₂ + m₁, by rw [Function.iterate_add_apply, h₁, h₂, Function.iterate_succ_apply]⟩

end TauCeti

namespace Function

/-- The second iterate of a self-map is its composite with itself. -/
theorem iterate_two {α : Type*} (f : α → α) : f^[2] = f ∘ f := by
  rw [iterate_succ, iterate_one]

/-- If {lean}`f` is a left inverse of {lean}`g`, then {lean}`j` steps of {lean}`f` undo {lean}`j` of
the $`n \ge j` steps of {lean}`g`. -/
theorem LeftInverse.iterate_iterate_of_le {α : Type*} {f g : α → α} (h : LeftInverse f g)
    {j n : ℕ} (hj : j ≤ n) (x : α) : f^[j] (g^[n] x) = g^[n - j] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, iterate_add_apply, h.iterate j]

/-- If {lean}`f` is a left inverse of {lean}`g`, then {lean}`j` of the $`n \ge j` steps of {lean}`f`
undo {lean}`j` steps of {lean}`g`. -/
theorem LeftInverse.iterate_iterate_of_ge {α : Type*} {f g : α → α} (h : LeftInverse f g)
    {j n : ℕ} (hj : j ≤ n) (x : α) : f^[n] (g^[j] x) = f^[n - j] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, Nat.add_comm, iterate_add_apply, h.iterate j]

/-- The iterates of precomposition with {lean}`f` are precomposition with the iterates of {lean}`f`.
-/
theorem iterate_comp_right_apply {α β : Type*} (f : α → α) (n : ℕ) (x : α → β) :
    (fun y : α → β ↦ y ∘ f)^[n] x = x ∘ f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, iterate_succ, comp_assoc]

/-- If {lean}`p` is the only point of {lean}`s` fixed by $`f^n`, and {lean}`f` fixes {lean}`p`, then
{lean}`p` is the only point of {lean}`s` fixed by {lean}`f`, since every fixed point of {lean}`f` is
fixed by $`f^n`. -/
theorem setOf_mem_and_apply_eq_of_iterate {α : Type*} {f : α → α} {s : Set α} {p : α} {n : ℕ}
    (h : {z | z ∈ s ∧ f^[n] z = z} = {p}) (hp : f p = p) : {z | z ∈ s ∧ f z = z} = {p} := by
  ext z
  refine ⟨fun ⟨hzs, hz⟩ ↦ ?_, fun (hz : z = p) ↦ hz ▸ ⟨((Set.ext_iff.1 h p).2 rfl).1, hp⟩⟩
  have hz' : z ∈ {z | z ∈ s ∧ f^[n] z = z} := ⟨hzs, iterate_fixed hz n⟩
  rwa [h] at hz'

/-- If every point of {lean}`s` fixed by {lean}`f^[k * n]` is fixed by $`f^n`, then the points of
{lean}`s` fixed by {lean}`f^[k * n]` are those fixed by $`f^n`, since every fixed point of $`f^n` is
fixed by its iterates. -/
theorem setOf_mem_and_iterate_mul_eq {α : Type*} {f : α → α} {s : Set α} {k n : ℕ}
    (h : ∀ z ∈ s, f^[k * n] z = z → f^[n] z = z) :
    {z | z ∈ s ∧ f^[k * n] z = z} = {z | z ∈ s ∧ f^[n] z = z} :=
  Set.ext fun z ↦ and_congr_right fun hz ↦ ⟨h z hz, fun hz' ↦ by
    rw [Nat.mul_comm, iterate_mul]
    exact iterate_fixed hz' k⟩

end Function

namespace Equiv

/-- {lean}`n` steps of a self-equivalence {lean}`e` cancel {lean}`n` steps of {lean}`e.symm`. -/
@[simp]
theorem iterate_apply_iterate_symm_apply {α : Type*} (e : α ≃ α) (n : ℕ) (a : α) :
    e^[n] (e.symm^[n] a) = a :=
  e.rightInverse_symm.iterate n a

/-- {lean}`n` steps of {lean}`e.symm` cancel {lean}`n` steps of a self-equivalence {lean}`e`. -/
@[simp]
theorem iterate_symm_apply_iterate_apply {α : Type*} (e : α ≃ α) (n : ℕ) (a : α) :
    e.symm^[n] (e^[n] a) = a :=
  e.leftInverse_symm.iterate n a

end Equiv
