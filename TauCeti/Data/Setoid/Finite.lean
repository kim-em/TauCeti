/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Setoid.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of the lattice of equivalence relations

On a finite type there are finitely many equivalence relations, and conversely a locally finite
lattice {forward_lean}`Setoid α` forces $`\alpha` to be finite. The converse uses the relations
$`\ker` of {forward_lean}`fun (x : α) => if x = b then c else x`, which identify a fixed $`b` with
$`c` and nothing else; they are pairwise distinct as $`c` varies, and each has
{forward_lean}`Nat.card α - 1` classes when $`c \ne b`.

## Main declarations

* {forward}`Setoid.finite`: {forward_lean}`Finite (Setoid α)` for finite $`\alpha`.
* {forward}`Setoid.ker_ite_rel`: the relation identifying $`b` with $`c` relates $`b` and $`c`.
* {forward}`Setoid.ker_ite_injective`:
  $`c \mapsto \ker\left(x \mapsto \begin{cases} c & x = b \\ x & x \ne b \end{cases}\right)` is
  injective.
* {forward}`Setoid.card_quotient_ker_ite`: identifying $`b` with some $`c \ne b` leaves
  {forward_lean}`Nat.card α - 1` classes.
* {forward}`Setoid.finite_of_locallyFiniteOrder`: a locally finite {forward_lean}`Setoid α` forces
  $`\alpha` to be finite.
-/

public section

namespace Setoid

variable {α : Type*}

/-- On a finite type there are finitely many equivalence relations. -/
instance finite [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => (⇑r : α → α → Prop)) fun _ _ h =>
    eq_iff_rel_eq.2 h

/-- The equivalence relation identifying {lean}`b` with {lean}`c` (and nothing else) relates
{lean}`b` and {lean}`c`. -/
theorem ker_ite_rel [DecidableEq α] (b c : α) :
    (ker fun x => if x = b then c else x) b c := by
  by_cases hcb : c = b <;> simp [ker_def, hcb]

/-- The equivalence relations identifying a fixed {lean}`b` with $`c` (and nothing else) are
pairwise distinct as $`c` varies. -/
theorem ker_ite_injective [DecidableEq α] (b : α) :
    Function.Injective fun c => ker fun x => if x = b then c else x := by
  intro c c' h
  have h1 := ker_ite_rel b c
  have h2 := ker_ite_rel b c'
  dsimp only at h
  rw [h] at h1
  rw [← h] at h2
  simp only [ker_def, ↓reduceIte] at h1 h2
  split_ifs at h1 h2 with hc hc'
  · rw [hc, hc']
  · exact h2
  · exact h1.symm
  · exact h1.symm

/-- Identifying {lean}`b` with some $`c \ne b` leaves {lean}`Nat.card α - 1` classes. -/
theorem card_quotient_ker_ite [DecidableEq α] {b c : α} (hcb : c ≠ b) :
    Nat.card (Quotient (ker fun x => if x = b then c else x)) = Nat.card α - 1 := by
  have hrange : Set.range (fun x => if x = b then c else x) = {b}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx => ⟨x, by simp [hx]⟩⟩
    rintro ⟨z, rfl⟩
    split_ifs <;> assumption
  rw [Nat.card_congr (quotientKerEquivRange _), hrange, Nat.card_coe_set_eq,
    Set.ncard_compl _ (Set.finite_singleton b), Set.ncard_singleton]

/-- If the lattice of equivalence relations on {lean}`α` is locally finite, then {lean}`α` is
finite. -/
theorem finite_of_locallyFiniteOrder [LocallyFiniteOrder (Setoid α)] : Finite α := by
  classical
  obtain hα | ⟨⟨b⟩⟩ := isEmpty_or_nonempty α
  · infer_instance
  have : Finite (Setoid α) := by
    have := (Set.finite_Icc (⊥ : Setoid α) ⊤).to_subtype
    exact Finite.of_injective (fun s : Setoid α => (⟨s, bot_le, le_top⟩ : Set.Icc (⊥ : Setoid α) ⊤))
      fun s t h => congrArg Subtype.val h
  exact Finite.of_injective _ (ker_ite_injective b)

end Setoid
