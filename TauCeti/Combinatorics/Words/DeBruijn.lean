/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.CyclicFactor
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# de Bruijn sequences

A de Bruijn sequence of order $`n` on $`k` letters is a word of length $`k^n` in which every word of
length $`n` occurs exactly once as a cyclic factor.

## Main definitions

* {forward_lean}`TauCeti.IsDeBruijn k n s`: the word
  {forward_lean (ns := TauCeti)}`(s : Fin (k ^ n) → Fin k)` is a de Bruijn sequence of order $`n` on
  $`k` letters.

## Main results

* {forward}`TauCeti.isDeBruijn_iff_bijective_cyclicFactor`: $`s` is a de Bruijn sequence of order
  $`n` exactly when its cyclic factors of length $`n` ({name}`TauCeti.cyclicFactor`) are the words
  of length $`n`, each once.
* {forward}`TauCeti.isDeBruijn_of_forall_exists`: it suffices that every word of length $`n` occurs
  at least once as a cyclic factor, since there are as many cyclic factors as words.
-/

public section

namespace TauCeti

/-- A de Bruijn sequence of order {lean}`n` on {lean}`k` letters: a word of length $`k^n` in which
every word of length {lean}`n` occurs exactly once as a cyclic factor. -/
def IsDeBruijn (k n : ℕ) (s : Fin (k ^ n) → Fin k) : Prop :=
  ∀ u : Fin n → Fin k, ∃! i : Fin (k ^ n),
    ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j

theorem isDeBruijn_iff {k n : ℕ} {s : Fin (k ^ n) → Fin k} :
    IsDeBruijn k n s ↔ ∀ u : Fin n → Fin k, ∃! i : Fin (k ^ n),
      ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j :=
  (Iff.rfl)

/-- A word {lean}`s` of length $`k^n` is a de Bruijn sequence of order {lean}`n` exactly when the
map sending a position to the cyclic factor of length {lean}`n` of {lean}`s` there is a bijection
onto the words of length {lean}`n`. -/
theorem isDeBruijn_iff_bijective_cyclicFactor {k n : ℕ} {s : Fin (k ^ n) → Fin k} :
    IsDeBruijn k n s ↔ Function.Bijective (cyclicFactor s n) := by
  simp only [isDeBruijn_iff, Function.bijective_iff_existsUnique, funext_iff, cyclicFactor_apply]

/-- In a de Bruijn sequence every word of length {lean}`n` occurs exactly once as a cyclic factor.
-/
theorem IsDeBruijn.existsUnique {k n : ℕ} {s : Fin (k ^ n) → Fin k} (hs : IsDeBruijn k n s)
    (u : Fin n → Fin k) : ∃! i : Fin (k ^ n),
      ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j :=
  isDeBruijn_iff.mp hs u

/-- A word of length $`k^n` in which every word of length {lean}`n` occurs at least once as a cyclic
factor is a de Bruijn sequence: it has exactly $`k^n` cyclic factors of length {lean}`n`, one for
each of the $`k^n` words. -/
theorem isDeBruijn_of_forall_exists {k n : ℕ} {s : Fin (k ^ n) → Fin k}
    (h : ∀ u : Fin n → Fin k, ∃ i : Fin (k ^ n),
      ∀ j : Fin n, s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩ = u j) :
    IsDeBruijn k n s := by
  let F : Fin (k ^ n) → Fin n → Fin k := fun i j ↦ s ⟨((i : ℕ) + j) % k ^ n, Nat.mod_lt _ i.pos⟩
  have hF : F.Bijective := (Fintype.bijective_iff_surjective_and_card F).mpr
    ⟨fun u ↦ (h u).imp fun _ hi ↦ funext hi, by simp⟩
  intro u
  obtain ⟨i, hi, huniq⟩ := hF.existsUnique u
  exact ⟨i, congrFun hi, fun i' hi' ↦ huniq i' (funext hi')⟩

end TauCeti
