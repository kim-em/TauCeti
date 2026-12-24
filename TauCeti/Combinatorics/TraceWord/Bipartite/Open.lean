/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TraceWord.Bipartite.Basic
public import TauCeti.Data.Fin.Interleave
import scripts.DocRoles

set_option doc.verso true

/-!
# Open bipartite words

An entry of a product of $`l` blocks $`B \cdot C`, with $`B` indexed by rows and columns and $`C` by
columns and rows, expands over the open words

$`u 0, v 0, u 1, v 1, \ldots, u (l - 1), v (l - 1), u l`

alternating between a row word $`u : \operatorname{Fin}(l + 1) \to \alpha` and a column word
$`v : \operatorname{Fin}(l) \to \beta`, from the row $`u(0)` to the row $`u(l)`. As a walk on
$`\alpha \oplus \beta` of $`2 \cdot l` steps it is
{forward_lean (ns := TauCeti)}`(openBipartiteWord u v : Fin (2 * l + 1) → α ⊕ β)`, indexed through
the interleaving {name}`TauCeti.finSuccSumFinInterleaveEquiv`, which places $`u` at the even times
and $`v` at the odd times. This is the open analogue of the closed word
{name}`TauCeti.bipartiteWord`, which it extends by its last row
({forward}`TauCeti.openBipartiteWord_castSucc`).

The steps of the walk are indexed by {forward_lean}`Fin (2 * l)` through
{name}`TauCeti.finSumFinInterleaveEquiv`: the step $`\operatorname{inl}(t)` goes from $`u(t)` to
$`v(t)` and the step $`\operatorname{inr}(t)` goes from $`v(t)` to $`u(t + 1)`. The walk never steps
straight back exactly when consecutive rows are distinct and consecutive columns are distinct, and a
walk on $`\alpha \oplus \beta` is an open bipartite word exactly when it visits rows at even times
and columns at odd times.

## Main declarations

* {forward}`TauCeti.openBipartiteWord`: the open bipartite word as a walk on $`\alpha \oplus \beta`,
  which determines $`u` and $`v` ({forward}`TauCeti.openBipartiteWord_inj`).
* {forward}`TauCeti.openBipartiteWord_castSucc`: before its last row it reads the closed word
  {name}`TauCeti.bipartiteWord` of its first $`l` rows.
* {forward}`TauCeti.openBipartiteWord_ne_of_val_add_two_eq_iff`: it never steps straight back
  exactly when consecutive rows and consecutive columns are distinct.
* {forward}`TauCeti.exists_openBipartiteWord_eq_iff`: the open bipartite words are the walks
  visiting rows exactly at even times.
-/

public section

namespace TauCeti

variable {α β : Type*} {l : ℕ}

/-- The open bipartite word $`u 0 \to v 0 \to u 1 \to v 1 \to \cdots \to v (l - 1) \to u l` on
$`\alpha \oplus \beta`, a walk of $`2 \cdot l` steps from the row {lean}`u 0` to the row $`u(l)`:
its even times visit {lean}`u` and its odd times visit {lean}`v`. It is built like the closed word
{name}`TauCeti.bipartiteWord`, through the odd-length interleaving
{name}`TauCeti.finSuccSumFinInterleaveEquiv` in place of {name}`TauCeti.finSumFinInterleaveEquiv`.
-/
def openBipartiteWord (u : Fin (l + 1) → α) (v : Fin l → β) (s : Fin (2 * l + 1)) : α ⊕ β :=
  Sum.map u v ((finSuccSumFinInterleaveEquiv l).symm s)

@[simp]
theorem openBipartiteWord_inl (u : Fin (l + 1) → α) (v : Fin l → β) (t : Fin (l + 1)) :
    openBipartiteWord u v (finSuccSumFinInterleaveEquiv l (.inl t)) = .inl (u t) := by
  simp [openBipartiteWord]

@[simp]
theorem openBipartiteWord_inr (u : Fin (l + 1) → α) (v : Fin l → β) (t : Fin l) :
    openBipartiteWord u v (finSuccSumFinInterleaveEquiv l (.inr t)) = .inr (v t) := by
  simp [openBipartiteWord]

/-- An open bipartite word starts at its first row. -/
@[simp]
theorem openBipartiteWord_zero (u : Fin (l + 1) → α) (v : Fin l → β) :
    openBipartiteWord u v 0 = .inl (u 0) := by
  rw [← finSuccSumFinInterleaveEquiv_inl_zero, openBipartiteWord_inl]

/-- An open bipartite word ends at its last row. -/
@[simp]
theorem openBipartiteWord_last (u : Fin (l + 1) → α) (v : Fin l → β) :
    openBipartiteWord u v (Fin.last (2 * l)) = .inl (u (Fin.last l)) := by
  rw [← finSuccSumFinInterleaveEquiv_inl_last, openBipartiteWord_inl]

/-- Before its last row, an open bipartite word reads the closed bipartite word of its first
{lean}`l` rows. -/
theorem openBipartiteWord_castSucc (u : Fin (l + 1) → α) (v : Fin l → β) (s : Fin (2 * l)) :
    openBipartiteWord u v s.castSucc = bipartiteWord (Fin.init u) v s := by
  obtain ⟨a | a, rfl⟩ := (finSumFinInterleaveEquiv l).surjective s <;> simp [Fin.init]

/-- An open bipartite word determines its row and column words. -/
@[simp]
theorem openBipartiteWord_inj {u u' : Fin (l + 1) → α} {v v' : Fin l → β} :
    openBipartiteWord u v = openBipartiteWord u' v' ↔ u = u' ∧ v = v' := by
  refine ⟨fun h ↦ ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using congrFun h (finSuccSumFinInterleaveEquiv l (.inl t))
  · simpa using congrFun h (finSuccSumFinInterleaveEquiv l (.inr t))

/-- An open bipartite word visits rows exactly at even times. -/
theorem isLeft_openBipartiteWord (u : Fin (l + 1) → α) (v : Fin l → β) (s : Fin (2 * l + 1)) :
    (openBipartiteWord u v s).isLeft ↔ Even (s : ℕ) := by
  obtain ⟨a | a, rfl⟩ := (finSuccSumFinInterleaveEquiv l).surjective s <;> simp [parity_simps]

/-- An open bipartite word never steps straight back exactly when consecutive rows are distinct
and consecutive columns are distinct. -/
theorem openBipartiteWord_ne_of_val_add_two_eq_iff (u : Fin (l + 1) → α) (v : Fin l → β) :
    (∀ s t : Fin (2 * l + 1), (s : ℕ) + 2 = t → openBipartiteWord u v s ≠ openBipartiteWord u v t) ↔
      (∀ t : Fin l, u t.castSucc ≠ u t.succ) ∧ ∀ s t : Fin l, (s : ℕ) + 1 = t → v s ≠ v t := by
  refine ⟨fun h ↦ ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩, fun ⟨hu, hv⟩ s t hst ↦ ?_⟩
  · simpa using h (finSuccSumFinInterleaveEquiv l (.inl t.castSucc))
      (finSuccSumFinInterleaveEquiv l (.inl t.succ)) (by simp; omega)
  · simpa using h (finSuccSumFinInterleaveEquiv l (.inr s))
      (finSuccSumFinInterleaveEquiv l (.inr t)) (by simp; omega)
  obtain ⟨a | a, rfl⟩ := (finSuccSumFinInterleaveEquiv l).surjective s <;>
    obtain ⟨b | b, rfl⟩ := (finSuccSumFinInterleaveEquiv l).surjective t <;>
    simp only [val_finSuccSumFinInterleaveEquiv_inl, val_finSuccSumFinInterleaveEquiv_inr]
      at hst <;>
    simp only [openBipartiteWord_inl, openBipartiteWord_inr, ne_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, not_false_eq_true]
  · have := hu ⟨a, by omega⟩
    rwa [show (⟨a, _⟩ : Fin l).castSucc = a from Fin.ext rfl,
      show (⟨a, _⟩ : Fin l).succ = b from Fin.ext (by simp; omega)] at this
  · exact hv a b (by omega)

/-- A walk on $`\alpha \oplus \beta` of $`2 \cdot l` steps is an open bipartite word exactly when it
visits rows at even times and columns at odd times. -/
theorem exists_openBipartiteWord_eq_iff {w : Fin (2 * l + 1) → α ⊕ β} :
    (∃ u v, openBipartiteWord u v = w) ↔ ∀ s, ((w s).isLeft ↔ Even (s : ℕ)) := by
  refine ⟨by rintro ⟨u, v, rfl⟩; exact isLeft_openBipartiteWord u v, fun h ↦ ?_⟩
  let e := finSuccSumFinInterleaveEquiv l
  refine ⟨fun t ↦ (w (e (.inl t))).getLeft ((h _).2 (by simp [e])),
    fun t ↦ (w (e (.inr t))).getRight (by simpa [e, parity_simps] using h (e (.inr t))),
    funext fun s ↦ ?_⟩
  obtain ⟨a | a, rfl⟩ := e.surjective s <;> simp [e]

end TauCeti
