/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Order.Interval.Finset.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Monotone tuples in a lexicographic sum

In the lexicographic sum {forward_lean}`α ⊕ₗ β` every element of $`\alpha` precedes every element of
$`\beta`. So a monotone map {forward_lean}`(φ : Fin k → α ⊕ₗ β)` sends an initial segment of
{forward_lean}`Fin k` to $`\alpha` and the rest to $`\beta`: $`\varphi j` lies in $`\alpha` exactly
when $`j` is smaller than the number $`\#\{j \mid \varphi(j) \in \alpha\}` of indices sent to
$`\alpha` ({forward}`Monotone.isLeft_iff_lt_card`).

Conversely, {forward_lean}`(Fin.appendLex ψ χ : Fin k → α ⊕ₗ β)` sends the first $`i` indices to
$`\alpha` along {forward_lean}`(ψ : Fin i → α)` and the other $`k - i` to $`\beta` along
{forward_lean}`(χ : Fin (k - i) → β)`. For $`i \le k` it determines $`\psi` and $`\chi`
({forward}`Fin.appendLex_inj`), it is strictly monotone exactly when $`\psi` and $`\chi` are
({forward}`Fin.strictMono_appendLex_iff`), and every monotone map sending $`i` indices to $`\alpha`
is of this form ({forward}`Monotone.exists_appendLex_eq`). Together these split the strictly
monotone maps {forward_lean}`Fin k → α ⊕ₗ β` according to the number of indices they send to
$`\alpha`; this is how a sum over the strictly increasing choices of letters from an ordered union
of two alphabets splits into sums over the two alphabets.

Mathlib's {name}`Fin.append` would give a map on {forward_lean}`Fin (i + (k - i))` rather than on
{forward_lean}`Fin k`; {forward}`Fin.appendLex` is defined on {forward_lean}`Fin k` for every $`i`,
so that it can be compared with an arbitrary map {forward_lean}`Fin k → α ⊕ₗ β`.

For two finite ordinals, {forward_lean}`(OrderIso.finSumFinLex m n : Fin m ⊕ₗ Fin n ≃o Fin (m + n))`
is Mathlib's {name}`finSumFinEquiv` as an order isomorphism: it lists {forward_lean}`Fin m` first
and then {forward_lean}`Fin n`.
-/

public section

open Finset

namespace Fin

variable {α β : Type*} {k i : ℕ}

/-- The map {lean}`Fin k → α ⊕ₗ β` that sends the first {lean}`i` indices into {lean}`α` along
{lean}`ψ` and the remaining $`k - i` indices into {lean}`β` along {lean}`χ`. -/
def appendLex (ψ : Fin i → α) (χ : Fin (k - i) → β) (j : Fin k) : α ⊕ₗ β :=
  if hj : (j : ℕ) < i then toLex (Sum.inl (ψ ⟨j, hj⟩))
  else toLex (Sum.inr (χ ⟨j - i, by omega⟩))

/-- {lean}`Fin.appendLex ψ χ` sends an index $`j < i` to $`\psi j`. -/
theorem appendLex_of_lt (ψ : Fin i → α) (χ : Fin (k - i) → β) (j : Fin k) (hj : (j : ℕ) < i) :
    appendLex ψ χ j = toLex (Sum.inl (ψ ⟨j, hj⟩)) := by
  simp [appendLex, hj]

/-- {lean}`Fin.appendLex ψ χ` sends an index $`j \ge i` to $`\chi (j - i)`. -/
theorem appendLex_of_le (ψ : Fin i → α) (χ : Fin (k - i) → β) (j : Fin k) (hj : i ≤ (j : ℕ)) :
    appendLex ψ χ j = toLex (Sum.inr (χ ⟨j - i, by omega⟩)) := by
  simp [appendLex, not_lt.mpr hj]

/-- {lean}`Fin.appendLex ψ χ` sends the index $`a < i` to {lean}`ψ a`. -/
@[simp]
theorem appendLex_mk_of_lt (ψ : Fin i → α) (χ : Fin (k - i) → β) (a : Fin i) (h : (a : ℕ) < k) :
    appendLex ψ χ ⟨a, h⟩ = toLex (Sum.inl (ψ a)) :=
  appendLex_of_lt ψ χ _ a.isLt

/-- {lean}`Fin.appendLex ψ χ` sends the index $`i + b` to {lean}`χ b`. -/
@[simp]
theorem appendLex_mk_add (ψ : Fin i → α) (χ : Fin (k - i) → β) (b : Fin (k - i))
    (h : i + (b : ℕ) < k) : appendLex ψ χ ⟨i + b, h⟩ = toLex (Sum.inr (χ b)) := by
  rw [appendLex_of_le ψ χ _ (Nat.le_add_right i b)]
  simp

/-- For $`i \le k`, {lean}`Fin.appendLex ψ χ` determines {lean}`ψ` and {lean}`χ`. -/
theorem appendLex_inj (hik : i ≤ k) {ψ ψ' : Fin i → α} {χ χ' : Fin (k - i) → β} :
    appendLex ψ χ = appendLex ψ' χ' ↔ ψ = ψ' ∧ χ = χ' := by
  refine ⟨fun h => ⟨funext fun a => ?_, funext fun b => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using congrFun h ⟨a, a.isLt.trans_le hik⟩
  · have := congrFun h ⟨i + b, by omega⟩
    rw [appendLex_mk_add, appendLex_mk_add] at this
    exact Sum.inr_injective (toLex.injective this)

/-- For $`i \le k`, the indices that {lean}`Fin.appendLex ψ χ` sends to the left summand are the
first {lean}`i`. -/
theorem card_filter_isLeft_appendLex (hik : i ≤ k) (ψ : Fin i → α) (χ : Fin (k - i) → β) :
    #{j | (ofLex (appendLex ψ χ j)).isLeft} = i := by
  have (j : Fin k) : (ofLex (appendLex ψ χ j)).isLeft ↔ (j : ℕ) < i := by
    rcases lt_or_ge (j : ℕ) i with hj | hj
    · simp [appendLex_of_lt ψ χ j hj, hj]
    · simp [appendLex_of_le ψ χ j hj, not_lt.mpr hj]
  simp only [this, Fin.card_filter_val_lt, min_eq_right hik]

end Fin

variable {α β : Type*} [Preorder α] [Preorder β]

/-- In a monotone map into a lexicographic sum, the indices sent to the left summand come before
the indices sent to the right summand. -/
theorem Monotone.isLeft_of_le {ι : Type*} [Preorder ι] {φ : ι → α ⊕ₗ β} (hφ : Monotone φ)
    {i j : ι} (hij : i ≤ j) (hj : (ofLex (φ j)).isLeft) : (ofLex (φ i)).isLeft := by
  obtain ⟨a | b, ha⟩ := toLex.surjective (φ i)
  · rw [← ha, ofLex_toLex, Sum.isLeft_inl]
  · obtain ⟨a, ha'⟩ := Sum.isLeft_iff.mp hj
    have := hφ hij
    rw [← ha, ← toLex_ofLex (φ j), ha'] at this
    exact absurd this Sum.Lex.not_inr_le_inl

/-- In a monotone map {lean}`φ : Fin k → α ⊕ₗ β`, the indices sent to the left summand are exactly
the first $`\#\{j \mid \varphi(j) \in \alpha\}` indices. -/
theorem Monotone.isLeft_iff_lt_card {k : ℕ} {φ : Fin k → α ⊕ₗ β} (hφ : Monotone φ) (j : Fin k) :
    (ofLex (φ j)).isLeft ↔ (j : ℕ) < #{j | (ofLex (φ j)).isLeft} := by
  constructor
  · intro hj
    calc (j : ℕ) < #(Iic j) := by simp
      _ ≤ _ := card_le_card fun i hi =>
        mem_filter.mpr ⟨mem_univ i, hφ.isLeft_of_le (mem_Iic.mp hi) hj⟩
  · intro hj
    by_contra hn
    refine (lt_irrefl (j : ℕ)) (hj.trans_le ?_)
    calc #{j | (ofLex (φ j)).isLeft} ≤ #(Iio j) := card_le_card fun i hi => mem_Iio.mpr <|
          lt_of_not_ge fun hji => hn (hφ.isLeft_of_le hji (mem_filter.mp hi).2)
      _ = j := by simp

/-- A monotone map {lean}`φ : Fin k → α ⊕ₗ β` that sends {lean}`i` indices to the left summand is
{forward_lean}`Fin.appendLex ψ χ` for some {forward_lean}`(ψ : Fin i → α)` and
{forward_lean}`(χ : Fin (k - i) → β)`. -/
theorem Monotone.exists_appendLex_eq {k i : ℕ} {φ : Fin k → α ⊕ₗ β} (hφ : Monotone φ)
    (hi : #{j | (ofLex (φ j)).isLeft} = i) :
    ∃ (ψ : Fin i → α) (χ : Fin (k - i) → β), Fin.appendLex ψ χ = φ := by
  have hik : i ≤ k := hi ▸ (card_filter_le _ _).trans (by simp)
  have hl (j : Fin k) (hj : (j : ℕ) < i) : (ofLex (φ j)).isLeft :=
    (hφ.isLeft_iff_lt_card j).2 (hi ▸ hj)
  have hr (j : Fin k) (hj : i ≤ (j : ℕ)) : (ofLex (φ j)).isRight := by
    rw [← Sum.not_isLeft, hφ.isLeft_iff_lt_card j, hi]
    exact not_lt.mpr hj
  refine ⟨fun a => (ofLex (φ ⟨a, by omega⟩)).getLeft (hl _ a.isLt),
    fun b => (ofLex (φ ⟨i + b, by omega⟩)).getRight (hr _ (Nat.le_add_right i b)),
    funext fun j => ?_⟩
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · rw [Fin.appendLex_of_lt _ _ j hj, Sum.inl_getLeft, toLex_ofLex]
  · rw [Fin.appendLex_of_le _ _ j hj, Sum.inr_getRight, toLex_ofLex]
    exact congrArg φ (Fin.ext (Nat.add_sub_cancel' hj))

/-- For $`i \le k`, {lean}`Fin.appendLex ψ χ` is strictly monotone exactly when {lean}`ψ` and
{lean}`χ` are. -/
theorem Fin.strictMono_appendLex_iff {k i : ℕ} (hik : i ≤ k) {ψ : Fin i → α}
    {χ : Fin (k - i) → β} : StrictMono (appendLex ψ χ) ↔ StrictMono ψ ∧ StrictMono χ := by
  refine ⟨fun h => ⟨fun a a' haa' => ?_, fun b b' hbb' => ?_⟩, fun h j j' hjj' => ?_⟩
  · simpa using h (a := ⟨a, a.isLt.trans_le hik⟩) (b := ⟨a', a'.isLt.trans_le hik⟩)
      (Fin.mk_lt_mk.mpr (Fin.lt_def.mp haa'))
  · have := h (a := ⟨i + b, by omega⟩) (b := ⟨i + b', by omega⟩)
      (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hbb') i))
    rwa [appendLex_mk_add, appendLex_mk_add, Sum.Lex.inr_lt_inr_iff] at this
  have hjj'' : (j : ℕ) < j' := Fin.lt_def.mp hjj'
  rcases lt_or_ge (j' : ℕ) i with hj' | hj'
  · rw [appendLex_of_lt ψ χ j (hjj''.trans hj'), appendLex_of_lt ψ χ j' hj']
    exact Sum.Lex.inl_lt_inl_iff.mpr (h.1 (Fin.mk_lt_mk.mpr hjj''))
  rw [appendLex_of_le ψ χ j' hj']
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · rw [appendLex_of_lt ψ χ j hj]
    exact Sum.Lex.inl_lt_inr _ _
  · rw [appendLex_of_le ψ χ j hj]
    exact Sum.Lex.inr_lt_inr_iff.mpr (h.2 (Fin.mk_lt_mk.mpr (by omega)))

namespace OrderIso

/-- {name}`finSumFinEquiv` as an order isomorphism from the lexicographic sum: the first {lean}`m`
indices of {lean}`Fin (m + n)` come from {lean}`Fin m` and the last {lean}`n` from {lean}`Fin n`. -/
def finSumFinLex (m n : ℕ) : Fin m ⊕ₗ Fin n ≃o Fin (m + n) where
  toEquiv := ofLex.trans finSumFinEquiv
  map_rel_iff' {x y} := by
    obtain ⟨a | a, rfl⟩ := toLex.surjective x <;> obtain ⟨b | b, rfl⟩ := toLex.surjective y <;>
      simp [← Fin.val_fin_le] <;> omega

@[simp]
theorem finSumFinLex_apply (m n : ℕ) (x : Fin m ⊕ₗ Fin n) :
    finSumFinLex m n x = finSumFinEquiv (ofLex x) :=
  (rfl)

@[simp]
theorem finSumFinLex_symm_apply (m n : ℕ) (i : Fin (m + n)) :
    (finSumFinLex m n).symm i = toLex (finSumFinEquiv.symm i) :=
  (rfl)

end OrderIso
