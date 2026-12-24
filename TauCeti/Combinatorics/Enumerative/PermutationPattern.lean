/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# Pattern containment for permutations

A permutation $`\sigma` of {forward_lean}`Fin n` _contains_ a permutation $`\pi` of
{forward_lean}`Fin k`, the pattern, when some $`k` positions $`f 0 < \cdots < f (k - 1)` carry
values of $`\sigma` in the relative order of $`\pi`. Permutations are read in one-line notation
$`\sigma(0) \sigma(1) \cdots`; the pattern $`231` is {lean}`finRotate 3`, which maps
$`0 \mapsto 1 \mapsto 2 \mapsto 0`, and $`\sigma` contains it exactly when there are positions
$`i < j < k` with $`\sigma k < \sigma i < \sigma j`. Reversal
$`\sigma \mapsto \sigma \circ \operatorname{rev}`, complement
$`\sigma \mapsto \operatorname{rev} \circ \sigma` and inversion $`\sigma \mapsto \sigma^{-1}` act
compatibly on permutations and patterns.

## Main definitions

* {forward_lean}`Equiv.Perm.ContainsPattern σ π`: the permutation $`\sigma` contains the pattern
  $`\pi`.

## Main results

* {forward}`Equiv.Perm.containsPattern_finRotate_three_iff`: $`\sigma` contains $`231` if and only
  if there are positions $`i < j < k` with $`\sigma k < \sigma i < \sigma j`.
* {forward}`Equiv.Perm.containsPattern_self`, {forward}`Equiv.Perm.ContainsPattern.trans`,
  {forward}`Equiv.Perm.not_containsPattern_of_lt`: containment is reflexive and transitive, and no
  permutation of {forward_lean}`Fin n` contains a pattern of length $`k > n`.
* {forward}`Equiv.Perm.containsPattern_mul_revPerm_iff`,
  {forward}`Equiv.Perm.containsPattern_revPerm_mul_iff`,
  {forward}`Equiv.Perm.containsPattern_inv_iff`: containment is invariant under reversal, complement
  and inversion applied to both the permutation and the pattern.

## References

* R. P. Stanley, _Catalan Numbers_, Cambridge University Press, 2015, Chapter 2, item 116,
  p. 37.
-/

public section

namespace Equiv.Perm

/-- A permutation {lean}`σ` of {lean}`Fin n` contains the pattern {lean}`π`, a permutation of
{lean}`Fin k`, when some {lean}`k` positions $`f 0 < \cdots < f (k - 1)` carry values of {lean}`σ`
in the relative order of {lean}`π`. -/
def ContainsPattern {n k : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ (f i) < σ (f j) ↔ π i < π j

/-- Unfolding lemma for {name}`ContainsPattern`. -/
theorem containsPattern_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) :
    σ.ContainsPattern π ↔ ∃ f : Fin k ↪o Fin n, ∀ i j, σ (f i) < σ (f j) ↔ π i < π j :=
  Iff.rfl

/-- A permutation {lean}`σ` of {lean}`Fin n` contains $`231`, the rotation {lean}`finRotate 3`, if
and only if there are positions $`i < j < k` with $`\sigma k < \sigma i < \sigma j`. -/
theorem containsPattern_finRotate_three_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ContainsPattern (finRotate 3) ↔ ∃ i j k, i < j ∧ j < k ∧ σ k < σ i ∧ σ i < σ j := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide),
      (hf 2 0).2 (by decide), (hf 0 1).2 (by decide)⟩
  · rintro ⟨i, j, k, hij, hjk, hki, hij'⟩
    refine ⟨OrderEmbedding.ofStrictMono ![i, j, k] ?_, fun a b => ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro a
      fin_cases a <;> simpa
    · have hkj := hki.trans hij'
      fin_cases a <;> fin_cases b <;>
        simp [finRotate_apply, hki, hij', hkj, hki.le, hij'.le, hkj.le]

/-- Every permutation contains itself as a pattern. -/
@[simp]
theorem containsPattern_self {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.ContainsPattern σ :=
  ⟨(OrderIso.refl _).toOrderEmbedding, fun _ _ => Iff.rfl⟩

/-- Pattern containment is transitive: if {lean}`σ` contains {lean}`τ` and {lean}`τ` contains
{lean}`π`, then {lean}`σ` contains {lean}`π`. -/
theorem ContainsPattern.trans {n k m : ℕ} {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin k)}
    {π : Equiv.Perm (Fin m)} (h₁ : σ.ContainsPattern τ) (h₂ : τ.ContainsPattern π) :
    σ.ContainsPattern π := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g.trans f, fun i j => (hf (g i) (g j)).trans (hg i j)⟩

/-- A permutation of {lean}`Fin n` contains no pattern of length $`k > n`. -/
theorem not_containsPattern_of_lt {n k : ℕ} (h : n < k) (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin k)) : ¬σ.ContainsPattern π := fun ⟨f, _⟩ =>
  h.not_ge (by simpa using Fintype.card_le_of_embedding f.toEmbedding)

/-- Reversal: if {lean}`σ` contains {lean}`π`, then the reversed permutation {lean}`⇑σ ∘ Fin.rev`
contains {lean}`⇑π ∘ Fin.rev`. -/
theorem ContainsPattern.mul_revPerm {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : σ.ContainsPattern π) : (σ * Fin.revPerm).ContainsPattern (π * Fin.revPerm) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨OrderEmbedding.ofStrictMono (fun i => Fin.rev (f (Fin.rev i)))
    fun a b hab => Fin.rev_lt_rev.2 (f.strictMono (Fin.rev_lt_rev.2 hab)), fun i j => ?_⟩
  -- `OrderEmbedding.coe_ofStrictMono` does not fire through the embedding coercion here.
  have e (a : Fin k) : OrderEmbedding.ofStrictMono (fun i => Fin.rev (f (Fin.rev i)))
      (fun a b hab => Fin.rev_lt_rev.2 (f.strictMono (Fin.rev_lt_rev.2 hab))) a =
        Fin.rev (f (Fin.rev a)) := rfl
  simpa [e] using hf (Fin.rev i) (Fin.rev j)

/-- Complement: if {lean}`σ` contains {lean}`π`, then the complemented permutation
{lean}`Fin.rev ∘ ⇑σ` contains {lean}`Fin.rev ∘ ⇑π`. -/
theorem ContainsPattern.revPerm_mul {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : σ.ContainsPattern π) : (Fin.revPerm * σ).ContainsPattern (Fin.revPerm * π) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun i j => by simpa [Fin.rev_lt_rev] using hf j i⟩

/-- Inversion: if {lean}`σ` contains {lean}`π`, then $`\sigma^{-1}` contains $`\pi^{-1}`. -/
theorem ContainsPattern.inv {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : σ.ContainsPattern π) : σ⁻¹.ContainsPattern π⁻¹ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨OrderEmbedding.ofStrictMono (fun j => σ (f (π⁻¹ j))) fun a b hab => ?_, fun i j => ?_⟩
  · exact (hf _ _).2 (by simpa using hab)
  · simp

/-- {lean}`⇑σ ∘ Fin.rev` contains {lean}`⇑π ∘ Fin.rev` if and only if {lean}`σ` contains {lean}`π`.
-/
@[simp]
theorem containsPattern_mul_revPerm_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {π : Equiv.Perm (Fin k)} :
    (σ * Fin.revPerm).ContainsPattern (π * Fin.revPerm) ↔ σ.ContainsPattern π :=
  ⟨fun h => by simpa [mul_assoc] using h.mul_revPerm, ContainsPattern.mul_revPerm⟩

/-- {lean}`Fin.rev ∘ ⇑σ` contains {lean}`Fin.rev ∘ ⇑π` if and only if {lean}`σ` contains {lean}`π`.
-/
@[simp]
theorem containsPattern_revPerm_mul_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {π : Equiv.Perm (Fin k)} :
    (Fin.revPerm * σ).ContainsPattern (Fin.revPerm * π) ↔ σ.ContainsPattern π :=
  ⟨fun h => by simpa [← mul_assoc] using h.revPerm_mul, ContainsPattern.revPerm_mul⟩

/-- $`\sigma^{-1}` contains $`\pi^{-1}` if and only if {lean}`σ` contains {lean}`π`. -/
@[simp]
theorem containsPattern_inv_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)} :
    σ⁻¹.ContainsPattern π⁻¹ ↔ σ.ContainsPattern π :=
  ⟨fun h => by simpa using h.inv, ContainsPattern.inv⟩

end Equiv.Perm
