/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import TauCeti.Data.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinite Ramsey theorem

For every $`m : \mathbb{N}`, every colouring of the $`m`-element subsets of an infinite set with
finitely many colours has an infinite monochromatic subset: an infinite set all of whose
$`m`-element subsets have the same colour. This is Ramsey's theorem $`\omega \to (\omega)^m_k`. The
finite Ramsey theorem for hypergraphs is
{name (scope := "TauCeti.Combinatorics.Ramsey.Hypergraph")}`TauCeti.hypergraphRamseyProp_iff`.

Colourings are functions $`\chi : \operatorname{Finset}(\alpha) \to K`, of which only the values on
$`m`-element sets matter, as in
{name (scope := "TauCeti.Combinatorics.Ramsey.Hypergraph")}`Finset.exists_monochromatic_subset_of_hypergraphRamseyNumber_le`.
Finiteness of $`K` cannot be dropped for $`m \ge 1`: an injective colouring of the finite subsets of
$`\mathbb{N}` by $`\mathbb{N}` has no monochromatic set with two distinct $`m`-element subsets, so
no infinite monochromatic set.

## Main results

* {forward}`Set.Infinite.exists_infinite_monochromatic_subset`: the infinite Ramsey theorem. Every
  infinite set $`S` has an infinite subset $`H` whose $`m`-element subsets all have one colour.
* {forward}`Set.Infinite.exists_infinite_monochromatic_subset_list`: the same statement for
  colourings of strictly increasing lists of length $`m` in a linear order, the form in which
  $`m`-element subsets of $`\mathbb{N}` are coded as increasing $`m`-tuples in computability theory
  and reverse mathematics.
* {forward (full := TauCeti.exists_strictMono_monochromatic)}`exists_strictMono_monochromatic`: the
  subsequence form over $`\mathbb{N}`. Some strictly increasing
  $`\varphi : \mathbb{N} \to \mathbb{N}` maps every $`m`-element set to a set of one colour.

## Implementation notes

The theorem is proved first for subsets of $`\mathbb{N}`, by induction on $`m`. For an infinite
$`B \subseteq \mathbb{N}` with least element $`a`, the induction hypothesis, applied to
$`A \mapsto \chi(\operatorname{insert}(a, A))` on the elements of $`B` above $`a`, gives an infinite
subset and a colour. Iterating this from $`S` produces a strictly increasing sequence
$`a_0 < a_1 < \cdots` of least elements, each $`a_j` with $`j > i` lying in the set chosen at step
$`i`. By the pigeonhole principle infinitely many steps share a colour, and the corresponding $`a_i`
form the monochromatic set. An arbitrary infinite set contains a copy of $`\mathbb{N}`
({name}`Set.Infinite.natEmbedding`), which transfers the theorem.

## References

* F. P. Ramsey, _On a problem of formal logic_, Proceedings of the London Mathematical Society
  (2) 30 (1930), 264–286, Theorem A.
* R. Diestel, _Graph Theory_, sixth edition, Theorem 9.1.2.
-/

public section

open Finset Function

namespace TauCeti

variable {K : Type*} [Finite K]

/-- The induction step of the infinite Ramsey theorem on $`\mathbb{N}`, from uniformity {lean}`m` to
$`m + 1`. -/
private theorem exists_infinite_monochromatic_subset_nat_succ {m : ℕ}
    (ih : ∀ S : Set ℕ, S.Infinite → ∀ χ : Finset ℕ → K,
      ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset ℕ, ↑A ⊆ H → #A = m → χ A = k)
    {S : Set ℕ} (hS : S.Infinite) (χ : Finset ℕ → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset ℕ, ↑A ⊆ H → #A = m + 1 → χ A = k := by
  -- One refinement step: from an infinite `B` with least element `sInf B`, an infinite subset of
  -- the elements above `sInf B` on which `A ↦ χ (insert (sInf B) A)` has a single colour.
  have step (B : {B : Set ℕ // B.Infinite}) : ∃ (k : K) (C : {C : Set ℕ // C.Infinite}),
      C.val ⊆ B.val \ Set.Iic (sInf B.val) ∧
        ∀ A : Finset ℕ, ↑A ⊆ C.val → #A = m → χ (insert (sInf B.val) A) = k := by
    obtain ⟨k, C, hCB, hC, hχ⟩ :=
      ih _ (B.property.sdiff (Set.finite_Iic_nat _)) fun A ↦ χ (insert (sInf B.val) A)
    exact ⟨k, ⟨C, hC⟩, hCB, hχ⟩
  choose col next hnext hcol using step
  -- Iterating the step from `S`, with `a i` the least element of the `i`-th set.
  let seq : ℕ → {B : Set ℕ // B.Infinite} := fun i ↦ next^[i] ⟨S, hS⟩
  have seq_succ (i : ℕ) : seq (i + 1) = next (seq i) := iterate_succ_apply' _ _ _
  have hle : next ≤ id := fun B ↦ (hnext B).trans Set.sdiff_subset
  have anti : Antitone fun i ↦ (seq i).val := fun _ _ hij ↦
    antitone_iterate_of_le_id hle hij ⟨S, hS⟩
  let a : ℕ → ℕ := fun i ↦ sInf (seq i).val
  have a_mem (i : ℕ) : a i ∈ (seq i).val := Nat.sInf_mem (seq i).property.nonempty
  have a_mem_next {i j : ℕ} (hij : i < j) : a j ∈ (next (seq i)).val := by
    rw [← seq_succ]
    exact anti hij (a_mem j)
  have a_strictMono : StrictMono a := fun i j hij ↦
    not_le.1 (hnext _ (a_mem_next hij)).2
  -- Infinitely many steps share a colour `k`.
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber fun i ↦ col (seq i)
  have hI : {i | col (seq i) = k}.Infinite := Set.infinite_coe_iff.1 hk
  refine ⟨k, a '' {i | col (seq i) = k}, ?_, hI.image a_strictMono.injective.injOn, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact anti (Nat.zero_le i) (a_mem i)
  · intro A hA hcard
    obtain ⟨x, B, hlt, rfl⟩ := (card_pos.1 (by omega) : A.Nonempty).exists_forall_lt_insert_eq
    have hxB : x ∉ B := fun h ↦ lt_irrefl x (hlt x h)
    obtain ⟨i, hi, rfl⟩ := hA (mem_insert_self _ _)
    -- The elements of `A` above its least element `a i` lie in the set chosen at step `i`.
    have hsub : ↑B ⊆ (next (seq i)).val := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := hA (mem_insert_of_mem hy)
      exact a_mem_next (a_strictMono.lt_iff_lt.1 (hlt _ hy))
    rw [card_insert_of_notMem hxB] at hcard
    rw [← hi]
    exact hcol (seq i) B hsub (by omega)

/-- The infinite Ramsey theorem on $`\mathbb{N}`. -/
private theorem exists_infinite_monochromatic_subset_nat (m : ℕ) {S : Set ℕ} (hS : S.Infinite)
    (χ : Finset ℕ → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset ℕ, ↑A ⊆ H → #A = m → χ A = k := by
  induction m generalizing S χ with
  | zero => exact ⟨χ ∅, S, subset_rfl, hS, fun A _ hA ↦ by rw [card_eq_zero.1 hA]⟩
  | succ m ih => exact exists_infinite_monochromatic_subset_nat_succ (fun _ h χ ↦ ih h χ) hS χ

end TauCeti

/-- *The infinite Ramsey theorem.* For a colouring {lean}`χ` of the finite subsets of a type with
finitely many colours, every infinite set {lean}`S` has an infinite subset $`H` all of whose
{lean}`m`-element subsets have the same colour. -/
theorem Set.Infinite.exists_infinite_monochromatic_subset {α K : Type*} [Finite K] {S : Set α}
    (hS : S.Infinite) (m : ℕ) (χ : Finset α → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset α, ↑A ⊆ H → #A = m → χ A = k := by
  classical
  -- Transfer along an embedding of `ℕ` into `S`.
  let f : ℕ → α := fun n ↦ Set.Infinite.natEmbedding S hS n
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding S hS).injective
  obtain ⟨k, H, -, hH, hχ⟩ := TauCeti.exists_infinite_monochromatic_subset_nat m
    Set.infinite_univ fun A ↦ χ (A.image f)
  refine ⟨k, f '' H, ?_, hH.image hf.injOn, ?_⟩
  · rintro _ ⟨n, -, rfl⟩
    exact (Set.Infinite.natEmbedding S hS n).property
  · intro A hA hcard
    obtain ⟨B, hBH, rfl⟩ := Finset.subset_set_image_iff.1 hA
    exact hχ B hBH (by rwa [Finset.card_image_of_injective _ hf] at hcard)

/-- *The infinite Ramsey theorem for increasing tuples.* For a colouring {lean}`χ` of the lists in a
linear order with finitely many colours, every infinite set {lean}`S` has an infinite subset $`H`
such that all strictly increasing lists of length {lean}`m` with entries in $`H` have the same
colour. -/
theorem Set.Infinite.exists_infinite_monochromatic_subset_list {α K : Type*} [LinearOrder α]
    [Finite K] {S : Set α} (hS : S.Infinite) (m : ℕ) (χ : List α → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧
      ∀ l : List α, l.SortedLT → l.length = m → (∀ x ∈ l, x ∈ H) → χ l = k := by
  classical
  obtain ⟨k, H, hHS, hH, hχ⟩ :=
    hS.exists_infinite_monochromatic_subset m fun A ↦ χ (A.sort (· ≤ ·))
  refine ⟨k, H, hHS, hH, fun l hl hlen hlH ↦ ?_⟩
  have := hχ l.toFinset (fun x hx ↦ hlH x (List.mem_toFinset.1 hx))
    (by rw [List.toFinset_card_of_nodup hl.nodup, hlen])
  rwa [hl.sort_toFinset] at this

namespace TauCeti

variable {K : Type*} [Finite K]

/-- *The infinite Ramsey theorem, subsequence form.* For a colouring {lean}`χ` of the finite sets of
natural numbers with finitely many colours, some strictly increasing
$`\varphi : \mathbb{N} \to \mathbb{N}` sends all {lean}`m`-element sets to sets of the same colour.
-/
theorem exists_strictMono_monochromatic (χ : Finset ℕ → K) (m : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k, ∀ A : Finset ℕ, #A = m → χ (A.image φ) = k := by
  obtain ⟨k, H, -, hH, hχ⟩ :=
    Set.infinite_univ.exists_infinite_monochromatic_subset m χ
  refine ⟨Nat.nth (· ∈ H), Nat.nth_strictMono hH, k, fun A hA ↦ hχ _ ?_ ?_⟩
  · exact coe_image_subset_range.trans (Nat.range_nth_of_infinite hH).le
  · exact (card_image_of_injective _ (Nat.nth_strictMono hH).injective).trans hA

end TauCeti
