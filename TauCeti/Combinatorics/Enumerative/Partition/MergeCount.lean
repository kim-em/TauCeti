/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import Mathlib.GroupTheory.Perm.DomMulAct
import TauCeti.Combinatorics.Young.Partitions
import scripts.DocRoles

set_option doc.verso true

/-!
# Merging the parts of a partition into those of another

For partitions $`\mu` and $`\nu` of $`n`, with parts $`\mu_0 \ge \mu_1 \ge \cdots` and
$`\nu_0 \ge \nu_1 \ge \cdots`, the *merge count* {forward_lean}`Nat.Partition.mergeCount μ ν` is the
number of maps $`\varphi` from the parts of $`\mu` to the parts of $`\nu` such that, for every $`j`,
the parts $`\mu_i` with $`\varphi i = j` add up to $`\nu_j`: the number of ways of obtaining $`\nu`
by merging the parts of $`\mu` into groups. The parts are numbered by their rows in the Young
diagram, so $`\varphi` is a map $`\operatorname{Fin}(\ell(\mu)) \to \operatorname{Fin}(\ell(\nu))`,
and two equal parts of $`\mu` count as different.

This is the transition matrix from the power sums to the monomial symmetric functions,
$`p_\mu = \sum_\nu \operatorname{mergeCount}(\mu, \nu) \, m_\nu` (Macdonald I.6, the matrix
$`L(p, m)`; Stanley, Proposition 7.7.1): expanding
$`p_\mu = \prod_i \left(\sum_k x_k^{\mu_i}\right)` chooses a letter $`x_{\varphi i}` for each part,
and the coefficient of the sorted monomial of $`\nu` counts the choices whose fibres have the sizes
of the parts of $`\nu`. In an alphabet larger than the number of parts of $`\nu`, the letters naming
no part of $`\nu` are never chosen; {forward}`Nat.Partition.mergeCount_eq_card` states the count in
this form.

The matrix is triangular for dominance: merging parts only increases the partial sums of the sorted
parts, so a merge of $`\mu` into $`\nu` exists only if $`\nu` dominates $`\mu`
({forward}`Nat.Partition.dominates_of_mergeCount_ne_zero`). On the diagonal, a merge of $`\mu` into
itself is a permutation of the parts preserving their sizes, so
$`\operatorname{mergeCount}(\mu, \mu) = \prod_j m_j(\mu)!`, where $`m_j(\mu)` is the multiplicity of
$`j` as a part of $`\mu` ({forward}`Nat.Partition.mergeCount_self`).

## Main definitions

* {forward_lean}`Nat.Partition.mergeCount μ ν`: the number of ways of merging the parts of $`\mu`
  into those of $`\nu`.

## Main results

* {forward}`Nat.Partition.mergeCount_eq_card`: the merges, with the parts of $`\nu` named by the
  letters of any alphabet into which they embed.
* {forward}`Nat.Partition.dominates_of_mergeCount_ne_zero`: if $`\mu` can be merged into $`\nu`,
  then $`\nu` dominates $`\mu`.
* {forward}`Nat.Partition.mergeCount_self`:
  $`\operatorname{mergeCount}(\mu, \mu) = \prod_j m_j(\mu)!`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 6, the matrix $`L(p, m)` and its triangularity.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Proposition 7.7.1.
-/

public section

namespace Nat.Partition

open Finset YoungDiagram

variable {n : ℕ}

/-- *The number of ways of merging the parts of {lean}`μ` into those of {lean}`ν`*: the number of
maps $`\varphi` from the rows of the Young diagram of {lean}`μ` to those of {lean}`ν` such that, for
every row $`j` of {lean}`ν`, the rows of {lean}`μ` sent to $`j` have total length $`\nu_j`. It is
the coefficient of the monomial symmetric function $`m_{\nu}` in the power-sum product $`p_{\mu}`.
-/
def mergeCount (μ ν : n.Partition) : ℕ :=
  #{φ : Fin μ.parts.card → Fin ν.parts.card |
    ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition ν).rowLen j}

theorem mergeCount_def (μ ν : n.Partition) :
    mergeCount μ ν = #{φ : Fin μ.parts.card → Fin ν.parts.card |
      ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition ν).rowLen j} :=
  (rfl)

/-- *The merges of {lean}`μ` into {lean}`ν`, in any alphabet.* Name the parts of {lean}`ν` by
letters of an alphabet {lean}`τ` through an injective map {lean}`g`, and let
$`w : \tau \to \mathbb{N}` give each letter the size of the part it names, and $`0` to the letters
naming no part. Then the merges of {lean}`μ` into {lean}`ν` are the maps from the parts of {lean}`μ`
to {lean}`τ` whose fibre over each letter $`k` has total size $`w(k)`: since the parts of {lean}`μ`
are positive, such a map uses no letter of weight $`0`. -/
theorem mergeCount_eq_card {τ : Type*} [Fintype τ] [DecidableEq τ] (μ ν : n.Partition)
    {g : Fin ν.parts.card → τ} (hg : Function.Injective g) {w : τ → ℕ}
    (hw : ∀ j, w (g j) = (ofPartition ν).rowLen j) (hw₀ : ∀ k, k ∉ Set.range g → w k = 0) :
    mergeCount μ ν =
      #{φ : Fin μ.parts.card → τ | ∀ k, ∑ i with φ i = k, (ofPartition μ).rowLen i = w k} := by
  rw [mergeCount_def]
  refine card_bij (fun ψ _ => g ∘ ψ) (fun ψ hψ => mem_filter.mpr ⟨mem_univ _, fun k => ?_⟩)
    (fun ψ₁ _ ψ₂ _ h => funext fun i => hg (congrFun h i)) fun φ hφ => ?_
  · -- `g ∘ ψ` puts the parts sent to `j` on the letter `g j`, and nothing on the other letters.
    replace hψ := (mem_filter.mp hψ).2
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hk
      simp only [Function.comp_apply, hg.eq_iff, hψ j, hw j]
    · rw [hw₀ k hk, sum_eq_zero_iff]
      exact fun i hi => absurd ⟨ψ i, (mem_filter.mp hi).2⟩ hk
  · -- Every letter used by `φ` names a part of `ν`, since its fibre has positive size.
    replace hφ := (mem_filter.mp hφ).2
    have hrange : ∀ i, φ i ∈ Set.range g := fun i => by
      by_contra hi
      have hsum := hφ (φ i)
      rw [hw₀ _ hi, sum_eq_zero_iff] at hsum
      exact (rowLen_ofPartition_pos_iff.mpr i.isLt).ne' (hsum i (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    choose ψ hψ using hrange
    have hφψ : g ∘ ψ = φ := funext hψ
    refine ⟨ψ, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩, hφψ⟩
    rw [← hw j, ← hφ (g j)]
    simp only [← hφψ, Function.comp_apply, hg.eq_iff]

/-- *Merging parts increases dominance*: if the parts of {lean}`μ` can be merged into those of
{lean}`ν`, then {lean}`ν` dominates {lean}`μ`. The first {lean}`k` parts of {lean}`μ` are merged
into at most {lean}`k` parts of {lean}`ν`, whose total is at most that of the first {lean}`k` parts
of {lean}`ν`. -/
theorem dominates_of_mergeCount_ne_zero {μ ν : n.Partition} (h : mergeCount μ ν ≠ 0) :
    ν.Dominates μ := by
  rw [mergeCount_def, Finset.card_ne_zero] at h
  obtain ⟨φ, hφ⟩ := h
  replace hφ := (mem_filter.mp hφ).2
  refine dominates_iff.mpr fun k => ?_
  rw [← sum_range_rowLen_ofPartition, ← sum_range_rowLen_ofPartition,
    sum_range_rowLen_ofPartition_eq_sum_fin_filter]
  set S := univ.filter fun i : Fin μ.parts.card => (i : ℕ) < k
  -- The first `k` parts of `μ` lie in the fibres of `φ` over the image `φ '' S`.
  calc ∑ i ∈ S, (ofPartition μ).rowLen i
      = ∑ j ∈ S.image φ, ∑ i ∈ S with φ i = j, (ofPartition μ).rowLen i :=
        (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem φ hi) _).symm
    _ ≤ ∑ j ∈ S.image φ, ∑ i with φ i = j, (ofPartition μ).rowLen i :=
        sum_le_sum fun j _ => sum_le_sum_of_subset (filter_subset_filter _ (subset_univ S))
    _ = ∑ j ∈ S.image φ, (ofPartition ν).rowLen j := sum_congr rfl fun j _ => hφ j
    _ ≤ ∑ j ∈ range k, (ofPartition ν).rowLen j := by
        exact sum_rowLen_ofPartition_le_sum_range ν
          (Finset.card_image_le.trans (Fin.card_filter_val_lt.trans_le (min_le_right _ _)))

/-- A merge of {lean}`μ` into itself is a bijection sending each part to a part of the same size:
each part of {lean}`μ` is positive, so every fibre of the merge is nonempty. -/
private theorem bijective_and_rowLen_apply_of_merge_self {μ : n.Partition}
    {φ : Fin μ.parts.card → Fin μ.parts.card}
    (hφ : ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition μ).rowLen j) :
    Function.Bijective φ ∧ ∀ i, (ofPartition μ).rowLen (φ i) = (ofPartition μ).rowLen i := by
  have hsurj : Function.Surjective φ := fun j => by
    obtain ⟨i, hi, -⟩ := exists_ne_zero_of_sum_ne_zero
      ((hφ j).trans_ne (rowLen_ofPartition_pos_iff.mpr j.isLt).ne')
    exact ⟨i, (mem_filter.mp hi).2⟩
  have hinj : Function.Injective φ := Finite.injective_iff_surjective.mpr hsurj
  refine ⟨⟨hinj, hsurj⟩, fun i => ?_⟩
  -- The fibre of the injective map `φ` over `φ i` is `{i}`.
  rw [← hφ (φ i)]
  simp only [hinj.eq_iff, filter_eq', mem_univ, ite_true, sum_singleton]

/-- The merges of {lean}`μ` into itself are the permutations of its parts preserving their sizes. -/
private noncomputable def mergeSelfEquiv (μ : n.Partition) :
    {φ : Fin μ.parts.card → Fin μ.parts.card //
        ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition μ).rowLen j} ≃
      {g : Equiv.Perm (Fin μ.parts.card) //
        (fun i : Fin μ.parts.card => (ofPartition μ).rowLen i) ∘ g =
          fun i : Fin μ.parts.card => (ofPartition μ).rowLen i} where
  toFun φ := ⟨Equiv.ofBijective φ.val (bijective_and_rowLen_apply_of_merge_self φ.property).1,
    funext (bijective_and_rowLen_apply_of_merge_self φ.property).2⟩
  invFun g := ⟨g.val, fun j => by
    obtain ⟨i, rfl⟩ := g.val.surjective j
    simp only [g.val.injective.eq_iff, filter_eq', mem_univ, ite_true, sum_singleton]
    exact (congrFun g.property i).symm⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- *The diagonal of the merge counts*: $`\operatorname{mergeCount}(\mu, \mu) = \prod_j m_j(\mu)!`,
where $`m_j(\mu)` is the multiplicity of $`j` as a part of {lean}`μ`. A merge of {lean}`μ` into
itself permutes the parts of each size among themselves. -/
theorem mergeCount_self (μ : n.Partition) :
    mergeCount μ μ = ∏ j ∈ μ.parts.toFinset, (μ.parts.count j)! := by
  classical
  set a : Fin μ.parts.card → ℕ := fun i => (ofPartition μ).rowLen i
  have ha : univ.val.map a = μ.parts := map_univ_rowLen_ofPartition μ
  rw [mergeCount_def, ← Fintype.card_subtype, Fintype.card_congr (mergeSelfEquiv μ),
    DomMulAct.stabilizer_card']
  have himage : univ.image a = μ.parts.toFinset := by
    ext j
    rw [mem_image, Multiset.mem_toFinset]
    conv_rhs => rw [← ha]
    simp
  refine prod_congr himage fun j _ => congrArg Nat.factorial ?_
  conv_rhs => rw [← ha]
  rw [Fintype.card_subtype, Multiset.count_map, card_def, filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

end Nat.Partition
