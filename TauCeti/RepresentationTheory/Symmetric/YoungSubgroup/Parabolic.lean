/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.GroupTheory.Perm.Poincare
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Basic
public import TauCeti.RepresentationTheory.Symmetric.Relabel
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.StandardTableau.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.RepresentationTheory.Symmetric.TableauSubgroupConjugacy
import scripts.DocRoles

set_option doc.verso true

/-!
# Young subgroups as standard parabolic subgroups of $`S_n`

For a partition $`\mu` of $`n`, the decreasing parts $`\mu_1 \ge \mu_2 \ge \cdots` partition
{forward_lean}`Fin n` into consecutive blocks recorded by {forward_lean}`TauCeti.youngBlock μ`. Let
{forward_lean}`TauCeti.youngParabolicSet μ` be the set of simple reflection indices
{forward_lean}`(i : Fin (n - 1))` whose adjacent strands $`i` and $`i + 1` lie in the same block of
$`\mu`.

This file identifies the standard parabolic subgroup
{forward_lean (ns := TauCeti.YoungTableau)}`(permCoxeterSystem n).parabolic (youngParabolicSet μ)`
of the type-$`A` Coxeter system on {forward_lean}`Equiv.Perm (Fin n)` with the Young subgroup
{forward_lean}`TauCeti.youngSubgroup μ`, shows that Coxeter length on
{forward_lean (ns := TauCeti.YoungTableau)}`youngSubgroup μ` splits additively across the block
decomposition {name}`TauCeti.youngSubgroupMulEquiv`, evaluates the parabolic length generating
function as the product of the quantum factorials of the parts of $`\mu`, and characterizes minimal
left-coset representatives as the permutations strictly increasing on every $`\mu`-block. Since
{forward_lean (ns := TauCeti.YoungTableau)}`youngBlock μ` is monotone,
{forward_lean (ns := TauCeti.YoungTableau)}`youngParabolicSet μ` is its set of level indices
{forward_lean (ns := TauCeti.YoungTableau)}`TauCeti.levelParabolicSet (youngBlock μ)`, and the
parabolic identification and the minimal-coset criterion are the case
$`f = \operatorname{youngBlock}(\mu)` of
{name}`TauCeti.parabolic_levelParabolicSet_eq_fiberSubgroup` and
{name}`TauCeti.isMinimalCosetRep_levelParabolicSet_iff`.

## Main definitions

* {forward}`TauCeti.youngParabolicSet`: the set of simple reflection indices
  {forward_lean}`(i : Fin (n - 1))` whose strands $`i` and $`i + 1` belong to the same consecutive
  block of $`\mu`.

## Main results

* {forward}`TauCeti.parabolic_youngParabolicSet_eq_youngSubgroup`: the standard parabolic subgroup
  of {forward_lean (ns := TauCeti.YoungTableau)}`youngParabolicSet μ` in
  {forward_lean (ns := TauCeti.YoungTableau)}`permCoxeterSystem n` is
  {forward_lean (ns := TauCeti.YoungTableau)}`youngSubgroup μ`.
* {forward}`TauCeti.length_coe_youngSubgroup`: the Coxeter length of an element of
  {forward_lean (ns := TauCeti.YoungTableau)}`youngSubgroup μ` is the sum of the Coxeter lengths of
  its block components.
* {forward}`TauCeti.sum_pow_length_youngSubgroup` and
  {forward}`TauCeti.sum_pow_length_parabolic_youngParabolicSet`: the length generating function of a
  Young subgroup is the product of the quantum factorials of the parts of $`\mu`.
* {forward}`TauCeti.isMinimalCosetRep_youngParabolicSet_iff`: $`d` is a minimal left-coset
  representative for {forward_lean (ns := TauCeti.YoungTableau)}`youngParabolicSet μ` if and only if
  $`d` is strictly increasing on each block of $`\mu`.
* {forward}`TauCeti.mem_youngParabolicSet_iff_forall_ne`:
  {forward_lean (ns := TauCeti.YoungTableau)}`i ∈ youngParabolicSet μ` exactly when $`i + 1` is not
  a partial sum of the decreasing parts of $`\mu`.

## References

* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Section 2.4.
* A. Mathas, _Iwahori–Hecke algebras and Schur algebras of the symmetric group_,
  University Lecture Series 15, AMS (1999), Sections 1.3 and 3.1.
-/

public section

namespace TauCeti

open BraidGroup

/-- *The parabolic index set of a partition {lean}`μ` of {lean}`n`:* the simple reflection indices
{forward_lean}`(i : Fin (n - 1))` whose adjacent strands {forward_lean}`strand i` and
{forward_lean}`strandSucc i` lie in the same consecutive block of {lean}`μ`. -/
noncomputable def youngParabolicSet {n : ℕ} (μ : n.Partition) : Set (Fin (n - 1)) :=
  levelParabolicSet (youngBlock μ)

/-- Membership in {lean}`youngParabolicSet μ` means that strands {lean}`i` and $`i + 1` share a
{lean}`μ`-block. -/
@[simp]
theorem mem_youngParabolicSet_iff {n : ℕ} (μ : n.Partition) (i : Fin (n - 1)) :
    i ∈ youngParabolicSet μ ↔ youngBlock μ (strand i) = youngBlock μ (strandSucc i) :=
  mem_levelParabolicSet

/-- Strands {lean}`i` and $`i + 1` share a {lean}`μ`-block exactly when $`i + 1` is not a partial
sum of the decreasingly sorted parts of {lean}`μ`. -/
theorem mem_youngParabolicSet_iff_forall_ne {n : ℕ} (μ : n.Partition) (i : Fin (n - 1)) :
    i ∈ youngParabolicSet μ ↔ ∀ k, ((μ.parts.sort (· ≥ ·)).take k).sum ≠ i + 1 := by
  rw [youngParabolicSet, ← levelParabolicSet_comp Fin.val_injective]
  exact mem_levelParabolicSet_iff_forall_ne (fun x k ↦ youngBlock_lt_iff μ x k) i

/-- An adjacent transposition belongs to {lean}`youngSubgroup μ` if and only if its index lies in
{lean}`youngParabolicSet μ`. -/
theorem transposition_mem_youngSubgroup_iff {n : ℕ} (μ : n.Partition) (i : Fin (n - 1)) :
    transposition i ∈ youngSubgroup μ ↔ i ∈ youngParabolicSet μ := by
  rw [mem_youngSubgroup_iff, mem_youngParabolicSet_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hi := congrFun h (strand i)
    rwa [Function.comp_apply, transposition_apply_strand, eq_comm] at hi
  · ext x
    rw [Function.comp_apply, transposition_eq_swap]
    rcases eq_or_ne x (strand i) with rfl | hx₁
    · rw [Equiv.swap_apply_left, h]
    · rcases eq_or_ne x (strandSucc i) with rfl | hx₂
      · rw [Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hx₁ hx₂]

/-- The parabolic index set of the single-row partition $`(n)` is the full generator set. -/
@[simp]
theorem youngParabolicSet_indiscrete (n : ℕ) :
    youngParabolicSet (Nat.Partition.indiscrete n) = Set.univ := by
  ext i
  rw [← transposition_mem_youngSubgroup_iff, youngSubgroup_indiscrete]
  simp

/-- The parabolic index set of the single-column partition $`(1^n)` is empty. -/
@[simp]
theorem youngParabolicSet_ones (n : ℕ) :
    youngParabolicSet (Nat.Partition.ones n) = ∅ := by
  ext i
  rw [← transposition_mem_youngSubgroup_iff, youngSubgroup_ones, Subgroup.mem_bot,
    Set.mem_empty_iff_false, iff_false]
  intro h
  have hi := Equiv.Perm.congr_fun h (strand i)
  rw [transposition_apply_strand, Equiv.Perm.one_apply] at hi
  exact strand_ne_strandSucc i hi.symm

/-- *The Young subgroup of {lean}`μ` is the standard parabolic subgroup of
{lean}`youngParabolicSet μ` in {lean}`permCoxeterSystem n`.* -/
theorem parabolic_youngParabolicSet_eq_youngSubgroup {n : ℕ} (μ : n.Partition) :
    (permCoxeterSystem n).parabolic (youngParabolicSet μ) = youngSubgroup μ := by
  rw [youngSubgroup_eq_fiberSubgroup, youngParabolicSet]
  exact parabolic_levelParabolicSet_eq_fiberSubgroup (youngBlock_mono μ)

/-! ### Coxeter length and Poincaré polynomial on a Young subgroup -/

/-- Applying a Young-subgroup element in block coordinates acts independently on each block. -/
theorem coe_youngSubgroup_youngBlocksEquiv {n : ℕ} (μ : n.Partition) (σ : youngSubgroup μ)
    (i : Fin (μ.parts.sort (· ≥ ·)).length) (a : Fin ((μ.parts.sort (· ≥ ·)).get i)) :
    (σ : Equiv.Perm (Fin n)) (youngBlocksEquiv μ ⟨i, a⟩) =
      youngBlocksEquiv μ ⟨i, youngSubgroupMulEquiv μ σ i a⟩ := by
  apply (youngBlocksEquiv μ).symm.injective
  rw [youngSubgroupMulEquiv_apply_youngBlocksEquiv, Equiv.symm_apply_apply]

/-- *Coxeter length on a Young subgroup is the sum of the Coxeter lengths on its blocks.* -/
theorem length_coe_youngSubgroup {n : ℕ} (μ : n.Partition) (σ : youngSubgroup μ) :
    (permCoxeterSystem n).length (σ : Equiv.Perm (Fin n)) =
      ∑ i, (permCoxeterSystem ((μ.parts.sort (· ≥ ·)).get i)).length
        (youngSubgroupMulEquiv μ σ i) := by
  classical
  simp_rw [permCoxeterSystem_length_eq_card_inversion]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij
    (fun s _ => (youngBlocksEquiv μ ⟨s.1, s.2.1⟩, youngBlocksEquiv μ ⟨s.1, s.2.2⟩))
    (fun ⟨i, a, b⟩ hs => ?_) (fun ⟨i, a, b⟩ _ ⟨j, c, e⟩ _ h => ?_) (fun ⟨p, q⟩ hpq => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs ⊢
    rw [coe_youngSubgroup_youngBlocksEquiv, coe_youngSubgroup_youngBlocksEquiv,
      youngBlocksEquiv_lt_youngBlocksEquiv_iff, youngBlocksEquiv_lt_youngBlocksEquiv_iff]
    exact ⟨Or.inr ⟨rfl, Fin.lt_def.mp hs.1⟩, Or.inr ⟨rfl, Fin.lt_def.mp hs.2⟩⟩
  · rw [Prod.mk.injEq] at h
    have h₁ := (youngBlocksEquiv μ).injective h.1
    have h₂ := (youngBlocksEquiv μ).injective h.2
    cases h₁
    cases h₂
    rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    obtain ⟨⟨i, a⟩, rfl⟩ := (youngBlocksEquiv μ).surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := (youngBlocksEquiv μ).surjective q
    rw [coe_youngSubgroup_youngBlocksEquiv, coe_youngSubgroup_youngBlocksEquiv,
      youngBlocksEquiv_lt_youngBlocksEquiv_iff, youngBlocksEquiv_lt_youngBlocksEquiv_iff] at hpq
    rcases hpq with ⟨hij | ⟨hij, hab⟩, hji | ⟨hji, hba⟩⟩
    · exact absurd hji hij.not_gt
    · exact absurd hji.symm hij.ne
    · subst hij
      exact absurd hji (lt_irrefl _)
    · subst hij
      refine ⟨⟨i, (a, b)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨Fin.lt_def.mpr hab, Fin.lt_def.mpr hba⟩

/-- *The length generating function of {lean}`youngSubgroup μ` is the product of the quantum
factorials of the parts of {lean}`μ`.* -/
theorem sum_pow_length_youngSubgroup {R : Type*} [CommSemiring R] (x : R) {n : ℕ}
    (μ : n.Partition) [Fintype (youngSubgroup μ)] :
    (∑ σ : youngSubgroup μ, x ^ (permCoxeterSystem n).length (σ : Equiv.Perm (Fin n))) =
      (μ.parts.map fun p => ∏ d ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range d, x ^ j).prod := by
  set L := μ.parts.sort (· ≥ ·)
  set f : ℕ → R := fun p => ∏ d ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range d, x ^ j
  calc
    (∑ σ : youngSubgroup μ, x ^ (permCoxeterSystem n).length (σ : Equiv.Perm (Fin n)))
        = ∑ σ : youngSubgroup μ,
            ∏ i : Fin L.length,
              x ^ (permCoxeterSystem (L.get i)).length (youngSubgroupMulEquiv μ σ i) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [length_coe_youngSubgroup, Finset.prod_pow_eq_pow_sum]
    _ = ∑ p : (∀ i : Fin L.length, Equiv.Perm (Fin (L.get i))),
          ∏ i : Fin L.length, x ^ (permCoxeterSystem (L.get i)).length (p i) :=
          (youngSubgroupMulEquiv μ).toEquiv.sum_comp fun p =>
            ∏ i : Fin L.length, x ^ (permCoxeterSystem (L.get i)).length (p i)
    _ = ∏ i : Fin L.length,
          ∑ τ : Equiv.Perm (Fin (L.get i)), x ^ (permCoxeterSystem (L.get i)).length τ :=
          (Fintype.prod_sum fun (i : Fin L.length) (τ : Equiv.Perm (Fin (L.get i))) =>
            x ^ (permCoxeterSystem (L.get i)).length τ).symm
    _ = ∏ i : Fin L.length, f (L.get i) :=
          Finset.prod_congr rfl fun i _ => sum_pow_permCoxeterSystem_length x _
    _ = (μ.parts.map f).prod := by
          simp_rw [List.get_eq_getElem]
          rw [Fin.prod_univ_fun_getElem L f, ← Multiset.prod_coe, ← Multiset.map_coe]
          simp [L]

/-- *The length generating function of the standard parabolic subgroup
{lean}`(permCoxeterSystem n).parabolic (youngParabolicSet μ)` is the product of the quantum
factorials of the parts of {lean}`μ`.* -/
theorem sum_pow_length_parabolic_youngParabolicSet {R : Type*} [CommSemiring R] (x : R) {n : ℕ}
    (μ : n.Partition)
    [Fintype ((permCoxeterSystem n).parabolic (youngParabolicSet μ))] :
    (∑ σ : (permCoxeterSystem n).parabolic (youngParabolicSet μ),
        x ^ (permCoxeterSystem n).length (σ : Equiv.Perm (Fin n))) =
      (μ.parts.map fun p => ∏ d ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range d, x ^ j).prod := by
  classical
  let e : (permCoxeterSystem n).parabolic (youngParabolicSet μ) ≃ youngSubgroup μ :=
    Equiv.subtypeEquivRight fun σ => by rw [parabolic_youngParabolicSet_eq_youngSubgroup]
  rw [Fintype.sum_equiv e
    (fun σ => x ^ (permCoxeterSystem n).length (σ : Equiv.Perm (Fin n)))
    (fun σ => x ^ (permCoxeterSystem n).length (σ : Equiv.Perm (Fin n)))
    (fun _ => rfl)]
  exact sum_pow_length_youngSubgroup x μ

/-! ### Minimal left-coset representatives -/

/-- *A permutation {lean}`d` is a minimal left-coset representative for {lean}`youngParabolicSet μ`
if and only if {lean}`d` is strictly increasing on each {lean}`μ`-block.* -/
theorem isMinimalCosetRep_youngParabolicSet_iff {n : ℕ} (μ : n.Partition)
    (d : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).IsMinimalCosetRep (youngParabolicSet μ) d ↔
      ∀ ⦃x y : Fin n⦄, youngBlock μ x = youngBlock μ y → x < y → d x < d y := by
  rw [youngParabolicSet, isMinimalCosetRep_levelParabolicSet_iff (youngBlock_mono μ)]
  exact ⟨fun h _ _ hblk hxy ↦ h hxy hblk, fun h _ _ hxy hblk ↦ h hblk hxy⟩

/-! ### Relabelling standard tableaux and row-column disjointness -/

open YoungTableau

/-- The adjacent row generators of the row-reading tableau are exactly the Young generators. -/
@[simp]
theorem _root_.YoungDiagram.levelParabolicSet_rowIndex_rowSuperstandard (μ : YoungDiagram) :
    levelParabolicSet (rowIndex (StandardYoungTableau.rowSuperstandard μ).toTableau) =
      youngParabolicSet (shapePartition μ) := by
  have h : rowIndex (StandardYoungTableau.rowSuperstandard μ).toTableau =
      Fin.val ∘ youngBlock (shapePartition μ) :=
    funext (YoungTableau.rowIndex_rowSuperstandard μ)
  rw [h, youngParabolicSet]
  exact levelParabolicSet_comp Fin.val_injective _

/-- Relabelling between standard tableaux preserves the order of labels in each source row,
so it is minimal for the adjacent row parabolic. -/
theorem StandardYoungTableau.isMinimalCosetRep_relabelPerm_rowIndex {μ : YoungDiagram}
    (s t : StandardYoungTableau μ) :
    (permCoxeterSystem μ.card).IsMinimalCosetRep (levelParabolicSet (rowIndex s.toTableau))
      (relabelPerm s.toTableau t.toTableau) := by
  apply isMinimalCosetRep_levelParabolicSet_of_lt
  intro x y hxy hrow
  have hcol := (s.lt_iff_colIndex_lt hrow).mp hxy
  simp only [relabelPerm_apply]
  apply t.lt_of_colIndex_lt
  · simpa only [rowIndex_apply, ← rowIndex_def] using hrow
  · simpa only [colIndex_apply, ← colIndex_def] using hcol

/-- Relabelling between standard tableaux preserves the order of labels in each source column,
so it is minimal for the adjacent column parabolic. -/
theorem StandardYoungTableau.isMinimalCosetRep_relabelPerm_colIndex {μ : YoungDiagram}
    (s t : StandardYoungTableau μ) :
    (permCoxeterSystem μ.card).IsMinimalCosetRep (levelParabolicSet (colIndex s.toTableau))
      (relabelPerm s.toTableau t.toTableau) := by
  apply isMinimalCosetRep_levelParabolicSet_of_lt
  intro x y hxy hcol
  have hrow := (s.lt_iff_rowIndex_lt hcol).mp hxy
  simp only [relabelPerm_apply]
  apply t.lt_of_rowIndex_lt
  · simpa only [colIndex_apply, ← colIndex_def] using hcol
  · simpa only [rowIndex_apply, ← rowIndex_def] using hrow

/-- The adjacent row parabolic of a tableau is disjoint from the column parabolic of any
same-shape tableau transported along their relabelling permutation. Standardness is unnecessary. -/
theorem YoungTableau.disjoint_parabolic_rowIndex_map_conj_relabelPerm {μ : YoungDiagram}
    (s t : YoungTableau μ) :
    Disjoint ((permCoxeterSystem μ.card).parabolic (levelParabolicSet (rowIndex s)))
      (((permCoxeterSystem μ.card).parabolic (levelParabolicSet (colIndex t))).map
        (MulAut.conj (relabelPerm t s)).toMonoidHom) := by
  have hconj : (colSubgroup t).map (MulAut.conj (relabelPerm t s)).toMonoidHom =
      colSubgroup s := by
    rw [← colSubgroup_relabel, relabel_relabelPerm]
  apply (disjoint_rowSubgroup_colSubgroup s).mono
  · rw [rowSubgroup_def]
    exact parabolic_levelParabolicSet_le_fiberSubgroup _
  · rw [← hconj]
    apply Subgroup.map_mono
    rw [colSubgroup_def]
    exact parabolic_levelParabolicSet_le_fiberSubgroup _

end TauCeti
