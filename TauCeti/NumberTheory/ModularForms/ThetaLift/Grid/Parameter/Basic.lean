/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Gap
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Signature
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.PrefixCount
import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Doubled parameters of the theta-lift grids

At one infinite place, with source rank $`k`, base weight $`\kappa`, half-gap $`g`, $`m` lifts,
block length $`t` and offset $`o`, the node $`(i, j)` of a grid has the index type
{name}`TauCeti.ThetaLift.GridIndex` applied to enlarged, $`k - 1 + m`, $`t`, $`i` and $`j`: the
base, then $`i` blocks of the first kind and $`j` blocks of the second kind. Its _doubled parameter_
{forward}`TauCeti.ThetaLift.gridParam` is the vector $`g(i, j)` of the node in the ordinary grid
(enlarged being {name}`Bool.false`) and the vector $`\operatorname{gTilde}(i, j)` in the enlarged
grid (enlarged being {name}`Bool.true`); the doubled parameter of the space at a node of the
enlarged grid is $`-\operatorname{gTilde}(i, j)`. It is $`2 \varsigma_n + e` on the base index $`n`,
where {forward_lean}`ς = TauCeti.OneSidedBound.targetParameter k κ g` and $`e` is $`1` in the
enlarged grid and $`0` otherwise; the $`l`-th block of the first kind is the doubled block of length
$`t + e` centred at $`\kappa_{l+1}`, and the $`l`-th block of the second kind the doubled block of
length $`t - e` centred at $`-\kappa_{o+l+1}`, where $`\kappa_a = \kappa + (2 a + 1) g`. In the
ordinary grid all entries are lowered by $`1` when $`i + j` is odd. The entries before the lowering
are {forward}`TauCeti.ThetaLift.gridEntry`.

Let $`i \le m` and $`o + j \le m`, let the stem of the centre system
{name}`TauCeti.OneSidedBound.thetaGridCenterSystem` at $`k, \kappa, g, m, t` and enlarged have
$`k - 1 + m + e` entries (as it does for $`0 < g` and $`k \le k / 2 + \kappa + 2 g`, by
{name}`TauCeti.OneSidedBound.card_thetaGridCenterSystem_stem`), and let $`k - 1 + m` be odd when
$`i + j` is. Then the entries {forward (full := TauCeti.ThetaLift.gridEntry)}`gridEntry` are the
raised entries $`\lambda^+_B` of the parameter $`\lambda_B` of the system for the set
{forward_lean}`TauCeti.ThetaLift.gridBlocks m o i j` of the up centres $`\kappa_{l+1}`, $`l < i`,
and the down centres $`-\kappa_{l+1}`, $`o \le l < o + j`: the lowering of the node is that of the
system ({forward}`TauCeti.ThetaLift.gridParam_add_lowering`), the rank of the node is the rank of
$`B` ({forward}`TauCeti.ThetaLift.card_gridIndex_eq_rank`), and the raised entries are the entries
of $`B` ({forward}`TauCeti.ThetaLift.image_gridEntry`). So the doubled parameter is $`\lambda_B` for
signs $`s` exactly when $`s` is $`\sigma` times the sign of the system evaluated at the raised entry
{forward_lean (ns := TauCeti.ThetaLift)}`gridEntry x`
({forward}`TauCeti.ThetaLift.isParam_gridParam_iff`), and it is $`\lambda_B` for the signs of the
system ({forward}`TauCeti.ThetaLift.isParam_gridParam`). For odd $`t < 2 g`, odd $`k - 1 + m` and
the size conditions it then has the gap $`2 g` for these signs
({forward}`TauCeti.ThetaLift.hasGap_gridParam`). An up step $`(i, j) \to (i + 1, j)` with $`i < m`
inserts the up centre $`\kappa_{i+1}` ({forward}`TauCeti.ThetaLift.gridBlocks_succ_left`), and a
down step $`(i, j) \to (i, j + 1)` with $`o + j < m` inserts the down centre $`-\kappa_{o+j+1}`
({forward}`TauCeti.ThetaLift.gridBlocks_succ_right`).

## Main definitions

* {forward}`TauCeti.ThetaLift.gridBlocks`: the centres whose blocks are present at the node
  $`(i, j)`.
* {forward}`TauCeti.ThetaLift.gridEntry`, {forward}`TauCeti.ThetaLift.gridParam`: the doubled
  entries of the node, before and after the lowering.

## Main results

* {forward}`TauCeti.ThetaLift.card_gridIndex_eq_rank`, {forward}`TauCeti.ThetaLift.image_gridEntry`,
  {forward}`TauCeti.ThetaLift.gridParam_add_lowering`: the rank, entries and lowering of the node.
* {forward}`TauCeti.ThetaLift.isParam_gridParam_iff`,
  {forward}`TauCeti.ThetaLift.isParam_gridParam`: the node is $`\lambda_B` up to the signs.
* {forward}`TauCeti.ThetaLift.hasGap_gridParam`: it has the gap $`2 g` for the signs of the system.

## Provenance

the source's grid parameter definition, the source's grid blocks definition, the source's lemma on
an up step of the grid blocks, the source's lemma on a down step of the grid blocks, the source's
lemma on the lowering of the grid parameter, the source's theorem that the grid parameter is a
parameter and the source's injectivity theorem for the grid parameter in
[New/UpperBound/Objects/Parameters.lean][params] of grh-lean (Apache 2.0, Copyright 2026 Anthropic
PBC). Of the source's theorem that the grid parameter is a parameter, this file formalizes the
direct comparison of ranks and entries with those of $`\lambda_B`, leaving the signs as a
hypothesis; the gap replaces the injectivity, which is its projection. There the parameters depend
on admissible data and an infinite place, the index type is split by a chosen equivalence and the
centres are indexed by $`\mathbb{N} \oplus \mathbb{N}`; here they depend on the numbers
$`k \kappa g m t` of main's {name}`TauCeti.OneSidedBound.thetaGridCenterSystem`, on main's
{forward_lean (ns := TauCeti.ThetaLift)}`GridIndex`, and the centres are indexed by
{forward_lean}`Fin m ⊕ Fin m`.

[params]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Parameters.lean
-/

public section

open Finset TauCeti.DiscreteSeries TauCeti.OneSidedBound

namespace TauCeti.ThetaLift

/-! ### The centres present at a node -/

/-- The centres whose blocks are present at the node $`(i, j)` with offset {lean}`o`: the up centres
{forward_lean}`(Sum.inl l : Fin m ⊕ Fin m)` with $`l < i` and the down centres
{forward_lean}`(Sum.inr l : Fin m ⊕ Fin m)` with $`o \le l < o + j`. -/
def gridBlocks (m o i j : ℕ) : Finset (Fin m ⊕ Fin m) :=
  ({l : Fin m | (l : ℕ) < i} : Finset (Fin m)).disjSum
    {l : Fin m | o ≤ (l : ℕ) ∧ (l : ℕ) < o + j}

variable {m o i j : ℕ}

/-- The defining formula of {name}`TauCeti.ThetaLift.gridBlocks`. -/
theorem gridBlocks_def : gridBlocks m o i j =
    ({l : Fin m | (l : ℕ) < i} : Finset (Fin m)).disjSum
      {l : Fin m | o ≤ (l : ℕ) ∧ (l : ℕ) < o + j} :=
  (rfl)

/-- The up centre {lean}`l` is present at the node $`(i, j)` exactly when $`l < i`. -/
@[simp] theorem inl_mem_gridBlocks {l : Fin m} : .inl l ∈ gridBlocks m o i j ↔ (l : ℕ) < i := by
  simp [gridBlocks]

/-- The down centre {lean}`l` is present at the node $`(i, j)` exactly when $`o \le l < o + j`. -/
@[simp] theorem inr_mem_gridBlocks {l : Fin m} :
    .inr l ∈ gridBlocks m o i j ↔ o ≤ (l : ℕ) ∧ (l : ℕ) < o + j := by
  simp [gridBlocks]

/-- No centre is present at the initial node $`(0, 0)`. -/
@[simp] theorem gridBlocks_zero_zero : gridBlocks m o 0 0 = ∅ := by
  ext (l | l) <;> simp

/-- For $`i < m`, the step from $`(i, j)` to $`(i + 1, j)` adds the up centre {lean}`i`. -/
theorem gridBlocks_succ_left (hi : i < m) :
    gridBlocks m o (i + 1) j = insert (.inl ⟨i, hi⟩) (gridBlocks m o i j) := by
  ext (l | l)
  · simp only [inl_mem_gridBlocks, mem_insert, Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp

/-- For $`o + j < m`, the step from $`(i, j)` to $`(i, j + 1)` adds the down centre $`o + j`. -/
theorem gridBlocks_succ_right (hj : o + j < m) :
    gridBlocks m o i (j + 1) = insert (.inr ⟨o + j, hj⟩) (gridBlocks m o i j) := by
  ext (l | l)
  · simp
  · simp only [inr_mem_gridBlocks, mem_insert, Sum.inr.injEq, Fin.ext_iff]
    omega

/-- For $`i \le m` and $`o + j \le m`, there are $`i + j` centres at the node $`(i, j)`. -/
theorem card_gridBlocks (hi : i ≤ m) (hj : o + j ≤ m) : #(gridBlocks m o i j) = i + j := by
  rw [gridBlocks, card_disjSum, Fin.card_filter_val_lt, Fin.card_filter_le_val_lt]
  omega

/-! ### The doubled entries of a node -/

/-- The doubled entries of the node $`(i, j)` with offset {lean}`o`, before the lowering:
$`2 \varsigma_n + e` on the base index $`n`, with {forward_lean}`ς = targetParameter k κ g` and $`e`
equal to {lean}`enlarged.toNat`; the entry $`2 \kappa_{l+1} + (t + e) - 1 - 2 b` at the position
$`b` of the $`l`-th block of the first kind; and $`-2 \kappa_{o+l+1} + (t - e) - 1 - 2 b` at the
position $`b` of the $`l`-th block of the second kind, where $`\kappa_a = \kappa + (2 a + 1) g`. -/
def gridEntry (enlarged : Bool) (k κ g m t o i j : ℕ) :
    GridIndex enlarged (k - 1 + m) t i j → ℤ :=
  Sum.elim (fun n ↦ 2 * targetParameter k κ g n + enlarged.toNat) <|
    Sum.elim
      (fun p ↦ 2 * ((κ : ℤ) + (2 * (p.1 : ℤ) + 3) * g) + (t + enlarged.toNat : ℕ) - 1 -
        2 * (p.2 : ℤ))
      fun p ↦ -2 * ((κ : ℤ) + (2 * ((o + p.1 : ℕ) : ℤ) + 3) * g) + (t - enlarged.toNat : ℕ) - 1 -
        2 * (p.2 : ℤ)

/-- The doubled parameter of the node $`(i, j)` with offset {lean}`o`: the entries
{name}`gridEntry`, all lowered by $`1` in the ordinary grid when $`i + j` is odd. This is $`g(i, j)`
in the ordinary grid and $`\operatorname{gTilde}(i, j)` in the enlarged grid, where the space of the
node has the doubled parameter $`-\operatorname{gTilde}(i, j)`. -/
def gridParam (enlarged : Bool) (k κ g m t o i j : ℕ) :
    GridIndex enlarged (k - 1 + m) t i j → ℤ :=
  fun x ↦ gridEntry enlarged k κ g m t o i j x - if enlarged = false ∧ Odd (i + j) then 1 else 0

variable {enlarged : Bool} {k κ g t : ℕ}

/-- The defining formula of {name}`TauCeti.ThetaLift.gridParam`. -/
theorem gridParam_apply (x : GridIndex enlarged (k - 1 + m) t i j) :
    gridParam enlarged k κ g m t o i j x =
      gridEntry enlarged k κ g m t o i j x - if enlarged = false ∧ Odd (i + j) then 1 else 0 :=
  (rfl)

/-- The entry $`2 \varsigma_n + e` of a base index {lean}`n`. -/
@[simp] theorem gridEntry_inl (n : Fin (k - 1 + m + enlarged.toNat)) :
    gridEntry enlarged k κ g m t o i j (.inl n) = 2 * targetParameter k κ g n + enlarged.toNat :=
  (rfl)

/-- The entry $`2 \kappa_{l+1} + (t + e) - 1 - 2 b` at the position {lean}`b` of the {lean}`l`-th
block of the first kind. -/
@[simp] theorem gridEntry_inr_inl (l : Fin i) (b : Fin (t + enlarged.toNat)) :
    gridEntry enlarged k κ g m t o i j (.inr (.inl (l, b))) =
      2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t + enlarged.toNat : ℕ) - 1 - 2 * (b : ℤ) :=
  (rfl)

/-- The entry $`-2 \kappa_{o+l+1} + (t - e) - 1 - 2 b` at the position {lean}`b` of the {lean}`l`-th
block of the second kind. -/
@[simp] theorem gridEntry_inr_inr (l : Fin j) (b : Fin (t - enlarged.toNat)) :
    gridEntry enlarged k κ g m t o i j (.inr (.inr (l, b))) =
      -2 * ((κ : ℤ) + (2 * ((o + l : ℕ) : ℤ) + 3) * g) + (t - enlarged.toNat : ℕ) - 1 -
        2 * (b : ℤ) :=
  (rfl)

local notation "𝒦" => thetaGridCenterSystem k κ g m t enlarged

/-- For $`i \le m`, $`o + j \le m` and a stem of $`k - 1 + m + e` entries, the rank of the node
$`(i, j)` is the rank of its centres. -/
theorem card_gridIndex_eq_rank (hs : #(𝒦).stem = k - 1 + m + enlarged.toNat) (hi : i ≤ m)
    (hj : o + j ≤ m) :
    Fintype.card (GridIndex enlarged (k - 1 + m) t i j) = (𝒦).rank (gridBlocks m o i j) := by
  have hj' : min m (o + j) - o = j := by omega
  rw [← Nat.card_eq_fintype_card, card_gridIndex]
  simp [CenterSystem.rank_def, hs, gridBlocks_def, sum_disjSum, Fin.card_filter_val_lt,
    min_eq_right hi, Fin.card_filter_le_val_lt, hj']

/-- For $`i \le m` and $`o + j \le m`, the entries of the node $`(i, j)` before the lowering are the
entries of its centres: the stem and the blocks of the centres in {lean}`gridBlocks m o i j`. -/
theorem image_gridEntry (hi : i ≤ m) (hj : o + j ≤ m) :
    univ.image (gridEntry enlarged k κ g m t o i j) = (𝒦).entries (gridBlocks m o i j) := by
  ext y
  simp only [mem_image, mem_univ, true_and, CenterSystem.mem_entries,
    mem_thetaGridCenterSystem_stem, mem_centeredBlock_iff_exists_lt]
  constructor
  · rintro ⟨n | ⟨l, b⟩ | ⟨l, b⟩, rfl⟩
    · exact .inl ⟨n, gridEntry_inl n⟩
    · refine .inr ⟨.inl ⟨l, by omega⟩, by simp, b, by simp, ?_⟩
      simp only [gridEntry_inr_inl, thetaGridCenterSystem_center_inl,
        thetaGridCenterSystem_length_inl]
    · refine .inr ⟨.inr ⟨o + l, by omega⟩, by simp, b, by simp, ?_⟩
      simp only [gridEntry_inr_inr, thetaGridCenterSystem_center_inr,
        thetaGridCenterSystem_length_inr]
      ring
  · rintro (⟨n, rfl⟩ | ⟨l | l, hl, b, hb, rfl⟩)
    · exact ⟨.inl n, gridEntry_inl n⟩
    · rw [inl_mem_gridBlocks] at hl
      rw [thetaGridCenterSystem_length_inl] at hb
      exact ⟨.inr (.inl (⟨l, hl⟩, ⟨b, hb⟩)), by simp⟩
    · rw [inr_mem_gridBlocks] at hl
      rw [thetaGridCenterSystem_length_inr] at hb
      refine ⟨.inr (.inr (⟨l - o, by omega⟩, ⟨b, hb⟩)), ?_⟩
      -- the block of the second kind with number `l - o` is centred at `-κ_{o+(l-o)+1}`
      have hl' : ((o + (l - o) : ℕ) : ℤ) = (l : ℤ) := by omega
      simp only [gridEntry_inr_inr, thetaGridCenterSystem_center_inr,
        thetaGridCenterSystem_length_inr, hl']
      ring

/-- For $`i \le m`, $`o + j \le m`, a stem of $`k - 1 + m + e` entries, and $`k - 1 + m` odd when
$`i + j` is, the lowering of the node $`(i, j)` is the lowering of its centres: raising the doubled
parameter by the lowering of {lean}`gridBlocks m o i j` gives the entries {name}`gridEntry`. -/
theorem gridParam_add_lowering (hs : #(𝒦).stem = k - 1 + m + enlarged.toNat)
    (hr : Odd (i + j) → Odd (k - 1 + m)) (hi : i ≤ m) (hj : o + j ≤ m)
    (x : GridIndex enlarged (k - 1 + m) t i j) :
    gridParam enlarged k κ g m t o i j x + (𝒦).lowering (gridBlocks m o i j) =
      gridEntry enlarged k κ g m t o i j x := by
  rw [gridParam_apply, CenterSystem.lowering_eq_mod_two, hs, card_gridBlocks hi hj]
  by_cases h : Odd (i + j)
  · cases enlarged
    · rw [Nat.odd_iff.1 (Nat.odd_mul.2 ⟨by simpa using hr h, h⟩)]
      simp [h]
    · rw [Nat.even_iff.1 (Nat.even_mul.2 (.inl (by simpa using (hr h).add_one)))]
      simp
  · rw [Nat.even_iff.1 (Nat.even_mul.2 (.inr (Nat.not_odd_iff_even.1 h)))]
    simp [h]

/-- For $`i \le m`, $`o + j \le m`, a stem of $`k - 1 + m + e` entries, and $`k - 1 + m` odd when
$`i + j` is, the doubled parameter of the node $`(i, j)` is the parameter $`\lambda_B` of
{lean}`gridBlocks m o i j` with the signs {lean}`s` and the common sign {lean}`σ` exactly when each
sign $`s(x)` is {lean}`σ` times the sign of the system evaluated at the raised entry
{forward_lean}`gridEntry x`. -/
theorem isParam_gridParam_iff (hs : #(𝒦).stem = k - 1 + m + enlarged.toNat)
    (hr : Odd (i + j) → Odd (k - 1 + m)) (hi : i ≤ m) (hj : o + j ≤ m) {σ : ℤˣ}
    {s : GridIndex enlarged (k - 1 + m) t i j → ℤˣ} :
    (𝒦).IsParam (gridBlocks m o i j) σ s (gridParam enlarged k κ g m t o i j) ↔
      ∀ x, s x = σ * (𝒦).sign (gridBlocks m o i j) (gridEntry enlarged k κ g m t o i j x) := by
  have h := gridParam_add_lowering (t := t) (o := o) hs hr hi hj
  refine ⟨fun hl x ↦ by rw [hl.sign_eq x, h x], fun hσ ↦
    ⟨card_gridIndex_eq_rank hs hi hj, ?_, fun x ↦ by rw [hσ x, h x]⟩⟩
  rw [funext h]
  exact image_gridEntry hi hj

/-- For $`i \le m`, $`o + j \le m`, a stem of $`k - 1 + m + e` entries, and $`k - 1 + m` odd when
$`i + j` is, the doubled parameter of the node $`(i, j)` is the parameter $`\lambda_B` of
{lean}`gridBlocks m o i j` for the signs of the system evaluated at its raised entries. -/
theorem isParam_gridParam (hs : #(𝒦).stem = k - 1 + m + enlarged.toNat)
    (hr : Odd (i + j) → Odd (k - 1 + m)) (hi : i ≤ m) (hj : o + j ≤ m) :
    (𝒦).IsParam (gridBlocks m o i j) 1
      (fun x ↦ (𝒦).sign (gridBlocks m o i j) (gridEntry enlarged k κ g m t o i j x))
      (gridParam enlarged k κ g m t o i j) :=
  (isParam_gridParam_iff hs hr hi hj).2 fun _ ↦ (one_mul _).symm

/-- For odd $`t < 2 g`, odd $`k - 1 + m`, $`k \le k / 2 + \kappa + 2 g`, $`i \le m` and
$`o + j \le m`, the doubled parameter of the node $`(i, j)` has the gap $`2 g` for the signs of the
system at its raised entries: its entries are distinct, and entries of opposite signs are at least
$`4 g` apart. -/
theorem hasGap_gridParam (ht : Odd t) (htg : t < 2 * g) (hr : Odd (k - 1 + m))
    (hk : k ≤ k / 2 + κ + 2 * g) (hi : i ≤ m) (hj : o + j ≤ m) :
    HasGap (2 * g)
      (fun x ↦ (𝒦).sign (gridBlocks m o i j) (gridEntry enlarged k κ g m t o i j x))
      (gridParam enlarged k κ g m t o i j) :=
  (isParam_gridParam (card_thetaGridCenterSystem_stem (by omega) hk) (fun _ ↦ hr) hi
    hj).hasGap_thetaGridCenterSystem ht htg hr hk

end TauCeti.ThetaLift
