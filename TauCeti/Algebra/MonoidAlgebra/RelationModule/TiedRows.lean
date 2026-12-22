/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.RelationModule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rows tied modulo a left ideal

For elements $`\operatorname{gen}_i` of a monoid $`G` and a left ideal $`\mathfrak{a}` of the monoid
algebra $`R[G]`, a row $`(r_i)` over $`R[G]` is *tied* modulo $`\mathfrak{a}` if
$`\sum_i r_i (\operatorname{gen}_i - 1)` lies in $`\mathfrak{a}`
({forward}`TauCeti.MonoidAlgebra.tiedRows`). The tied rows form a left $`R[G]`-submodule, the
preimage of $`\mathfrak{a}` under the map $`R[G]^{\iota} \to R[G]`,
$`e_i \mapsto \operatorname{gen}_i - 1`; modulo $`0` they are the relation module
{name}`TauCeti.MonoidAlgebra.relationModule` of the $`\operatorname{gen}_i`. A square matrix $`B`
whose rows are tied has every entry of $`B y` in $`\mathfrak{a}`, for $`y` the column of the
$`\operatorname{gen}_i - 1`; this is how the matrices of Ribet's method are built.

When the elements $`z(g)` of $`R[G]^{\iota}` are coordinates of the $`g - 1` in the
$`\operatorname{gen}_i - 1` modulo $`\mathfrak{a}`, these coordinates extend linearly to every
combination $`\sum_g \theta_g (g - 1)`
({forward}`TauCeti.MonoidAlgebra.sum_linearCombination_mul_sub_mem`). Hence the rows given by the
linear relations among the $`g - 1`, and in particular by the cocycle rule, are tied
({forward}`TauCeti.MonoidAlgebra.linearCombination_mem_tiedRows`,
{forward}`TauCeti.MonoidAlgebra.sub_sub_smul_mem_tiedRows`); a row gives coordinates of a generator
exactly when it differs from the unit row by a tied row
({forward}`TauCeti.MonoidAlgebra.sub_single_mem_tiedRows_iff`). The coordinates are needed only on a
finite set containing the elements that occur.

## Main definitions

* {forward}`TauCeti.MonoidAlgebra.tiedRows` for gen and 𝔞: the rows $`r` with
  $`\sum_i r_i (\operatorname{gen}_i - 1) \in \mathfrak{a}`.

## Main results

* {forward}`TauCeti.MonoidAlgebra.mem_tiedRows`, {forward}`TauCeti.MonoidAlgebra.tiedRows_mono`,
  {forward}`TauCeti.MonoidAlgebra.single_mem_tiedRows_iff`, and
  {forward}`TauCeti.MonoidAlgebra.tiedRows_bot`: tied modulo $`0` means a relation.
* {forward}`TauCeti.MonoidAlgebra.sum_linearCombination_mul_sub_mem`: coordinates modulo
  $`\mathfrak{a}` extend linearly.
* {forward}`TauCeti.MonoidAlgebra.linearCombination_mem_tiedRows`,
  {forward}`TauCeti.MonoidAlgebra.sub_sub_smul_mem_tiedRows`: the linear relations and the cocycle
  rows are tied modulo $`\mathfrak{a}` when the $`z(g)` are coordinates modulo $`\mathfrak{a}`.
* {forward}`TauCeti.MonoidAlgebra.sub_single_mem_tiedRows_iff`: the generator rows.

## Provenance

The tied rows and the tied relations are adapted from grh-lean (https://github.com/lsernau/grh-lean,
file
[src/New/Congruences/FirstOrder/RibetMatrices.lean](https://github.com/lsernau/grh-lean/blob/main/src/New/Congruences/FirstOrder/RibetMatrices.lean),
Apache 2.0, Copyright 2026 Anthropic, PBC): the source's definition of tied rows and the lemmas for
cocycle rows, for generator rows and for linear combinations. Here coordinates are taken modulo an
arbitrary left ideal, and only at the elements that occur.

## References

* J. Bellaïche and G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque 324 (2009), for Ribet's method.
-/

public section

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

variable {R G ι : Type*} [Ring R] [Monoid G] [Fintype ι]

/-- The rows tied modulo a left ideal {lean}`𝔞` of $`R[G]`, for elements $`\operatorname{gen}(i)` of
{lean}`G`: the rows $`r` over $`R[G]` with
$`\sum_i r(i) (\operatorname{gen}(i) - 1) \in \mathfrak{a}`. They form a left $`R[G]`-submodule. -/
noncomputable def tiedRows (gen : ι → G) (𝔞 : Ideal R[G]) : Submodule R[G] (ι → R[G]) :=
  Submodule.comap (Fintype.linearCombination R[G] fun i ↦ single (gen i) (1 : R) - 1) 𝔞

variable {gen : ι → G} {𝔞 𝔟 : Ideal R[G]}

/-- The tied rows are the preimage of {lean}`𝔞` under the map $`R[G]^{\iota} \to R[G]`,
$`e_i \mapsto \operatorname{gen}(i) - 1`. -/
theorem tiedRows_def :
    tiedRows gen 𝔞 =
      Submodule.comap (Fintype.linearCombination R[G] fun i ↦ single (gen i) (1 : R) - 1) 𝔞 := by
  rw [tiedRows]

/-- A row {lean}`r` is tied modulo {lean}`𝔞` exactly when its weighted sum
{lean}`∑ i, r i * (single (gen i) (1 : R) - 1)` against the $`\operatorname{gen}(i) - 1` lies in
{lean}`𝔞`. -/
@[simp]
theorem mem_tiedRows {r : ι → R[G]} :
    r ∈ tiedRows gen 𝔞 ↔ ∑ i, r i * (single (gen i) 1 - 1) ∈ 𝔞 := by
  simp [tiedRows_def, Fintype.linearCombination_apply]

/-- Rows tied modulo {lean}`𝔞` are tied modulo every larger left ideal. -/
theorem tiedRows_mono (h : 𝔞 ≤ 𝔟) : tiedRows gen 𝔞 ≤ tiedRows gen 𝔟 :=
  Submodule.comap_mono h

/-- The rows tied modulo $`0` are the relation module of the $`\operatorname{gen}(i)`. -/
@[simp]
theorem tiedRows_bot : tiedRows gen (⊥ : Ideal R[G]) = relationModule R G gen := by
  ext r
  simp

/-- The relations among the $`\operatorname{gen}(i) - 1` are tied modulo every left ideal. -/
theorem relationModule_le_tiedRows : relationModule R G gen ≤ tiedRows gen 𝔞 :=
  (tiedRows_bot (R := R) (gen := gen)).symm.le.trans (tiedRows_mono bot_le)

/-- The row with the single entry {lean}`c` at {lean}`i` is tied exactly when
$`c(\operatorname{gen}(i) - 1)` lies in {lean}`𝔞`. -/
@[simp high]
theorem single_mem_tiedRows_iff [DecidableEq ι] {i : ι} {c : R[G]} :
    Pi.single i c ∈ tiedRows gen 𝔞 ↔ c * (single (gen i) 1 - 1) ∈ 𝔞 := by
  rw [tiedRows_def, Submodule.mem_comap, Fintype.linearCombination_apply_single, smul_eq_mul]

/-- A row {lean}`w` gives coordinates of $`\operatorname{gen}(i) - 1` in the
$`\operatorname{gen}(j) - 1` modulo {lean}`𝔞` exactly when {lean}`w` minus the unit row at {lean}`i`
is tied modulo {lean}`𝔞`. -/
@[simp high]
theorem sub_single_mem_tiedRows_iff [DecidableEq ι] {w : ι → R[G]} {i : ι} :
    w - Pi.single i 1 ∈ tiedRows gen 𝔞 ↔
      ∑ j, w j * (single (gen j) 1 - 1) - (single (gen i) 1 - 1) ∈ 𝔞 := by
  rw [tiedRows_def, Submodule.mem_comap, map_sub, Fintype.linearCombination_apply_single, one_smul,
    Fintype.linearCombination_apply]
  simp only [smul_eq_mul]

variable {z : G → ι → R[G]}

/-- Coordinates extend linearly. If the rows $`z(g)` are coordinates of the $`g - 1` in the
$`\operatorname{gen}(i) - 1` modulo {lean}`𝔞` for the $`g` in a finite set {lean}`s` containing the
support of {lean}`θ`, then the row $`\sum_g \theta g z g` gives coordinates of
$`\sum_g \theta g (g - 1)` modulo {lean}`𝔞`. -/
theorem sum_linearCombination_mul_sub_mem (θ : G →₀ R[G]) {s : Finset G} (hs : θ.support ⊆ s)
    (hz : ∀ g ∈ s, ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞) :
    ∑ i, Finsupp.linearCombination R[G] z θ i * (single (gen i) 1 - 1) -
      Finsupp.linearCombination R[G] (fun g ↦ single g (1 : R) - 1) θ ∈ 𝔞 := by
  have h := Finsupp.apply_linearCombination R[G]
    (Fintype.linearCombination R[G] fun i ↦ single (gen i) (1 : R) - 1) z θ
  simp only [Fintype.linearCombination_apply, smul_eq_mul] at h
  rw [h, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← Finsupp.sum_sub]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  simp only [Function.comp_apply, ← smul_sub]
  exact Submodule.smul_mem _ _ (by simpa [Fintype.linearCombination_apply] using hz g (hs hg))

/-- The linear relations. If the rows $`z(g)` are coordinates of the $`g - 1` in the
$`\operatorname{gen}(i) - 1` modulo {lean}`𝔞` for the $`g` in a finite set {lean}`s` containing the
support of {lean}`θ`, and $`\sum_g \theta g (g - 1)` lies in {lean}`𝔞`, then the row
$`\sum_g \theta g z g` is tied modulo {lean}`𝔞`. -/
theorem linearCombination_mem_tiedRows (θ : G →₀ R[G]) {s : Finset G} (hs : θ.support ⊆ s)
    (hz : ∀ g ∈ s, ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞)
    (hθ : Finsupp.linearCombination R[G] (fun g ↦ single g (1 : R) - 1) θ ∈ 𝔞) :
    Finsupp.linearCombination R[G] z θ ∈ tiedRows gen 𝔞 :=
  mem_tiedRows.mpr (by simpa using add_mem (sum_linearCombination_mul_sub_mem θ hs hz) hθ)

/-- The cocycle rule. If the rows {lean}`z (g * h)`, {lean}`z g` and {lean}`z h` are coordinates of
the $`g h - 1`, $`g - 1` and $`h - 1` in the $`\operatorname{gen}(i) - 1` modulo {lean}`𝔞`, then the
row {lean}`z (g * h) - z g - single g (1 : R) • z h` is tied modulo {lean}`𝔞`. -/
theorem sub_sub_smul_mem_tiedRows {g h : G}
    (hgh : ∑ i, z (g * h) i * (single (gen i) 1 - 1) - (single (g * h) 1 - 1) ∈ 𝔞)
    (hg : ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞)
    (hh : ∑ i, z h i * (single (gen i) 1 - 1) - (single h 1 - 1) ∈ 𝔞) :
    z (g * h) - z g - single g (1 : R) • z h ∈ tiedRows gen 𝔞 := by
  classical
  have h := linearCombination_mem_tiedRows (gen := gen) (z := z)
    (Finsupp.single (g * h) 1 - Finsupp.single g 1 - Finsupp.single h (single g (1 : R)))
    (s := {g * h} ∪ {g} ∪ {h})
    (Finsupp.support_sub.trans <| Finset.union_subset_union
      (Finsupp.support_sub.trans <| Finset.union_subset_union
        Finsupp.support_single_subset Finsupp.support_single_subset)
      Finsupp.support_single_subset)
    (by simpa only [Finset.forall_mem_union, Finset.mem_singleton, forall_eq] using ⟨⟨hgh, hg⟩, hh⟩)
    (by simp [mul_sub, single_mul_single])
  simpa using h

end TauCeti.MonoidAlgebra
