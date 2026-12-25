/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# The short-root weight table of type F4

This file tabulates twenty-six elements of the type-$`F_4` character lattice: the twenty-four short
roots, each once, and the zero weight twice. The numbering of the nodes is the Bourbaki one, in
which the nodes $`0` and $`1` are long and the nodes $`2` and $`3` are short, and the entries are
expressed in the fundamental-weight basis {lean}`Fin 4 → ℤ`, so the $`i`th coordinate of an entry is
its pairing with the $`i`th simple coroot.

This is the weight table on which the explicit twenty-six-dimensional representation of
{module -checked}`TauCeti.Algebra.Lie.F4.ShortRoot.Basic` is constructed. Nothing here identifies it
with the weight multiset of the irreducible representation of highest weight $`\varpi_4`. The first
entry is $`\varpi_4`, which is the highest short root; the ordering is by decreasing height, with
the two zero-weight entries adjacent, as in the minuscule tables of types $`E_6` and $`E_7`.

The short roots generate the root lattice of $`F_4`, which is also its weight lattice, and the
spanning statement {forward}`TauCeti.DynkinType.span_range_f4ShortRootWeight_eq_top` records that
the twenty-six weights span the full character lattice {lean}`Fin 4 → ℤ`. It is the input that lets
the weight torus of an integral carrier built on this weight diagram be a closed immersion.

## Main declarations

* {forward}`TauCeti.DynkinType.f4ShortRootWeight`: the twenty-six weights in fundamental
  coordinates.
* {forward}`TauCeti.DynkinType.f4ShortRootWeight_eq_zero_iff`: the two zero-weight indices.
* {forward}`TauCeti.DynkinType.range_f4ShortRootWeight_eq`: the values of the table are exactly the
  zero weight and the short roots of $`F_4`.
* {forward}`TauCeti.DynkinType.span_range_f4ShortRootWeight_eq_top`: the weights span the character
  lattice.
* {forward}`TauCeti.DynkinType.exists_f4Length_eq_one_pairing_ne_zero`: every root pairs
  nontrivially with some short root.

## References

The node numbering and the root coordinates follow Bourbaki, *Lie Groups and Lie Algebras, Chapters
4--6*, Plate VIII. The table is not quoted from a source: it was derived from the root data of the
pinned $`F_4` datum by listing the twenty-four roots of squared length one in the fundamental-weight
coordinates of {name}`TauCeti.DynkinType.f4Root`, by decreasing height, and inserting the zero
weight twice at height zero. {forward}`TauCeti.DynkinType.range_f4ShortRootWeight_eq` proves that
the values are exactly the short roots and the zero weight.
-/

public section

namespace TauCeti.DynkinType

/-! ## The weight table -/

/-- *The short-root weight table of type $`F_4`*: the twenty-four short roots, each once, and the
zero weight twice.

Coordinates are pairings with the four Bourbaki-numbered simple coroots. The ordering begins at
$`\varpi_4 = (0, 0, 0, 1)`, lists the twenty-four short roots by decreasing height, and places the
two copies of the zero weight at the indices $`12` and $`13`; no mathematical structure depends on
the ordering. -/
@[expose] def f4ShortRootWeight : Fin 26 → Fin 4 → ℤ := ![
  ![0, 0, 0, 1], ![0, 0, 1, -1], ![0, 1, -1, 0], ![1, -1, 1, 0],
  ![-1, 0, 1, 0], ![1, 0, -1, 1], ![-1, 1, -1, 1], ![1, 0, 0, -1],
  ![0, -1, 1, 1], ![-1, 1, 0, -1], ![0, 0, -1, 2], ![0, -1, 2, -1],
  ![0, 0, 0, 0], ![0, 0, 0, 0],
  ![0, 1, -2, 1], ![0, 0, 1, -2], ![1, -1, 0, 1], ![0, 1, -1, -1],
  ![-1, 0, 0, 1], ![1, -1, 1, -1], ![-1, 0, 1, -1], ![1, 0, -1, 0],
  ![-1, 1, -1, 0], ![0, -1, 1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]

/-- The first weight in the table is the fourth fundamental weight $`\varpi_4`. -/
@[simp]
theorem f4ShortRootWeight_zero : f4ShortRootWeight 0 = Pi.single 3 1 := by
  decide

/-- The zero weight occurs exactly at the two indices $`12` and $`13`. -/
theorem f4ShortRootWeight_eq_zero_iff (a : Fin 26) :
    f4ShortRootWeight a = 0 ↔ a = 12 ∨ a = 13 := by
  revert a
  decide +kernel

/-- The last weight in the table is the lowest weight $`-\varpi_4`. -/
@[simp]
theorem f4ShortRootWeight_last : f4ShortRootWeight 25 = -Pi.single 3 1 := by
  decide

/-- Distinct indices with nonzero weight carry distinct weights: the short roots have
multiplicity one. -/
theorem f4ShortRootWeight_injOn :
    Set.InjOn f4ShortRootWeight {a | f4ShortRootWeight a ≠ 0} := by
  intro a ha b hb hab
  revert a b
  decide +kernel

/-- Every pairing of a weight with a simple coroot has absolute value at most two. -/
theorem abs_f4ShortRootWeight_le_two (a : Fin 26) (i : Fin 4) :
    |f4ShortRootWeight a i| ≤ 2 := by
  revert a i
  decide +kernel

/-! ## The values are the zero weight and the short roots -/

/-- Each nonzero value of the weight table is a short root of the pinned $`F_4` datum, one of the
twenty-four roots {forward_lean}`f4Root i` with {forward_lean}`f4Length i = 1`. -/
theorem f4ShortRootWeight_ne_zero_iff_exists_shortRoot (a : Fin 26) :
    f4ShortRootWeight a ≠ 0 ↔
      ∃ i : Fin 48, f4Length i = 1 ∧ f4Root i = f4ShortRootWeight a := by
  rw [f4Length_def]
  revert a
  decide +kernel

/-- Every short root of the pinned $`F_4` datum occurs as a value of the weight table. -/
theorem exists_f4ShortRootWeight_eq_of_f4Length_eq_one {i : Fin 48} (hi : f4Length i = 1) :
    ∃ a : Fin 26, f4ShortRootWeight a = f4Root i := by
  rw [f4Length_def] at hi
  revert i
  decide +kernel

/-- *The values of the weight table are exactly the zero weight and the short roots of $`F_4`.* The
nonzero values are the twenty-four short roots {forward_lean}`f4Root i` (those with
{forward_lean}`f4Length i = 1`), each occurring once, and the zero weight occurs (with multiplicity
two). -/
theorem range_f4ShortRootWeight_eq :
    Set.range f4ShortRootWeight = insert 0 (f4Root '' {i | f4Length i = 1}) := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    rcases eq_or_ne (f4ShortRootWeight a) 0 with h | h
    · exact h ▸ Set.mem_insert _ _
    · obtain ⟨i, hi, hiv⟩ := (f4ShortRootWeight_ne_zero_iff_exists_shortRoot a).mp h
      exact Set.mem_insert_of_mem _ ⟨i, hi, hiv⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨12, by decide⟩
    · obtain ⟨a, ha⟩ := exists_f4ShortRootWeight_eq_of_f4Length_eq_one hi
      exact ⟨a, ha⟩

/-! ## Spanning the character lattice -/

/-- Each standard basis vector of the type-$`F_4` character lattice is an explicit integral
combination of weights from the table. -/
private theorem pi_single_eq_f4ShortRootWeight_sum : ∀ i : Fin 4,
    (Pi.single i 1 : Fin 4 → ℤ) = ![
      f4ShortRootWeight 3 + f4ShortRootWeight 2,
      f4ShortRootWeight 2 + f4ShortRootWeight 1 + f4ShortRootWeight 0,
      f4ShortRootWeight 1 + f4ShortRootWeight 0,
      f4ShortRootWeight 0] i := by
  decide +kernel

/-- *The twenty-six weights span the full type-$`F_4` character lattice.* The four weights at the
top of the table, $`\varpi_4` and the three obtained from it by successively subtracting
$`\alpha_4`, $`\alpha_3` and $`\alpha_2`, already form a basis of {lean}`Fin 4 → ℤ`. -/
theorem span_range_f4ShortRootWeight_eq_top :
    Submodule.span ℤ (Set.range f4ShortRootWeight) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℤ (Fin 4)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  have h (a : Fin 26) : f4ShortRootWeight a ∈ Submodule.span ℤ (Set.range f4ShortRootWeight) :=
    Submodule.subset_span (Set.mem_range_self a)
  set S := Submodule.span ℤ (Set.range f4ShortRootWeight)
  rw [pi_single_eq_f4ShortRootWeight_sum i]
  fin_cases i
  · exact S.add_mem (h 3) (h 2)
  · exact S.add_mem (S.add_mem (h 2) (h 1)) (h 0)
  · exact S.add_mem (h 1) (h 0)
  · exact h 0

/-- Every F₄ root has a short root pairing nontrivially with it: the short-root weights span the
root lattice, so they detect every coroot. -/
theorem exists_f4Length_eq_one_pairing_ne_zero (α : Fin 48) :
    ∃ β : Fin 48, f4Length β = 1 ∧ f4SimplyConnectedRootDatum.pairing β α ≠ 0 := by
  let P := f4SimplyConnectedRootDatum
  by_contra h
  push Not at h
  have hφ : P.toLinearMap.flip (P.coroot α) = 0 := by
    refine LinearMap.ext_on_range span_range_f4ShortRootWeight_eq_top fun a => ?_
    by_cases ha : f4ShortRootWeight a = 0
    · simp [ha]
    · obtain ⟨β, hβ, hroot⟩ := (f4ShortRootWeight_ne_zero_iff_exists_shortRoot a).mp ha
      have hroot' : P.root β = f4ShortRootWeight a := by
        simpa only [P, f4SimplyConnectedRootDatum_root] using hroot
      rw [LinearMap.flip_apply, ← hroot', P.root_coroot_eq_pairing]
      exact h β hβ
  have hbad := LinearMap.congr_fun hφ (P.root α)
  simp only [LinearMap.flip_apply, P.root_coroot_eq_pairing, P.pairing_same] at hbad
  norm_num at hbad

end TauCeti.DynkinType
