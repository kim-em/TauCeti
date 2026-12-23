/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary matrix of an ordering of faces

For an enumeration $`\sigma : \operatorname{Fin}(m) \to \operatorname{Finset}(\iota)` of faces with
linearly ordered vertices, the signed boundary matrix
$`\operatorname{boundaryMatrix}(\Bbbk, \sigma)` has entry $`(i, j)` equal to the incidence sign
$`(-1)^k` when $`\sigma i` is $`\sigma j` with its $`k`-th vertex (counted from $`0` in increasing
order) deleted, and $`0` otherwise. Over {lean}`ZMod 2` it is the boundary matrix that the
persistence algorithm reduces. When the enumeration lists every face before its cofaces, the
boundary matrix is strictly upper triangular.

## Main definitions

* $`\operatorname{boundaryMatrix}(\Bbbk, \sigma)`: the signed boundary matrix of $`\sigma`.

## Main results

* {forward}`TauCeti.boundaryMatrix_apply_erase`: the entry for a facet $`\sigma(j) \setminus \{v\}`
  is $`(-1)^{\#\{w \in \sigma(j) \mid w < v\}}`.
* {forward}`TauCeti.boundaryMatrix_apply_ne_zero_iff`: over a nontrivial ring, the nonzero entries
  are exactly the facet incidences.
* {forward}`TauCeti.isStrictlyUpperTriangular_boundaryMatrix`: for an enumeration listing faces
  before cofaces, the boundary matrix is strictly upper triangular.

## References

* H. Edelsbrunner and J. Harer, _Computational Topology: An Introduction_, AMS, 2010, §IV.2,
  p. 102.
-/

public section

open Finset

namespace TauCeti

variable (𝕜 : Type*) [Ring 𝕜] {ι : Type*} [LinearOrder ι] {m : ℕ}

/-- The signed boundary matrix of an enumeration {lean}`σ` of faces: the entry $`(i, j)` is the
incidence sign $`(-1)^k` when $`\sigma i` is $`\sigma j` with its $`k`-th vertex deleted, and $`0`
otherwise. -/
def boundaryMatrix (σ : Fin m → Finset ι) : Matrix (Fin m) (Fin m) 𝕜 :=
  fun i j => if σ i ⊆ σ j ∧ (σ i).card + 1 = (σ j).card then
    ∑ v ∈ σ j \ σ i, (-1 : 𝕜) ^ ((σ j).filter (· < v)).card else 0

/-- The entries of {name}`TauCeti.boundaryMatrix`. -/
theorem boundaryMatrix_apply (σ : Fin m → Finset ι) (i j : Fin m) :
    boundaryMatrix 𝕜 σ i j = if σ i ⊆ σ j ∧ (σ i).card + 1 = (σ j).card then
      ∑ v ∈ σ j \ σ i, (-1 : 𝕜) ^ ((σ j).filter (· < v)).card else 0 :=
  (rfl)

variable {𝕜}

/-- If {lean}`σ i` is {lean}`σ j` with the vertex {lean}`v` deleted, the entry $`(i, j)` of the
boundary matrix is $`(-1)^k`, where $`k` is the number of vertices of {lean}`σ j` below {lean}`v`.
-/
theorem boundaryMatrix_apply_erase {σ : Fin m → Finset ι} {i j : Fin m} {v : ι} (hv : v ∈ σ j)
    (h : σ i = (σ j).erase v) :
    boundaryMatrix 𝕜 σ i j = (-1 : 𝕜) ^ ((σ j).filter (· < v)).card := by
  rw [boundaryMatrix_apply, ite_eq_left ⟨h ▸ erase_subset v (σ j), by
    rw [h, card_erase_add_one hv]⟩, h, sdiff_erase_self hv, sum_singleton]

/-- Over a nontrivial ring, the entry $`(i, j)` of the boundary matrix is nonzero exactly when
{lean}`σ i` is a facet of {lean}`σ j`: a subset with one vertex fewer. -/
theorem boundaryMatrix_apply_ne_zero_iff [Nontrivial 𝕜] {σ : Fin m → Finset ι} {i j : Fin m} :
    boundaryMatrix 𝕜 σ i j ≠ 0 ↔ σ i ⊆ σ j ∧ (σ i).card + 1 = (σ j).card := by
  refine ⟨fun h => by_contra fun hn => h (by rw [boundaryMatrix_apply, ite_eq_right hn]),
    fun h => ?_⟩
  have hcard : (σ j \ σ i).card = 1 := by
    rw [card_sdiff_of_subset h.1]
    omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hcard
  have hvj : v ∈ σ j := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
  have hi : σ i = (σ j).erase v := by
    rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self h.1]
  rw [boundaryMatrix_apply_erase hvj hi]
  exact (isUnit_neg_one.pow _).ne_zero

/-- If the enumeration {lean}`σ` lists every face before its proper supersets, the boundary matrix
is strictly upper triangular. -/
theorem isStrictlyUpperTriangular_boundaryMatrix {σ : Fin m → Finset ι}
    (hface : ∀ i j, σ i ⊂ σ j → i < j) : (boundaryMatrix 𝕜 σ).IsStrictlyUpperTriangular := by
  intro i j hji
  rw [boundaryMatrix_apply, ite_eq_right]
  rintro ⟨hsub, hcard⟩
  exact absurd (hface i j (ssubset_of_subset_of_ne hsub fun heq => by
    rw [heq] at hcard
    omega)) (not_lt.mpr hji)

end TauCeti
