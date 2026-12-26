/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Basic

import Mathlib.RingTheory.TensorProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt ideals in tensor products modulo powers of $`p`

For a commutative ring $`K`, a subring $`O \subseteq K`, an ideal $`\mathfrak{m}` of $`O`, and a
commutative ring $`R` with an algebra map from $`R` to $`W(K)`, we define the additive subgroup
$`S_m = W(\mathfrak{m}) \cdot (1 \otimes 1)` ({forward}`TauCeti.WittVector.tensorIdealModPow`
applied to $`p`, $`R`, $`𝔪` and $`m`) of $`W(K) \otimes_{R} (R / p^m R)` and characterize its
membership.

## Main definitions and results

* {forward}`TauCeti.WittVector.tensorIdealModPow`,
  {forward (full := TauCeti.WittVector.tensorIdealModPow_def)}`tensorIdealModPow_def`,
  {forward (full := TauCeti.WittVector.mem_tensorIdealModPow)}`mem_tensorIdealModPow`: the additive
  subgroup $`S_m = W(\mathfrak{m}) \cdot (1 \otimes 1)` of $`W(K) \otimes_{R} (R / p^m R)` and its
  membership characterization.
* {forward}`TauCeti.WittVector.tmul_one_mem_tensorIdealModPow_iff`:
  $`x \otimes 1 \in S_m \leftrightarrow x \in W(\mathfrak{m}) + p^m W(K)`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/ArtinSchreierSequence.lean][ArtinSchreierSequence]
(the source's small-part definition).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ArtinSchreierSequence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/ArtinSchreierSequence.lean
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {O : Subring K} {𝔪 : Ideal O}

local notation "𝕎" => _root_.WittVector p

/-- The additive subgroup $`W(\mathfrak{m}) \cdot (1 \otimes 1)` of $`W(K) \otimes_{R} (R / p^m R)`,
obtained as the image of $`W(\mathfrak{m})` under $`w \mapsto W(\iota)(w) \otimes 1` (where $`\iota`
is {lean}`O.subtype`). -/
def tensorIdealModPow (p : ℕ) [Fact p.Prime] {K : Type*} [CommRing K] {O : Subring K}
    (R : Type*) [CommRing R] [Algebra R (_root_.WittVector p K)] (𝔪 : Ideal O) (m : ℕ) :
    AddSubgroup (_root_.WittVector p K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})) :=
  (ideal p 𝔪).toAddSubgroup.map
    (((TensorProduct.mk R (_root_.WittVector p K)
        (R ⧸ Ideal.span {(p : R) ^ m})).flip 1).toAddMonoidHom.comp
      (_root_.WittVector.map O.subtype).toAddMonoidHom)

section TensorIdealModPow

variable {R : Type*} [CommRing R] [Algebra R (_root_.WittVector p K)]

/-- Definitional unfolding of {name}`tensorIdealModPow`. -/
theorem tensorIdealModPow_def (m : ℕ) :
    tensorIdealModPow p R 𝔪 m =
      (ideal p 𝔪).toAddSubgroup.map
        (((TensorProduct.mk R (𝕎 K) (R ⧸ Ideal.span {(p : R) ^ m})).flip 1).toAddMonoidHom.comp
          (_root_.WittVector.map O.subtype).toAddMonoidHom) := by
  rfl

/-- Membership in {lean}`tensorIdealModPow p R 𝔪 m`: an element lies in
$`W(\mathfrak{m}) \cdot (1 \otimes 1)` iff it is $`W(\iota)(w) \otimes 1`, with $`\iota` the
inclusion of $`O` into $`K`, for some $`w \in W(\mathfrak{m})`. -/
theorem mem_tensorIdealModPow {m : ℕ} {y : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})} :
    y ∈ tensorIdealModPow p R 𝔪 m ↔
      ∃ w ∈ ideal p 𝔪,
        _root_.WittVector.map O.subtype w ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) = y := by
  simp [tensorIdealModPow, AddSubgroup.mem_map]

/-- $`x \otimes 1 \in W(\mathfrak{m}) \cdot (1 \otimes 1)` in $`W(K) \otimes_{R} (R / p^m R)` iff
$`x \in W(\mathfrak{m}) + p^m W(K)`. -/
@[simp]
theorem tmul_one_mem_tensorIdealModPow_iff {m : ℕ} {x : 𝕎 K} :
    x ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) ∈ tensorIdealModPow p R 𝔪 m ↔
      x ∈ idealModPow p 𝔪 m := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (𝕎 K) (Ideal.span {(p : R) ^ m})
  have hmap : Ideal.map (algebraMap R (𝕎 K)) (Ideal.span {(p : R) ^ m}) =
      Ideal.span {(p : 𝕎 K) ^ m} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have heq (w : 𝕎 O) :
      _root_.WittVector.map O.subtype w ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) =
        x ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) ↔
      x - _root_.WittVector.map O.subtype w ∈ Ideal.span {(p : 𝕎 K) ^ m} := by
    have h1 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk (𝕎 K) (Ideal.span {(p : R) ^ m})
    rw [← h1 (_root_.WittVector.map O.subtype w), ← h1 x, e.injective.eq_iff, eq_comm,
      Ideal.Quotient.eq, hmap]
  rw [mem_tensorIdealModPow]
  constructor
  · rintro ⟨w, hw, hwx⟩
    simpa [add_sub_cancel] using add_mem (map_mem_idealModPow hw m)
      (mem_idealModPow_of_mem_span ((heq w).mp hwx))
  · intro hx
    obtain ⟨w, hw, y, hy, hwy⟩ := mem_idealModPow.mp hx
    exact ⟨w, hw, (heq w).mpr (by rwa [← hwy, add_sub_cancel_left])⟩

end TensorIdealModPow

end TauCeti.WittVector
