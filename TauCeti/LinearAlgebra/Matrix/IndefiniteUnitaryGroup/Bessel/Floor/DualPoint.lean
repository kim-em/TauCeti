/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Algebra.GroupWithZero.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine parametrization of vectors dual to $`e_a` on a floor

For a floor {forward_lean (ns := TauCeti)}`(a : Fin ϱ)` and a semiring $`R`,
{forward}`TauCeti.dualPoint` applied to $`a` and $`(c, v)` sends a pair $`(c, v)` in
{forward_lean (ns := TauCeti)}`R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)` to the vector
$`e^*_a + v + c\, e_a` in {forward_lean (ns := TauCeti)}`SplitIndex ϱ μ → R` (where $`v` is extended
by zero off floors strictly above $`a`). Over a star semiring $`R`, its pairing with itself under
{forward_lean (ns := TauCeti)}`splitGram ϱ T` is $`c + \operatorname{star}(c) + h(v, v)`
({forward}`TauCeti.star_dualPoint_dotProduct_splitGram_mulVec`).

## Main definitions and results

* {forward}`TauCeti.dualPoint`, {forward}`TauCeti.dualPoint_def`,
  {forward}`TauCeti.dualPoint_inl_self`, {forward}`TauCeti.dualPoint_eStar_self`,
  {forward}`TauCeti.dualPoint_of_le`, {forward}`TauCeti.dualPoint_of_lt`: affine parametrization
  $`(c, v) \mapsto e^*_a + v + c\, e_a` and its coordinate evaluations.
* {forward}`TauCeti.star_dualPoint_dotProduct_splitGram_mulVec`: split-form pairing
  $`h(e^*_a + v + c\, e_a, e^*_a + v + c\, e_a) = c + \operatorname{star}(c) + h(v, v)`.

## Provenance

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean][FloorFibre] (the source's dual-vector
fibre-measure lemma), generalized to an arbitrary semiring $`R` and arbitrary middle block $`T` on
{forward_lean (ns := TauCeti)}`SplitIndex ϱ μ`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FloorFibre]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Semiring R] {ϱ : ℕ} {μ : Type*} [DecidableEq μ]

/-- Affine parametrization $`(c, v) \mapsto e^*_a + v + c\, e_a` of vectors in
{lean}`SplitIndex ϱ μ → R` with $`e^*_a`-coordinate $`1`, where $`v` is supported on floors strictly
above {lean}`a`. -/
noncomputable def dualPoint (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) : SplitIndex ϱ μ → R :=
  Pi.single (.inr (.inr a)) 1 + Function.extend Subtype.val p.2 0 + p.1 • Pi.single (.inl a) 1

/-- Unfolding lemma for {name}`TauCeti.dualPoint`. -/
theorem dualPoint_def (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) :
    dualPoint a p =
      Pi.single (.inr (.inr a)) 1 + Function.extend Subtype.val p.2 0 +
        p.1 • Pi.single (.inl a) 1 := (rfl)

/-- The $`e_a`-coordinate of {name}`dualPoint` at $`a` and $`(c, v)` is $`c`. -/
@[simp]
theorem dualPoint_inl_self (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) :
    dualPoint a p (.inl a) = p.1 := by
  simp [dualPoint]

/-- The $`e^*_a`-coordinate of {name}`dualPoint` at $`a` and $`(c, v)` is $`1`. -/
@[simp]
theorem dualPoint_eStar_self (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) :
    dualPoint a p (.inr (.inr a)) = 1 := by
  simp [dualPoint]

/-- On floors strictly above {lean}`a`, {name}`dualPoint` at $`a` and $`(c, v)` agrees with $`v`. -/
@[simp]
theorem dualPoint_of_le (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R))
    {i : SplitIndex ϱ μ} (hi : a + 1 ≤ splitFloor i) :
    dualPoint a p i = p.2 ⟨i, hi⟩ := by
  have hne1 : i ≠ .inl a := by rintro rfl; simp at hi
  have hne2 : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
  simp [dualPoint,
    Function.extend_val_apply (p := fun j : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor j) hi,
    Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

/-- On floors strictly below {lean}`a`, {name}`dualPoint` at $`a` and $`(c, v)` vanishes. -/
@[simp]
theorem dualPoint_of_lt (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R))
    {i : SplitIndex ϱ μ} (hi : splitFloor i < a) :
    dualPoint a p i = 0 := by
  have hnot : ¬(a + 1 ≤ splitFloor i) := by omega
  have hne1 : i ≠ .inl a := by rintro rfl; simp at hi
  have hne2 : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
  simp [dualPoint,
    Function.extend_val_apply' (p := fun j : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor j) hnot,
    Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

/-- The split-form pairing of $`e^*_a + v + c\, e_a` with itself is
$`c + \operatorname{star}(c) + h(v, v)`. -/
theorem star_dualPoint_dotProduct_splitGram_mulVec [StarRing R] [Fintype μ]
    {T : Matrix μ μ R} (a : Fin ϱ)
    (c : R) (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R) :
    star (dualPoint a (c, v)) ⬝ᵥ splitGram ϱ T *ᵥ dualPoint a (c, v) =
      c + star c +
        star (Function.extend Subtype.val v 0) ⬝ᵥ
          splitGram ϱ T *ᵥ Function.extend Subtype.val v 0 := by
  have h3 : star (Function.extend Subtype.val v 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) c = 0 := by
    rw [dotProduct_mulVec]
    simp
  have h4 : star (Function.extend Subtype.val v 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) (1 : R) = 0 := by
    rw [dotProduct_mulVec]
    simp
  have hleft (w : SplitIndex ϱ μ → R) :
      star (dualPoint a (c, v)) ⬝ᵥ splitGram ϱ T *ᵥ w =
        w (.inl a) + star (Function.extend Subtype.val v 0) ⬝ᵥ splitGram ϱ T *ᵥ w +
          star c * w (.inr (.inr a)) := by
    simp [dualPoint_def, Pi.smul_single_one, add_dotProduct, single_dotProduct,
      splitGram_mulVec_apply_inl]
  rw [hleft, dualPoint_inl_self, dualPoint_eStar_self, mul_one, dualPoint_def, Pi.smul_single_one]
  simp only [mulVec_add, dotProduct_add, h3, h4, add_zero, zero_add]
  ac_rfl

end TauCeti
