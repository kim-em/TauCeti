/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Identification of the Euclidean Minkowski space of $`\mathbb{Q}` with $`\mathbb{R}`

The field $`\mathbb{Q}` has a unique infinite place {name}`Rat.infinitePlace`, which is real, and no
complex places. Evaluating at {name}`Rat.infinitePlace` identifies
{lean}`NumberField.mixedEmbedding.euclidean.mixedSpace ℚ` isometrically with $`\mathbb{R}`
({forward}`TauCeti.NumberField.mixedEmbedding.euclidean.mixedSpaceRatEquivReal`), sending the
canonical embedding of $`q : \mathbb{Q}` to $`(q : \mathbb{R})` and identifying
{lean}`NumberField.mixedEmbedding.euclidean.integerLattice ℚ` with $`\mathbb{Z}`.

## Main definitions and results

* {forward}`TauCeti.NumberField.mixedEmbedding.euclidean.mixedSpaceRatEquivReal`: the canonical
  $`\mathbb{R}`-linear isometric equivalence from
  {lean}`NumberField.mixedEmbedding.euclidean.mixedSpace ℚ` to $`\mathbb{R}`, with evaluation
  lemmas
  {forward (full := TauCeti.NumberField.mixedEmbedding.euclidean.mixedSpaceRatEquivReal_apply)}`mixedSpaceRatEquivReal_apply`
  and
  {forward (full := TauCeti.NumberField.mixedEmbedding.euclidean.mixedSpaceRatEquivReal_symm_apply)}`mixedSpaceRatEquivReal_symm_apply`.
* {forward}`TauCeti.NumberField.mixedEmbedding.euclidean.mixedSpaceRatEquivReal_toMixed_symm_mixedEmbedding`:
  {forward (full := TauCeti.NumberField.mixedEmbedding.euclidean.mixedSpaceRatEquivReal)}`mixedSpaceRatEquivReal`
  sends
  {forward_lean (ns := NumberField.mixedEmbedding.euclidean)}`(toMixed ℚ).symm (mixedEmbedding ℚ q)`
  to $`(q : \mathbb{R})`.
* {forward}`TauCeti.NumberField.mixedEmbedding.euclidean.mem_integerLattice_rat_iff`: a point of
  {forward_lean (ns := NumberField.mixedEmbedding)}`euclidean.mixedSpace ℚ` belongs to
  {forward_lean (ns := NumberField.mixedEmbedding)}`euclidean.integerLattice ℚ` iff its image under
  {forward (full := TauCeti.NumberField.mixedEmbedding.euclidean.mixedSpaceRatEquivReal)}`mixedSpaceRatEquivReal`
  is an integer.
-/

public section

noncomputable section

open NumberField NumberField.mixedEmbedding
open scoped RealInnerProductSpace

namespace TauCeti.NumberField.mixedEmbedding.euclidean

/-- The linear equivalence {lean}`mixedSpace ℚ ≃ₗ[ℝ] ℝ` given by evaluation at
{name}`Rat.infinitePlace`. -/
private def mixedRatEquivReal : mixedSpace ℚ ≃ₗ[ℝ] ℝ where
  toFun x := x.1 ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := (fun _ ↦ r, isEmptyElim)
  left_inv x := by
    ext w
    · exact congrArg x.1 (Subtype.ext (Subsingleton.elim Rat.infinitePlace w.val))
    · exact isEmptyElim w
  right_inv _ := rfl

open Classical in
/-- The canonical linear isometry identifying {lean}`euclidean.mixedSpace ℚ` with $`\mathbb{R}` via
the unique infinite place of $`\mathbb{Q}`. -/
def mixedSpaceRatEquivReal : NumberField.mixedEmbedding.euclidean.mixedSpace ℚ ≃ₗᵢ[ℝ] ℝ :=
  { (NumberField.mixedEmbedding.euclidean.toMixed ℚ).toLinearEquiv.trans mixedRatEquivReal with
    norm_map' x := by
      let _ : Unique {w : InfinitePlace ℚ // w.IsReal} :=
        { default := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
          uniq w := Subtype.ext (Subsingleton.elim w.val Rat.infinitePlace) }
      have hinner : ⟪x, x⟫ =
          ((NumberField.mixedEmbedding.euclidean.toMixed ℚ x).1
            ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩) ^ 2 := by
        rw [← TauCeti.NumberField.mixedEmbedding.mixedInner_toMixed,
          TauCeti.NumberField.mixedEmbedding.mixedInner_def, Fintype.sum_unique, Fintype.sum_empty,
          add_zero, Unique.eq_default (⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ :
            {w : InfinitePlace ℚ // w.IsReal}), sq]
      rw [norm_eq_sqrt_real_inner x, hinner, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs]
      simp [mixedRatEquivReal] }

open Classical in
/-- {name}`mixedSpaceRatEquivReal` evaluates the real coordinate at {name}`Rat.infinitePlace`. -/
@[simp]
theorem mixedSpaceRatEquivReal_apply (x : NumberField.mixedEmbedding.euclidean.mixedSpace ℚ) :
    mixedSpaceRatEquivReal x =
      (NumberField.mixedEmbedding.euclidean.toMixed ℚ x).1
        ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ := by
  simp [mixedSpaceRatEquivReal, mixedRatEquivReal]

open Classical in
/-- The inverse of {name}`mixedSpaceRatEquivReal` embeds $`r : \mathbb{R}` with mixed-space
coordinates {lean}`((fun _ ↦ r, isEmptyElim) : NumberField.mixedEmbedding.mixedSpace ℚ)`. -/
@[simp]
theorem mixedSpaceRatEquivReal_symm_apply (r : ℝ) :
    mixedSpaceRatEquivReal.symm r =
      (NumberField.mixedEmbedding.euclidean.toMixed ℚ).symm (fun _ ↦ r, isEmptyElim) :=
  mixedSpaceRatEquivReal.injective (by simp)

open Classical in
/-- {name}`mixedSpaceRatEquivReal` sends the canonical embedding of $`q : \mathbb{Q}` to
$`(q : \mathbb{R})`. -/
theorem mixedSpaceRatEquivReal_toMixed_symm_mixedEmbedding (q : ℚ) :
    mixedSpaceRatEquivReal
        ((NumberField.mixedEmbedding.euclidean.toMixed ℚ).symm (mixedEmbedding ℚ q)) = (q : ℝ) := by
  simp

open Classical in
/-- A point of {lean}`euclidean.mixedSpace ℚ` lies in {lean}`euclidean.integerLattice ℚ` if and only
if its image in $`\mathbb{R}` under {name}`mixedSpaceRatEquivReal` is an integer. -/
theorem mem_integerLattice_rat_iff (x : NumberField.mixedEmbedding.euclidean.mixedSpace ℚ) :
    x ∈ NumberField.mixedEmbedding.euclidean.integerLattice ℚ ↔
      ∃ z : ℤ, mixedSpaceRatEquivReal x = z := by
  let e := NumberField.mixedEmbedding.euclidean.toMixed ℚ
  have hmem : x ∈ NumberField.mixedEmbedding.euclidean.integerLattice ℚ ↔
      ∃ a : 𝓞 ℚ, mixedEmbedding ℚ a = e x := by
    simp [e, NumberField.mixedEmbedding.euclidean.integerLattice, ZLattice.comap]
  rw [hmem]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨Rat.ringOfIntegersEquiv a, ?_⟩,
    fun ⟨z, hz⟩ ↦ ⟨Rat.ringOfIntegersEquiv.symm z, ?_⟩⟩
  · have hx : x = e.symm (mixedEmbedding ℚ a) := e.injective (by simpa [e] using ha.symm)
    rw [hx, mixedSpaceRatEquivReal_toMixed_symm_mixedEmbedding, RingOfIntegers.coe_eq_algebraMap,
      ← Rat.ringOfIntegersEquiv_apply_coe, Rat.cast_intCast]
  · have hx : x = e.symm (mixedEmbedding ℚ (z : ℚ)) := mixedSpaceRatEquivReal.injective
      (by rw [hz, mixedSpaceRatEquivReal_toMixed_symm_mixedEmbedding, Rat.cast_intCast])
    rw [hx, ContinuousLinearEquiv.apply_symm_apply, Rat.ringOfIntegersEquiv_symm_apply_coe]

end TauCeti.NumberField.mixedEmbedding.euclidean

end
