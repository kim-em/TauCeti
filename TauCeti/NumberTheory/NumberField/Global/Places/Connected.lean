/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Connectedness in the unit groups of archimedean completions

Let $`w` be an infinite place of a number field $`K`. The completion
{name}`NumberField.InfinitePlace.Completion` of $`w` is isometric to $`\mathbb{R}` when $`w` is real
and to $`\mathbb{C}` when $`w` is complex. Consequently the unit group of units of
{name}`NumberField.InfinitePlace.Completion` of $`w` is connected at a complex place, being
homeomorphic to $`\mathbb{C}^x`, while at a real place the units of positive real part form a
preconnected set, homeomorphic to the positive half-line.

These are the archimedean inputs to the description of the open subgroups of the idele class
group: an open subgroup is also closed, so it contains every connected set of ideles through the
identity, and in particular the whole unit group at each complex place and the positive units at
each real place.

## Main results

* {forward}`NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex_apply` and
  {forward}`NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal_apply`: the isometries of
  a completion with $`\mathbb{C}` and with $`\mathbb{R}` evaluate to the extension embeddings.
* {forward}`NumberField.InfinitePlace.Completion.continuousMulEquivComplexOfIsComplex` and
  {forward}`NumberField.InfinitePlace.Completion.continuousMulEquivRealOfIsReal`: the continuous
  multiplicative isomorphisms of the completion at $`w` with $`\mathbb{C}` for a complex place
  $`w` and with $`\mathbb{R}` for a real place $`w`.
* {forward}`NumberField.InfinitePlace.Completion.norm_continuousMulEquivComplexOfIsComplex_symm` and
  {forward}`NumberField.InfinitePlace.Completion.norm_continuousMulEquivRealOfIsReal_symm`: the
  inverses of these isomorphisms preserve absolute values.
* {forward}`NumberField.InfinitePlace.Completion.connectedSpace_units_of_isComplex`: the unit group
  of a complex completion is connected.
* {forward}`NumberField.InfinitePlace.Completion.isPreconnected_setOf_extensionEmbeddingOfIsReal_pos`:
  the positive units of a real completion form a preconnected set.
-/

public section

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] {w : InfinitePlace K}

/-- The isometry {lean}`w.Completion ≃ᵢ ℂ` of a complex place evaluates to the extension embedding.
This records the definition of {name}`isometryEquivComplexOfIsComplex`, whose underlying equivalence
is {lean}`ringEquivComplexOfIsComplex hw`. -/
@[simp]
theorem isometryEquivComplexOfIsComplex_apply (hw : w.IsComplex) (x : w.Completion) :
    isometryEquivComplexOfIsComplex hw x = extensionEmbedding w x := rfl

/-- The isometry {lean}`w.Completion ≃ᵢ ℝ` of a real place evaluates to the real extension
embedding. This records the definition of {name}`isometryEquivRealOfIsReal`, whose underlying
equivalence is {lean}`ringEquivRealOfIsReal hw`. -/
@[simp]
theorem isometryEquivRealOfIsReal_apply (hw : w.IsReal) (x : w.Completion) :
    isometryEquivRealOfIsReal hw x = extensionEmbeddingOfIsReal hw x := rfl

/-- The continuous multiplicative isomorphism {lean}`w.Completion ≃ₜ* ℂ` of a complex place. Its
underlying map is the ring isomorphism {lean}`ringEquivComplexOfIsComplex hw`, which respects open
sets because it is the isometry {lean}`isometryEquivComplexOfIsComplex hw`. -/
noncomputable def continuousMulEquivComplexOfIsComplex (hw : w.IsComplex) : w.Completion ≃ₜ* ℂ :=
  (ringEquivComplexOfIsComplex hw).toMulEquiv.toContinuousMulEquiv fun _ ↦
    (isometryEquivComplexOfIsComplex hw).toHomeomorph.isOpen_preimage

/-- The continuous multiplicative isomorphism {lean}`w.Completion ≃ₜ* ℂ` of a complex place
evaluates to the extension embedding. -/
@[simp]
theorem continuousMulEquivComplexOfIsComplex_apply (hw : w.IsComplex) (x : w.Completion) :
    continuousMulEquivComplexOfIsComplex hw x = extensionEmbedding w x := (rfl)

/-- The continuous multiplicative isomorphism {lean}`w.Completion ≃ₜ* ℝ` of a real place. Its
underlying map is the ring isomorphism {lean}`ringEquivRealOfIsReal hw`, which respects open sets
because it is the isometry {lean}`isometryEquivRealOfIsReal hw`. -/
noncomputable def continuousMulEquivRealOfIsReal (hw : w.IsReal) : w.Completion ≃ₜ* ℝ :=
  (ringEquivRealOfIsReal hw).toMulEquiv.toContinuousMulEquiv fun _ ↦
    (isometryEquivRealOfIsReal hw).toHomeomorph.isOpen_preimage

/-- The continuous multiplicative isomorphism {lean}`w.Completion ≃ₜ* ℝ` of a real place evaluates
to the real extension embedding. -/
@[simp]
theorem continuousMulEquivRealOfIsReal_apply (hw : w.IsReal) (x : w.Completion) :
    continuousMulEquivRealOfIsReal hw x = extensionEmbeddingOfIsReal hw x := (rfl)

/-- The extension embedding inverts the continuous multiplicative isomorphism
{lean}`w.Completion ≃ₜ* ℂ` of a complex place. -/
@[simp]
theorem extensionEmbedding_continuousMulEquivComplexOfIsComplex_symm (hw : w.IsComplex)
    (z : ℂ) : extensionEmbedding w ((continuousMulEquivComplexOfIsComplex hw).symm z) = z :=
  (continuousMulEquivComplexOfIsComplex hw).apply_symm_apply z

/-- The real extension embedding inverts the continuous multiplicative isomorphism
{lean}`w.Completion ≃ₜ* ℝ` of a real place. -/
@[simp]
theorem extensionEmbeddingOfIsReal_continuousMulEquivRealOfIsReal_symm (hw : w.IsReal) (x : ℝ) :
    extensionEmbeddingOfIsReal hw ((continuousMulEquivRealOfIsReal hw).symm x) = x :=
  (continuousMulEquivRealOfIsReal hw).apply_symm_apply x

/-- The inverse of the continuous multiplicative isomorphism {lean}`w.Completion ≃ₜ* ℂ` of a complex
place preserves norms. -/
@[simp]
theorem norm_continuousMulEquivComplexOfIsComplex_symm (hw : w.IsComplex) (z : ℂ) :
    ‖(continuousMulEquivComplexOfIsComplex hw).symm z‖ = ‖z‖ :=
  (isometryEquivComplexOfIsComplex hw).symm.isometry.norm_map_of_map_zero
    (map_zero (ringEquivComplexOfIsComplex hw).symm) z

/-- The inverse of the continuous multiplicative isomorphism {lean}`w.Completion ≃ₜ* ℝ` of a real
place takes a real number to an element of the same absolute value. -/
@[simp]
theorem norm_continuousMulEquivRealOfIsReal_symm (hw : w.IsReal) (x : ℝ) :
    ‖(continuousMulEquivRealOfIsReal hw).symm x‖ = |x| :=
  (isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
    (map_zero (ringEquivRealOfIsReal hw).symm) x

/-- *The unit group of a complex completion is connected*: it is homeomorphic to $`\mathbb{C}^x`
through {lean}`continuousMulEquivComplexOfIsComplex hw`. -/
theorem connectedSpace_units_of_isComplex (hw : w.IsComplex) : ConnectedSpace w.Completionˣ :=
  (Units.mapContinuousMulEquiv
    (continuousMulEquivComplexOfIsComplex hw)).toHomeomorph.connectedSpace_iff.mpr inferInstance

/-- *The positive units of a real completion form a preconnected set*: they are homeomorphic to
the positive real half-line. -/
theorem isPreconnected_setOf_extensionEmbeddingOfIsReal_pos (hw : w.IsReal) :
    IsPreconnected {u : w.Completionˣ | 0 < extensionEmbeddingOfIsReal hw u} := by
  have h := (isometryEquivRealOfIsReal hw).toHomeomorph.isPreconnected_preimage.mpr
    (isPreconnected_Ioi (a := (0 : ℝ)))
  rw [IsometryEquiv.coe_toHomeomorph] at h
  have hset : {u : w.Completionˣ | 0 < extensionEmbeddingOfIsReal hw u} =
      Units.val ⁻¹' ((isometryEquivRealOfIsReal hw) ⁻¹' Set.Ioi 0) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, isometryEquivRealOfIsReal_apply]
  rw [hset]
  exact IsPreconnected.preimage_units_val h (by simp)

end NumberField.InfinitePlace.Completion
