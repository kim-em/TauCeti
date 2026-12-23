/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Jets of derivative fields for $`C^{k,\alpha}` spaces

The spaces $`C^{k,\alpha}` of
{name (scope := "TauCeti.Analysis.Holder.Iterated")}`TauCeti.CkHolderSpace` (on the whole space) and
{name (scope := "TauCeti.Analysis.Holder.OpenSet.Basic")}`TauCeti.CkHolderSpaceOn` (on an open set)
are both closed subspaces of a space of jets: bounded continuous derivative fields on a metric space
$`X` of orders below $`k`, with the $`\mathcal{l}^1` norm, together with a bounded Hölder field of
order $`k`. The fields of a jet are arbitrary: a jet need not satisfy any derivative identity, and
those identities cut out the two spaces. This file provides the jet space, its construction from
fields, its field projections, through which both spaces state the derivative identities, and the
description of equality and of the norm of jets through the fields. The field domain $`X` is $`E`
for the whole space and the open set for
{name (scope := "TauCeti.Analysis.Holder.OpenSet.Basic")}`TauCeti.CkHolderSpaceOn`.

## Main declarations

* {forward}`TauCeti.CkHolderJet` $`k\, \alpha\, X\, E\, F`: the jet space.
* {forward}`TauCeti.CkHolderJet.ofFields`: the jet with given fields.
* {forward}`TauCeti.CkHolderJet.fieldL`: the field of order $`i \le k`, as a continuous linear map
  to the bounded continuous functions; for $`i = k` this forgets the Hölder structure.
* {forward}`TauCeti.CkHolderJet.holderFieldL`: the field of order $`k`, as a continuous linear map
  to the bounded Hölder space.
* {forward}`TauCeti.CkHolderJet.ext`, {forward}`TauCeti.CkHolderJet.norm_eq`: a jet is determined by
  its fields, and its norm is the sum of the supremum norms of the fields and the Hölder seminorm of
  the top field.
-/

public section

noncomputable section

namespace TauCeti

open scoped NNReal BoundedContinuousFunction

universe u v w

variable (k : ℕ) (α : ℝ≥0) (X : Type u) [MetricSpace X] (E : Type v) (F : Type w)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Shortcut instance for bounded continuous fields of {lean}`n`-multilinear maps. Without it,
instance search for the module structure of $`\mathcal{l}^1` products of these fields indexed by the
order {lean}`n` exceeds the default synthesis depth. It is local so that the instance path for these
fields is unchanged outside this file. -/
local instance CkHolderJet.instNormedAddCommGroupBoundedContinuousFunction (n : ℕ) :
    NormedAddCommGroup (X →ᵇ (E [×n]→L[ℝ] F)) :=
  inferInstance

/-- Shortcut instance for bounded continuous fields of {lean}`n`-multilinear maps, needed for the
module structure of $`\mathcal{l}^1` products of these fields. It is local for the same reason. -/
local instance CkHolderJet.instNormedSpaceBoundedContinuousFunction (n : ℕ) :
    NormedSpace ℝ (X →ᵇ (E [×n]→L[ℝ] F)) :=
  inferInstance

/-- The jet space of $`C^{k,\alpha}` maps with derivative fields on {lean}`X`: bounded continuous
fields of $`i`-multilinear maps on {lean}`X` for orders $`i < k`, with the $`\mathcal{l}^1` norm,
together with a bounded {lean}`α`-Hölder field of {lean}`k`-multilinear maps on {lean}`X`. The
fields are independent of each other: a jet need not satisfy any derivative identity. -/
abbrev CkHolderJet := WithLp 1
  ((PiLp 1 fun i : Fin k ↦ X →ᵇ (E [×i]→L[ℝ] F)) × HolderSpace α X (E [×k]→L[ℝ] F))

namespace CkHolderJet

variable {k α X E F}

/-- The field of order $`i \le k` of a jet, as a bounded continuous field. For $`i = k` this is the
bounded continuous view of the Hölder field {forward}`holderFieldL`. -/
def fieldL (i : Fin (k + 1)) : CkHolderJet k α X E F →L[ℝ] (X →ᵇ (E [×i]→L[ℝ] F)) :=
  Fin.lastCases (motive := fun i : Fin (k + 1) ↦
      CkHolderJet k α X E F →L[ℝ] (X →ᵇ (E [×i]→L[ℝ] F)))
    (HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)) i

/-- The derivative fields below order {lean}`k` are the components of the first factor. -/
theorem fieldL_castSucc (j : Fin k) (J : CkHolderJet k α X E F) :
    fieldL j.castSucc J = J.ofLp.1 j :=
  (congrArg (· J) (Fin.lastCases_castSucc (motive := fun i : Fin (k + 1) ↦
    CkHolderJet k α X E F →L[ℝ] (X →ᵇ (E [×i]→L[ℝ] F))) j)).trans (by simp)

/-- The derivative field of order {lean}`k` is the Hölder field. -/
theorem fieldL_last (J : CkHolderJet k α X E F) :
    fieldL (Fin.last k) J = J.ofLp.2.toBoundedContinuousFunction :=
  (congrArg (· J) (Fin.lastCases_last (motive := fun i : Fin (k + 1) ↦
    CkHolderJet k α X E F →L[ℝ] (X →ᵇ (E [×i]→L[ℝ] F)))
    (last := HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (cast := fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)))).trans (by simp)

/-- The Hölder field of order {lean}`k` of a jet, as an element of the bounded Hölder space. -/
def holderFieldL : CkHolderJet k α X E F →L[ℝ] HolderSpace α X (E [×k]→L[ℝ] F) :=
  WithLp.sndL 1 ℝ _ _

/-- The Hölder field is the second factor. -/
theorem holderFieldL_apply (J : CkHolderJet k α X E F) : holderFieldL J = J.ofLp.2 := by
  rw [holderFieldL, WithLp.sndL_apply, WithLp.ofLp_snd]

/-- The bounded continuous view of the Hölder field is the field of order {lean}`k`. -/
theorem toBoundedContinuousFunction_holderFieldL (J : CkHolderJet k α X E F) :
    (holderFieldL J).toBoundedContinuousFunction = fieldL (Fin.last k) J := by
  rw [fieldL_last, holderFieldL_apply]

/-- A jet is determined by its derivative fields. -/
theorem ext {J K : CkHolderJet k α X E F} (h : ∀ i, fieldL i J = fieldL i K) : J = K := by
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · apply WithLp.ofLp_injective 1
    funext j
    simpa only [fieldL_castSucc] using h j.castSucc
  · apply HolderSpace.toBoundedContinuousFunction_injective
    simpa only [fieldL_last] using h (Fin.last k)

/-- The norm of a jet is the sum of the supremum norms of its fields and the {lean}`α`-Hölder
seminorm of its field of order {lean}`k`. -/
theorem norm_eq (J : CkHolderJet k α X E F) :
    ‖J‖ = ∑ i : Fin (k + 1), ‖fieldL i J‖ + nnHolderNorm α ⇑(fieldL (Fin.last k) J) := by
  rw [WithLp.prod_norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_castSucc, HolderSpace.norm_def,
    add_assoc]
  simp only [fieldL_castSucc, fieldL_last, HolderSpace.coe_toBoundedContinuousFunction,
    WithLp.ofLp_fst, WithLp.ofLp_snd]

/-- The jet with fields $`g(j)` below order {lean}`k` and Hölder field {lean}`h` of order {lean}`k`.
-/
def ofFields (g : ∀ j : Fin k, X →ᵇ (E [×j]→L[ℝ] F)) (h : HolderSpace α X (E [×k]→L[ℝ] F)) :
    CkHolderJet k α X E F :=
  WithLp.toLp 1 (WithLp.toLp 1 g, h)

/-- The fields below order {lean}`k` of {lean}`ofFields g h` are the {lean}`g j`. -/
theorem fieldL_castSucc_ofFields (g : ∀ j : Fin k, X →ᵇ (E [×j]→L[ℝ] F))
    (h : HolderSpace α X (E [×k]→L[ℝ] F)) (j : Fin k) :
    fieldL j.castSucc (ofFields g h) = g j := by
  rw [ofFields, fieldL_castSucc]

/-- The field of order {lean}`k` of {lean}`ofFields g h` is {lean}`h`. -/
theorem fieldL_last_ofFields (g : ∀ j : Fin k, X →ᵇ (E [×j]→L[ℝ] F))
    (h : HolderSpace α X (E [×k]→L[ℝ] F)) :
    fieldL (Fin.last k) (ofFields g h) = h.toBoundedContinuousFunction := by
  rw [ofFields, fieldL_last]

/-- The Hölder field of {lean}`ofFields g h` is {lean}`h`. -/
theorem holderFieldL_ofFields (g : ∀ j : Fin k, X →ᵇ (E [×j]→L[ℝ] F))
    (h : HolderSpace α X (E [×k]→L[ℝ] F)) :
    holderFieldL (ofFields g h) = h := by
  rw [ofFields, holderFieldL_apply]

end CkHolderJet

end TauCeti
