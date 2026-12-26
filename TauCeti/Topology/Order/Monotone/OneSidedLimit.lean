/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Monotone
import scripts.DocRoles

set_option doc.verso true

/-!
# One-sided limits of monotone functions into complete linear orders

A monotone or antitone function from a linearly ordered space into a complete linear order has a
limit on each side of every point $`x`, given by the indexed supremum or infimum of its values on
that side. These are the {name}`iSup`/{name}`iInf` forms of Mathlib's
{name}`Monotone.tendsto_nhdsLT`, {name}`Monotone.tendsto_nhdsGT`, {name}`Antitone.tendsto_nhdsLT`
and {name}`Antitone.tendsto_nhdsGT`, which state the limit as {name}`sSup`/{name}`sInf` of an image.

## Main results

* {forward}`Monotone.tendsto_nhdsLT_biSup`, {forward}`Monotone.tendsto_nhdsGT_biInf`
* {forward}`Antitone.tendsto_nhdsLT_biInf`, {forward}`Antitone.tendsto_nhdsGT_biSup`
-/

public section

open Filter Set Topology

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {f : α → β}

/-- A monotone function tends to the supremum of its values to the left of {lean}`x` as its argument
tends to {lean}`x` from the left. -/
theorem Monotone.tendsto_nhdsLT_biSup (hf : Monotone f) (x : α) :
    Tendsto f (𝓝[<] x) (𝓝 (⨆ y < x, f y)) := by
  have h := hf.tendsto_nhdsLT x
  rwa [sSup_image] at h

/-- A monotone function tends to the infimum of its values to the right of {lean}`x` as its argument
tends to {lean}`x` from the right. -/
theorem Monotone.tendsto_nhdsGT_biInf (hf : Monotone f) (x : α) :
    Tendsto f (𝓝[>] x) (𝓝 (⨅ y > x, f y)) := by
  have h := hf.tendsto_nhdsGT x
  rwa [sInf_image] at h

/-- An antitone function tends to the infimum of its values to the left of {lean}`x` as its argument
tends to {lean}`x` from the left. -/
theorem Antitone.tendsto_nhdsLT_biInf (hf : Antitone f) (x : α) :
    Tendsto f (𝓝[<] x) (𝓝 (⨅ y < x, f y)) := by
  have h := hf.tendsto_nhdsLT x
  rwa [sInf_image] at h

/-- An antitone function tends to the supremum of its values to the right of {lean}`x` as its
argument tends to {lean}`x` from the right. -/
theorem Antitone.tendsto_nhdsGT_biSup (hf : Antitone f) (x : α) :
    Tendsto f (𝓝[>] x) (𝓝 (⨆ y > x, f y)) := by
  have h := hf.tendsto_nhdsGT x
  rwa [sSup_image] at h
