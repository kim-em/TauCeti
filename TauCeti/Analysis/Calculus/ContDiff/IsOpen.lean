/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The open set where a map is $`C^n`

For an order $`n \ne \infty`, that is a finite order or the analytic order $`n = \omega`, being
$`C^n` at a point propagates to a neighbourhood of that point ({name}`ContDiffAt.eventually`), so
the points at which a map is $`C^n` form an open set, on which the map is $`C^n`. Hence a map which
is $`C^n` at every point of a set is $`C^n` on an open superset of that set. This fails for
$`n = \infty`, where the neighbourhood on which the map is $`C^m` may shrink as $`m` grows.

## Main declarations

* {forward}`TauCeti.isOpen_setOf_contDiffAt`: for $`n \ne \infty`, the points at which $`f` is
  $`C^n` form an open set.
* {forward}`TauCeti.exists_isOpen_superset_contDiffOn`: for $`n \ne \infty`, a map which is $`C^n`
  at every point of $`s` is $`C^n` on an open superset of $`s`.
* {forward}`TauCeti.isOpen_inter_preimage_fderiv`: for $`n \ge 1` and a map $`C^n` at every point of
  an open set $`s`, the points of $`s` at which the derivative lies in a given open set form an open
  set.
* {forward}`TauCeti.isOpen_inter_preimage_fderiv_det_ne_zero`: for a map $`C^1` on an open set $`s`,
  the points of $`s` at which the derivative has nonzero determinant form an open set.
-/

public section

namespace TauCeti

open scoped ContDiff

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {s : Set E}

/-- For $`n \ne \infty`, the points at which {lean}`f` is $`C^n` form an open set. -/
theorem isOpen_setOf_contDiffAt (hn : n ≠ ∞) : IsOpen {x | ContDiffAt 𝕜 n f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx ↦ hx.eventually hn

/-- For $`n \ne \infty`, a map which is $`C^n` at every point of {lean}`s` is $`C^n` on an open
superset of {lean}`s`. -/
theorem exists_isOpen_superset_contDiffOn (hn : n ≠ ∞) (hf : ∀ x ∈ s, ContDiffAt 𝕜 n f x) :
    ∃ U, IsOpen U ∧ s ⊆ U ∧ ContDiffOn 𝕜 n f U :=
  ⟨{x | ContDiffAt 𝕜 n f x}, isOpen_setOf_contDiffAt hn, hf, fun _ hx ↦ hx.contDiffWithinAt⟩

/-- For $`n \ge 1` and a map {lean}`f` which is $`C^n` at every point of an open set {lean}`s`, the
points of {lean}`s` at which the derivative of {lean}`f` lies in an open set {lean}`U` of continuous
linear maps form an open set: the derivative is continuous on {lean}`s`. -/
theorem isOpen_inter_preimage_fderiv (hs : IsOpen s) (hn : 1 ≤ n)
    (hf : ∀ x ∈ s, ContDiffAt 𝕜 n f x) {U : Set (E →L[𝕜] F)} (hU : IsOpen U) :
    IsOpen (s ∩ fderiv 𝕜 f ⁻¹' U) :=
  (ContDiffOn.continuousOn_fderiv_of_isOpen (fun x hx ↦ (hf x hx).contDiffWithinAt) hs
    hn).isOpen_inter_preimage hs hU

/-- For a map {lean}`f` which is $`C^1` on an open set {lean}`s`, the points of {lean}`s` at which
the derivative of {lean}`f` has nonzero determinant form an open set. -/
theorem isOpen_inter_preimage_fderiv_det_ne_zero [CompleteSpace 𝕜] {f : E → E} (hs : IsOpen s)
    (hf : ContDiffOn 𝕜 1 f s) : IsOpen (s ∩ fderiv 𝕜 f ⁻¹' {L : E →L[𝕜] E | L.det ≠ 0}) :=
  isOpen_inter_preimage_fderiv hs le_rfl (fun _ hx ↦ hf.contDiffAt (hs.mem_nhds hx))
    (isOpen_ne.preimage ContinuousLinearMap.continuous_det)

end TauCeti
