/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Translates of large multiples in an open cone

Let $`\Gamma` be an open subset of a real topological vector space which is closed under
multiplication by positive reals, such as an open cone of frequencies in microlocal analysis. If
$`\xi \in \Gamma`, then $`\Gamma` contains $`t \cdot \xi + w` for every fixed $`w` and all
sufficiently large $`t`: writing $`t \cdot \xi + w = t \cdot (\xi + t^{-1} \cdot w)`, the vector
$`\xi + t^{-1} \cdot w` tends to $`\xi`.

## Main results

* {forward}`IsOpen.eventually_smul_add_mem`: an open set closed under positive scaling contains
  $`t \cdot \xi + w` for all large $`t` whenever it contains $`\xi`.
-/

public section

open Filter Topology

namespace IsOpen

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- An open set {lean}`Γ` containing {lean}`ξ` and closed under multiplication by positive reals
contains $`t \cdot \xi + w` for all sufficiently large $`t`, since
$`t \cdot \xi + w = t \cdot (\xi + t^{-1} \cdot w)` and $`\xi + t^{-1} \cdot w` tends to {lean}`ξ`.
-/
theorem eventually_smul_add_mem {Γ : Set E} (hΓ : IsOpen Γ) {ξ : E} (hξΓ : ξ ∈ Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) (w : E) : ∀ᶠ t : ℝ in atTop, t • ξ + w ∈ Γ := by
  have hlim : Tendsto (fun t : ℝ => ξ + t⁻¹ • w) atTop (𝓝 ξ) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w)
  filter_upwards [hlim (hΓ.mem_nhds hξΓ), eventually_gt_atTop 0] with t ht ht0
  simpa [smul_add, smul_smul, ht0.ne'] using hcone t ht0 _ ht

end IsOpen
