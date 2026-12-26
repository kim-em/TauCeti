/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ClosedAnnulus
public import TauCeti.Topology.CWComplex.Classical.Circle
public import TauCeti.Topology.CWComplex.Classical.ClosedBall
public import TauCeti.Topology.CWComplex.Classical.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed annuli have finite CW type

The closed annulus $`r_1 \le \|z\| \le r_2` in $`\mathbb{C}` with $`0 < r_1` is homeomorphic to
$`\operatorname{Circle} \times [r_1, r_2]` by polar coordinates
({name}`Complex.closedAnnulusHomeomorph`), and for $`r_1 \le 0` it is the closed ball of radius
$`r_2`, so closed annuli have finite CW type for all radii.

## Main declarations

* {forward}`TauCeti.finiteCWType_closedAnnulus`: every closed annulus in $`\mathbb{C}` has finite CW
  type.
-/

public section

open Complex Metric

namespace TauCeti

/-- A closed annulus in $`\mathbb{C}` has finite CW type: for $`0 < r_1` it is homeomorphic to
$`\operatorname{Circle} \times [r_1, r_2]`, and for $`r_1 \le 0` it is the closed ball of radius
{lean}`r₂`. -/
instance finiteCWType_closedAnnulus (r₁ r₂ : ℝ) : FiniteCWType (closedAnnulus r₁ r₂) := by
  rcases le_or_gt r₁ 0 with h₀ | h₀
  · have : closedAnnulus r₁ r₂ = closedBall 0 r₂ := by
      ext z
      rw [mem_closedAnnulus, mem_closedBall_zero_iff]
      exact ⟨And.right, fun h ↦ ⟨h₀.trans (norm_nonneg _), h⟩⟩
    rw [this]
    infer_instance
  · exact (closedAnnulusHomeomorph h₀).finiteCWType

end TauCeti
