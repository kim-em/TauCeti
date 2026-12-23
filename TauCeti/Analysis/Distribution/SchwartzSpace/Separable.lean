/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import TauCeti.Analysis.Distribution.TestFunction.Separable
import TauCeti.Analysis.Distribution.SchwartzSpace.SupportedIn
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schwartz space is separable

On a finite-dimensional real normed space $`E`, with values in a second countable real normed space
$`F`, the Schwartz space $`\mathcal{S}(E, F)` is separable
({forward}`SchwartzMap.instSeparableSpace`). The compactly supported Schwartz functions are dense
({name}`SchwartzMap.dense_hasCompactSupport`), and each of them is supported in a closed ball
$`\operatorname{closedBall}(0, n)`, $`n \in \mathbb{N}`, so it lies in the image of the second
countable space $`\mathcal{D}_{\operatorname{closedBall}(0, n)}(E, F)` under the continuous
inclusion {name}`ContDiffMapSupportedIn.toSchwartzMapCLM`. The union of these countably many images
is separable ({forward}`SchwartzMap.isSeparable_setOf_hasCompactSupport`). Through a continuous map
of dense range, such as the inclusion of Schwartz functions into a little Besov space, every
separable space has a separable target, and this is how function spaces in which the Schwartz
functions are dense are shown to be separable.
-/

public section

open Set TopologicalSpace Metric
open scoped SchwartzMap Distributions

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

/-- *The compactly supported Schwartz functions form a separable set.* Each lies in the image of the
second countable space of smooth functions supported in some closed ball
{forward_lean}`closedBall 0 n`, $`n \in \mathbb{N}`. -/
theorem isSeparable_setOf_hasCompactSupport :
    IsSeparable {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  let K (n : ℕ) : Compacts E := ⟨closedBall 0 n, isCompact_closedBall 0 n⟩
  refine (IsSeparable.iUnion fun n ↦ isSeparable_range
    (ContDiffMapSupportedIn.toSchwartzMapCLM ℝ (K := K n) (F := F)).continuous).mono ?_
  intro f hf
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hsupp : Function.support f ⊆ K n :=
    (subset_tsupport f).trans (hr.trans (closedBall_subset_closedBall hn))
  exact mem_iUnion.2 ⟨n, ContDiffMapSupportedIn.of_support_subset (f.smooth ⊤) hsupp,
    SchwartzMap.ext fun x ↦ ContDiffMapSupportedIn.toSchwartzMapCLM_apply ℝ _ x⟩

/-- *The Schwartz space is separable*, for a finite-dimensional domain and a second countable
target. -/
instance instSeparableSpace : SeparableSpace 𝓢(E, F) :=
  dense_hasCompactSupport.isSeparable_iff.1 isSeparable_setOf_hasCompactSupport

end SchwartzMap
