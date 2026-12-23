/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import scripts.DocRoles

set_option doc.verso true

/-!
# The topology of compact convergence is locally convex

For topological vector spaces $`E` and $`F` with $`F` locally convex, the space
$`E \to_{\mathrm{SL}_c[\sigma]} F` of continuous linear maps with the topology of uniform
convergence on compact sets ({name}`CompactConvergenceCLM`) is locally convex
({forward}`CompactConvergenceCLM.instLocallyConvexSpace`), as the space of continuous
$`\sigma`-semilinear maps from $`E` to $`F` with the topology of uniform convergence on bounded sets
is ({name}`ContinuousLinearMap.instLocallyConvexSpace`): finite unions of compact sets are compact,
so {name}`UniformConvergenceCLM.locallyConvexSpace` applies.

The space of distributions $`\mathcal{D}'(\Omega, F)` is the space of continuous
$`\mathbb{R}`-linear maps from $`\mathcal{D}(\Omega, \mathbb{R})` to $`F` with the topology of
uniform convergence on compact sets, so for a locally convex $`F` it is locally convex. This is what
the universal property of the topology of test functions
({name (scope := "Mathlib.Analysis.Distribution.TestFunction")}`TestFunction.continuous_iff_continuous_comp`)
asks of the target to test the continuity of a linear map from test functions to distributions on
each space of test functions supported in a fixed compact set.
-/

public section

open scoped CompactConvergenceCLM

namespace CompactConvergenceCLM

variable {R 𝕜₁ 𝕜₂ E F : Type*} [Semiring R] [PartialOrder R] [NormedField 𝕜₁] [NormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜₂ F] [Module R F]
  [ContinuousConstSMul R F] [LocallyConvexSpace R F] [SMulCommClass 𝕜₂ R F]

/-- The topology of compact convergence on continuous linear maps into a locally convex space is
locally convex. -/
instance instLocallyConvexSpace : LocallyConvexSpace R (E →SL_c[σ] F) :=
  UniformConvergenceCLM.locallyConvexSpace R _ ⟨∅, isCompact_empty⟩
    (directedOn_of_sup_mem fun _ _ ↦ IsCompact.union)

end CompactConvergenceCLM
