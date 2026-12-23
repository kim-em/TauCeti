/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Schwartz functions under linear changes of variables

For a continuous linear equivalence $`g` from $`D` to $`E` of real normed spaces, Mathlib's
{name}`SchwartzMap.compCLMOfContinuousLinearEquiv` sends $`f : \mathcal{S}(E, F)` to
$`f \circ g : \mathcal{S}(D, F)`. This map is surjective
({forward}`SchwartzMap.compCLMOfContinuousLinearEquiv_surjective`): a Schwartz function $`f` on $`D`
is the image of $`f \circ g^{-1}`. So dense spans in $`\mathcal{S}(E, F)` pull back to dense spans
in $`\mathcal{S}(D, F)` along a linear change of variables.
-/

public section

open Function
open scoped SchwartzMap

namespace SchwartzMap

variable {𝕜 D E F : Type*} [RCLike 𝕜] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F]

variable (𝕜) in
/-- Composition with a continuous linear equivalence {lean}`g : D ≃L[ℝ] E` maps $`\mathcal{S}(E, F)`
onto $`\mathcal{S}(D, F)`: a Schwartz function $`f` on {lean}`D` is the image of $`f \circ g^{-1}`.
-/
theorem compCLMOfContinuousLinearEquiv_surjective (g : D ≃L[ℝ] E) :
    Surjective (compCLMOfContinuousLinearEquiv 𝕜 g : 𝓢(E, F) →L[𝕜] 𝓢(D, F)) :=
  fun f ↦ ⟨compCLMOfContinuousLinearEquiv 𝕜 g.symm f, by ext; simp⟩

end SchwartzMap
