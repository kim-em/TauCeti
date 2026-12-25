/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate idempotents of a finite product of modules

For a finite family of modules $`\varphi i`, the endomorphisms
$`\operatorname{single}(i) \circ \operatorname{proj}(i)` of $`\Pi i, \varphi i`, which keep the
$`i`-th coordinate and kill the others, form a complete family of orthogonal idempotents of the
endomorphism ring ({name}`LinearMap.completeOrthogonalIdempotents_single_comp_proj`, in
{module}`TauCeti.LinearAlgebra.Pi.Map`). Relative to this family, the component
$`e(j) \cdot f \cdot e(i)` of an endomorphism $`f` is the map $`\varphi i \to \varphi j` read off
from $`f`, so statements about block matrices of linear maps, such as triangularity, can be phrased
in the endomorphism ring: the component vanishes exactly when the map
$`\operatorname{proj}(j) \circ f \circ \operatorname{single}(i)` does
({forward}`LinearMap.single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff`). The block calculus of
linear maps between finite products is in {module -checked}`TauCeti.LinearAlgebra.Pi.Blocks`.
-/

public section

namespace LinearMap

variable (R : Type*) {ι : Type*} (φ : ι → Type*) [Semiring R] [∀ i, AddCommMonoid (φ i)]
  [∀ i, Module R (φ i)]

section Idempotents

variable [DecidableEq ι]

/-- The component of an endomorphism of {lean}`Π i, φ i` relative to the coordinate idempotents
vanishes exactly when the map {lean}`φ i → φ j` read off from it vanishes. -/
theorem single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff
    (f : Module.End R ((i : ι) → φ i)) (i j : ι) :
    (single R φ j ∘ₗ proj j) * f * (single R φ i ∘ₗ proj i) = 0 ↔
      proj j ∘ₗ f ∘ₗ single R φ i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    simpa using congr($h (Pi.single i x) j)
  · refine LinearMap.ext fun x ↦ ?_
    simpa using congr(Pi.single j ($h (x i)))

end Idempotents

end LinearMap
