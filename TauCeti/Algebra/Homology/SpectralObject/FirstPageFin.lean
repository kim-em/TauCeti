/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
import scripts.DocRoles

set_option doc.verso true

/-!
# The first page of the spectral sequence of a spectral object with finitely many rows

For $`l : \mathbb{N}` and a spectral object $`X` indexed by {forward_lean}`Fin (l + 1)`, Mathlib's
recipe
{forward_lean (ns := CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore)}`coreE₂CohomologicalFin l`
gives a spectral sequence starting on the page $`2`, with objects at
$`(p, q) : \mathbb{Z} \times \operatorname{Fin}(l)`. On the page $`r` the object at $`(p, q)` is
$`E^{p+q}(i_0 \le q \le q + 1 \le i_3)` with the clamped indices $`i_0 = \max(0, q - r + 2)` and
$`i_3 = \min(l, q + r - 1)`. On the page $`2` these are $`i_0 = q` and $`i_3 = q + 1`, since
$`q < l`. So the recipe satisfies
{name (full := CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore.HasFirstPageComputation)}`SpectralSequenceDataCore.HasFirstPageComputation`
({forward (full := CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore.instHasFirstPageComputationCoreE₂CohomologicalFin)}`SpectralSequenceDataCore.instHasFirstPageComputationCoreE₂CohomologicalFin`),
and Mathlib's
{name (full := CategoryTheory.Abelian.SpectralObject.spectralSequenceFirstPageXIso)}`spectralSequenceFirstPageXIso`
identifies the object at $`(p, q)` on the page $`2` with $`H^{p+q}(q \le q + 1)`, as for the recipes
on {name}`EInt`.

## References

* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), 1855–1878, Definition 4.5 and Remark 4.6.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore

/-- The recipe {lean}`coreE₂CohomologicalFin l` has the indices $`i_0 = i_1` and $`i_2 = i_3` on its
first page $`2`, so its first page is computed by the objects $`H^n(q \le q + 1)`. -/
instance instHasFirstPageComputationCoreE₂CohomologicalFin (l : ℕ) :
    (coreE₂CohomologicalFin l).HasFirstPageComputation where
  hi₀₁ pq := by
    ext
    simp
  hi₂₃ pq := by
    ext
    simp [Fin.clamp]
    lia

end CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore
