/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.LocallyConvex.GFiniteDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Density of the $`G`-finite vectors in a Banach representation of a compact group

Let $`\pi` be a representation of a compact group $`G` on a Banach space $`E` over $`\mathbb{R}` or
$`\mathbb{C}` that is *strongly continuous*: every orbit $`g \mapsto \pi g v` is continuous. This
file records that the $`G`-finite vectors, those whose orbit spans a finite-dimensional subspace,
are dense in $`E` ({forward}`ContRepresentation.dense_gFiniteSubmodule`). No continuity of
$`g \mapsto \pi g` in the operator norm is assumed, and none would be available in the examples that
matter, such as the regular representations on $`L^p(G)`.

A Banach space over $`\mathbb{R}` or $`\mathbb{C}` is a complete Hausdorff locally convex real
space, so this is the special case of the locally convex density theorem
{name}`ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace`, which smooths a vector
against representative functions on $`G`.

## Main statements

* {forward}`ContRepresentation.dense_gFiniteSubmodule`: the $`G`-finite vectors of a strongly
  continuous representation of a compact group on a Banach space are dense.
* {forward}`ContRepresentation.continuousLinearMap_ext_of_isGFinite`: so two continuous linear maps
  out of such a representation that agree on the $`G`-finite vectors are equal.

## References

* G. B. Folland, _A Course in Abstract Harmonic Analysis_, 2nd ed., CRC (2016), Theorem 5.11.
* N. R. Wallach, _Real Reductive Groups I_, Academic Press (1988), Lemma 1.4.4.
-/

public section

namespace ContRepresentation

variable {𝕜 G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- *The {lean}`G`-finite vectors are dense.* For a strongly continuous representation {lean}`π` of
a compact group on a Banach space, the vectors whose orbit spans a finite-dimensional subspace are
dense.

Strong continuity means continuity of each orbit $`g \mapsto \pi g v`; continuity of
$`g \mapsto \pi g` in the operator norm is not assumed. This is the Banach case of
{name}`dense_gFiniteSubmodule_of_locallyConvexSpace`. -/
theorem dense_gFiniteSubmodule [CompleteSpace E] (π : ContRepresentation 𝕜 G E)
    (hπ : ∀ v, Continuous fun g => π g v) :
    Dense (π.toRepresentation.gFiniteSubmodule : Set E) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact dense_gFiniteSubmodule_of_locallyConvexSpace π hπ

/-- Two continuous linear maps out of a strongly continuous Banach representation of a compact
group that agree on the {lean}`G`-finite vectors are equal, since those vectors are dense. -/
theorem continuousLinearMap_ext_of_isGFinite [CompleteSpace E] (π : ContRepresentation 𝕜 G E)
    (hπ : ∀ v, Continuous fun g => π g v) {F : Type*} [TopologicalSpace F] [T2Space F]
    [AddCommMonoid F] [Module 𝕜 F] {T T' : E →L[𝕜] F}
    (h : ∀ v, π.toRepresentation.IsGFinite v → T v = T' v) : T = T' :=
  ContinuousLinearMap.coeFn_injective <| T.continuous.ext_on (dense_gFiniteSubmodule π hπ)
    T'.continuous fun v hv => h v ((Representation.mem_gFiniteSubmodule _).1 hv)

end ContRepresentation
