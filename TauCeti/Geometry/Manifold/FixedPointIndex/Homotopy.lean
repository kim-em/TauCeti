/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Homotopy
public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
import TauCeti.Topology.Homotopy.LabelOpens
import scripts.DocRoles

set_option doc.verso true

/-!
# Signed counts of labelled fixed points along a homotopy

Let $`M` be a compact manifold without boundary and $`\Phi` a homotopy from $`F_0` to $`F_1` among
continuous self-maps of $`M`. The count $`\sum \operatorname{sgn} \det(1 - dF_x)` of the fixed
points of a self-map with nondegenerate fixed points is its fixed-point index
({name}`TauCeti.globalFixedPointIndex_eq_sum_fixedPointSign`), so it is the same for $`F_0` and
$`F_1`. This file refines that count by a label. Let $`\mathcal{l}` be a function on
$`[0, 1] \times M`, with values in a discrete space, continuous on the fixed set
$`\{(t, x) \mid \Phi(t, x) = x\}` of the homotopy, assumed compact. Then for every label $`g`, the
signed count of the nondegenerate fixed points of label $`g` is the same at both ends
({forward}`TauCeti.sum_fixedPointSign_eq_of_homotopy`), although fixed points may be created or
cancelled at intermediate times.

For example, for the iterate $`F_t = \psi_t^n` of an isotopy of maps $`\psi_t`, the label of a fixed
point can be the class in $`H_1` of the mapping torus of the closed orbit of the suspension through
it.

The proof restricts each $`F_t` to the open set of the points that are not fixed points of another
label ({name}`ContinuousMap.Homotopy.labelOpens`). There the index is the signed count of the fixed
points of label $`g` ({name}`TauCeti.retractFixedPointIndex_eq_sum_localFixedPointIndex`,
{name}`TauCeti.IsNondegenerateFixedPt.localFixedPointIndex_eq_fixedPointSign`), and it is a homotopy
invariant ({name}`ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn`).

## Main results

* {forward}`TauCeti.retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign`: on an open set
  whose fixed points are exactly those of a label $`g`, the index is the signed count of those
  points.
* {forward}`TauCeti.retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy`: the signed count of
  the fixed points of label $`g` at the end of a homotopy is the index of its start on such an open
  set, even if the start has degenerate fixed points.
* {forward}`TauCeti.sum_fixedPointSign_eq_of_homotopy`: along a homotopy of self-maps of a compact
  manifold, the signed count of the nondegenerate fixed points of each label is invariant.

## References

* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VII, §5.
-/

public section

open TopologicalSpace

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsEuclideanNeighborhoodRetract M]

variable (I) in
/-- *The index on the points that are not fixed points of another label.* Let {lean}`ℓ` label the
points of {lean}`M`, and let {lean}`U` be an open set whose fixed points of {lean}`F` are exactly
those of label {lean}`g`. If the fixed points {lean}`s` of {lean}`F` of label {lean}`g` are all
nondegenerate, then the fixed-point index of {lean}`F` on {lean}`U` is
$`\sum_{x \in s} \operatorname{sgn} \det(1 - dF_x)`. -/
theorem retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign {F : C(M, M)} {G : Type*}
    {ℓ : M → G} {g : G} {U : Opens M} (hU : ∀ x, F x = x → (x ∈ U ↔ ℓ x = g)) {s : Finset M}
    (hs : ∀ x, x ∈ s ↔ F x = x ∧ ℓ x = g) (h : ∀ x ∈ s, IsNondegenerateFixedPt I F x) :
    (F.comp U.subtypeVal).retractFixedPointIndex = ∑ x ∈ s, fixedPointSign I F x := by
  rw [retractFixedPointIndex_eq_sum_localFixedPointIndex I (F := F) (fun _ ↦ rfl) fun x ↦ ?_]
  · exact Finset.sum_congr rfl fun x hx ↦ (h x hx).localFixedPointIndex_eq_fixedPointSign
  · rw [hs x]
    exact ⟨fun ⟨hx, hℓx⟩ ↦ ⟨(hU x hx).2 hℓx, hx⟩, fun ⟨hxU, hx⟩ ↦ ⟨hx, (hU x hx).1 hxU⟩⟩

variable (I) in
/-- *The labelled count at the end of a homotopy is an index at its start.* Let {lean}`Φ` be a
homotopy from {lean}`F₀` to {lean}`F₁` among continuous self-maps of {lean}`M`, with compact fixed
set, and let {lean}`ℓ` be a function on $`[0, 1] \times M` with values in a discrete space,
continuous on that fixed set. For a label {lean}`g`, let {lean}`U₀` be an open set whose fixed
points of {lean}`F₀` are exactly those of label {lean}`g`, and let {lean}`s₁` be the fixed points of
{lean}`F₁` of label {lean}`g`, all nondegenerate. Then the fixed-point index of {lean}`F₀` on
{lean}`U₀` is $`\sum_{x \in s_1} \operatorname{sgn} \det(1 - d(F_1)_x)`. The map {lean}`F₀` may have
degenerate fixed points.
-/
theorem retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy {F₀ F₁ : C(M, M)}
    (Φ : F₀.Homotopy F₁) (hF : IsCompact {p : unitInterval × M | Φ p = p.2}) {G : Type*}
    [TopologicalSpace G] [DiscreteTopology G] {ℓ : unitInterval × M → G}
    (hℓ : ContinuousOn ℓ {p | Φ p = p.2}) (g : G) {U₀ : Opens M}
    (hU₀ : ∀ x, F₀ x = x → (x ∈ U₀ ↔ ℓ (0, x) = g)) {s₁ : Finset M}
    (hs₁ : ∀ x, x ∈ s₁ ↔ F₁ x = x ∧ ℓ (1, x) = g) (h₁ : ∀ x ∈ s₁, IsNondegenerateFixedPt I F₁ x) :
    (F₀.comp U₀.subtypeVal).retractFixedPointIndex = ∑ x ∈ s₁, fixedPointSign I F₁ x := by
  have hU₁ (x : M) (hx : F₁ x = x) : x ∈ Φ.labelOpens hF.isClosed hℓ g 1 ↔ ℓ (1, x) = g :=
    Φ.mem_labelOpens_iff hF.isClosed hℓ g (by rwa [Φ.apply_one])
  rw [ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn Φ hF hℓ g hU₀ hU₁]
  exact retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign I
    (ℓ := fun x ↦ ℓ (1, x)) hU₁ hs₁ h₁

variable (I) in
/-- *Signed counts of labelled fixed points are homotopy invariant.* Let {lean}`Φ` be a homotopy
from {lean}`F₀` to {lean}`F₁` among continuous self-maps of a manifold {lean}`M` without boundary
that is a Euclidean neighbourhood retract, such as a compact smooth manifold
({name (scope := "TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract")}`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`),
with compact fixed set {lean}`{(t, x) | Φ (t, x) = x}`, as when {lean}`M` is compact. Let {lean}`ℓ`
be a function on $`[0, 1] \times M` with values in a discrete space, continuous on that fixed set.
For a label {lean}`g`, let {lean}`s₀` and {lean}`s₁` be the fixed points of {lean}`F₀` and of
{lean}`F₁` of label {lean}`g`, all nondegenerate. Then
$`\sum_{x \in s_0} \operatorname{sgn} \det(1 - d(F_0)_x) = \sum_{x \in s_1} \operatorname{sgn} \det(1 - d(F_1)_x)`.
-/
theorem sum_fixedPointSign_eq_of_homotopy {F₀ F₁ : C(M, M)} (Φ : F₀.Homotopy F₁)
    (hF : IsCompact {p : unitInterval × M | Φ p = p.2}) {G : Type*} [TopologicalSpace G]
    [DiscreteTopology G] {ℓ : unitInterval × M → G} (hℓ : ContinuousOn ℓ {p | Φ p = p.2}) (g : G)
    {s₀ s₁ : Finset M}
    (hs₀ : ∀ x, x ∈ s₀ ↔ F₀ x = x ∧ ℓ (0, x) = g) (hs₁ : ∀ x, x ∈ s₁ ↔ F₁ x = x ∧ ℓ (1, x) = g)
    (h₀ : ∀ x ∈ s₀, IsNondegenerateFixedPt I F₀ x) (h₁ : ∀ x ∈ s₁, IsNondegenerateFixedPt I F₁ x) :
    ∑ x ∈ s₀, fixedPointSign I F₀ x = ∑ x ∈ s₁, fixedPointSign I F₁ x := by
  have hU₀ (x : M) (hx : F₀ x = x) : x ∈ Φ.labelOpens hF.isClosed hℓ g 0 ↔ ℓ (0, x) = g :=
    Φ.mem_labelOpens_iff hF.isClosed hℓ g (by rwa [Φ.apply_zero])
  rw [← retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign I
    (ℓ := fun x ↦ ℓ (0, x)) hU₀ hs₀ h₀]
  exact retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy I Φ hF hℓ g hU₀ hs₁ h₁

end TauCeti
