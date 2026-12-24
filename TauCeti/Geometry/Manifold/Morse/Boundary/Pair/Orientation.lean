/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Sign
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.Analysis.Normed.Module.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientations of the intersections of a Morse–Smale pair

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them forming a Morse–Smale pair
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let $`p` and $`r` be critical points
of $`f_0` and $`f_1`. The intersection $`W^u_{X_0}(p) \cap W^s_{X_1}(r)` is a manifold of dimension
$`k = \operatorname{ind}(p) - \operatorname{ind}(r)`. For the pair transported by the transition
diffeomorphism of a continuation, these intersections are the spaces of continuation trajectories
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse")}`TauCeti.IsContinuationField.eventually_morseContinuationSlice_eq_preimage_mpullback`):
rigid ones when $`k = 0`, counted with the signs {name}`TauCeti.IsAdaptedPseudoGradient.pairSign` by
the integral continuation map, and arcs when $`k = 1`, whose ends are the broken configurations of
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation`. Comparing the signed
counts of these ends needs the arcs oriented. This file constructs the orientation of the tangent
space of the intersection at each of its points, following the convention

$`T W^u_{X_0}(p) = T (W^u_{X_0}(p) \cap W^s_{X_1}(r)) \oplus T W^u_{X_1}(r)`,

with the intersection first and the unstable manifold of $`r` standing for the normal space of
$`W^s_{X_1}(r)`.

Fix Morse charts $`\varphi_p` of $`f_0` at $`p` and $`\varphi_r` of $`f_1` at $`r` in which $`X_0`
and $`X_1` are linear, and orientations $`\operatorname{op}` and {name}`or` of their spaces $`V_p`
and $`V_r` of coordinates of negative weight. At a point $`y` of the intersection, the comparison
map $`C : V_p \to V_r` ({name}`TauCeti.IsAdaptedPseudoGradient.pairComparison`) reads the vector
$`F_p(v)` of the unstable frame of $`W^u_{X_0}(p)` through the normal coordinates of
$`W^s_{X_1}(r)`. For a Morse–Smale pair:

* $`C` is onto ({name}`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison`): the tangent
  spaces of $`W^u_{X_0}(p)` and $`W^s_{X_1}(r)` span the tangent space of $`M`, and the normal
  coordinates vanish on the second;
* its kernel is the tangent space of the intersection, read through the unstable frame
  ({forward}`TauCeti.IsAdaptedPseudoGradient.mem_ker_pairComparison_iff`), of dimension $`k`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.finrank_ker_pairComparison_add`).

So $`0 \to \ker C \to V_p \to V_r \to 0` is a short exact sequence, and $`\operatorname{op}` and
{name}`or` induce an orientation of $`\ker C`, subspace first ({name}`Orientation.shortExactLeft`).
This is the orientation of the intersection at $`y`
({forward}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`). Concretely, a basis of
$`\ker C` is positive exactly when it is followed to an $`\operatorname{op}`-positive basis of
$`V_p` by lifts along $`C` of an {name}`or`-positive basis of $`V_r`
({forward}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_eq_orientation_iff`).

When $`k = 0` the comparison map is an isomorphism, and whether it carries $`\operatorname{op}` to
{name}`or` is the sign {name}`TauCeti.IsAdaptedPseudoGradient.pairSign` of the point. Unlike the
spaces of trajectories of a single pseudo-gradient, the intersection is not invariant under a flow,
so no flow direction is split off and the convention has two factors rather than three.

The orientation reverses when either of $`\operatorname{op}` and {name}`or` does
({forward}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_neg_left`,
{forward}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_neg_right`), and it does not
depend on the Morse charts: changing them and transporting $`\operatorname{op}` and {name}`or` along
the changes of negative coordinates transports the orientation along the induced isomorphism of the
kernels ({forward}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_map_negativeChange`).

The comparison map depends continuously on the point of the intersection
({forward}`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_pairComparison`), so the orientation
is locally constant along the intersection: read on bases of the kernels converging to a basis of
the kernel at $`y_0`, the orientations at the points near $`y_0` are the orientation at $`y_0`
({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff`). This is
what makes the pointwise orientations an orientation of the arcs of the one-dimensional
intersections.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`: the orientation of the
  tangent space of $`W^u_{X_0}(p) \cap W^s_{X_1}(r)` at one of its points.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.mem_ker_pairComparison_iff)}`mem_ker_pairComparison_iff`:
  its kernel is the tangent space of the intersection.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_add_of_surjective)}`finrank_ker_add_of_surjective`:
  a linear map from the unstable directions of $`p` onto a space $`W` has a kernel of dimension
  $`\operatorname{ind}(p) - \dim W`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_of_surjective)}`finrank_ker_of_surjective`:
  one onto the unstable directions of $`r` has a kernel of dimension
  $`\operatorname{ind}(p) - \operatorname{ind}(r)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_pairComparison_add)}`finrank_ker_pairComparison_add`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_pairComparison)}`finrank_ker_pairComparison`:
  where it is onto, the kernel of the comparison map has dimension
  $`\operatorname{ind}(p) - \operatorname{ind}(r)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.shortExact_pairIntersectionOrientation)}`shortExact_pairIntersectionOrientation`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_eq_iff)}`pairIntersectionOrientation_eq_iff`:
  the orientation is the unique one inducing $`\operatorname{op}` with the subspace first.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_eq_orientation_iff)}`pairIntersectionOrientation_eq_orientation_iff`:
  its positive bases.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_neg_left)}`pairIntersectionOrientation_neg_left`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_neg_right)}`pairIntersectionOrientation_neg_right`:
  reversing an orientation of an unstable manifold reverses it.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.map_ker_pairComparison_negativeChange)}`map_ker_pairComparison_negativeChange`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_map_negativeChange)}`pairIntersectionOrientation_map_negativeChange`:
  it does not depend on the Morse charts.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_pairComparison)}`continuousWithinAt_pairComparison`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.continuousOn_pairComparison)}`continuousOn_pairComparison`:
  the comparison maps vary continuously along the intersection.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff)}`eventually_pairIntersectionOrientation_eq_iff`:
  the orientation is locally constant along the intersection.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds and of the
  moduli spaces) and §4.1 (continuation maps).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p r : M}
  {φp : MorseChart E f₀ p} {φr : MorseChart E f₁ r}

/-! ### The comparison map on the intersection -/

section Comparison

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφr

/-- *The kernel of the comparison map is the tangent space of the intersection.* For a Morse–Smale
pair, at a point {lean}`y` of $`W^u_{X_0}(p) \cap W^s_{X_1}(r)`, the unstable frame of {lean}`X₀`
carries a vector {lean}`v` to a vector tangent to the intersection exactly when the comparison map
vanishes on {lean}`v`. -/
theorem mem_ker_pairComparison_iff (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {y : M} (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (v : {i // φp.weight i < 0} → ℝ) :
    v ∈ LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap ↔
      hX₀.unstableFrame φp y v ∈ Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) y) := by
  have hu : hX₀.unstableFrame φp y v ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) y) :=
    (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hy.1) _).1 ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pairComparison_apply,
    h.span_mtangentConeAt_unstableSet_inter_stableSet hf₀ hy]
  exact ⟨fun h ↦ ⟨hu, (stableNormal_eq_zero_iff hφr hy.2 _).1 h⟩,
    fun h ↦ (stableNormal_eq_zero_iff hφr hy.2 _).2 h.2⟩

/-- *The comparison maps vary continuously on $`W^u_{X_0}(p) \cap W^s_{X_1}(r)`.* The comparison map
at $`y` is continuous at every point of the intersection within it, as a function of $`y` with
values in the fixed space of linear maps from $`V_p` to $`V_r`. No index or transversality condition
is needed. -/
theorem continuousWithinAt_pairComparison (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    ContinuousWithinAt (hX₀.pairComparison hX₁ φp φr)
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) y₀ := by
  convert hX₀.continuousWithinAt_stableNormal_comp_unstableFrame hφp hφr hf₀ hy₀ using 2 with y
  ext v : 1
  exact pairComparison_apply ..

/-- *The comparison maps vary continuously on all of $`W^u_{X_0}(p) \cap W^s_{X_1}(r)`.* -/
theorem continuousOn_pairComparison (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    ContinuousOn (hX₀.pairComparison hX₁ φp φr)
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :=
  fun _ hy ↦ continuousWithinAt_pairComparison hφp hφr hf₀ hy

end Comparison

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- *The dimension of the kernel of a surjection from the unstable directions.* A linear map from
the unstable directions $`V_p` of a Morse chart at {lean}`p` onto a space {lean}`W` has a kernel of
dimension $`\operatorname{ind}(p) - \dim W`. -/
theorem finrank_ker_add_of_surjective {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {G : ({i // φp.weight i < 0} → ℝ) →L[ℝ] W} (hG : Surjective G) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) + Module.finrank ℝ W =
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
  have h := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φp.finrank_negativeWeight_fun] at h
  omega

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- *The dimension of the kernel of a surjection between unstable directions.* A linear map from the
unstable directions $`V_p` of a Morse chart at {lean}`p` onto those $`V_r` of a Morse chart at
{lean}`r` has a kernel of dimension {lean}`k` when
$`\operatorname{ind}(p) = k + \operatorname{ind}(r)`. -/
theorem finrank_ker_of_surjective {k : ℕ}
    {G : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φr.weight i < 0} → ℝ)} (hG : Surjective G)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) = k := by
  have := finrank_ker_add_of_surjective hG
  rw [φr.finrank_negativeWeight_fun] at this
  omega

/-- *The dimension of the kernel of the comparison map.* Where the comparison map is onto, as at
every point of $`W^u_{X_0}(p) \cap W^s_{X_1}(r)` for a Morse–Smale pair
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison`), its kernel, the tangent space
of the intersection, has dimension $`\operatorname{ind}(p) - \operatorname{ind}(r)`. -/
theorem finrank_ker_pairComparison_add {y : M}
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
  rw [← finrank_ker_add_of_surjective hC, φr.finrank_negativeWeight_fun]

/-! ### The orientation of the intersection -/

section Orientation

variable {y : M} {k : ℕ}

/-- *The dimension of the intersection.* Where the comparison map is onto, its kernel has dimension
{lean}`k` when $`\operatorname{ind}(p) = k + \operatorname{ind}(r)`. This is the dimension at which
{forward}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients the kernel. -/
theorem finrank_ker_pairComparison (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) = k :=
  finrank_ker_of_surjective hC hk

variable (hX₀ hX₁ φp φr)

/-- The *orientation of the intersection* $`W^u_{X_0}(p) \cap W^s_{X_1}(r)` of a pair at one of its
points {lean}`y`: the orientation of the kernel of the comparison map $`C : V_p \to V_r` induced,
subspace first, by the orientations {lean}`op` of $`V_p` and {name}`or` of $`V_r`. This is the
convention $`T W^u_{X_0}(p) = T (W^u_{X_0}(p) \cap W^s_{X_1}(r)) \oplus T W^u_{X_1}(r)`. It is
defined when $`C` is onto, which holds at every point of the intersection for a Morse–Smale pair
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison`), and {lean}`k` is the dimension
$`\operatorname{ind}(p) - \operatorname{ind}(r)` of the intersection. -/
noncomputable def pairIntersectionOrientation
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) (y : M)
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    Orientation ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) (Fin k) :=
  Orientation.shortExactLeft
    (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
    (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_pairComparison hC hk)
    φr.finrank_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr hk) op) or

/-- The defining formula of {name}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`. -/
theorem pairIntersectionOrientation_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) (y : M)
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC =
      Orientation.shortExactLeft
        (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_pairComparison hC hk)
        φr.finrank_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr hk) op) or :=
  (rfl)

variable {hX₀ hX₁ φp φr}

variable
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r}

/-- The orientation of the intersection, followed by {name}`or`, induces {lean}`op` on $`V_p`. -/
@[simp]
theorem shortExact_pairIntersectionOrientation
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (ha : Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φr.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    Orientation.shortExact
        (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC
        (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC) or ha hc =
      Orientation.reindex ℝ _ (finCongr hk) op :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- *The characterization of the orientation of the intersection*: it is the unique orientation
of the kernel of the comparison map which, followed by {name}`or`, induces {lean}`op`. -/
theorem pairIntersectionOrientation_eq_iff (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (ha : Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φr.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (o : Orientation ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) (Fin k)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC = o ↔
      Orientation.shortExact
        (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hC o or ha hc =
        Orientation.reindex ℝ _ (finCongr hk) op :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- *The positive bases of the intersection.* Let {lean}`b` be a basis of the kernel of the
comparison map $`C`, {lean}`e` a basis of $`V_r`, and {lean}`B` a basis of $`V_p` made of {lean}`b`
followed by lifts along $`C` of the vectors of {lean}`e`. Then {lean}`b` is positive for the
orientation of the intersection defined by {lean}`op` and the orientation of {lean}`e` exactly when
{lean}`B` is positive for {lean}`op`. -/
theorem pairIntersectionOrientation_eq_orientation_iff
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (b : Module.Basis (Fin k) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap))
    (e : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)) ℝ ({i // φr.weight i < 0} → ℝ))
    (B : Module.Basis (Fin (k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)) ℝ
      ({i // φp.weight i < 0} → ℝ))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = b i)
    (hB₂ : ∀ j, hX₀.pairComparison hX₁ φp φr y (B (Fin.natAdd k j)) = e j) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op e.orientation hk y hC = b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr hk) op := by
  rw [pairIntersectionOrientation_eq_iff hC (finrank_ker_pairComparison hC hk)
      φr.finrank_negativeWeight_fun,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b e B hB₁ hB₂]

/-- *Reversing the orientation at the source reverses the orientation of the intersection.* -/
@[simp]
theorem pairIntersectionOrientation_neg_left
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr (-op) or hk y hC =
      -hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC := by
  rw [pairIntersectionOrientation_def, pairIntersectionOrientation_def, Orientation.reindex_neg,
    Orientation.shortExactLeft_neg_left]

/-- *Reversing the orientation at the target reverses the orientation of the intersection.* -/
@[simp]
theorem pairIntersectionOrientation_neg_right
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op (-or) hk y hC =
      -hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC := by
  rw [pairIntersectionOrientation_def, pairIntersectionOrientation_def,
    Orientation.shortExactLeft_neg_right]

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφr

/-- *The orientation of the intersection is locally constant.* Let {lean}`y₀` be a point of
$`W^u_{X_0}(p) \cap W^s_{X_1}(r)` at which the comparison map is onto, {lean}`b₀` a basis of its
kernel, and $`v(y)` families of vectors of $`V_p` tending to {lean}`b₀` as $`y` tends to {lean}`y₀`
in the intersection. Then at the points $`y` of the intersection near {lean}`y₀`, a basis of the
kernel of the comparison map at $`y` made of the vectors $`v(y)` is positive for the orientation of
the intersection at $`y` exactly when {lean}`b₀` is positive for the orientation at {lean}`y₀`. The
comparison maps are continuous
({name}`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_pairComparison`), so this is the local
constancy of the orientations of the kernels of a continuous family of surjections. -/
theorem eventually_pairIntersectionOrientation_eq_iff
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (hC₀ : Surjective (hX₀.pairComparison hX₁ φp φr y₀))
    (b₀ : Module.Basis (Fin k) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y₀).toLinearMap))
    {v : M → Fin k → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v (𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] y₀)
      (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ y in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] y₀,
      ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
        (b : Module.Basis (Fin k) ℝ
          (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap)),
        (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v y i) →
        (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC = b.orientation ↔
          hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y₀ hC₀ = b₀.orientation) := by
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (continuousWithinAt_pairComparison hφp hφr hf₀ hy₀) hC₀ b₀ hv φr.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr hk) op) or] with y hy hC b hb
  rw [eq_comm, eq_comm (a := hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y₀ hC₀)]
  exact hy hC (finrank_ker_pairComparison hC hk) b hb

end Orientation

/-! ### Changing the Morse charts -/

section ChartChange

variable {φp' : MorseChart E f₀ p} {φr' : MorseChart E f₁ r} {y : M} {k : ℕ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφp' : ∀ y ∈ φp'.toChart.source,
    φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart y (X₀ y)) =
      fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφr' : ∀ y ∈ φr'.toChart.source,
    φr'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr'.toChart y (X₁ y)) =
      fun i ↦ -(φr'.weight i * φr'.coord (φr'.toChart y) i))
include hφp hφp' hφr hφr'

/-- *The kernel of the comparison map in other Morse charts.* At a point of
$`W^u_{X_0}(p) \cap W^s_{X_1}(r)`, the change of negative coordinates at {lean}`p` carries the
kernel of the comparison map in the charts {lean}`φp`, {lean}`φr` onto the kernel of the comparison
map in the charts {lean}`φp'`, {lean}`φr'`. -/
theorem map_ker_pairComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).map
        (φp.negativeChange φp' : ({i // φp.weight i < 0} → ℝ) →ₗ[ℝ] {i // φp'.weight i < 0} → ℝ) =
      LinearMap.ker (hX₀.pairComparison hX₁ φp' φr' y).toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext v
  obtain ⟨w, rfl⟩ := (φp.negativeChange φp').surjective v
  simp [-pairComparison_apply, pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy]

/-- *The orientation of the intersection does not depend on the Morse charts.* At a point of
$`W^u_{X_0}(p) \cap W^s_{X_1}(r)`, replacing the Morse charts {lean}`φp` and {lean}`φr` by
{lean}`φp'` and {lean}`φr'` and transporting {lean}`op` and {name}`or` along the changes of negative
coordinates transports the orientation of the intersection along the isomorphism of the kernels of
the comparison maps induced by the change of negative coordinates at {lean}`p`. -/
theorem pairIntersectionOrientation_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (hC' : Surjective (hX₀.pairComparison hX₁ φp' φr' y)) :
    hX₀.pairIntersectionOrientation hX₁ φp' φr' (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φr.negativeChange φr') or) hk y hC' =
      Orientation.map _ ((φp.negativeChange φp').ofSubmodules _ _
          (map_ker_pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy))
        (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC) := by
  have hK := map_ker_pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy
  set eK := (φp.negativeChange φp').ofSubmodules _ _ hK
  rw [pairIntersectionOrientation_eq_iff hC' (finrank_ker_pairComparison hC' hk)
      φr'.finrank_negativeWeight_fun,
    ← Orientation.map_shortExact
      (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_pairComparison hC hk)
      φr.finrank_negativeWeight_fun _ _ _ eK
      (φp.negativeChange φp') (φr.negativeChange φr')
      (LinearMap.ext fun v ↦ (LinearEquiv.ofSubmodules_apply _ hK v).symm)
      (LinearMap.ext fun v ↦ pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy v),
    shortExact_pairIntersectionOrientation, Orientation.map_reindex]

end ChartChange

end IsAdaptedPseudoGradient

end TauCeti
