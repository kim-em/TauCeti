/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.Analysis.Normed.Module.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientations of the spaces of Morse trajectories

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, $`X` a Morse–Smale
pseudo-gradient adapted to $`f`, and $`p \ne q` critical points with
$`\operatorname{ind}(p) = k + 1 + \operatorname{ind}(q)`. The trajectories from $`p` to $`q` cross
each regular level $`f = c` between $`f(q)` and $`f(p)` once, so the space $`\mathcal{M}(p, q)` of
unparametrized trajectories is the level slice $`W^u(p) \cap W^s(q) \cap \{f = c\}`, a manifold of
dimension $`k`. Once the unstable manifolds of the critical points are oriented, these spaces are
oriented by the convention

$`T W^u(p) = T \mathcal{M}(p, q) \oplus \mathbb{R} (-X) \oplus T W^u(q)`,

with the trajectory space first, then the negative-flow direction, then the unstable manifold of
$`q` standing for the normal space of $`W^s(q)`. These are the factors, in the same order, against
which {name}`TauCeti.IsAdaptedPseudoGradient.trajectorySign` signs the rigid trajectories counted by
the integral Morse differential. This file constructs the orientation for every $`k`, which is what
the compactified spaces of trajectories of dimension one need, so that their oriented boundaries can
be compared with the signed counts of broken trajectories in the proof that the integral Morse
boundary squares to zero.

Fix Morse charts $`\varphi_p` at $`p` and $`\varphi_q` at $`q` in which $`X` is linear, and
orientations $`\operatorname{op}` and $`\operatorname{oq}` of their spaces $`V_p` and $`V_q` of
coordinates of negative weight. At a point $`y` of $`W^u(p) \cap W^s(q)` the comparison map
$`C : V_p \to \mathbb{R} \times V_q` ({name}`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`)
reads the vector $`F_p(v)` of the unstable frame of $`W^u(p)` through the differential of $`f` and
the normal coordinates of $`W^s(q)`. Under the Morse–Smale condition:

* $`C` is onto ({name}`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`): the normal
  coordinates of $`W^s(q)` are onto along $`W^u(p)` by transversality, and the velocity $`X(y)`,
  which is tangent to both manifolds, adds the direction of $`\mathbb{R}`, since $`df_y(X(y)) < 0`;
* its kernel is the tangent space of the level slice through $`y`, read through the unstable frame
  ({forward}`TauCeti.IsAdaptedPseudoGradient.mem_ker_trajectoryComparison_iff`): the vectors tangent
  to $`W^u(p) \cap W^s(q)` on which $`df_y` vanishes. It has dimension $`k`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.finrank_ker_trajectoryComparison`).

So $`0 \to \ker C \to V_p \to \mathbb{R} \times V_q \to 0` is a short exact sequence, and
$`\operatorname{op}` together with the standard orientation of $`\mathbb{R}` followed by
$`\operatorname{oq}` induces an orientation of $`\ker C`, subspace first
({name}`Orientation.shortExactLeft`). This is the *orientation of the space of trajectories* at $`y`
({forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`). Concretely, a basis of
$`\ker C` is positive exactly when it is followed to an $`\operatorname{op}`-positive basis of
$`V_p` by a lift along $`C` of $`(1, 0)`, a positive multiple of a frame vector of the negative-flow
direction, and by lifts of the vectors $`(0, e_j)` of an $`\operatorname{oq}`-positive basis $`e` of
$`V_q` ({forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_eq_orientation_iff`).

The orientation reverses when either of $`\operatorname{op}` and $`\operatorname{oq}` does
({forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_left`,
{forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_right`), and it does not
depend on the Morse charts: changing them and transporting $`\operatorname{op}` and
$`\operatorname{oq}` along the changes of negative coordinates transports the orientation along the
induced isomorphism of the kernels
({forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_map_negativeChange`).

The comparison map depends continuously on the point of $`W^u(p) \cap W^s(q)`
({name}`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_trajectoryComparison`), so the
orientation is locally constant there: read on bases of the kernels converging to a basis of the
kernel at $`y_0`, the orientations at the points near $`y_0` are the orientation at $`y_0`
({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff`). Carried
to a fixed space $`F` by continuous linear maps $`A_y : V_p \to F` that restrict to isomorphisms of
the kernels onto $`F`, it is a locally constant orientation of $`F`
({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_map_trajectorySpaceOrientation_eq`). This is
what makes the pointwise orientations an orientation of the spaces of trajectories.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`: the orientation of the
  space of trajectories from $`p` to $`q` at a point of one of them.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.mem_ker_trajectoryComparison_iff)}`mem_ker_trajectoryComparison_iff`:
  the kernel of the comparison map is the tangent space of the level slice.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_add_one_add_of_surjective)}`finrank_ker_add_one_add_of_surjective`:
  a surjection $`V_p \to \mathbb{R} \times V_q` has a kernel of dimension
  $`\operatorname{ind}(p) - 1 - \operatorname{ind}(q)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_trajectoryComparison_add)}`finrank_ker_trajectoryComparison_add`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_trajectoryComparison)}`finrank_ker_trajectoryComparison`:
  where it is onto, its kernel has dimension $`\operatorname{ind}(p) - \operatorname{ind}(q) - 1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.shortExact_trajectorySpaceOrientation)}`shortExact_trajectorySpaceOrientation`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_eq_iff)}`trajectorySpaceOrientation_eq_iff`:
  the orientation is the unique one inducing $`\operatorname{op}` with the subspace first.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_eq_orientation_iff)}`trajectorySpaceOrientation_eq_orientation_iff`:
  its positive bases.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_left)}`trajectorySpaceOrientation_neg_left`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_right)}`trajectorySpaceOrientation_neg_right`:
  reversing an orientation of an unstable manifold reverses it.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff)}`eventually_trajectorySpaceOrientation_eq_iff`:
  the orientation is locally constant along $`W^u(p) \cap W^s(q)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_map_trajectorySpaceOrientation_eq)}`eventually_map_trajectorySpaceOrientation_eq`:
  the orientation, read through a continuous family of maps, is locally constant.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.map_ker_trajectoryComparison_negativeChange)}`map_ker_trajectoryComparison_negativeChange`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_map_negativeChange)}`trajectorySpaceOrientation_map_negativeChange`:
  it does not depend on the Morse charts.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds and of the
  spaces of trajectories).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (orientations of the spaces of trajectories).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p q : M}
  {φp : MorseChart E f p} {φq : MorseChart E f q}

/-! ### The comparison map along a trajectory -/

section Comparison

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-- *The kernel of the comparison map is the tangent space of the level slice.* Under the
Morse–Smale condition, at a point {lean}`y` of $`W^u(p) \cap W^s(q)`, the comparison map vanishes on
{lean}`v` exactly when the vector $`F_p(v)` of the unstable frame is tangent to
$`W^u(p) \cap W^s(q)` and lies in the kernel of the differential of {lean}`f`, that is, when it is
tangent to the slice of $`W^u(p) \cap W^s(q)` by the level of {lean}`y`, which is a copy of the
space of trajectories from {lean}`p` to {lean}`q`. -/
theorem mem_ker_trajectoryComparison_iff (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (v : {i // φp.weight i < 0} → ℝ) :
    v ∈ LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ↔
      hX.unstableFrame φp y v ∈ Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p ∩ hX.flow.stableSet q) y) ∧
        mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φp y v) = 0 := by
  have hu : hX.unstableFrame φp y v ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) y) :=
    (Set.ext_iff.1 (hX.range_unstableFrame hφp hf hy.1) _).1 ⟨v, rfl⟩
  have hspan := SetLike.ext_iff.1 (hX.span_mtangentConeAt_unstableSet_inter_stableSet hX hf hy
    (hMS.span_mtangentConeAt_sup_eq_top hy)) (hX.unstableFrame φp y v)
  have hN := stableNormal_eq_zero_iff hφq hy.2 (hX.unstableFrame φp y v)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, trajectoryComparison_apply, Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨hspan.2 (Submodule.mem_inf.2 ⟨hu, hN.1 h.2⟩), h.1⟩,
    fun h ↦ ⟨h.2, hN.2 (Submodule.mem_inf.1 (hspan.1 h.1)).2⟩⟩

end Comparison

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- *The dimension of the kernel of a surjection onto $`\mathbb{R} \times V_q`.* A linear map from
the unstable directions $`V_p` of a Morse chart at {lean}`p` onto $`\mathbb{R}` times those $`V_q`
of a Morse chart at {lean}`q` has a kernel of dimension
$`\operatorname{ind}(p) - 1 - \operatorname{ind}(q)`. -/
theorem finrank_ker_add_one_add_of_surjective
    {G : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × ({i // φq.weight i < 0} → ℝ)}
    (hG : Surjective G) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q) =
      manifoldMorseIndex 𝓘(ℝ, E) f p := by
  have h := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φq.finrank_prod_negativeWeight_fun,
    φp.finrank_negativeWeight_fun] at h
  omega

/-- *The dimension of the kernel of the comparison map.* Where the comparison map is onto, as at
every point of a trajectory between distinct critical points under the Morse–Smale condition
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`), its kernel, the tangent
space of the space of trajectories, has dimension
$`\operatorname{ind}(p) - 1 - \operatorname{ind}(q)`. -/
theorem finrank_ker_trajectoryComparison_add {y : M}
    (hC : Surjective (hX.trajectoryComparison φp φq y)) :
    Module.finrank ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) +
      (1 + manifoldMorseIndex 𝓘(ℝ, E) f q) = manifoldMorseIndex 𝓘(ℝ, E) f p :=
  finrank_ker_add_one_add_of_surjective hC

/-- *The dimension of the space of trajectories.* Where the comparison map is onto, its kernel has
dimension {lean}`k` when $`\operatorname{ind}(p) = k + (1 + \operatorname{ind}(q))`. This is the
dimension at which {forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation` orients the
kernel. -/
theorem finrank_ker_trajectoryComparison {y : M} {k : ℕ}
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) :
    Module.finrank ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) = k := by
  have := finrank_ker_trajectoryComparison_add hC
  omega

/-! ### The orientation of the space of trajectories -/

section Orientation

variable {y : M} {k : ℕ}

variable (hX φp φq)

/-- The *orientation of the space of trajectories* from {lean}`p` to {lean}`q` at one of its points
{lean}`y`: the orientation of the kernel of the comparison map $`C : V_p \to \mathbb{R} \times V_q`
induced, subspace first, by the orientation {lean}`op` of $`V_p` and the standard orientation of
$`\mathbb{R}` followed by the orientation {lean}`oq` of $`V_q`. This is the convention
$`T W^u(p) = T \mathcal{M}(p, q) \oplus \mathbb{R} (-X) \oplus T W^u(q)`. It is defined when $`C` is
onto, which holds at every point of $`W^u(p) \cap W^s(q)` for a Morse–Smale pseudo-gradient
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`), and {lean}`k` is the
dimension $`\operatorname{ind}(p) - 1 - \operatorname{ind}(q)` of the space of trajectories. -/
noncomputable def trajectorySpaceOrientation
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) (y : M)
    (hC : Surjective (hX.trajectoryComparison φp φq y)) :
    Orientation ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) (Fin k) :=
  Orientation.shortExactLeft
    (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap).subtype_injective
    (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_trajectoryComparison hC hk)
    φq.finrank_prod_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr hk) op)
    ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod oq (Module.finrank_self ℝ)
      φq.finrank_negativeWeight_fun)

/-- The defining formula of {name}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`. -/
theorem trajectorySpaceOrientation_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) (y : M)
    (hC : Surjective (hX.trajectoryComparison φp φq y)) :
    hX.trajectorySpaceOrientation φp φq op oq hk y hC =
      Orientation.shortExactLeft
        (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_trajectoryComparison hC hk)
        φq.finrank_prod_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr hk) op)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod oq (Module.finrank_self ℝ)
          φq.finrank_negativeWeight_fun) :=
  (rfl)

variable {hX φp φq}

variable
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))}
  {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)}

/-- The orientation of the space of trajectories, followed by the standard orientation of
$`\mathbb{R}` and by {lean}`oq`, induces {lean}`op` on $`V_p`. -/
@[simp]
theorem shortExact_trajectorySpaceOrientation
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (ha : Module.finrank ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) = k)
    (hc : Module.finrank ℝ (ℝ × ({i // φq.weight i < 0} → ℝ)) =
      1 + manifoldMorseIndex 𝓘(ℝ, E) f q) :
    Orientation.shortExact
        (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC
        (hX.trajectorySpaceOrientation φp φq op oq hk y hC)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod oq (Module.finrank_self ℝ)
          φq.finrank_negativeWeight_fun) ha hc =
      Orientation.reindex ℝ _ (finCongr hk) op :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- *The characterization of the orientation of the space of trajectories*: it is the unique
orientation of the kernel of the comparison map which, followed by the standard orientation of
$`\mathbb{R}` and by {lean}`oq`, induces {lean}`op`. -/
theorem trajectorySpaceOrientation_eq_iff (hC : Surjective (hX.trajectoryComparison φp φq y))
    (ha : Module.finrank ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) = k)
    (hc : Module.finrank ℝ (ℝ × ({i // φq.weight i < 0} → ℝ)) =
      1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (o : Orientation ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) (Fin k)) :
    hX.trajectorySpaceOrientation φp φq op oq hk y hC = o ↔
      Orientation.shortExact
        (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hC o
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod oq (Module.finrank_self ℝ)
            φq.finrank_negativeWeight_fun) ha hc =
        Orientation.reindex ℝ _ (finCongr hk) op :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- *The positive bases of the space of trajectories.* Let {lean}`b` be a basis of the kernel of the
comparison map $`C`, {lean}`e` a basis of $`\mathbb{R} \times V_q` whose orientation is the standard
orientation of $`\mathbb{R}` followed by {lean}`oq`, for instance $`(1, 0)` followed by the vectors
$`(0, e_j)` of an {lean}`oq`-positive basis of $`V_q`, and {lean}`B` a basis of $`V_p` made of
{lean}`b` followed by lifts along $`C` of the vectors of {lean}`e`. Then {lean}`b` is positive for
the orientation of the space of trajectories exactly when {lean}`B` is positive for {lean}`op`. -/
theorem trajectorySpaceOrientation_eq_orientation_iff
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (b : Module.Basis (Fin k) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap))
    (e : Module.Basis (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
      (ℝ × ({i // φq.weight i < 0} → ℝ)))
    (he : e.orientation = (Module.Basis.singleton (Fin 1) ℝ).orientation.prod oq
      (Module.finrank_self ℝ) φq.finrank_negativeWeight_fun)
    (B : Module.Basis (Fin (k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) ℝ
      ({i // φp.weight i < 0} → ℝ))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = b i)
    (hB₂ : ∀ j, hX.trajectoryComparison φp φq y (B (Fin.natAdd k j)) = e j) :
    hX.trajectorySpaceOrientation φp φq op oq hk y hC = b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr hk) op := by
  rw [trajectorySpaceOrientation_eq_iff hC (finrank_ker_trajectoryComparison hC hk)
      φq.finrank_prod_negativeWeight_fun, ← he,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b e B hB₁ hB₂]

/-- *Reversing the orientation at the source reverses the orientation of the space of
trajectories.* -/
@[simp]
theorem trajectorySpaceOrientation_neg_left (hC : Surjective (hX.trajectoryComparison φp φq y)) :
    hX.trajectorySpaceOrientation φp φq (-op) oq hk y hC =
      -hX.trajectorySpaceOrientation φp φq op oq hk y hC := by
  rw [trajectorySpaceOrientation_def, trajectorySpaceOrientation_def, Orientation.reindex_neg,
    Orientation.shortExactLeft_neg_left]

/-- *Reversing the orientation at the target reverses the orientation of the space of
trajectories.* -/
@[simp]
theorem trajectorySpaceOrientation_neg_right (hC : Surjective (hX.trajectoryComparison φp φq y)) :
    hX.trajectorySpaceOrientation φp φq op (-oq) hk y hC =
      -hX.trajectorySpaceOrientation φp φq op oq hk y hC := by
  rw [trajectorySpaceOrientation_def, trajectorySpaceOrientation_def, Orientation.prod_neg_right,
    Orientation.shortExactLeft_neg_right]

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-- *The orientation of the space of trajectories is locally constant.* Let {lean}`y₀` be a point of
$`W^u(p) \cap W^s(q)` at which the comparison map is onto, {lean}`b₀` a basis of its kernel, and
$`v(y)` families of vectors of $`V_p` tending to {lean}`b₀` as $`y` tends to {lean}`y₀` in
$`W^u(p) \cap W^s(q)`. Then at the points $`y` of $`W^u(p) \cap W^s(q)` near {lean}`y₀`, a basis of
the kernel of the comparison map at $`y` made of the vectors $`v(y)` is positive for the orientation
of the space of trajectories at $`y` exactly when {lean}`b₀` is positive for the orientation at
{lean}`y₀`. The comparison maps are continuous
({name}`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_trajectoryComparison`), so this is the
local constancy of the orientations of the kernels of a continuous family of surjections. -/
theorem eventually_trajectorySpaceOrientation_eq_iff
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (hf : IsMorse 𝓘(ℝ, E) f) {y₀ : M} (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (hC₀ : Surjective (hX.trajectoryComparison φp φq y₀))
    (b₀ : Module.Basis (Fin k) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y₀).toLinearMap))
    {v : M → Fin k → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v (𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q] y₀)
      (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ y in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q] y₀,
      ∀ (hC : Surjective (hX.trajectoryComparison φp φq y))
        (b : Module.Basis (Fin k) ℝ
          (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap)),
        (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v y i) →
        (hX.trajectorySpaceOrientation φp φq op oq hk y hC = b.orientation ↔
          hX.trajectorySpaceOrientation φp φq op oq hk y₀ hC₀ = b₀.orientation) := by
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (continuousWithinAt_trajectoryComparison hφp hφq hf hy₀) hC₀ b₀ hv
    φq.finrank_prod_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr hk) op)
    ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod oq (Module.finrank_self ℝ)
      φq.finrank_negativeWeight_fun)] with y hy hC b hb
  rw [eq_comm, eq_comm (a := hX.trajectorySpaceOrientation φp φq op oq hk y₀ hC₀)]
  exact hy hC (finrank_ker_trajectoryComparison hC hk) b hb

omit hφp hφq in
/-- Where a linear map {lean}`A` restricted to the kernel of a surjection
$`C : V_p \to \mathbb{R} \times V_q` is an isomorphism {lean}`G` onto {lean}`F`, the map
$`(A, C) : V_p \to F \times (\mathbb{R} \times V_q)` is injective. -/
private theorem injective_prod_trajectoryComparison {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : ({i // φp.weight i < 0} → ℝ) →L[ℝ] F)
    (G : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ≃ₗ[ℝ] F)
    (hG : ∀ v, G v = A v) :
    Injective (A.prod (hX.trajectoryComparison φp φq y)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hv' := Prod.ext_iff.1 hv
  have hk : v ∈ LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap := hv'.2
  have h0 : G ⟨v, hk⟩ = 0 := by rw [hG]; exact hv'.1
  simpa using h0

omit hφp hφq in
/-- Where a linear map $`A : V_p \to F` restricts to an isomorphism {lean}`G` from the kernel of the
comparison map $`C : V_p \to \mathbb{R} \times V_q` onto a space {lean}`F` of dimension
$`\operatorname{ind}(p) - 1 - \operatorname{ind}(q)`, the map
$`(A, C) : V_p \to F \times (\mathbb{R} \times V_q)` is an isomorphism. -/
private theorem exists_continuousLinearEquiv_prod_trajectoryComparison {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F = k)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (A : ({i // φp.weight i < 0} → ℝ) →L[ℝ] F)
    (G : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ≃ₗ[ℝ] F)
    (hG : ∀ v, G v = A v) :
    ∃ e : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] F × (ℝ × ({i // φq.weight i < 0} → ℝ)),
      (e : _ →L[ℝ] _) = A.prod (hX.trajectoryComparison φp φq y) := by
  have hdim : Module.finrank ℝ ({i // φp.weight i < 0} → ℝ) =
      Module.finrank ℝ (F × (ℝ × ({i // φq.weight i < 0} → ℝ))) := by
    rw [Module.finrank_prod, φq.finrank_prod_negativeWeight_fun, φp.finrank_negativeWeight_fun,
      hF, hk]
  exact ⟨(LinearMap.linearEquivOfInjective _ (injective_prod_trajectoryComparison A G hG)
    hdim).toContinuousLinearEquiv, rfl⟩

omit hφp hφq in
/-- In the situation of {name}`exists_continuousLinearEquiv_prod_trajectoryComparison`, the inverse
of $`(A, C)` sends $`(w, 0)` to the vector $`G^{-1} w` of the kernel. -/
private theorem inverse_prod_trajectoryComparison_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F = k)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (A : ({i // φp.weight i < 0} → ℝ) →L[ℝ] F)
    (G : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ≃ₗ[ℝ] F)
    (hG : ∀ v, G v = A v) (w : F) :
    ContinuousLinearMap.inverse (A.prod (hX.trajectoryComparison φp φq y)) (w, 0) =
      (G.symm w : ({i // φp.weight i < 0} → ℝ)) := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_prod_trajectoryComparison hF hk A G hG
  rw [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_eq]
  have h0 : hX.trajectoryComparison φp φq y (G.symm w : _) = 0 := (G.symm w).property
  rw [← ContinuousLinearEquiv.coe_coe e, he, ContinuousLinearMap.prod_apply, h0, ← hG,
    LinearEquiv.apply_symm_apply]

/-- *The orientation of the space of trajectories, read through a continuous family of maps, is
locally constant.* Let $`A(y) : V_p \to F` be continuous linear maps depending continuously on the
point $`y` of $`W^u(p) \cap W^s(q)`, and suppose that at {lean}`y₀` the map {lean}`A y₀` restricts
to an isomorphism {lean}`G₀` from the kernel of the comparison map onto {lean}`F`. Then at every
point $`y` near {lean}`y₀` at which $`A(y)` restricts to an isomorphism $`G` of the kernel onto
{lean}`F`, the orientation of the space of trajectories at $`y`, carried to {lean}`F` by $`G`, is
the one at {lean}`y₀` carried to {lean}`F` by {lean}`G₀`. -/
theorem eventually_map_trajectorySpaceOrientation_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = k)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (hf : IsMorse 𝓘(ℝ, E) f) {y₀ : M} (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (hC₀ : Surjective (hX.trajectoryComparison φp φq y₀))
    {A : M → ({i // φp.weight i < 0} → ℝ) →L[ℝ] F}
    (hA : ContinuousWithinAt A (hX.flow.unstableSet p ∩ hX.flow.stableSet q) y₀)
    (G₀ : LinearMap.ker (hX.trajectoryComparison φp φq y₀).toLinearMap ≃ₗ[ℝ] F)
    (hG₀ : ∀ v, G₀ v = A y₀ v) :
    ∀ᶠ y in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q] y₀,
      ∀ (hC : Surjective (hX.trajectoryComparison φp φq y))
        (G : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ≃ₗ[ℝ] F),
        (∀ v, G v = A y v) →
          Orientation.map (Fin k) G (hX.trajectorySpaceOrientation φp φq op oq hk y hC) =
            Orientation.map (Fin k) G₀ (hX.trajectorySpaceOrientation φp φq op oq hk y₀ hC₀) := by
  let fb : Module.Basis (Fin k) ℝ F := Module.finBasisOfFinrankEq ℝ F hF
  obtain ⟨e₀, he₀⟩ := exists_continuousLinearEquiv_prod_trajectoryComparison hF hk (A y₀) G₀ hG₀
  -- The maps `(A y, C y)` vary continuously, and so do their inverses near `y₀`, where
  -- `(A y₀, C y₀)` is an isomorphism; the inverses carry `(fb i, 0)` to vectors tending to the
  -- basis `G₀⁻¹ fb` of the kernel at `y₀`.
  have hΨ : ContinuousWithinAt (fun y ↦ (A y).prod (hX.trajectoryComparison φp φq y))
      (hX.flow.unstableSet p ∩ hX.flow.stableSet q) y₀ :=
    (ContinuousLinearMap.prodL ℝ).continuous.continuousAt.comp_continuousWithinAt
      (hA.prodMk (continuousWithinAt_trajectoryComparison hφp hφq hf hy₀))
  have h₀ : ContinuousAt ContinuousLinearMap.inverse
      ((A y₀).prod (hX.trajectoryComparison φp φq y₀)) :=
    he₀ ▸ (contDiffAt_map_inverse (n := 0) e₀).continuousAt
  have hv : Tendsto (fun y i ↦ ContinuousLinearMap.inverse
        ((A y).prod (hX.trajectoryComparison φp φq y)) (fb i, 0))
      (𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q] y₀)
      (𝓝 fun i ↦ ((fb.map G₀.symm) i : ({i // φp.weight i < 0} → ℝ))) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have h := ((ContinuousLinearMap.apply ℝ _ ((fb i, 0) :
      F × (ℝ × ({i // φq.weight i < 0} → ℝ)))).continuous.tendsto _).comp
        (ContinuousAt.comp_continuousWithinAt
          (f := fun y ↦ (A y).prod (hX.trajectoryComparison φp φq y)) h₀ hΨ)
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply] at h
    rwa [inverse_prod_trajectoryComparison_apply hF hk (A y₀) G₀ hG₀] at h
  filter_upwards [eventually_trajectorySpaceOrientation_eq_iff hφp hφq op oq hk hf hy₀ hC₀
    (fb.map G₀.symm) hv] with y hy hC G hG
  -- Both orientations carried to `F` are `fb.orientation` or its opposite, and they are
  -- `fb.orientation` together.
  have hb := hy hC (fb.map G.symm) fun i ↦
    (inverse_prod_trajectoryComparison_apply hF hk (A y) G hG (fb i)).symm
  rw [Module.Basis.orientation_map, Module.Basis.orientation_map, ← Orientation.map_symm,
    ← Orientation.map_symm, Equiv.eq_symm_apply, Equiv.eq_symm_apply] at hb
  have hcard : Nat.card (Fin k) = Module.finrank ℝ F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hF]
  rcases Orientation.eq_or_eq_neg (Orientation.map (Fin k) G₀
      (hX.trajectorySpaceOrientation φp φq op oq hk y₀ hC₀)) fb.orientation hcard with h₀ | h₀
  · rw [h₀, hb.2 h₀]
  · rw [h₀, (Orientation.eq_or_eq_neg _ fb.orientation hcard).resolve_left fun h ↦
      Module.Ray.ne_neg_self fb.orientation ((hb.1 h).symm.trans h₀)]

end Orientation

/-! ### Changing the Morse charts -/

section ChartChange

variable {φp' : MorseChart E f p} {φq' : MorseChart E f q} {y : M} {k : ℕ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφp' : ∀ y ∈ φp'.toChart.source,
    φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart y (X y)) =
      fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφq' : ∀ y ∈ φq'.toChart.source,
    φq'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq'.toChart y (X y)) =
      fun i ↦ -(φq'.weight i * φq'.coord (φq'.toChart y) i))
include hφp hφp' hφq hφq'

/-- *The kernel of the comparison map in other Morse charts.* At a point of $`W^u(p) \cap W^s(q)`,
the change of negative coordinates at {lean}`p` carries the kernel of the comparison map in the
charts {lean}`φp`, {lean}`φq` onto the kernel of the comparison map in the charts {lean}`φp'`,
{lean}`φq'`. -/
theorem map_ker_trajectoryComparison_negativeChange (hf : IsMorse 𝓘(ℝ, E) f)
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap).map
        (φp.negativeChange φp' : ({i // φp.weight i < 0} → ℝ) →ₗ[ℝ] {i // φp'.weight i < 0} → ℝ) =
      LinearMap.ker (hX.trajectoryComparison φp' φq' y).toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext v
  obtain ⟨w, rfl⟩ := (φp.negativeChange φp').surjective v
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe,
    trajectoryComparison_negativeChange hφp hφp' hφq hφq' hf hy,
    LinearEquiv.map_eq_zero_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- *The orientation of the space of trajectories does not depend on the Morse charts.* At a point
of $`W^u(p) \cap W^s(q)`, replacing the Morse charts {lean}`φp` and {lean}`φq` by {lean}`φp'` and
{lean}`φq'` and transporting {lean}`op` and {lean}`oq` along the changes of negative coordinates
transports the orientation of the space of trajectories along the isomorphism of the kernels of the
comparison maps induced by the change of negative coordinates at {lean}`p`. -/
theorem trajectorySpaceOrientation_map_negativeChange (hf : IsMorse 𝓘(ℝ, E) f)
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (hC' : Surjective (hX.trajectoryComparison φp' φq' y)) :
    hX.trajectorySpaceOrientation φp' φq' (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φq.negativeChange φq') oq) hk y hC' =
      Orientation.map _ ((φp.negativeChange φp').ofSubmodules _ _
          (map_ker_trajectoryComparison_negativeChange hφp hφp' hφq hφq' hf hy))
        (hX.trajectorySpaceOrientation φp φq op oq hk y hC) := by
  have hK := map_ker_trajectoryComparison_negativeChange hφp hφp' hφq hφq' hf hy
  set eK := (φp.negativeChange φp').ofSubmodules _ _ hK
  -- The target orientation `[ℝ][oq]` is transported along `id × (change at q)`.
  have ht : (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (Orientation.map _ (φq.negativeChange φq') oq) (Module.finrank_self ℝ)
        φq'.finrank_negativeWeight_fun =
      Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr (φq.negativeChange φq'))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod oq (Module.finrank_self ℝ)
          φq.finrank_negativeWeight_fun) := by
    rw [Orientation.map_prod, Orientation.map_refl, Equiv.refl_apply]
  rw [trajectorySpaceOrientation_eq_iff hC' (finrank_ker_trajectoryComparison hC' hk)
      φq'.finrank_prod_negativeWeight_fun, ht, ← Orientation.map_shortExact
      (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_trajectoryComparison hC hk)
      φq.finrank_prod_negativeWeight_fun _ _ _ eK
      (φp.negativeChange φp') ((LinearEquiv.refl ℝ ℝ).prodCongr (φq.negativeChange φq'))
      (LinearMap.ext fun v ↦ (LinearEquiv.ofSubmodules_apply _ hK v).symm)
      (LinearMap.ext fun v ↦ trajectoryComparison_negativeChange hφp hφp' hφq hφq' hf hy v),
    shortExact_trajectorySpaceOrientation, Orientation.map_reindex]

end ChartChange

end IsAdaptedPseudoGradient

end TauCeti
