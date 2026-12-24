/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Comparison
public import TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation
public import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.Analysis.Normed.Module.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation of the spaces of trajectories near a broken trajectory

Let $`f` be a Morse function on a compact boundaryless manifold, $`X` a Morse–Smale pseudo-gradient
adapted to $`f`, linear in Morse charts $`\varphi_p`, $`\varphi_r`, $`\varphi_q` at critical points
$`p`, $`r`, $`q` with
$`\operatorname{ind}(p) = \operatorname{ind}(r) + 1 = \operatorname{ind}(q) + 2`, and
$`\operatorname{op}`, {name}`or`, $`\operatorname{oq}` orientations of their unstable manifolds. The
space of trajectories from $`p` to $`q` is one-dimensional, oriented at each of its points by
{name}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`, and its arcs end at the
trajectories broken once at a critical point $`r` of intermediate index. The integral
$`\partial \circ \partial = 0` compares the sign of such a broken trajectory, the product
$`\varepsilon(u) \varepsilon(v)` of the signs of its two components
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Sign")}`TauCeti.IsAdaptedPseudoGradient.brokenTrajectorySign`),
with the direction in which the orientation of the arcs points at it. This file computes the
orientation of the arcs near the broken trajectory, through the limit of their comparison maps.

Let $`u` be a trajectory from $`p` to $`r` through $`y_0` and $`v` one from $`r` to $`q` through
$`z_0`, and let $`y_n \in W^u(p) \cap W^s(q)` tend to $`y_0`, with times $`T_n \to \infty` such that
$`\Phi_{T_n} y_n \to z_0`.

* *The comparison maps converge.* The comparison maps $`C_{pq}(y_n)` tend to
  $`G = (id \times B_2) \circ A`, where $`A = C_{pr}(y_0) : V_p \to \mathbb{R} \times V_r` is the
  comparison map of $`u` and $`B = (B_1, B_2) = C_{rq}(z_0) : V_r \to \mathbb{R} \times V_q` that of
  $`v` ({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`).
* *The orientation of the limiting kernel.* Under the Morse–Smale condition $`A` and $`B` are
  isomorphisms ({name}`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`), so $`G` is
  onto ({forward}`TauCeti.IsAdaptedPseudoGradient.surjective_prodMap_comp_trajectoryComparison`)
  with kernel the line $`A^{-1} (0 \times B^{-1} (\mathbb{R} \times 0))`, spanned by the gluing
  direction $`g`, the vector with $`A g = (0, w_0)` and $`B w_0 = (1, 0)`. Orient this kernel from
  $`\operatorname{op}` and $`[\mathbb{R}][oq]` as the spaces of trajectories are oriented, subspace
  first. Then a vector $`w` of the kernel is positive exactly when
  $`-\varepsilon(u) \varepsilon(v) (B (A w)_2)_1 > 0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_broken`):
  the limiting kernel is oriented by $`-\varepsilon(u) \varepsilon(v) g`. The linear algebra is
  {name}`Orientation.basis_orientation_eq_shortExactLeft_ker_iff_of_equiv`.
* *The orientation of the arcs.* The orientations of the kernels of convergent surjections, read on
  vectors converging to a basis of the limiting kernel, are eventually that of the limit
  ({name}`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points
  $`y_n`, a vector of $`V_p` close to $`w` spanning the tangent line of the space of trajectories,
  read through the unstable frame, is positive for its orientation exactly when
  $`-\varepsilon(u) \varepsilon(v) (B (A w)_2)_1 > 0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_of_broken`).

The gluing direction points out of the space of unbroken trajectories at the broken trajectory
({module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Direction`). Read together, the
two facts say that at every broken trajectory the orientation of the arcs points outward exactly
when $`-\varepsilon(u) \varepsilon(v) = 1`, the same sign rule at every end. This is the comparison
through which the vanishing signed count of the ends of a compact oriented one-manifold
({name (scope := "TauCeti.Geometry.Manifold.Boundary.LocalModels")}`TauCeti.ncard_eq_ncard_of_forall_exists_homeomorph_Ico`)
is to cancel the signed counts of broken trajectories in $`\partial \circ \partial`; assembling it
into oriented charts of the compactified space is not done here.

*Broken trajectories of any index.* The same computation orients the spaces of trajectories of every
dimension near their codimension-one faces. Let
$`\operatorname{ind}(p) = m_1 + 1 + \operatorname{ind}(r)` and
$`\operatorname{ind}(r) = m_2 + 1 + \operatorname{ind}(q)`, and let the comparison maps $`A` and
$`B` be onto, as they are for a Morse–Smale $`X`; their kernels are the tangent spaces of
$`\mathcal{M}(p, r)` at $`y_0` and of $`\mathcal{M}(r, q)` at $`z_0`. The kernel of $`G` then
contains $`\ker A`, with quotient the kernel of $`B_2`, which is $`\ker B` followed by the line of
$`w_0`. A basis of $`\ker G` made of the gluing direction $`g`, then of a positive basis of
$`\ker A`, then of lifts along $`A` of a positive basis of $`\ker B` placed in the second factor,
has orientation $`(-1)^{m_1 + 1} = (-1)^{\operatorname{ind}(p) - \operatorname{ind}(r)}` times that
of $`\ker G`
({forward}`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_of_broken`, from
{name}`Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_cons`), and so,
eventually, are the nearby bases of the tangent spaces of $`\mathcal{M}(p, q)` at the points $`y_n`
(in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`,
{forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken)}`eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken`).
When $`g` points outward, this is the sign of the face
$`\mathcal{M}(p, r) \times \mathcal{M}(r, q)`, outward first, in the convention of
{name}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`, which reads the line
$`\mathbb{R}` through $`df`. Reading it through the flow, that is through $`-df`, reverses the
orientations of all three spaces of trajectories, and turns the sign into
$`(-1)^{\operatorname{ind}(p) - \operatorname{ind}(r) - 1} = (-1)^{\operatorname{ind}(p) + \operatorname{ind}(r) - 1}`.
That $`g` points outward is proved in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Direction` in every dimension: for
$`m_2 > 0` the vector $`w_0` is determined only up to $`\ker B`, and the gluing direction decreases
the leaving coordinate read through any linear form positive on the leaving direction and vanishing
on $`\ker B`, such as $`w \mapsto -(B w)_1`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.surjective_prodMap_comp_trajectoryComparison)}`surjective_prodMap_comp_trajectoryComparison`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_prodMap_comp_trajectoryComparison)}`finrank_ker_prodMap_comp_trajectoryComparison`:
  the limit of the comparison maps at a broken trajectory is onto, with a one-dimensional kernel
  when $`\operatorname{ind}(p) = \operatorname{ind}(q) + 2`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_broken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_broken`:
  the orientation of that kernel is given by minus the product of the signs of the two trajectories.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_of_broken)}`eventually_trajectorySpaceOrientation_eq_iff_of_broken`:
  so is the orientation of the space of index-two trajectories near the broken trajectory.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.surjective_prodMap_comp_trajectoryComparison_of_surjective)}`surjective_prodMap_comp_trajectoryComparison_of_surjective`:
  the limit is onto whenever the two comparison maps are.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_of_broken)}`basis_orientation_eq_shortExactLeft_ker_of_broken`:
  in any dimension, the orientation of the limiting kernel read on a basis made of the gluing
  direction and positive bases of the two spaces of trajectories.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken)}`eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken`:
  so is the orientation of the space of trajectories near the broken trajectory.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and the
  boundary of the compactified space of index-two trajectories).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (orientations, and the proof that the integral Morse boundary squares to zero).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p r q : M} {φp : MorseChart E f p}
  {φr : MorseChart E f r} {φq : MorseChart E f q}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφr hφq

variable {y₀ z₀ : M}

omit hφp hφr hφq in
/-- *The limit at a broken trajectory is onto when the two comparison maps are.* At points
{lean}`y₀` and {lean}`z₀` where the comparison maps $`C_{pr}(y_0)` and $`C_{rq}(z_0)` are onto, so
is the map $`(id \times B_2) \circ C_{pr}(y_0)`, where $`B_2` is the second component of
$`C_{rq}(z_0)`. -/
theorem surjective_prodMap_comp_trajectoryComparison_of_surjective
    (hA : Surjective (hX.trajectoryComparison φp φr y₀))
    (hB : Surjective (hX.trajectoryComparison φr φq z₀)) :
    Surjective (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)) := by
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_prodMap']
  refine (Surjective.prodMap surjective_id fun w ↦ ?_).comp hA
  obtain ⟨v, hv⟩ := hB (0, w)
  exact ⟨v, by simpa using congrArg Prod.snd hv⟩

/-- *The limit at a broken trajectory is onto.* For a Morse–Smale {lean}`X` and critical points
$`p \ne r \ne q`, at points {lean}`y₀` of a trajectory from {lean}`p` to {lean}`r` and {lean}`z₀` of
a trajectory from {lean}`r` to {lean}`q`, the map $`(id \times B_2) \circ C_{pr}(y_0)` is onto,
where $`B_2` is the second component of $`C_{rq}(z_0)`: both comparison maps are onto, whatever the
indices ({name}`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`). -/
theorem surjective_prodMap_comp_trajectoryComparison (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hpr : p ≠ r) (hrq : r ≠ q)
    (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hz₀ : z₀ ∈ hX.flow.unstableSet r ∩ hX.flow.stableSet q) :
    Surjective (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)) :=
  surjective_prodMap_comp_trajectoryComparison_of_surjective
    (surjective_trajectoryComparison hφp hφr hMS hf hpr hy₀)
    (surjective_trajectoryComparison hφr hφq hMS hf hrq hz₀)

omit hφp hφr hφq in
/-- *The kernel of the limit is a line.* Where $`(id \times B_2) \circ C_{pr}(y_0)` is onto, as at a
broken trajectory
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_prodMap_comp_trajectoryComparison`), its kernel
is one-dimensional when $`\operatorname{ind}(p) = \operatorname{ind}(q) + 2`. -/
theorem finrank_ker_prodMap_comp_trajectoryComparison
    (hG : Surjective (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2) :
    finrank ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap) = 1 := by
  have := finrank_ker_add_one_add_of_surjective hG
  omega

/-- *The orientation at a broken trajectory.* Let {lean}`X` be Morse–Smale and {lean}`p`, {lean}`r`,
{lean}`q` critical points with
$`\operatorname{ind}(p) = \operatorname{ind}(r) + 1 = \operatorname{ind}(q) + 2`, with orientations
{lean}`op`, {name}`or`, {lean}`oq` of their unstable manifolds. Let {lean}`y₀` be a point of a
trajectory $`u` from {lean}`p` to {lean}`r` and {lean}`z₀` a point of a trajectory $`v` from
{lean}`r` to {lean}`q`. Orient the kernel of the limit $`G = (id \times B_2) \circ A` of the
comparison maps ({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`),
where $`A = C_{pr}(y_0)` and $`B = (B_1, B_2) = C_{rq}(z_0)`, from {lean}`op` and
$`[\mathbb{R}][oq]`, subspace first, as
{name}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation` orients the spaces of
trajectories. Then a vector $`w` spanning this kernel is positive exactly when
$`-\varepsilon(u) \varepsilon(v) (B (A w)_2)_1 > 0`, where $`\varepsilon(u)` and $`\varepsilon(v)`
are the signs of the two trajectories. For the gluing direction $`g`, with $`A g = (0, w_0)` and
$`B w_0 = (1, 0)`, the last factor is $`1`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_broken (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hz₀ : z₀ ∈ hX.flow.unstableSet r ∩ hX.flow.stableSet q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_prodMap_comp_trajectoryComparison hφp hφr hφq hMS hf
          (by rintro rfl; omega) (by rintro rfl; omega) hy₀ hz₀)
        (finrank_ker_prodMap_comp_trajectoryComparison
          (surjective_prodMap_comp_trajectoryComparison hφp hφr hφq hMS hf
            (by rintro rfl; omega) (by rintro rfl; omega) hy₀ hz₀)
          (by omega))
        φq.finrank_prod_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr (by omega)) op)
        ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
          φq.finrank_negativeWeight_fun) ↔
      0 < -(hX.trajectorySign φp φr op or hpr y₀ * hX.trajectorySign φr φq or oq hrq z₀ : ℝ) *
        (hX.trajectoryComparison φr φq z₀ (hX.trajectoryComparison φp φr y₀ (b 0)).2).1 := by
  have hA := bijective_trajectoryComparison hφp hφr hMS hf hpr hy₀
  have hB := bijective_trajectoryComparison hφr hφq hMS hf hrq hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := op) (oq := or) (hpq := hpr) hA
  obtain ⟨u₂, hu₂, h₂⟩ := exists_trajectorySign_eq_and_map_eq (op := or) (oq := oq) (hpq := hrq) hB
  -- Read the two signs as the units by which the comparison maps of the two trajectories carry
  -- the orientations, with the indices recast to that of `q`.
  have h₁' : Orientation.map _ (LinearEquiv.ofBijective _ hA)
      (Orientation.reindex ℝ _ (finCongr (by omega : manifoldMorseIndex 𝓘(ℝ, E) f p =
        1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) op) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₁ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (Orientation.reindex ℝ _ (finCongr (by omega : manifoldMorseIndex 𝓘(ℝ, E) f r =
            1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) or) (finrank_self ℝ)
          ((LinearEquiv.ofBijective _ hB).finrank_eq.trans
            (by rw [φq.finrank_prod_negativeWeight_fun])) := by
    rw [Orientation.map_reindex, h₁]
    simp [MorseChart.trajectoryTargetOrientation_def, Orientation.prod_reindex_finCongr_right]
  have h₂' : Orientation.map _ (LinearEquiv.ofBijective _ hB)
      (Orientation.reindex ℝ _ (finCongr (by omega : manifoldMorseIndex 𝓘(ℝ, E) f r =
        1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) or) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₂ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
          φq.finrank_negativeWeight_fun := by
    rw [Orientation.map_reindex, h₂]
    simp [MorseChart.trajectoryTargetOrientation_def]
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_iff_of_equiv _ _
    (fun _ ↦ by
      -- Both sides apply the same comparison maps. The first component of the left side is the
      -- identity of `ℝ` applied to a vector of `TangentSpace 𝓘(ℝ) (f y₀)`, which is `ℝ` only up to
      -- unfolding, so `simp` cannot use `id_eq` there.
      simp only [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_prodMap,
        ContinuousLinearMap.coe_id, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, comp_apply,
        trajectoryComparison_apply, LinearMap.prodMap_apply, LinearMap.id_coe,
        LinearEquiv.ofBijective_apply]
      exact Prod.ext (id_eq _) rfl)
    _ _ φq.finrank_negativeWeight_fun _ _ _ h₁' h₂', hu₁, hu₂]
  simp [LinearEquiv.ofBijective_apply]

/-- *The orientation of the spaces of index-two trajectories near a broken trajectory.* Let
{lean}`X` be Morse–Smale and {lean}`p`, {lean}`r`, {lean}`q` critical points with
$`\operatorname{ind}(p) = \operatorname{ind}(r) + 1 = \operatorname{ind}(q) + 2`, so that the space
of trajectories from {lean}`p` to {lean}`q` is one-dimensional, oriented by
{name}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`. Let {lean}`y₀` be a point of a
trajectory $`u` from {lean}`p` to {lean}`r` and {lean}`z₀` a point of a trajectory $`v` from
{lean}`r` to {lean}`q`. Let $`y_n \in W^u(p) \cap W^s(q)` tend to {lean}`y₀`, with
$`\Phi_{T_n} y_n \to z_0` for times $`T_n \to \infty`, and let $`w_n \in V_p` tend to a vector
$`w_0` spanning the kernel of the limit $`(id \times B_2) \circ A` of the comparison maps, where
$`A = C_{pr}(y_0)` and $`B = (B_1, B_2) = C_{rq}(z_0)`. Then eventually, whenever $`w_n` spans the
tangent line of the space of trajectories at $`y_n`, read through the unstable frame, it is positive
for its orientation exactly when $`-\varepsilon(u) \varepsilon(v) (B (A w_0)_2)_1 > 0`. -/
theorem eventually_trajectorySpaceOrientation_eq_iff_of_broken (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hz₀ : z₀ ∈ hX.flow.unstableSet r ∩ hX.flow.stableSet q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap))
    {ι : Type*} {l : Filter ι} {y : ι → M} {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hyl : ∀ᶠ n in l, y n ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀))
    {w : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hw : Tendsto w l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX.trajectoryComparison φp φq (y n)))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq (y n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = w n i) →
      (hX.trajectorySpaceOrientation φp φq op oq (by omega) (y n) hC = b.orientation ↔
        0 < -(hX.trajectorySign φp φr op or hpr y₀ * hX.trajectorySign φr φq or oq hrq z₀ : ℝ) *
          (hX.trajectoryComparison φr φq z₀ (hX.trajectoryComparison φp φr y₀ (b₀ 0)).2).1) := by
  -- Times of linear forward flow of `y₀` and of linear backward flow of `z₀` in the chart `φr`.
  obtain ⟨a, ha⟩ := hX.exists_eventually_mem_linearForwardTimes hφr hy₀.2
  obtain ⟨a', ha'⟩ := hX.exists_eventually_mem_linearBackwardTimes hφr hf hz₀.1
  replace ha := ha.self_of_nhds hy₀.2
  replace ha' := ha'.self_of_nhds hz₀.1
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_broken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_trajectoryComparison_of_broken hφp hφr hφq hf hy₀.1 hy₀.2 ha hz₀.1 ha' hz₀.2 hy hyl
      hT hz)
    (surjective_prodMap_comp_trajectoryComparison hφp hφr hφq hMS hf
      (by rintro rfl; omega) (by rintro rfl; omega) hy₀ hz₀) b₀ hw
    φq.finrank_prod_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr (by omega)) op)
    ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
      φq.finrank_negativeWeight_fun)] with n hn hC b hb
  rw [eq_comm, trajectorySpaceOrientation_def]
  exact (hn hC (finrank_ker_trajectoryComparison hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_broken hφp hφr hφq hMS hf hpr hrq hy₀ hz₀ op
      or oq b₀)

/-! ### Broken trajectories of any index -/

section AnyIndex

variable {m₁ m₂ : ℕ}

omit hφp hφr hφq in
/-- *The orientation of the limiting kernel at a broken trajectory, in any dimension.* Let
{lean}`p`, {lean}`r`, {lean}`q` be critical points with
$`\operatorname{ind}(p) = m_1 + 1 + \operatorname{ind}(r)` and
$`\operatorname{ind}(r) = m_2 + 1 + \operatorname{ind}(q)`, with orientations {lean}`op`,
{name}`or`, {lean}`oq` of their unstable manifolds, let {lean}`y₀` and {lean}`z₀` be points of
trajectories $`u` from {lean}`p` to {lean}`r` and $`v` from {lean}`r` to {lean}`q` at which the
comparison maps $`A = C_{pr}(y_0)` and $`B = C_{rq}(z_0)` are onto, and let $`w_0 \in V_r` with
$`B w_0 = (1, 0)`. Let {lean}`b₁` and {lean}`b₂` be positive bases of the tangent spaces of
$`\mathcal{M}(p, r)` at {lean}`y₀` and of $`\mathcal{M}(r, q)` at {lean}`z₀`, for
{name}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`. Orient the kernel of the limit
$`G = (id \times B_2) \circ A` of the comparison maps
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`) from {lean}`op` and
$`[\mathbb{R}][oq]`, subspace first, as the spaces of trajectories from {lean}`p` to {lean}`q` are
oriented. Then a basis of $`\ker G` made of the gluing direction $`g`, with $`A g = (0, w_0)`, then
of {lean}`b₁`, then of vectors $`v` with $`A v = (0, b_2 j)`, has orientation
$`(-1)^{m_1 + 1} = (-1)^{\operatorname{ind}(p) - \operatorname{ind}(r)}` times that of $`\ker G`. -/
theorem basis_orientation_eq_shortExactLeft_ker_of_broken
    (hA : Surjective (hX.trajectoryComparison φp φr y₀))
    (hB : Surjective (hX.trajectoryComparison φr φq z₀))
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + (1 + manifoldMorseIndex 𝓘(ℝ, E) f r))
    (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (b₁ : Basis (Fin m₁) ℝ (LinearMap.ker (hX.trajectoryComparison φp φr y₀).toLinearMap))
    (hb₁ : hX.trajectorySpaceOrientation φp φr op or hpr y₀ hA = b₁.orientation)
    (b₂ : Basis (Fin m₂) ℝ (LinearMap.ker (hX.trajectoryComparison φr φq z₀).toLinearMap))
    (hb₂ : hX.trajectorySpaceOrientation φr φq or oq hrq z₀ hB = b₂.orientation)
    {w₀ : {i // φr.weight i < 0} → ℝ} (hw₀ : hX.trajectoryComparison φr φq z₀ w₀ = (1, 0))
    (b : Basis (Fin (m₁ + m₂ + 1)) ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap))
    (hb_0 : hX.trajectoryComparison φp φr y₀ (b 0) = (0, w₀))
    (hb_1 : ∀ i, (b (Fin.castAdd m₂ i).succ : {i // φp.weight i < 0} → ℝ) = b₁ i)
    (hb_2 : ∀ j, hX.trajectoryComparison φp φr y₀ (b (Fin.natAdd m₁ j).succ) =
      (0, (b₂ j : {i // φr.weight i < 0} → ℝ))) :
    b.orientation = (-1 : ℝˣ) ^ (m₁ + 1) • Orientation.shortExactLeft
      (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map _)
      (surjective_prodMap_comp_trajectoryComparison_of_surjective hA hB)
      ((finrank_eq_card_basis b).trans (Fintype.card_fin _)) φq.finrank_prod_negativeWeight_fun
      (Orientation.reindex ℝ _ (finCongr (by omega)) op)
      ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
        φq.finrank_negativeWeight_fun) := by
  refine Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_cons hA hB
    (fun _ ↦ by simp) op or oq hpr hrq φr.finrank_negativeWeight_fun φq.finrank_negativeWeight_fun
    b₁ b₂ ?_ ?_ hw₀ b hb_0 hb_1 hb_2
  · rw [← hb₁, trajectorySpaceOrientation_def]
  · rw [← hb₂, trajectorySpaceOrientation_def]

/-- *The orientation of the spaces of trajectories near a broken trajectory, in any dimension.* Let
{lean}`p`, {lean}`r`, {lean}`q` be critical points with
$`\operatorname{ind}(p) = m_1 + 1 + \operatorname{ind}(r)` and
$`\operatorname{ind}(r) = m_2 + 1 + \operatorname{ind}(q)`, {lean}`y₀` and {lean}`z₀` points of
trajectories from {lean}`p` to {lean}`r` and from {lean}`r` to {lean}`q` at which the comparison
maps $`A = C_{pr}(y_0)` and $`B = C_{rq}(z_0)` are onto, and {lean}`b₀` a basis of the kernel of the
limit $`(id \times B_2) \circ A` made of the gluing direction $`g`, with $`A g = (0, w_0)` and
$`B w_0 = (1, 0)`, then of a positive basis {lean}`b₁` of the tangent space of $`\mathcal{M}(p, r)`
at {lean}`y₀`, then of vectors $`v` with $`A v = (0, b_2 j)` for a positive basis {lean}`b₂` of the
tangent space of $`\mathcal{M}(r, q)` at {lean}`z₀`. Let $`y_n \in W^u(p) \cap W^s(q)` tend to
{lean}`y₀`, with $`\Phi_{T_n} y_n \to z_0` for times $`T_n \to \infty`, and let $`w_n` tend to
{lean}`b₀`. Then eventually every basis of the tangent space of $`\mathcal{M}(p, q)` at $`y_n`, read
through the unstable frame, with vectors $`w_n`, has orientation
$`(-1)^{m_1 + 1} = (-1)^{\operatorname{ind}(p) - \operatorname{ind}(r)}` times the orientation
{name}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation` of $`\mathcal{M}(p, q)`.

The gluing direction points out of the space of unbroken trajectories
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Direction") (full := TauCeti.IsAdaptedPseudoGradient.eventually_apply_negativeCoord_mvfderiv_unstableFrame_lt_zero_of_trajectoryComparison_eq)}`eventually_apply_negativeCoord_mvfderiv_unstableFrame_lt_zero_of_trajectoryComparison_eq`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`), so the basis starts with an outward
vector and the sign is that of the face $`\mathcal{M}(p, r) \times \mathcal{M}(r, q)`, outward
first. The theorem is the analogue in every dimension of
{name}`TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_of_broken`,
where $`\operatorname{ind}(p) = \operatorname{ind}(r) + 1 = \operatorname{ind}(q) + 2` and the
spaces $`\mathcal{M}(p, r)` and $`\mathcal{M}(r, q)` are points. -/
theorem eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken
    (hf : IsMorse 𝓘(ℝ, E) f) (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hz₀ : z₀ ∈ hX.flow.unstableSet r ∩ hX.flow.stableSet q)
    (hA : Surjective (hX.trajectoryComparison φp φr y₀))
    (hB : Surjective (hX.trajectoryComparison φr φq z₀))
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + (1 + manifoldMorseIndex 𝓘(ℝ, E) f r))
    (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (b₁ : Basis (Fin m₁) ℝ (LinearMap.ker (hX.trajectoryComparison φp φr y₀).toLinearMap))
    (hb₁ : hX.trajectorySpaceOrientation φp φr op or hpr y₀ hA = b₁.orientation)
    (b₂ : Basis (Fin m₂) ℝ (LinearMap.ker (hX.trajectoryComparison φr φq z₀).toLinearMap))
    (hb₂ : hX.trajectorySpaceOrientation φr φq or oq hrq z₀ hB = b₂.orientation)
    {w₀ : {i // φr.weight i < 0} → ℝ} (hw₀ : hX.trajectoryComparison φr φq z₀ w₀ = (1, 0))
    (b₀ : Basis (Fin (m₁ + m₂ + 1)) ℝ (LinearMap.ker (((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
        (hX.trajectoryComparison φp φr y₀)).toLinearMap))
    (hb₀_0 : hX.trajectoryComparison φp φr y₀ (b₀ 0) = (0, w₀))
    (hb₀_1 : ∀ i, (b₀ (Fin.castAdd m₂ i).succ : {i // φp.weight i < 0} → ℝ) = b₁ i)
    (hb₀_2 : ∀ j, hX.trajectoryComparison φp φr y₀ (b₀ (Fin.natAdd m₁ j).succ) =
      (0, (b₂ j : {i // φr.weight i < 0} → ℝ)))
    {ι : Type*} {l : Filter ι} {y : ι → M} {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hyl : ∀ᶠ n in l, y n ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀))
    {w : ι → Fin (m₁ + m₂ + 1) → {i // φp.weight i < 0} → ℝ}
    (hw : Tendsto w l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX.trajectoryComparison φp φq (y n)))
      (b : Basis (Fin (m₁ + m₂ + 1)) ℝ
        (LinearMap.ker (hX.trajectoryComparison φp φq (y n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = w n i) →
      b.orientation = (-1 : ℝˣ) ^ (m₁ + 1) •
        hX.trajectorySpaceOrientation φp φq op oq (by omega) (y n) hC := by
  -- Times of linear forward flow of `y₀` and of linear backward flow of `z₀` in the chart `φr`.
  obtain ⟨a, ha⟩ := hX.exists_eventually_mem_linearForwardTimes hφr hy₀.2
  obtain ⟨a', ha'⟩ := hX.exists_eventually_mem_linearBackwardTimes hφr hf hz₀.1
  replace ha := ha.self_of_nhds hy₀.2
  replace ha' := ha'.self_of_nhds hz₀.1
  have h₀ := basis_orientation_eq_shortExactLeft_ker_of_broken hA hB hpr hrq op or oq b₁
    hb₁ b₂ hb₂ hw₀ b₀ hb₀_0 hb₀_1 hb₀_2
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_trajectoryComparison_of_broken hφp hφr hφq hf hy₀.1 hy₀.2 ha hz₀.1 ha' hz₀.2 hy hyl
      hT hz)
    (surjective_prodMap_comp_trajectoryComparison_of_surjective hA hB) b₀ hw
    φq.finrank_prod_negativeWeight_fun
    ((-1 : ℝˣ) ^ (m₁ + 1) • Orientation.reindex ℝ _ (finCongr (by omega)) op)
    ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
      φq.finrank_negativeWeight_fun)] with n hn hC b hb
  rw [← Orientation.shortExactLeft_units_smul_left] at h₀
  rw [trajectorySpaceOrientation_def, ← Orientation.shortExactLeft_units_smul_left]
  exact (hn hC (finrank_ker_trajectoryComparison hC (by omega)) b hb).2 h₀

end AnyIndex

end IsAdaptedPseudoGradient

end TauCeti
