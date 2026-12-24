/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDigonHomotopy
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametricFrame
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold
public import TauCeti.LinearAlgebra.Orientation.ParameterKernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientations of the parametrized intersections of a family of pairs

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them, and let $`\Phi : \mathbb{R} \to M \to M` be a
one-parameter family of maps. The parametrized intersection from $`p` to $`q`
({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is the set of pairs $`(\lambda, y)`
with $`\lambda \in [0, 1]`, $`y \in W^u_{X_0}(p)` and $`\Phi(\lambda, y) \in W^s_{X_1}(q)`. Where
the family is Morse–Smale it has dimension $`\operatorname{ind}(p) - \operatorname{ind}(q) + 1`
({name}`TauCeti.IsAdaptedPseudoGradient.finrank_parametrizedPairTangent_add_manifoldMorseIndex`).
For the transition maps of a family of continuation fields these are the spaces of digon
trajectories: rigid ones when $`\operatorname{ind}(q) = \operatorname{ind}(p) + 1`, counted with the
signs {name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign` by the integral digon homotopy,
and arcs when $`\operatorname{ind}(q) = \operatorname{ind}(p)`, whose ends are the broken
configurations and the points over the edges $`\lambda = 0` and $`\lambda = 1`. Comparing the signed
counts of these ends needs the arcs oriented. This file orients the tangent space of the
parametrized intersection at each of its points, following the convention

$`\mathbb{R} \oplus T W^u_{X_0}(p) = T(\text{parametrized intersection}) \oplus T W^u_{X_1}(q)`,

with the parameter line first, the intersection before the unstable manifold of $`q`, and the
unstable manifold of $`q` standing for the normal space of $`W^s_{X_1}(q)`.

Fix Morse charts $`\varphi_p` of $`f_0` at $`p` and $`\varphi_q` of $`f_1` at $`q` in which $`X_0`
and $`X_1` are linear, and orientations $`\operatorname{op}` and $`\operatorname{oq}` of their
spaces $`V_p` and $`V_q` of coordinates of negative weight. At a point $`z = (\lambda, y)` of the
parametrized intersection, the comparison map $`C : \mathbb{R} \times V_p \to V_q`
({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison`) reads the derivative of
$`(\lambda, y) \mapsto \Phi(\lambda, y)` on a parameter velocity and a vector of the unstable frame
of $`W^u_{X_0}(p)` through the normal coordinates of $`W^s_{X_1}(q)`. Its kernel is the tangent
space of the parametrized intersection, read through the unstable frame
({forward}`TauCeti.IsAdaptedPseudoGradient.mem_ker_parametrizedPairComparison_iff`). For a
Morse–Smale family $`C` is onto
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`) and its kernel has
dimension $`\operatorname{ind}(p) - \operatorname{ind}(q) + 1`
({forward}`TauCeti.IsAdaptedPseudoGradient.finrank_ker_parametrizedPairComparison_add`). So
$`0 \to \ker C \to \mathbb{R} \times V_p \to V_q \to 0` is a short exact sequence, and the standard
orientation of $`\mathbb{R}` followed by $`\operatorname{op}`, together with $`\operatorname{oq}`,
induces an orientation of $`\ker C`, subspace first ({name}`Orientation.shortExactLeft`). This is
the orientation of the parametrized intersection at $`z`
({forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`). It reverses
when either of $`\operatorname{op}` and $`\operatorname{oq}` does, and it does not depend on the
Morse charts. When $`(\lambda, y) \mapsto \Phi(\lambda, y)` is of class $`C^1`, the comparison maps
vary continuously with the point
({forward}`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_parametrizedPairComparison`), which
makes the orientation locally constant along the parametrized intersection.

When $`\operatorname{ind}(p) = \operatorname{ind}(q)`, the parametrized intersection is
one-dimensional. At a point $`z = (\lambda, y)` where the restriction $`v \mapsto C (0, v)` of the
comparison map to $`V_p` is already an isomorphism, as at the points over the edges $`\lambda = 0`
and $`\lambda = 1` of a family with transverse edges, the intersection is transverse to the levels
of $`\lambda`. The orientation of the parametrized intersection at $`z` then points towards
increasing $`\lambda` exactly when this restriction, which only involves the derivative of $`\Phi`
in the directions of $`M`, carries $`\operatorname{op}` to $`\operatorname{oq}`
({forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_parametrizedPairIntersectionOrientation_iff)}`basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). So a point over the edge $`\lambda = 1`
is an outgoing end of its arc exactly when this sign is $`1`, and a point over the edge
$`\lambda = 0` is an incoming end exactly when it is $`1`.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`: the
  orientation of the tangent space of a parametrized intersection at one of its points.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.mem_ker_parametrizedPairComparison_iff)}`mem_ker_parametrizedPairComparison_iff`:
  the kernel of the comparison map is the tangent space of the parametrized intersection.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_parametrizedPairComparison_add)}`finrank_ker_parametrizedPairComparison_add`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_parametrizedPairComparison)}`finrank_ker_parametrizedPairComparison`:
  where it is onto, the kernel of the comparison map has dimension
  $`\operatorname{ind}(p) - \operatorname{ind}(q) + 1`; likewise for any surjective map
  $`\mathbb{R} \times V_p \to V_q`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_prod_add_of_surjective)}`finrank_ker_prod_add_of_surjective`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_ker_prod_of_surjective)}`finrank_ker_prod_of_surjective`).
* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison_eq_comp_mvfderiv)}`parametrizedPairComparison_eq_comp_mvfderiv`:
  the comparison map is read through the flow of $`X_1` and a Morse chart at $`q`, as the derivative
  of a function on $`\mathbb{R} \times M`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_parametrizedPairComparison)}`continuousWithinAt_parametrizedPairComparison`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.continuousOn_parametrizedPairComparison)}`continuousOn_parametrizedPairComparison`:
  for $`(\lambda, y) \mapsto \Phi(\lambda, y)` of class $`C^1`, the comparison maps vary
  continuously along the set of pairs $`(\lambda, y)` with $`y \in W^u_{X_0}(p)` and
  $`\Phi(\lambda, y) \in W^s_{X_1}(q)`, so the orientations are locally constant along it.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.shortExact_parametrizedPairIntersectionOrientation)}`shortExact_parametrizedPairIntersectionOrientation`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation_eq_iff)}`parametrizedPairIntersectionOrientation_eq_iff`:
  the orientation is the unique one inducing the orientation $`[\mathbb{R}][op]` with the subspace
  first.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation_eq_orientation_iff)}`parametrizedPairIntersectionOrientation_eq_orientation_iff`:
  its positive bases.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation_neg_left)}`parametrizedPairIntersectionOrientation_neg_left`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation_neg_right)}`parametrizedPairIntersectionOrientation_neg_right`:
  reversing an orientation of an unstable manifold reverses it.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.map_ker_parametrizedPairComparison_negativeChange)}`map_ker_parametrizedPairComparison_negativeChange`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation_map_negativeChange)}`parametrizedPairIntersectionOrientation_map_negativeChange`:
  it does not depend on the Morse charts.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_parametrizedPairIntersectionOrientation_iff)}`basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`:
  on a one-dimensional parametrized intersection, at a point transverse to the levels of the
  parameter, the orientation points towards increasing parameter exactly when the comparison map at
  fixed parameter preserves orientations.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces) and §4.2 (the chain
  homotopy between the continuation maps of homotopic paths).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p q : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {Φ : ℝ → M → M} {z : ℝ × M}

/-! ### The kernel of the comparison map -/

/-- *The kernel of the comparison map is the tangent space of the parametrized intersection.* At a
point $`z = (\lambda, y)` of the parametrized intersection from {lean}`p` to {lean}`q`, a parameter
velocity $`\mu` and a vector $`v` of coordinates of negative weight lie in the kernel of the
comparison map exactly when $`\mu` followed by the vector of the unstable frame of $`W^u_{X_0}(p)`
on $`v` is tangent to the parametrized intersection. No transversality is needed. -/
theorem mem_ker_parametrizedPairComparison_iff
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q)
    (w : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    w ∈ LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ↔
      ((w.1, (hX₀.unstableFrame φp z.2 w.2 : E)) : ℝ × E) ∈
        hX₀.parametrizedPairTangent hX₁ Φ p q z := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hu : hX₀.unstableFrame φp z.2 w.2 ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z.2) :=
    (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hzu) _).1 ⟨w.2, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, parametrizedPairComparison_apply,
    mem_parametrizedPairTangent]
  exact ⟨fun h ↦ ⟨hu, (stableNormal_eq_zero_iff hφq hzs _).1 h⟩,
    fun h ↦ (stableNormal_eq_zero_iff hφq hzs _).2 h.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- *The dimension of the kernel of a map out of $`\mathbb{R} \times V_p`.* A linear map from
$`\mathbb{R} \times V_p`, for the unstable directions $`V_p` of a Morse chart at {lean}`p`, onto the
unstable directions $`V_q` of a Morse chart at {lean}`q`, as are the comparison maps of a
Morse–Smale family and their limits at broken configurations, has a kernel of dimension
$`\operatorname{ind}(p) - \operatorname{ind}(q) + 1`. -/
theorem finrank_ker_prod_add_of_surjective
    {G : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φq.weight i < 0} → ℝ)}
    (hG : Surjective G) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) + manifoldMorseIndex 𝓘(ℝ, E) f₁ q =
      1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
  have h := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φq.finrank_negativeWeight_fun,
    φp.finrank_prod_negativeWeight_fun] at h
  omega

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- *The dimension of the kernel of a map out of $`\mathbb{R} \times V_p`*, when
$`1 + \operatorname{ind}(p) = k + \operatorname{ind}(q)`. -/
theorem finrank_ker_prod_of_surjective {k : ℕ}
    {G : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φq.weight i < 0} → ℝ)}
    (hG : Surjective G)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) = k := by
  have := finrank_ker_prod_add_of_surjective hG
  omega

/-- *The dimension of the kernel of the comparison map.* Where the comparison map
$`\mathbb{R} \times V_p \to V_q` is onto, as at every point of a parametrized intersection of a
Morse–Smale family ({name}`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`),
its kernel, the tangent space of the parametrized intersection, has dimension
$`\operatorname{ind}(p) - \operatorname{ind}(q) + 1`. -/
theorem finrank_ker_parametrizedPairComparison_add
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    Module.finrank ℝ (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p :=
  finrank_ker_prod_add_of_surjective hC

/-- *The dimension of the kernel of the comparison map*, when
$`1 + \operatorname{ind}(p) = k + \operatorname{ind}(q)`. This is the dimension at which
{forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation` orients the
kernel. -/
theorem finrank_ker_parametrizedPairComparison {k : ℕ}
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    Module.finrank ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) = k :=
  finrank_ker_prod_of_surjective hC hk

/-! ### Continuity of the comparison maps -/

/-- *The comparison map read through the flow.* At a point {lean}`z` where
$`(\lambda, y) \mapsto \Phi(\lambda, y)` is $`C^1` and whose image $`\Phi z` has a time {lean}`T` of
linear forward flow in the Morse chart {lean}`φq`, the comparison map is $`e^{-T}` times the
coordinates of negative weight of the derivative of $`(\varphi_q \circ \Psi_T) \circ \Phi`, for the
flow $`\Psi` of {lean}`X₁`, on the parameter direction and the unstable frame. -/
theorem parametrizedPairComparison_eq_comp_mvfderiv
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    {z : ℝ × M} (hΦ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) z) {T : ℝ}
    (hT : T ∈ hX₁.linearForwardTimes φq (Φ z.1 z.2)) :
    hX₀.parametrizedPairComparison hX₁ φp φq Φ z =
      (Real.exp (-T) • LinearMap.toContinuousLinearMap φq.negativeCoord).comp
        ((mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((φq.toChart ∘ hX₁.flow T) ∘ uncurry Φ) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2))) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [parametrizedPairComparison_apply, stableNormal_eq_comp_mvfderiv hφq hT]
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg (Real.exp (-T) • LinearMap.toContinuousLinearMap φq.negativeCoord)
    (mvfderiv_comp_apply z
      ((hX₁.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes hT).mdifferentiableAt
        one_ne_zero) (hΦ.mdifferentiableAt one_ne_zero) _).symm

/-- *The comparison maps vary continuously.* For $`(\lambda, y) \mapsto \Phi(\lambda, y)` of class
$`C^1`, the comparison map at $`z` is continuous at every point {lean}`z₀` of the set of pairs
$`(\lambda, y)` with $`y \in W^u_{X_0}(p)` and $`\Phi(\lambda, y) \in W^s_{X_1}(q)`, within that
set, as a function of $`z` with values in the fixed space of linear maps from
$`\mathbb{R} \times V_p` to $`V_q`. No index or transversality condition is needed, and the
parameter $`\lambda` is unrestricted. -/
theorem continuousWithinAt_parametrizedPairComparison
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {z₀ : ℝ × M}
    (hz₀ : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) :
    ContinuousWithinAt (hX₀.parametrizedPairComparison hX₁ φp φq Φ)
      (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) z₀ := by
  -- Near `Φ z₀` on `W^s_{X₁}(q)`, the comparison maps are read at one time `T` of linear forward
  -- flow (`parametrizedPairComparison_eq_comp_mvfderiv`), and the derivative of
  -- `(φq ∘ Φ¹_T) ∘ Φ` on the parameter direction and the unstable frame is continuous along
  -- `ℝ × W^u_{X₀}(p)`.
  obtain ⟨T, hT⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφq hz₀.2
  have hCh : ContinuousWithinAt
      (fun z ↦ (Real.exp (-T) • LinearMap.toContinuousLinearMap φq.negativeCoord).comp
        ((mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((φq.toChart ∘ hX₁.flow T) ∘ uncurry Φ) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2))))
      (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) z₀ :=
    continuousWithinAt_const.clm_comp
      ((continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame hφp hf₀
        ((hX₁.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes
          (hT.self_of_nhds hz₀.2)).comp z₀ (hΦ z₀)) hz₀.1.2).mono fun _ hz ↦ hz.1.2)
  refine hCh.congr_of_eventuallyEq_of_mem ?_ hz₀
  filter_upwards [nhdsWithin_le_nhds (hΦ.continuous.continuousAt.eventually hT),
    self_mem_nhdsWithin] with z hzT hz
  exact parametrizedPairComparison_eq_comp_mvfderiv hφq (hΦ z) (hzT hz.2)

/-- *The comparison maps vary continuously* on the whole set of pairs $`(\lambda, y)` with
$`y \in W^u_{X_0}(p)` and $`\Phi(\lambda, y) \in W^s_{X_1}(q)`, for
$`(\lambda, y) \mapsto \Phi(\lambda, y)` of class $`C^1`. -/
theorem continuousOn_parametrizedPairComparison
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ)) :
    ContinuousOn (hX₀.parametrizedPairComparison hX₁ φp φq Φ)
      (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) :=
  fun _ hz ↦ continuousWithinAt_parametrizedPairComparison hφp hφq hf₀ hΦ hz

/-! ### The orientation of the parametrized intersection -/

section Orientation

variable {k : ℕ}

variable (hX₀ hX₁ φp φq Φ) in
/-- The *orientation of the parametrized intersection* from {lean}`p` to {lean}`q` at one of its
points {lean}`z`: the orientation of the kernel of the comparison map
$`C : \mathbb{R} \times V_p \to V_q` induced, subspace first, by the standard orientation of the
parameter line followed by the orientation {lean}`op` of $`V_p`, and by the orientation {lean}`oq`
of $`V_q`. This is the convention
$`\mathbb{R} \oplus T W^u_{X_0}(p) = T(\text{parametrized intersection}) \oplus T W^u_{X_1}(q)`. It
is defined when $`C` is onto, which holds at every point of the parametrized intersection for a
Morse–Smale family ({name}`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`),
and {lean}`k` is the dimension $`\operatorname{ind}(p) - \operatorname{ind}(q) + 1` of the
parametrized intersection.
-/
noncomputable def parametrizedPairIntersectionOrientation
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (z : ℝ × M) (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    Orientation ℝ (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)
      (Fin k) :=
  Orientation.shortExactLeft
    (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
    (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_parametrizedPairComparison hC hk)
    φq.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr hk)
      ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
        φp.finrank_negativeWeight_fun)) oq

variable (hX₀ hX₁ φp φq Φ) in
/-- The defining formula of the orientation of a parametrized intersection,
{name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`. -/
theorem parametrizedPairIntersectionOrientation_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (z : ℝ × M) (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC =
      Orientation.shortExactLeft
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_parametrizedPairComparison hC hk)
        φq.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr hk)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun)) oq :=
  (rfl)

variable
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q}

/-- The orientation of the parametrized intersection, followed by {lean}`oq`, induces the standard
orientation of the parameter line followed by {lean}`op` on $`\mathbb{R} \times V_p`. -/
@[simp]
theorem shortExact_parametrizedPairIntersectionOrientation
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φq.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    Orientation.shortExact
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC
        (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC) oq ha hc =
      Orientation.reindex ℝ _ (finCongr hk)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- *The characterization of the orientation of the parametrized intersection*: it is the unique
orientation of the kernel of the comparison map which, followed by {lean}`oq`, induces the standard
orientation of the parameter line followed by {lean}`op`. -/
theorem parametrizedPairIntersectionOrientation_eq_iff
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φq.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (o : Orientation ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) (Fin k)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC = o ↔
      Orientation.shortExact
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hC o oq ha hc =
        Orientation.reindex ℝ _ (finCongr hk)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun) :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- *The positive bases of the parametrized intersection.* Let {lean}`b` be a basis of the kernel of
the comparison map $`C`, {lean}`e` a basis of $`V_q`, and {lean}`B` a basis of
$`\mathbb{R} \times V_p` made of {lean}`b` followed by lifts along $`C` of the vectors of {lean}`e`.
Then {lean}`b` is positive for the orientation of the parametrized intersection defined by
{lean}`op` and the orientation of {lean}`e` exactly when {lean}`B` is positive for the standard
orientation of the parameter line followed by {lean}`op`. -/
theorem parametrizedPairIntersectionOrientation_eq_orientation_iff
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (b : Module.Basis (Fin k) ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap))
    (e : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)) ℝ ({i // φq.weight i < 0} → ℝ))
    (B : Module.Basis (Fin (k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)) ℝ
      (ℝ × ({i // φp.weight i < 0} → ℝ)))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = b i)
    (hB₂ : ∀ j, hX₀.parametrizedPairComparison hX₁ φp φq Φ z (B (Fin.natAdd k j)) = e j) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op e.orientation hk z hC =
        b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr hk)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) := by
  rw [parametrizedPairIntersectionOrientation_eq_iff hC
      (finrank_ker_parametrizedPairComparison hC hk) φq.finrank_negativeWeight_fun,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b e B hB₁ hB₂]

/-- *Reversing the orientation at the source reverses the orientation of the parametrized
intersection.* -/
@[simp]
theorem parametrizedPairIntersectionOrientation_neg_left
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ (-op) oq hk z hC =
      -hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC := by
  rw [parametrizedPairIntersectionOrientation_def, parametrizedPairIntersectionOrientation_def,
    Orientation.prod_neg_right, Orientation.reindex_neg, Orientation.shortExactLeft_neg_left]

/-- *Reversing the orientation at the target reverses the orientation of the parametrized
intersection.* -/
@[simp]
theorem parametrizedPairIntersectionOrientation_neg_right
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op (-oq) hk z hC =
      -hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC := by
  rw [parametrizedPairIntersectionOrientation_def, parametrizedPairIntersectionOrientation_def,
    Orientation.shortExactLeft_neg_right]

/-- *The orientation at a point transverse to the levels of the parameter.* Let
$`\operatorname{ind}(p) = \operatorname{ind}(q)`, so that the parametrized intersection is
one-dimensional, and let {lean}`z` be a point at which the restriction $`v \mapsto C (0, v)` of the
comparison map $`C` to $`V_p` is an isomorphism, as at the points over the edges of a family with
transverse edges; then $`C` is onto. A basis vector of the kernel of $`C` is positive for the
orientation of the parametrized intersection exactly when its parameter component, multiplied by the
sign {name}`Orientation.linearMapSign` of the restriction of $`C` to $`V_p` from {lean}`op` to
{lean}`oq`, is positive. So the parametrized intersection is oriented towards increasing parameter
exactly when this restriction carries {lean}`op` to {lean}`oq`. -/
theorem basis_orientation_eq_parametrizedPairIntersectionOrientation_iff
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (hL : Bijective ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)))
    (b : Module.Basis (Fin 1) ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)) :
    b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq
        (congrArg (1 + ·) hpq) z
        (Surjective.of_comp (f := (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)
          hL.2) ↔
      0 < (op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
        ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) : ℝ) *
        (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1 :=
  Orientation.basis_orientation_eq_shortExactLeft_ker_prod_iff hL _ φp.finrank_negativeWeight_fun
    φq.finrank_negativeWeight_fun _ op oq b

end Orientation

/-! ### Changing the Morse charts -/

section ChartChange

variable {φp' : MorseChart E f₀ p} {φq' : MorseChart E f₁ q} {k : ℕ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφp' : ∀ y ∈ φp'.toChart.source,
    φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart y (X₀ y)) =
      fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφq' : ∀ y ∈ φq'.toChart.source,
    φq'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq'.toChart y (X₁ y)) =
      fun i ↦ -(φq'.weight i * φq'.coord (φq'.toChart y) i))
include hφp hφp' hφq hφq'

/-- *The kernel of the comparison map in other Morse charts.* At a point of the parametrized
intersection from {lean}`p` to {lean}`q`, the identity of the parameter line times the change of
negative coordinates at {lean}`p` carries the kernel of the comparison map in the charts {lean}`φp`,
{lean}`φq` onto the kernel of the comparison map in the charts {lean}`φp'`, {lean}`φq'`. -/
theorem map_ker_parametrizedPairComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).map
        ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp') :
          ℝ × ({i // φp.weight i < 0} → ℝ) →ₗ[ℝ] ℝ × ({i // φp'.weight i < 0} → ℝ)) =
      LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp' φq' Φ z).toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext w
  obtain ⟨w, rfl⟩ := ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).surjective w
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe,
    parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz,
    LinearEquiv.map_eq_zero_iff]

/-- *The orientation of the parametrized intersection does not depend on the Morse charts.* At a
point of the parametrized intersection from {lean}`p` to {lean}`q`, replacing the Morse charts
{lean}`φp` and {lean}`φq` by {lean}`φp'` and {lean}`φq'` and transporting {lean}`op` and {lean}`oq`
along the changes of negative coordinates transports the orientation of the parametrized
intersection along the isomorphism of the kernels of the comparison maps induced by the identity of
the parameter line times the change of negative coordinates at {lean}`p`. -/
theorem parametrizedPairIntersectionOrientation_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (hC' : Surjective (hX₀.parametrizedPairComparison hX₁ φp' φq' Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp' φq' Φ
        (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φq.negativeChange φq') oq) hk z hC' =
      Orientation.map _ (((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).ofSubmodules
          _ _ (map_ker_parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz))
        (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC) := by
  have hK := map_ker_parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz
  set eK := ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).ofSubmodules _ _ hK
  have hprod : (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (Orientation.map _ (φp.negativeChange φp') op) (Module.finrank_self ℝ)
        φp'.finrank_negativeWeight_fun =
      Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp'))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) := by
    rw [Orientation.map_prod, Orientation.map_refl, Equiv.refl_apply]
  rw [parametrizedPairIntersectionOrientation_eq_iff hC'
      (finrank_ker_parametrizedPairComparison hC' hk) φq'.finrank_negativeWeight_fun,
    ← Orientation.map_shortExact
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_parametrizedPairComparison hC hk)
      φq.finrank_negativeWeight_fun _ _ _ eK
      ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')) (φq.negativeChange φq')
      (LinearMap.ext fun w ↦ (LinearEquiv.ofSubmodules_apply _ hK w).symm)
      (LinearMap.ext fun w ↦ parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz w),
    shortExact_parametrizedPairIntersectionOrientation, hprod, Orientation.map_reindex]

end ChartChange

end IsAdaptedPseudoGradient

end TauCeti
