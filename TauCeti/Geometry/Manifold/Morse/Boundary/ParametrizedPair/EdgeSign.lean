/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDigonHomotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# The signs of the points over the edges of a family of pairs

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them and orientation data $`\mathfrak{o}_0`,
$`\mathfrak{o}_1` orienting their unstable manifolds, and $`\Phi : \mathbb{R} \to M \to M` a family
of maps. For critical points $`p` of $`f_0` and $`q` of $`f_1` of the same index, the parametrized
intersection from $`p` to $`q` ({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is
one-dimensional when the family is Morse–Smale, and its points over the edges $`\lambda = 0` and
$`\lambda = 1` are among its ends. For the transition maps of a family of continuations, these are
the continuation trajectories along the two edges of the digon, whose signed counts the boundary
identity of the integral digon homotopy compares with the broken configurations
({module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SignedEnds`). This file
signs them.

A point $`z = (\lambda, y)` over an edge of a family with transverse edges is transverse to the
levels of $`\lambda`: the restriction $`v \mapsto C (0, v)` of the comparison map
$`C : \mathbb{R} \times V_p \to V_q` of
{name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison` to $`V_p` is an isomorphism
({forward}`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison_comp_inr`). Its sign
from the orientation of $`V_p` to that of $`V_q`
({forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign`) only involves the derivative of
$`\Phi(\lambda)`, and is $`1` exactly when the orientation of the parametrized intersection points
towards increasing $`\lambda`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Orientation")}`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). The signed counts of the edge points
({forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeCoeff`) are the coefficients of the
signed edge maps ({forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeMap`).

## Main definitions

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign)}`parametrizedEdgeSign`:
  the sign of a point of a parametrized intersection at fixed parameter.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeCoeff)}`parametrizedEdgeCoeff`:
  the signed count of the points of $`W^u_{X_0}(p) \cap (\Phi(\lambda))^{-1} (W^s_{X_1}(q))`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeMap)}`parametrizedEdgeMap`: the
  linear map between Morse chains with these coefficients.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison_comp_inr)}`bijective_parametrizedPairComparison_comp_inr`:
  at the points over the edges of a family with transverse edges, the comparison map at fixed
  parameter is an isomorphism.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign_eq_one_or_eq_neg_one)}`parametrizedEdgeSign_eq_one_or_eq_neg_one`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign_eq_one_or_eq_neg_one_of_edge)}`parametrizedEdgeSign_eq_one_or_eq_neg_one_of_edge`:
  the signs of these points are $`\pm1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations give chain homotopic maps).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### The sign of a point at fixed parameter -/

section EdgeSign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁) {p q : M}
  (φp : MorseChart E f₀ p) (φq : MorseChart E f₁ q) (Φ : ℝ → M → M)

/-- The *sign of a point at fixed parameter* $`z = (\lambda, y)` of a parametrized intersection from
{lean}`p` to {lean}`q`, where $`\operatorname{ind}(p) = \operatorname{ind}(q)`, for orientations
{lean}`op` and {lean}`oq` of the unstable manifolds of {lean}`X₀` at {lean}`p` and of {lean}`X₁` at
{lean}`q`: the sign {name}`Orientation.linearMapSign` of the restriction $`v \mapsto C (0, v)` of
the comparison map $`C` to $`V_p`, from {lean}`op` to {lean}`oq` reindexed. This restriction reads
the derivative of $`\Phi(\lambda)` alone on the unstable frame, in the normal coordinates of
$`W^s_{X_1}(q)`. At the points over the edges of a family with transverse edges it is an isomorphism
({forward}`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison_comp_inr`), and the
sign is $`1` exactly when the orientation of the parametrized intersection points towards increasing
$`\lambda`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Orientation")}`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). -/
noncomputable def parametrizedEdgeSign
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) (z : ℝ × M) : ℤ :=
  op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
    ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))

/-- The sign of a point at fixed parameter is the sign of the comparison map restricted to the
unstable directions. -/
theorem parametrizedEdgeSign_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) (z : ℝ × M) :
    hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq z =
      op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
        ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) :=
  (rfl)

variable {hX₀ hX₁ φp φq Φ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-- *The comparison map at fixed parameter is an isomorphism over the edges.* For a family with
transverse edges, {lean}`f₀` Morse and $`\operatorname{ind}(p) = \operatorname{ind}(q)`, at every
point $`z = (\lambda, y)` of the parametrized intersection from {lean}`p` to {lean}`q` with
$`\lambda = 0` or $`\lambda = 1`, the restriction $`v \mapsto C (0, v)` of the comparison map to
$`V_p` is bijective: every vector of $`V_q` is the normal coordinates of the image under the
derivative of $`\Phi(\lambda)` of a tangent vector of $`W^u_{X_0}(p)`, up to a tangent vector of
$`W^s_{X_1}(q)`, and $`V_p` and $`V_q` have the same dimension. -/
theorem bijective_parametrizedPairComparison_comp_inr (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (he : z.1 = 0 ∨ z.1 = 1) :
    Bijective ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hs : Surjective ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) := by
    intro w
    obtain ⟨u, rfl⟩ := hX₁.surjective_stableNormal_of_mem hφq hzs w
    -- Tangent vectors at `Φ λ y` are read as vectors of the model space `E`.
    obtain ⟨u', hu'⟩ : ∃ u' : E, u = u' := ⟨_, rfl⟩
    have hu : u' ∈ (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) (Φ z.1 z.2)) := by
      rw [hedge.map_sup_span_mtangentConeAt_eq_top hz he]
      exact Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Submodule.mem_sup.1 hu
    obtain ⟨⟨μ, v₁⟩, hv₁, hd⟩ := Submodule.mem_map.1 hu₁
    obtain ⟨hμ, hv₁⟩ := Submodule.mem_prod.1 hv₁
    obtain rfl : μ = 0 := (Submodule.mem_bot ℝ).1 hμ
    obtain ⟨v, rfl⟩ := (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hzu) v₁).2 hv₁
    have hN : hX₁.stableNormal φq (Φ z.1 z.2) u' = hX₁.stableNormal φq (Φ z.1 z.2) u₁ := by
      rw [← hu₁₂]
      exact stableNormal_add_of_mem_span hφq hzs u₁ hu₂
    refine ⟨v, ?_⟩
    rw [hu', hN, ← hd]
    exact parametrizedPairComparison_apply hX₀ hX₁ φp φq Φ z (0, v)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [φp.finrank_negativeWeight_fun, φq.finrank_negativeWeight_fun, hpq]

/-- *The sign of a point over an edge is $`\pm1`*, for a family with transverse edges and a Morse
function {lean}`f₀`. -/
theorem parametrizedEdgeSign_eq_one_or_eq_neg_one (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
    {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (he : z.1 = 0 ∨ z.1 = 1) :
    hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq z = 1 ∨
      hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq z = -1 :=
  Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective
    (bijective_parametrizedPairComparison_comp_inr hφp hφq hedge hf₀ hpq hz he)

/-- *The sign of the point $`(l, y)` over the edge $`\lambda = l` is $`\pm1`*, for $`l = 0` or
$`l = 1`, $`y \in W^u_{X_0}(p)` with $`\Phi l y \in W^s_{X_1}(q)`, a family with transverse edges
and a Morse function {lean}`f₀`. -/
theorem parametrizedEdgeSign_eq_one_or_eq_neg_one_of_edge (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
    {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {l : ℝ}
    (hl : l = 0 ∨ l = 1) {y : M} (hy : y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) :
    hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq (l, y) = 1 ∨
      hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq (l, y) = -1 :=
  parametrizedEdgeSign_eq_one_or_eq_neg_one hφp hφq hedge hf₀ hpq
    (mem_parametrizedPairSlice_of_edge hl hy) hl

end EdgeSign

/-! ### The signed counts of the edge points -/

section EdgeCoeff

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (Φ : ℝ → M → M)

/-- The *signed count of the points of the edge $`\lambda = l`* of the parametrized intersections
from the critical point {lean}`p` of {lean}`f₀` to the critical point {lean}`q` of {lean}`f₁`, for
the orientation data {lean}`𝔬₀` and {lean}`𝔬₁`: when
$`\operatorname{ind}(p) = \operatorname{ind}(q)`, the number of points $`y` of
$`W^u_{X_0}(p) \cap (\Phi l)^{-1} (W^s_{X_1}(q))` counted with the signs
{name}`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign` of $`(l, y)`, and $`0` otherwise. When
infinitely many points have nonzero sign, the count is the junk value $`0`. -/
noncomputable def parametrizedEdgeCoeff (l : ℝ) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) : ℤ :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q then
    ∑ᶠ y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q,
      hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
        (𝔬₁.orientation q) hpq (l, y)
  else 0

variable {hX₀ hX₁ 𝔬₀ 𝔬₁ Φ} {l : ℝ} {p : criticalPoints 𝓘(ℝ, E) f₀}
  {q : criticalPoints 𝓘(ℝ, E) f₁}

/-- For critical points of the same index, the edge count is the signed count of the points of
$`W^u_{X_0}(p) \cap (\Phi l)^{-1} (W^s_{X_1}(q))`. -/
theorem parametrizedEdgeCoeff_of_morseIndex_eq
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q =
      ∑ᶠ y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q,
        hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
          (𝔬₁.orientation q) hpq (l, y) :=
  dite_eq_left hpq

/-- The edge count vanishes between critical points of different indices. -/
@[simp]
theorem parametrizedEdgeCoeff_eq_zero_of_morseIndex_ne
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q = 0 :=
  dite_eq_right hpq

variable (hX₀ hX₁ 𝔬₀ 𝔬₁ Φ) in
/-- The *signed edge map* of the edge $`\lambda = l` with coefficients in a ring {lean}`R`: the
{lean}`R`-linear map from the free module on the critical points of {lean}`f₀` to that on the
critical points of {lean}`f₁` sending $`p` to the sum of the critical points $`q` weighted by the
signed counts {name}`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeCoeff` of the points of
$`W^u_{X_0}(p) \cap (\Phi l)^{-1} (W^s_{X_1}(q))`. -/
noncomputable def parametrizedEdgeMap (l : ℝ) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (R : Type*) [Ring R] :
    (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap R (hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l)

/-- The coefficient of {lean}`q` in the image of a chain {lean}`c` under the signed edge map is the
sum over the critical points $`p` of $`c(p)` times the signed count of the edge points from $`p` to
{lean}`q`. -/
theorem parametrizedEdgeMap_apply (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R]
    (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R) (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.parametrizedEdgeMap hX₁ 𝔬₀ 𝔬₁ Φ l hf₁ R c q =
      c.sum fun p a ↦ a * (hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_apply _ c q

/-- The coefficient of {lean}`q` in the image of $`a \cdot p` under the signed edge map is {lean}`a`
times the signed count of the edge points from {lean}`p` to {lean}`q`. -/
@[simp]
theorem parametrizedEdgeMap_single_apply (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R] (a : R) :
    hX₀.parametrizedEdgeMap hX₁ 𝔬₀ 𝔬₁ Φ l hf₁ R (Finsupp.single p a) q =
      a * (hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_single_apply _ p a q

end EdgeCoeff

end IsAdaptedPseudoGradient

end TauCeti
