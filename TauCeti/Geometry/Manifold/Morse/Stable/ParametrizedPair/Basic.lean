/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
public import TauCeti.Geometry.Manifold.TangentCone.Prod
public import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Submodule.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morse–Smale condition for a one-parameter family of pairs

Let $`f_0` and $`f_1` be Morse functions on compact boundaryless manifolds $`M` and $`M'`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them, and let $`\Phi : \mathbb{R} \to M \to M'` be a
family of maps. For points $`a` of $`M` and $`b` of $`M'`, the *parametrized intersection*
({forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is the set of pairs
$`(\lambda, y)` with $`\lambda \in [0, 1]`, $`y \in W^u_{X_0}(a)` and
$`\Phi(\lambda, y) \in W^s_{X_1}(b)`. Its points with $`0 < \lambda < 1` are the unbroken
configurations of the spaces of continuation trajectories along the homotopy $`\Phi`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized")}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`),
whose chains compare the continuation maps along $`\Phi 0` and $`\Phi 1`. When $`M' = M` and each
$`\Phi(\lambda)` is a diffeomorphism, $`\Phi(\lambda)^{-1}(W^s_{X_1}(b))` is the stable manifold of
$`\Phi(\lambda)^{-1}(b)` for the pullback $`\Phi(\lambda)^* X_1`, so its slice at $`\lambda` is an
intersection for the pair $`(X_0, \Phi(\lambda)^* X_1)`, as for a single continuation; for the
transition maps of a one-parameter family of continuations, the parametrized intersections record
the trajectories that the digon homotopy between the two continuations counts
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Digon.Basic")}`TauCeti.IsContinuationFamily.eventually_bijOn_morseDigonSlice`).

The family is *Morse–Smale*
({forward}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`) when the map
$`(\lambda, y) \mapsto \Phi(\lambda, y)`, restricted to $`\mathbb{R} \times W^u_{X_0}(a)`, is
transverse to $`W^s_{X_1}(b)` at every point of the parametrized intersection: the image of
$`\mathbb{R} \times T_y W^u_{X_0}(a)` under its derivative and the tangent space of $`W^s_{X_1}(b)`
span the tangent space of $`M'`. This is the transversality condition of a one-parameter family. The
pairs $`(X_0, \Phi(\lambda)^* X_1)` need not be Morse–Smale, since the derivative in the parameter
direction contributes, and the parametrized intersection has expected dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b) + 1`, one more than for a single pair. For a
Morse–Smale family, with $`(\lambda, y) \mapsto \Phi(\lambda, y)` continuous and differentiable at
the points of the parametrized intersections, and Morse–Smale pseudo-gradients $`X_0` and $`X_1`:

* *Index bound.* The parametrized intersection is empty unless
  $`\operatorname{ind}(b) \le \operatorname{ind}(a) + 1`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.manifoldMorseIndex_le_add_one)}`IsParametrizedMorseSmalePair.manifoldMorseIndex_le_add_one`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.parametrizedPairSlice_eq_empty)}`IsParametrizedMorseSmalePair.parametrizedPairSlice_eq_empty`).
* *Rigidity.* When $`\operatorname{ind}(b) = \operatorname{ind}(a) + 1` it is discrete
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.isDiscrete_parametrizedPairSlice)}`IsParametrizedMorseSmalePair.isDiscrete_parametrizedPairSlice`).
  At an accumulation point the set would have a nonzero tangent vector
  ({name}`TauCeti.mtangentConeAt_nonempty_of_properSpace`), lying in
  $`\mathbb{R} \times T_y W^u_{X_0}(a)` and carried by the derivative into $`T W^s_{X_1}(b)`. But
  transversality makes the derivative followed by the quotient by $`T W^s_{X_1}(b)` onto, from a
  space of dimension $`1 + \operatorname{ind}(a)` to one of dimension $`\operatorname{ind}(b)`,
  hence injective when the two agree.
* *Breaking.* A limit of points of the parametrized intersection from $`p` to $`q` lies in the
  parametrized intersection from $`a` to $`b`, where $`a = p` or
  $`\operatorname{ind}(a) < \operatorname{ind}(p)`, and $`b = q` or
  $`\operatorname{ind}(q) < \operatorname{ind}(b)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.exists_mem_parametrizedPairSlice_of_mem_closure)}`exists_mem_parametrizedPairSlice_of_mem_closure`).
* *Finiteness.* Hence when $`\operatorname{ind}(q) = \operatorname{ind}(p) + 1` the parametrized
  intersection is closed in the compact space $`[0, 1] \times M`, and finite
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.finite_parametrizedPairSlice)}`IsParametrizedMorseSmalePair.finite_parametrizedPairSlice`).
* *One-dimensional ends.* When $`\operatorname{ind}(q) = \operatorname{ind}(p)`, the closure of the
  parametrized intersection adds only once-broken configurations: a trajectory of $`X_0` from $`p`
  to a critical point $`a` with $`\operatorname{ind}(a) + 1 = \operatorname{ind}(q)`, followed by a
  point of the parametrized intersection from $`a` to $`q`, or a point of the parametrized
  intersection from $`p` to a critical point $`b` with
  $`\operatorname{ind}(b) = \operatorname{ind}(p) + 1`, followed by a trajectory of $`X_1` from $`b`
  to $`q`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset)}`IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset`).

For the transition maps of a family of continuations, the finiteness is that of the rigid digon
trajectories, so that the coefficients of the mod-two digon homotopy count finite sets.

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice)}`parametrizedPairSlice`:
  the parametrized intersection of $`W^u_{X_0}(a)` with the preimages of $`W^s_{X_1}(b)` under
  $`\Phi(\lambda)`, $`\lambda \in [0, 1]`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair)}`IsParametrizedMorseSmalePair`:
  the Morse–Smale condition for the family.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges)}`HasTransverseEdges`: the
  pairs on the edges $`\lambda = 0` and $`\lambda = 1` are transverse.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.hasTransverseEdges_of_span_mtangentConeAt_sup_eq_top)}`hasTransverseEdges_of_span_mtangentConeAt_sup_eq_top`:
  a family of maps with onto derivatives has transverse edges when the unstable manifolds of $`X_0`
  meet the preimages of the stable manifolds of $`X_1` transversely at $`\lambda = 0` and
  $`\lambda = 1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.mem_parametrizedPairSlice_neg_iff)}`mem_parametrizedPairSlice_neg_iff`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.neg)}`IsParametrizedMorseSmalePair.neg`:
  reversing both fields and inverting the family,
  $`(\lambda, y) \mapsto (\lambda, \Phi(\lambda, y))` carries the parametrized intersections from
  $`a` to $`b` onto the reversed ones from $`b` to $`a`, and the reversed family is again
  Morse–Smale.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.mk_apply_mem_parametrizedPairSlice_neg_iff)}`mk_apply_mem_parametrizedPairSlice_neg_iff`:
  the same reversal of parametrized intersections for a family $`\Psi` of left inverses of $`\Phi`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.manifoldMorseIndex_le_add_one)}`IsParametrizedMorseSmalePair.manifoldMorseIndex_le_add_one`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.parametrizedPairSlice_eq_empty)}`IsParametrizedMorseSmalePair.parametrizedPairSlice_eq_empty`:
  the index rises by at most one.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.manifoldMorseIndex_le_add_one_of_map_sup_eq_top)}`manifoldMorseIndex_le_add_one_of_map_sup_eq_top`:
  the same bound at a single transverse point of the cut of $`\mathbb{R} \times W^u_{X_0}(a)` by the
  preimage of $`W^s_{X_1}(b)` under any map $`F : \mathbb{R} \times M \to M'`, such as a homotopy.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.isDiscrete_parametrizedPairSlice)}`IsParametrizedMorseSmalePair.isDiscrete_parametrizedPairSlice`:
  rigid parametrized intersections are discrete.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.fst_mem_Ioo_of_manifoldMorseIndex_eq_add_one)}`fst_mem_Ioo_of_manifoldMorseIndex_eq_add_one`:
  rigid points lie off transverse edges.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.exists_mem_parametrizedPairSlice_of_mem_closure)}`exists_mem_parametrizedPairSlice_of_mem_closure`:
  limits of points of a parametrized intersection break.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.isClosed_parametrizedPairSlice)}`IsParametrizedMorseSmalePair.isClosed_parametrizedPairSlice`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.finite_parametrizedPairSlice)}`IsParametrizedMorseSmalePair.finite_parametrizedPairSlice`:
  rigid parametrized intersections are closed and finite.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset)}`IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset`:
  the limits of points of a one-dimensional parametrized intersection break at most once.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations, and the transversality of the
  one-parameter family, under which the trajectories of index $`-1` appear at isolated parameters).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {Φ : ℝ → M → M'} {a p : M} {b q : M'}
  {z : ℝ × M}

namespace IsAdaptedPseudoGradient

/-- *The parametrized intersection* of the unstable manifold of {lean}`a` for {lean}`X₀` with the
preimages of the stable manifold of {lean}`b` for {lean}`X₁` under a family of maps
$`\Phi(\lambda)`: the pairs $`(\lambda, y)` with $`\lambda \in [0, 1]`, $`y \in W^u_{X_0}(a)` and
$`\Phi(\lambda, y) \in W^s_{X_1}(b)`. -/
def parametrizedPairSlice (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Φ : ℝ → M → M') (a : M) (b : M') : Set (ℝ × M) :=
  {z | z.1 ∈ Icc 0 1 ∧ z.2 ∈ hX₀.flow.unstableSet a ∧ Φ z.1 z.2 ∈ hX₁.flow.stableSet b}

/-- Membership in a parametrized intersection. -/
@[simp]
theorem mem_parametrizedPairSlice {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b ↔
      z.1 ∈ Icc 0 1 ∧ z.2 ∈ hX₀.flow.unstableSet a ∧ Φ z.1 z.2 ∈ hX₁.flow.stableSet b :=
  Iff.rfl

/-- A parametrized intersection lies in the set of pairs $`(\lambda, y)` with $`y \in W^u_{X_0}(a)`
and $`\Phi(\lambda, y) \in W^s_{X_1}(b)`. -/
theorem parametrizedPairSlice_subset_prod_inter_preimage {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    hX₀.parametrizedPairSlice hX₁ Φ a b ⊆
      univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b :=
  fun _ hz ↦ ⟨⟨mem_univ _, hz.2.1⟩, hz.2.2⟩

/-- A point {lean}`y` of $`W^u_{X_0}(a)` with $`\Phi l y \in W^s_{X_1}(b)`, for $`l = 0` or
$`l = 1`, gives the point $`(l, y)` of the parametrized intersection over the edge $`\lambda = l`.
-/
theorem mem_parametrizedPairSlice_of_edge {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {l : ℝ} (hl : l = 0 ∨ l = 1) {y : M}
    (hy : y ∈ hX₀.flow.unstableSet a ∩ Φ l ⁻¹' hX₁.flow.stableSet b) :
    (l, y) ∈ hX₀.parametrizedPairSlice hX₁ Φ a b :=
  ⟨by rcases hl with rfl | rfl <;> simp, hy.1, hy.2⟩

/-- *The Morse–Smale condition for a one-parameter family of pairs.* At every point
$`z = (\lambda, y)` of every parametrized intersection {name}`parametrizedPairSlice` of {lean}`hX₀`,
{lean}`hX₁`, {lean}`Φ`, $`a` and $`b`, the derivative of $`(\lambda, y) \mapsto \Phi(\lambda, y)`
carries $`\mathbb{R} \times T_y W^u_{X_0}(a)` onto a subspace which, together with the tangent space
of $`W^s_{X_1}(b)` at $`\Phi(\lambda, y)`, spans the tangent space of {lean}`M'`. -/
def IsParametrizedMorseSmalePair (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Φ : ℝ → M → M') : Prop :=
  ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃z : ℝ × M⦄, z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b →
    (((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap : Submodule ℝ E') ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤

/-- The unfolding of {name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`. -/
theorem isParametrizedMorseSmalePair_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsParametrizedMorseSmalePair hX₀ hX₁ Φ ↔
      ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃z : ℝ × M⦄, z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b →
        (((⊤ : Submodule ℝ ℝ).prod
            (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
              (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap : Submodule ℝ E') ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤ :=
  Iff.rfl

/-- *Transverse edges of a family of pairs.* At every point $`z = (\lambda, y)` with $`\lambda = 0`
or $`\lambda = 1` of every parametrized intersection {name}`parametrizedPairSlice` of {lean}`hX₀`,
{lean}`hX₁`, {lean}`Φ`, $`a` and $`b`, the derivative of $`y \mapsto \Phi(\lambda, y)` carries
$`T_y W^u_{X_0}(a)` onto a subspace which, together with the tangent space of $`W^s_{X_1}(b)` at
$`\Phi(\lambda, y)`, spans the tangent space of {lean}`M'`: the pairs along {lean}`Φ 0` and
{lean}`Φ 1` are transverse. -/
def HasTransverseEdges (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Φ : ℝ → M → M') : Prop :=
  ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃z : ℝ × M⦄, z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b → z.1 = 0 ∨ z.1 = 1 →
    (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap : Submodule ℝ E') ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤

/-- The unfolding of {name}`TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges`. -/
theorem hasTransverseEdges_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    HasTransverseEdges hX₀ hX₁ Φ ↔
      ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃z : ℝ × M⦄, z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b → z.1 = 0 ∨ z.1 = 1 →
        (((⊥ : Submodule ℝ ℝ).prod
            (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
              (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap : Submodule ℝ E') ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤ :=
  Iff.rfl

/-- *The pointwise elimination rule for {name}`HasTransverseEdges`.* At a point {lean}`z` of a
parametrized intersection from {lean}`a` to {lean}`b` on an edge $`\lambda = 0` or $`\lambda = 1`,
the derivative of $`y \mapsto \Phi(\lambda, y)` carries $`T W^u_{X_0}(a)` onto a subspace which,
with the tangent space of $`W^s_{X_1}(b)`, spans the tangent space of {lean}`M'`. -/
theorem HasTransverseEdges.map_sup_span_mtangentConeAt_eq_top
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (h : HasTransverseEdges hX₀ hX₁ Φ) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (he : z.1 = 0 ∨ z.1 = 1) :
    (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap : Submodule ℝ E') ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤ :=
  h hz he

/-- *Transverse pairs at the edges give transverse edges.* Suppose that
$`(\lambda, y) \mapsto \Phi(\lambda, y)` is differentiable on the edges $`\lambda = 0` and
$`\lambda = 1`, with surjective derivative in $`y` there, as for a family of diffeomorphisms. If at
$`\lambda = 0` and $`\lambda = 1` the unstable manifolds of {lean}`X₀` meet the preimages under
$`\Phi(\lambda)` of the stable manifolds of {lean}`X₁` transversely, then the family has transverse
edges: the derivative of $`\Phi(\lambda)` carries the tangent spaces of these preimages into those
of the stable manifolds, and is onto. -/
theorem hasTransverseEdges_of_span_mtangentConeAt_sup_eq_top
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (hΦ : ∀ ⦃z : ℝ × M⦄, z.1 = 0 ∨ z.1 = 1 →
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z)
    (hsurj : ∀ ⦃z : ℝ × M⦄, z.1 = 0 ∨ z.1 = 1 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Φ z.1) z.2))
    (h : ∀ ⦃l : ℝ⦄, l = 0 ∨ l = 1 → ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃y : M⦄,
      y ∈ hX₀.flow.unstableSet a ∩ Φ l ⁻¹' hX₁.flow.stableSet b →
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ l ⁻¹' hX₁.flow.stableSet b) y) = ⊤) :
    HasTransverseEdges hX₀ hX₁ Φ := by
  rintro a b ⟨l, y⟩ ⟨-, hya, hyb⟩ (he : l = 0 ∨ l = 1)
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') (Φ l) y :=
    (hΦ (z := (l, y)) he).comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  -- The tangent spaces are the model spaces `E` and `E'`, so the derivatives are linear maps
  -- into `E'`.
  let D : E →ₗ[ℝ] E' := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Φ l) y).toLinearMap
  let F : ℝ × E →ₗ[ℝ] E' := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) (l, y)).toLinearMap
  -- On vertical vectors `(0, v)` the derivative of the family is that of `Φ l`.
  have hFD : F ∘ₗ LinearMap.inr ℝ ℝ E = D :=
    LinearMap.ext fun v ↦ (hΦ (z := (l, y)) he).mfderiv_uncurry_apply_zero_mk v
  -- The derivative of `Φ l` maps the tangent cone of the preimage into that of the stable set.
  have hpre : (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ l ⁻¹' hX₁.flow.stableSet b) y)).map D ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ l y)) := by
    exact hd.hasMFDerivAt.hasMFDerivWithinAt.map_span_mtangentConeAt_le.trans
      (Submodule.span_mono (mtangentConeAt_mono (image_preimage_subset _ _) _))
  have hD : (⊤ : Submodule ℝ E).map D = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.2 (hsurj (z := (l, y)) he)
  -- Read the derivative of the family in the goal as the linear map `F` of the model spaces, which
  -- is how `HasTransverseEdges` states it up to the identification `T_{(l, y)} (ℝ × M) = ℝ × E`.
  change ((⊥ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y))).map F ⊔ _ = ⊤
  refine eq_top_iff.2 ?_
  rw [← Submodule.map_inr, ← Submodule.map_comp, hFD, ← hD, ← h he ⟨hya, hyb⟩, Submodule.map_sup]
  exact sup_le_sup_left hpre _

/-- *Reversing a parametrized intersection.* Let $`\Psi(\lambda)` be a right inverse of
$`\Phi(\lambda)` for every $`\lambda`. Reversing both fields, a pair $`(\lambda, w)` lies in the
parametrized intersection from {lean}`b` to {lean}`a` of $`(-X_1, -X_0)` along {lean}`Ψ` exactly
when $`(\lambda, \Psi(\lambda, w))` lies in the parametrized intersection from {lean}`a` to
{lean}`b` of $`(X_0, X_1)` along {lean}`Φ`: the conditions $`w \in W^u_{-X_1}(b) = W^s_{X_1}(b)` and
$`\Psi(\lambda, w) \in W^s_{-X_0}(a) = W^u_{X_0}(a)` are those on $`(\lambda, \Psi(\lambda, w))`,
since $`\Phi(\lambda, \Psi(\lambda, w)) = w`. -/
theorem mem_parametrizedPairSlice_neg_iff (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {Ψ : ℝ → M' → M} (hΦΨ : ∀ s w, Φ s (Ψ s w) = w) {z : ℝ × M'} :
    z ∈ (hX₁.neg hf₁).parametrizedPairSlice (hX₀.neg hf₀) Ψ b a ↔
      (z.1, Ψ z.1 z.2) ∈ hX₀.parametrizedPairSlice hX₁ Φ a b := by
  rw [mem_parametrizedPairSlice, mem_parametrizedPairSlice, hΦΨ,
    ← hX₁.stableSet_eq_unstableSet_neg hf₁, ← hX₀.unstableSet_eq_stableSet_neg hf₀]
  exact and_congr_right fun _ ↦ and_comm

/-- *Reversing a parametrized intersection, along a left inverse.* Let $`\Psi(\lambda)` be a left
inverse of $`\Phi(\lambda)` for every $`\lambda`. Reversing both fields, $`(\lambda, y)` lies in the
parametrized intersection from {lean}`a` to {lean}`b` of $`(X_0, X_1)` along {lean}`Φ` exactly when
$`(\lambda, \Phi(\lambda, y))` lies in the one from {lean}`b` to {lean}`a` of $`(-X_1, -X_0)` along
{lean}`Ψ`. Unlike {name}`mem_parametrizedPairSlice_neg_iff`, only
$`\Psi(\lambda) \circ \Phi(\lambda) = \operatorname{id}` is needed. -/
theorem mk_apply_mem_parametrizedPairSlice_neg_iff (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {Ψ : ℝ → M' → M} (hΨΦ : ∀ s y, Ψ s (Φ s y) = y) {s : ℝ} {y : M} :
    (s, Φ s y) ∈ (hX₁.neg hf₁).parametrizedPairSlice (hX₀.neg hf₀) Ψ b a ↔
      (s, y) ∈ hX₀.parametrizedPairSlice hX₁ Φ a b := by
  simp only [mem_parametrizedPairSlice, hΨΦ, ← hX₁.stableSet_eq_unstableSet_neg hf₁,
    ← hX₀.unstableSet_eq_stableSet_neg hf₀]
  tauto

/-- A limit {lean}`z` of points of the parametrized intersection from {lean}`p` to {lean}`q` has its
point in the closure of $`W^u_{X_0}(p)` and its image under $`(\lambda, y) \mapsto \Phi(\lambda, y)`
in the closure of $`W^s_{X_1}(q)`. -/
private theorem mem_closure_of_mem_closure_parametrizedPairSlice
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (hΦ : Continuous (uncurry Φ)) (hz : z ∈ closure (hX₀.parametrizedPairSlice hX₁ Φ p q)) :
    z.2 ∈ closure (hX₀.flow.unstableSet p) ∧ uncurry Φ z ∈ closure (hX₁.flow.stableSet q) :=
  ⟨map_mem_closure continuous_snd hz fun w (hw : w ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) ↦
      hw.2.1,
    map_mem_closure hΦ hz fun w (hw : w ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) ↦ hw.2.2⟩

/-- *Limits of points of a parametrized intersection break.* Let {lean}`X₀` and {lean}`X₁` be
Morse–Smale, and $`(\lambda, y) \mapsto \Phi(\lambda, y)` continuous. A limit {lean}`z` of points of
the parametrized intersection from {lean}`p` to {lean}`q` lies in the parametrized intersection from
$`a` to $`b` for points $`a` and $`b` with $`a = p` or
$`\operatorname{ind}(a) < \operatorname{ind}(p)`, and $`b = q` or
$`\operatorname{ind}(q) < \operatorname{ind}(b)`, the indices being taken for {lean}`f₀` at $`a`,
{lean}`p` and for {lean}`f₁` at $`b`, {lean}`q`. -/
theorem exists_mem_parametrizedPairSlice_of_mem_closure {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hΦ : Continuous (uncurry Φ))
    (hz : z ∈ closure (hX₀.parametrizedPairSlice hX₁ Φ p q)) :
    ∃ a b, z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b ∧
      (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E') f₁ q < manifoldMorseIndex 𝓘(ℝ, E') f₁ b) := by
  -- The parameter stays in `[0, 1]`, the point in the closure of `W^u_{X₀}(p)`, and its image in
  -- the closure of `W^s_{X₁}(q)`.
  have hz₁ : z.1 ∈ Icc 0 1 :=
    closure_minimal (fun w (hw : w ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) ↦ hw.1)
      (isClosed_Icc.preimage continuous_fst) hz
  obtain ⟨hzu, hzs⟩ := mem_closure_of_mem_closure_parametrizedPairSlice hΦ hz
  -- The backward orbit of `z.2` for `X₀` and the forward orbit of `Φ z.1 z.2` for `X₁` converge
  -- to critical points.
  obtain ⟨a, -, hya⟩ := hX₀.exists_tendsto_atBot z.2
  obtain ⟨b, -, hyb⟩ := hX₁.exists_tendsto_atTop (Φ z.1 z.2)
  have hya : z.2 ∈ hX₀.flow.unstableSet a := Flow.mem_unstableSet.2 hya
  have hyb : Φ z.1 z.2 ∈ hX₁.flow.stableSet b := Flow.mem_stableSet.2 hyb
  refine ⟨a, b, ⟨hz₁, hya, hyb⟩, or_iff_not_imp_left.2 fun hap ↦ ?_,
    or_iff_not_imp_left.2 fun hbq ↦ ?_⟩
  · exact h₀.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf₀ hap
      ⟨z.2, hzu, hya⟩
  · exact h₁.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₁ hbq
      ⟨_, hzs, hyb⟩

/-- The space $`\mathbb{R} \times T_y W^u(a)` has dimension $`1 + \operatorname{ind}(a)`. -/
theorem finrank_prod_span_mtangentConeAt_unstableSet (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y : M} (hy : y ∈ hX₀.flow.unstableSet a) :
    Module.finrank ℝ ((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y))) =
      1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top,
    Module.finrank_self, hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hy]

/-- The quotient of {lean}`E'` by $`T_y W^s(b)` has dimension $`\operatorname{ind}(b)`. -/
theorem finrank_quotient_span_mtangentConeAt_stableSet (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    {y : M'} (hy : y ∈ hX₁.flow.stableSet b) :
    Module.finrank ℝ (E' ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) y)) =
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b := by
  have hS := hX₁.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hy
  have hQ := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) y))
  omega

/-- *The index rises by at most one across a transverse parametrized cut.* Let
$`F : \mathbb{R} \times M \to M'` and $`z = (\lambda, y)` with $`y \in W^u_{X_0}(a)` and
$`F z \in W^s_{X_1}(b)`, at which the derivative of {lean}`F` carries
$`\mathbb{R} \times T_y W^u_{X_0}(a)` onto a subspace which, with the tangent space of
$`W^s_{X_1}(b)`, spans the tangent space of {lean}`M'`. Then the index of {lean}`b` for {lean}`f₁`
is at most the index of {lean}`a` for {lean}`f₀` plus one: the quotient of {lean}`E'` by
$`T W^s_{X_1}(b)`, of dimension $`\operatorname{ind}(b)`, is the image of
$`\mathbb{R} \times T W^u_{X_0}(a)`, of dimension $`1 + \operatorname{ind}(a)`. For {lean}`F` the
map $`(\lambda, y) \mapsto \Phi(\lambda, y)` of a family of maps, this is
{forward}`IsParametrizedMorseSmalePair.manifoldMorseIndex_le_add_one`. -/
theorem manifoldMorseIndex_le_add_one_of_map_sup_eq_top (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {F : ℝ × M → M'} (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hzu : z.2 ∈ hX₀.flow.unstableSet a) (hzs : F z ∈ hX₁.flow.stableSet b)
    (htr : (((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') F z).toLinearMap : Submodule ℝ E') ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (F z)) = ⊤) :
    manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 := by
  -- The derivative on `ℝ × T W^u(a)`, followed by the quotient by `T W^s(b)`, is onto.
  have hsurj : Surjective
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (F z))).mkQ ∘ₗ
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') F z).toLinearMap : ℝ × E →ₗ[ℝ] E') ∘ₗ
        ((⊤ : Submodule ℝ ℝ).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).subtype) :=
    Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top htr
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [hX₁.finrank_quotient_span_mtangentConeAt_stableSet hzs,
    hX₀.finrank_prod_span_mtangentConeAt_unstableSet hf₀ hzu] at hle
  omega

/-- *Rigid points lie off transverse edges.* Let $`z = (\lambda, y)` be a point of the parametrized
intersection from {lean}`a` to {lean}`b`, where
$`\operatorname{ind}(b) = \operatorname{ind}(a) + 1`. If at $`\lambda = 0` and at $`\lambda = 1` the
derivative of $`y \mapsto \Phi(\lambda, y)` carries $`T_y W^u_{X_0}(a)` onto a subspace which, with
the tangent space of $`W^s_{X_1}(b)`, spans the tangent space of {lean}`M'`, then
$`0 < \lambda < 1`: on an edge, a space of dimension $`\operatorname{ind}(a)` would map onto the
quotient by $`T W^s_{X_1}(b)`, of dimension $`\operatorname{ind}(b)`. -/
theorem fst_mem_Ioo_of_manifoldMorseIndex_eq_add_one (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hab : manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (hedge : z.1 = 0 ∨ z.1 = 1 →
      (((⊥ : Submodule ℝ ℝ).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap : Submodule ℝ E') ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤) :
    z.1 ∈ Ioo 0 1 := by
  obtain ⟨hz₁, hza, hzb⟩ := mem_parametrizedPairSlice.1 hz
  set W := (⊥ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set S := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2))
  set d : ℝ × E →ₗ[ℝ] E' := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap
  have hne : ¬(z.1 = 0 ∨ z.1 = 1) := fun he ↦ by
    have hsurj : Surjective (S.mkQ ∘ₗ d ∘ₗ W.subtype) :=
      Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top (hedge he)
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [hX₁.finrank_quotient_span_mtangentConeAt_stableSet hzb,
      (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_bot, zero_add,
      hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hza] at hle
    omega
  exact ⟨lt_of_le_of_ne hz₁.1 fun h ↦ hne (Or.inl h.symm),
    lt_of_le_of_ne hz₁.2 fun h ↦ hne (Or.inr h)⟩

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- *The pointwise elimination rule for {name}`IsParametrizedMorseSmalePair`.* At a point {lean}`z`
of a parametrized intersection from {lean}`a` to {lean}`b`, the derivative of
$`(\lambda, y) \mapsto \Phi(\lambda, y)` carries $`\mathbb{R} \times T W^u_{X_0}(a)` onto a subspace
which, with the tangent space of $`W^s_{X_1}(b)`, spans the tangent space of {lean}`M'`. -/
theorem map_sup_span_mtangentConeAt_eq_top (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) :
    (((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap : Submodule ℝ E') ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤ :=
  h hz

/-- *Reversing a Morse–Smale family.* Let $`\Psi(\lambda)` be inverse to $`\Phi(\lambda)` for every
$`\lambda`, with $`(\lambda, y) \mapsto \Phi(\lambda, y)` and
$`(\lambda, w) \mapsto \Psi(\lambda, w)` differentiable. If the family {lean}`Φ` is Morse–Smale for
the pair $`(X_0, X_1)` of pseudo-gradients adapted to Morse functions {lean}`f₀` and {lean}`f₁`,
then the family {lean}`Ψ` is Morse–Smale for the reversed pair $`(-X_1, -X_0)`, adapted to
$`(-f_1, -f_0)`. -/
theorem neg (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {Ψ : ℝ → M' → M} (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
    (hΦΨ : ∀ s w, Φ s (Ψ s w) = w)
    (hΦ : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ))
    (hΨ : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E')) 𝓘(ℝ, E) (uncurry Ψ)) :
    IsParametrizedMorseSmalePair (hX₁.neg hf₁) (hX₀.neg hf₀) Ψ := by
  -- The parametrized intersections of `Ψ` are those of `Φ` read through `(λ, y) ↦ (λ, Φ λ y)`,
  -- and the derivative of `(λ, w) ↦ Ψ λ w` undoes that of `(λ, y) ↦ Φ λ y` in the parameter
  -- direction, which exchanges the two transversality conditions.
  intro b a z hz
  have htr := h ((mem_parametrizedPairSlice_neg_iff hX₀ hX₁ hf₀ hf₁ hΦΨ).1 hz)
  simp only [hΦΨ] at htr
  rw [← hX₁.stableSet_eq_unstableSet_neg hf₁, ← hX₀.unstableSet_eq_stableSet_neg hf₀]
  refine Submodule.map_top_prod_sup_eq_top_of_map_top_prod_sup_eq_top (fun μ v ↦ ?_) htr
  exact (hΨ z).mfderiv_uncurry_apply_mfderiv_uncurry_apply (hΦ _) hΨΦ (hΦΨ z.1 z.2) μ v

/-- *The index rises by at most one along a Morse–Smale family.* If the parametrized intersection
from {lean}`a` to {lean}`b` is nonempty, then the index of {lean}`b` for {lean}`f₁` is at most the
index of {lean}`a` for {lean}`f₀` plus one. -/
theorem manifoldMorseIndex_le_add_one (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) :
    manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 :=
  hX₀.manifoldMorseIndex_le_add_one_of_map_sup_eq_top hf₀ (F := uncurry Φ) hz.2.1 hz.2.2
    (h.map_sup_span_mtangentConeAt_eq_top hz)

/-- *The parametrized intersection is empty when the index rises by more than one.* -/
theorem parametrizedPairSlice_eq_empty (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 < manifoldMorseIndex 𝓘(ℝ, E') f₁ b) :
    hX₀.parametrizedPairSlice hX₁ Φ a b = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hz ↦ (h.manifoldMorseIndex_le_add_one hf₀ hz).not_gt hab

/-- *Rigid points of a Morse–Smale family are isolated.* If the index of {lean}`b` for {lean}`f₁` is
at least the index of {lean}`a` for {lean}`f₀` plus one, and
$`(\lambda, y) \mapsto \Phi(\lambda, y)` is differentiable at a point {lean}`z` of the parametrized
intersection from {lean}`a` to {lean}`b`, then {lean}`z` is not an accumulation point of that
intersection. -/
theorem not_accPt_parametrizedPairSlice (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ b)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z) :
    ¬AccPt z (Filter.principal (hX₀.parametrizedPairSlice hX₁ Φ a b)) := by
  intro hacc
  set D := hX₀.parametrizedPairSlice hX₁ Φ a b
  let d : ℝ × E →ₗ[ℝ] E' := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z).toLinearMap
  set W := (⊤ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set S := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ z.1 z.2))
  -- A nonzero tangent vector `v` of `D` at `z` lies in `ℝ × T W^u(a)` and is carried into
  -- `T W^s(b)`.
  obtain ⟨v, hv, hv0⟩ := mtangentConeAt_nonempty_of_properSpace (I := 𝓘(ℝ).prod 𝓘(ℝ, E)) hacc
  have hvW : v ∈ W := by
    have hD : D ⊆ univ ×ˢ hX₀.flow.unstableSet a := fun w hw ↦ ⟨trivial, hw.2.1⟩
    exact Submodule.mem_prod.2 ⟨trivial,
      Submodule.subset_span (mtangentConeAt_prod_subset (mtangentConeAt_mono hD z hv)).2⟩
  have hvS : d v ∈ S := by
    have hD : uncurry Φ '' D ⊆ hX₁.flow.stableSet b := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw.2.2
    exact Submodule.subset_span (mtangentConeAt_mono hD _
      (hΦ.hasMFDerivAt.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv))
  -- The derivative followed by the quotient by `T W^s(b)` is onto from `W`, by transversality, and
  -- the two spaces have the same dimension, so it is injective.
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (E' ⧸ S) := by
    have hle := h.manifoldMorseIndex_le_add_one hf₀ hz
    rw [hX₀.finrank_prod_span_mtangentConeAt_unstableSet hf₀ hz.2.1,
      hX₁.finrank_quotient_span_mtangentConeAt_stableSet hz.2.2]
    omega
  exact hv0 (Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq (d := d)
    (h.map_sup_span_mtangentConeAt_eq_top hz) hdim hvW hvS)

/-- *Rigid parametrized intersections are discrete.* For a Morse–Smale family with
$`(\lambda, y) \mapsto \Phi(\lambda, y)` differentiable at the points of the parametrized
intersection from {lean}`a` to {lean}`b`, if the index of {lean}`b` for {lean}`f₁` is at least the
index of {lean}`a` for {lean}`f₀` plus one, then this parametrized intersection is discrete. By
{name}`parametrizedPairSlice_eq_empty` it is empty unless the index rises by exactly one. -/
theorem isDiscrete_parametrizedPairSlice (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ∀ z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b,
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ b) :
    IsDiscrete (hX₀.parametrizedPairSlice hX₁ Φ a b) :=
  isDiscrete_iff_discreteTopology.2 <| discreteTopology_of_noAccPts fun z hz ↦
    h.not_accPt_parametrizedPairSlice hf₀ hind hz (hΦ z hz)

/-- *Rigid parametrized intersections are closed.* For a Morse–Smale family of Morse–Smale
pseudo-gradients, with $`(\lambda, y) \mapsto \Phi(\lambda, y)` continuous, if the index of
{lean}`q` for {lean}`f₁` is at least the index of {lean}`p` for {lean}`f₀` plus one, then the
parametrized intersection from {lean}`p` to {lean}`q` is closed. -/
theorem isClosed_parametrizedPairSlice (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hΦ : Continuous (uncurry Φ))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ q) :
    IsClosed (hX₀.parametrizedPairSlice hX₁ Φ p q) := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  -- A limit can break neither at the source nor at the target: either would make the index rise by
  -- more than one between its ends.
  obtain ⟨a, b, hz', hap, hbq⟩ :=
    exists_mem_parametrizedPairSlice_of_mem_closure h₀ h₁ hf₀ hf₁ hΦ hz
  have hba := h.manifoldMorseIndex_le_add_one hf₀ hz'
  obtain rfl : a = p := hap.resolve_right fun hlt ↦ by rcases hbq with rfl | hbq <;> omega
  obtain rfl : b = q := hbq.resolve_right fun hlt ↦ by omega
  exact hz'

/-- *Rigid parametrized intersections are finite.* For a Morse–Smale family of Morse–Smale
pseudo-gradients, with $`(\lambda, y) \mapsto \Phi(\lambda, y)` continuous and differentiable at the
points of the parametrized intersection from {lean}`p` to {lean}`q`, if the index of {lean}`q` for
{lean}`f₁` is at least the index of {lean}`p` for {lean}`f₀` plus one, then this parametrized
intersection is finite. For the transition maps of a family of continuations, these are the
trajectories of index $`-1` counted by the digon homotopy. -/
theorem finite_parametrizedPairSlice (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hΦc : Continuous (uncurry Φ))
    (hΦ : ∀ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q,
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Φ) z)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ q) :
    (hX₀.parametrizedPairSlice hX₁ Φ p q).Finite :=
  ((isCompact_Icc.prod isCompact_univ).of_isClosed_subset
    (h.isClosed_parametrizedPairSlice h₀ h₁ hf₀ hf₁ hΦc hind)
    fun _ hz ↦ ⟨hz.1, trivial⟩).finite (h.isDiscrete_parametrizedPairSlice hf₀ hΦ hind)

/-- *The ends of one-dimensional parametrized intersections are once broken.* Let the family be
Morse–Smale, {lean}`X₀` and {lean}`X₁` Morse–Smale, $`(\lambda, y) \mapsto \Phi(\lambda, y)`
continuous, and $`\operatorname{ind}(p) = \operatorname{ind}(q)`, for {lean}`f₀` at {lean}`p` and
{lean}`f₁` at {lean}`q`. Besides the parametrized intersection from {lean}`p` to {lean}`q` itself,
whose points with $`\lambda = 0` or $`\lambda = 1` lie on its edges, its closure meets only

* the parametrized intersections from {lean}`a` to {lean}`q`, for the points {lean}`a` with
  $`\operatorname{ind}(a) + 1 = \operatorname{ind}(q)` reached by a trajectory of {lean}`X₀` from
  {lean}`p`, and
* the parametrized intersections from {lean}`p` to $`b`, for the points $`b` with
  $`\operatorname{ind}(b) = \operatorname{ind}(p) + 1` from which a trajectory of {lean}`X₁` runs to
  {lean}`q`.

For the transition maps of a family of continuations, these are the digon trajectories broken at
the source and at the target. -/
theorem closure_parametrizedPairSlice_subset (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hΦ : Continuous (uncurry Φ))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ q) :
    closure (hX₀.parametrizedPairSlice hX₁ Φ p q) ⊆
      hX₀.parametrizedPairSlice hX₁ Φ p q ∪
        (⋃ a ∈ {a | manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E') f₁ q ∧
            (hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a).Nonempty},
          hX₀.parametrizedPairSlice hX₁ Φ a q) ∪
        (⋃ b ∈ {b | manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ∧
            (hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q).Nonempty},
          hX₀.parametrizedPairSlice hX₁ Φ p b) := by
  intro z hz
  obtain ⟨a, b, hz', hap, hbq⟩ :=
    exists_mem_parametrizedPairSlice_of_mem_closure h₀ h₁ hf₀ hf₁ hΦ hz
  have hba := h.manifoldMorseIndex_le_add_one hf₀ hz'
  obtain ⟨hzu, hzs⟩ := mem_closure_of_mem_closure_parametrizedPairSlice hΦ hz
  simp only [mem_union, mem_iUnion₂, mem_ofPred_eq, exists_prop]
  -- At most one end breaks, since the index can only drop at the source and rise at the target,
  -- and it rises by at most one along the family.
  rcases hap with rfl | hap
  · rcases hbq with rfl | hbq
    · exact Or.inl (Or.inl hz')
    · have hbq' : b ≠ q := by rintro rfl; omega
      refine Or.inr ⟨b, ⟨by omega, ?_⟩, hz'⟩
      exact h₁.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet
        hf₁ hbq' (by omega) ⟨_, hzs, hz'.2.2⟩
  · rcases hbq with rfl | hbq
    · have hap' : a ≠ p := by rintro rfl; omega
      refine Or.inl (Or.inr ⟨a, ⟨by omega, ?_⟩, hz'⟩)
      exact h₀.nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet
        hf₀ hap' (by omega) ⟨z.2, hzu, hz'.2.1⟩
    · omega

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
