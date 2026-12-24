/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space
public import TauCeti.Geometry.Manifold.Morse.Stable.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.DimensionZero
import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.Geometry.Manifold.TangentCone.Preimage
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation trajectories along a transverse map or homotopy form a manifold

Let $`f_0` be a Morse function on a compact boundaryless manifold $`M` and $`f_1` a smooth function
on a compact boundaryless manifold $`M'`, with adapted pseudo-gradients $`X_0` and $`X_1`, and let
$`\varphi : M \to M'` be a map. The continuation trajectories along $`\varphi` from a critical point
$`a` of $`f_0` to a critical point $`b` of $`f_1` are the points of
$`W^u_{X_0}(a) \cap \varphi^{-1} W^s_{X_1}(b)`; they are the unbroken part of the continuation
spaces ({name}`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`), and their counts are the
coefficients of the direct map $`\varphi_*` of Morse homology.

The map $`\varphi` is *Morse–Smale* for the pair $`(X_0, X_1)`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`) when, at every such point $`y`, the
derivative of $`\varphi` carries the tangent space of $`W^u_{X_0}(a)` onto a subspace which,
together with the tangent space of $`W^s_{X_1}(b)` at $`\varphi y`, spans the tangent space of
$`M'`. For $`M' = M` and $`\varphi` the identity this is the Morse–Smale condition for the pair
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_id_iff`), and for a diffeomorphism
$`\sigma` it is the Morse–Smale condition for the pair $`(X_0, \sigma^* X_1)` on $`M`
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_diffeomorph_iff`). Out of a manifold
modelled on a zero-dimensional space, $`\varphi` is Morse–Smale exactly when it sends every point
into the stable manifold of a critical point of index $`0`
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_iff_of_subsingleton`), as a map onto
critical points of index $`0` does
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints`).

For a Morse–Smale map of class $`C^1`, the following hold:

* *Slice charts.* Near each of its points $`y`, $`W^u_{X_0}(a) \cap \varphi^{-1} W^s_{X_1}(b)` is
  flattened by a chart of the maximal $`C^1` atlas of $`M` onto the subspace of the tangent vectors
  of $`W^u_{X_0}(a)` that the derivative of $`\varphi` carries into the tangent space of
  $`W^s_{X_1}(b)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_isSliceChart_unstableSet_inter_preimage_stableSet)}`IsMorseSmaleMap.exists_isSliceChart_unstableSet_inter_preimage_stableSet`).
  This is the cut of a flattened set by the transverse preimage of a flattened set
  ({name}`TauCeti.exists_isSliceChart_inter_preimage_of_map_sup_eq_top`), applied to the slice
  charts of $`W^u_{X_0}(a)` and of $`W^s_{X_1}(b)`.
* *Dimension.* That subspace is the tangent space of the intersection
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.span_mtangentConeAt_unstableSet_inter_preimage_stableSet)}`IsMorseSmaleMap.span_mtangentConeAt_unstableSet_inter_preimage_stableSet`,
  an instance of {name}`TauCeti.span_mtangentConeAt_inter_preimage_of_map_sup_eq_top`), of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex)}`finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex`),
  so the intersection is a $`C^1` manifold of that dimension
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_unstableSet_inter_preimage_stableSet_isManifold)}`IsMorseSmaleMap.exists_unstableSet_inter_preimage_stableSet_isManifold`).
  In particular it is empty unless $`\operatorname{ind}(b) \le \operatorname{ind}(a)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.manifoldMorseIndex_le)}`IsMorseSmaleMap.manifoldMorseIndex_le`);
  this part needs no smoothness of $`\varphi`.
* *The interior of the continuation spaces.* The unbroken configurations of the continuation space
  $`N(p, r)` along $`\varphi` form a topological manifold modelled on $`\mathbb{R}^d`,
  $`d = \operatorname{ind}(p) - \operatorname{ind}(r)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary)}`IsMorseSmaleMap.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary`).
  These are the charts on the interiors of the spaces of a continuation chain system which
  {name (scope := "TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem")}`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`
  asks for.

These are the analogues, for a map $`\varphi`, of the statements for a single pair, the case of the
identity
({name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.exists_unstableSet_inter_stableSet_isManifold)}`IsMorseSmalePair.exists_unstableSet_inter_stableSet_isManifold`),
and for a one-parameter family of pairs, the case of the family
$`(\lambda, y) \mapsto \Phi(\lambda, y)`
({name (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold)}`IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold`).

The same holds one dimension up along a homotopy. A family $`\Psi : \mathbb{R} \to M \to M'` is
*Morse–Smale* ({forward}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`) when at each
$`(\lambda, y)` with $`0 < \lambda < 1`, $`y \in W^u_{X_0}(a)` and
$`\Psi(\lambda, y) \in W^s_{X_1}(b)`, the derivative of $`(\lambda, y) \mapsto \Psi(\lambda, y)`
carries $`\mathbb{R} \times T_y W^u_{X_0}(a)` onto a subspace which, with the tangent space of
$`W^s_{X_1}(b)`, spans the tangent space of $`M'`. For such a family of class $`C^1`:

* *Index bound.* There are no such $`(\lambda, y)` unless
  $`\operatorname{ind}(b) \le \operatorname{ind}(a) + 1`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.manifoldMorseIndex_le_add_one)}`IsParametrizedMorseSmaleMap.manifoldMorseIndex_le_add_one`).
* *Dimension.* The pairs $`(\lambda, y)` with $`0 < \lambda < 1`, $`y \in W^u_{X_0}(a)` and
  $`\Psi(\lambda, y) \in W^s_{X_1}(b)` form a $`C^1` manifold of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b) + 1`, one more than along a single map
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.exists_Ioo_prod_unstableSet_inter_preimage_stableSet_isManifold)}`IsParametrizedMorseSmaleMap.exists_Ioo_prod_unstableSet_inter_preimage_stableSet_isManifold`):
  they are the transverse cut of $`\mathbb{R} \times W^u_{X_0}(a)` by the preimage of
  $`W^s_{X_1}(b)`, flattened by the charts of
  {name (full := TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet_of_map_sup_eq_top)}`exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet_of_map_sup_eq_top`.
* *The interior of the parametrized spaces.* If $`\Psi` agrees on $`[0, 1] \times M` with a homotopy
  $`\Phi`, the unbroken interior of the parametrized space from $`p` to $`r` along $`\Phi`
  ({name}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`), its configurations with
  parameter in $`(0, 1)` and neither half-trajectory broken, is a copy of these pairs
  ({name (full := TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry)}`exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry`),
  hence a topological manifold modelled on $`\mathbb{R}^d`,
  $`d = \operatorname{ind}(p) - \operatorname{ind}(r) + 1`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary)}`IsParametrizedMorseSmaleMap.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary`).
  These are the charts on the interiors of the spaces of a parametrized chain system which
  {name (scope := "TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem")}`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`
  asks for.

The parameter is read in $`\mathbb{R}`, through a family $`\Psi` defined on all of
$`\mathbb{R} \times M`, so that the transversality condition and the class $`C^1` are those of a map
between boundaryless manifolds, as for one-parameter families of pairs.

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap)}`IsMorseSmaleMap`: the
  Morse–Smale condition for a map, with
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_iff)}`isMorseSmaleMap_iff`, the
  case of the identity
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_id_iff)}`isMorseSmaleMap_id_iff`
  and of a diffeomorphism
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_diffeomorph_iff)}`isMorseSmaleMap_diffeomorph_iff`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_iff_of_subsingleton)}`isMorseSmaleMap_iff_of_subsingleton`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints)}`isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints`:
  maps out of a zero-dimensional manifold.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_isSliceChart_unstableSet_inter_preimage_stableSet)}`IsMorseSmaleMap.exists_isSliceChart_unstableSet_inter_preimage_stableSet`:
  slice charts.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.span_mtangentConeAt_unstableSet_inter_preimage_stableSet)}`IsMorseSmaleMap.span_mtangentConeAt_unstableSet_inter_preimage_stableSet`
  and, in the same namespace,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex)}`finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex`:
  the tangent space and its dimension $`\operatorname{ind}(a) - \operatorname{ind}(b)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_unstableSet_inter_preimage_stableSet_isManifold)}`IsMorseSmaleMap.exists_unstableSet_inter_preimage_stableSet_isManifold`:
  the intersection is a $`C^1` manifold.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.manifoldMorseIndex_le)}`IsMorseSmaleMap.manifoldMorseIndex_le`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.unstableSet_inter_preimage_stableSet_eq_empty)}`IsMorseSmaleMap.unstableSet_inter_preimage_stableSet_eq_empty`:
  the index cannot increase.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary)}`IsMorseSmaleMap.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary`:
  the unbroken configurations of a continuation space along $`\varphi` form a manifold of dimension
  $`\operatorname{ind}(p) - \operatorname{ind}(r)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap)}`IsParametrizedMorseSmaleMap`:
  the Morse–Smale condition for a homotopy, with
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isParametrizedMorseSmaleMap_iff)}`isParametrizedMorseSmaleMap_iff`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.isParametrizedMorseSmaleMap)}`IsParametrizedMorseSmalePair.isParametrizedMorseSmaleMap`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.isParametrizedMorseSmalePair)}`IsParametrizedMorseSmaleMap.isParametrizedMorseSmalePair`:
  a Morse–Smale family of pairs is a Morse–Smale homotopy, and conversely when the ends are
  Morse–Smale maps.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges.isMorseSmaleMap)}`HasTransverseEdges.isMorseSmaleMap`:
  the edges of a family with transverse edges are Morse–Smale maps.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.manifoldMorseIndex_le_add_one)}`IsParametrizedMorseSmaleMap.manifoldMorseIndex_le_add_one`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.Ioo_prod_unstableSet_inter_preimage_stableSet_eq_empty)}`IsParametrizedMorseSmaleMap.Ioo_prod_unstableSet_inter_preimage_stableSet_eq_empty`:
  the index rises by at most one.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.exists_Ioo_prod_unstableSet_inter_preimage_stableSet_isManifold)}`IsParametrizedMorseSmaleMap.exists_Ioo_prod_unstableSet_inter_preimage_stableSet_isManifold`:
  the parametrized intersection is a $`C^1` manifold of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b) + 1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary)}`IsParametrizedMorseSmaleMap.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary`:
  the unbroken configurations of a parametrized space form a manifold of dimension
  $`\operatorname{ind}(p) - \operatorname{ind}(r) + 1`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories along a map and along a homotopy, the direct maps and the chain
  homotopies between them).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the transversality of continuation maps and the dimension
  $`\operatorname{ind}(p) - \operatorname{ind}(q)` of their moduli spaces) and §4.2 (the
  transversality of a homotopy of continuations, one dimension up).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6, _Transversality_ (preimages of embedded submanifolds under
  transverse maps).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {φ : M → M'} {a y : M} {b : M'}

namespace IsAdaptedPseudoGradient

/-- *The Morse–Smale condition for a map* $`\varphi : M \to M'` and pseudo-gradients {lean}`X₀` on
{lean}`M` and {lean}`X₁` on {lean}`M'`: at each point $`y` of the unstable manifold of a point $`a`
for {lean}`X₀` that {lean}`φ` sends into the stable manifold of a point $`b` for {lean}`X₁`, the
derivative of {lean}`φ` carries the tangent space of $`W^u_{X_0}(a)` onto a subspace which, together
with the tangent space of $`W^s_{X_1}(b)` at $`\varphi y`, spans the tangent space of {lean}`M'`.
The restriction of {lean}`φ` to $`W^u_{X_0}(a)` is then transverse to $`W^s_{X_1}(b)`. The condition
only concerns critical points $`a` of {lean}`f₀` and $`b` of {lean}`f₁`, since the other unstable
and stable manifolds are empty. -/
def IsMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (φ : M → M') : Prop :=
  ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃y : M⦄, y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b →
    ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E') ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y)) = ⊤

/-- The unfolding of {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`. -/
theorem isMorseSmaleMap_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsMorseSmaleMap hX₀ hX₁ φ ↔
      ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃y : M⦄, y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b →
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E') ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y)) = ⊤ :=
  Iff.rfl

/-- *The identity is Morse–Smale exactly for a Morse–Smale pair.* For pseudo-gradients {lean}`X₀`
and {lean}`X₁` on the same manifold, the identity of {lean}`M` is a Morse–Smale map for
$`(X_0, X_1)` exactly when $`(X_0, X_1)` is a Morse–Smale pair. -/
@[simp]
theorem isMorseSmaleMap_id_iff {f₁ : M → ℝ} {X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsMorseSmaleMap hX₀ hX₁ id ↔ IsMorseSmalePair hX₀ hX₁ := by
  rw [isMorseSmaleMap_iff, isMorseSmalePair_iff]
  refine forall₃_congr fun a b y ↦ imp_congr_right fun _ ↦ ?_
  -- The derivative of the identity is the identity, which maps the tangent space of `W^u(a)` to
  -- itself.
  have hmap : ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) y).toLinearMap : E →ₗ[ℝ] E) : Submodule ℝ E) =
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) := by
    have hid : ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) y).toLinearMap : E →ₗ[ℝ] E) =
        (LinearMap.id : E →ₗ[ℝ] E) := by
      simp only [mfderiv_id]
      -- The identity of the tangent space at `y`, which is `E`, coerced to a linear map.
      rfl
    rw [hid]
    exact Submodule.map_id _
  -- The remaining differences, `id y` for `y` and `id ⁻¹' s` for `s`, are by unfolding `id`.
  exact Iff.of_eq (congrArg
    (· ⊔ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤) hmap)

/-- *A diffeomorphism is Morse–Smale exactly when the pulled-back pair is.* For a diffeomorphism
$`\sigma : M \to N` and pseudo-gradients {lean}`X₀` on {lean}`M` and {lean}`Y` on {lean}`N`, the map
{lean}`σ` is Morse–Smale for $`(X_0, Y)` exactly when $`(X_0, \sigma^* Y)` is a Morse–Smale pair on
{lean}`M`: the stable manifolds of $`\sigma^* Y` are the preimages under {lean}`σ` of those of
{lean}`Y`, and the differential of {lean}`σ` is invertible. -/
theorem isMorseSmaleMap_diffeomorph_iff {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N] {g : N → ℝ}
    {Y : (x : N) → TangentSpace 𝓘(ℝ, E) x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    (hY : IsAdaptedPseudoGradient g Y) (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) :
    IsMorseSmaleMap hX₀ hY σ ↔ IsMorseSmalePair hX₀ (hY.mpullback σ) := by
  rw [isMorseSmaleMap_iff, isMorseSmalePair_mpullback_iff hY]
  exact forall₃_congr fun a b y ↦ imp_congr_right fun _ ↦
    σ.map_span_mtangentConeAt_sup_eq_top_iff (by simp) _ _ y

section Subsingleton

variable [Subsingleton E]

/-- *Morse–Smale maps out of a zero-dimensional manifold.* Let {lean}`M` be modelled on a
zero-dimensional space, {lean}`X₀` a pseudo-gradient on {lean}`M` adapted to {lean}`f₀` and
{lean}`X₁` one on {lean}`M'` adapted to {lean}`f₁`. A map $`\varphi : M \to M'` is Morse–Smale for
$`(X_0, X_1)` exactly when every critical point $`b` of {lean}`f₁` whose stable manifold contains a
point $`\varphi y` has index $`0`: since the tangent spaces of {lean}`M` are zero, transversality
asks the tangent space of $`W^s_{X_1}(b)`, of dimension $`n - \operatorname{ind}(b)`, to be all of
the tangent space of {lean}`M'`. -/
theorem isMorseSmaleMap_iff_of_subsingleton (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) :
    IsMorseSmaleMap hX₀ hX₁ φ ↔
      ∀ (y : M) (b : M'), φ y ∈ hX₁.flow.stableSet b → manifoldMorseIndex 𝓘(ℝ, E') f₁ b = 0 := by
  -- The tangent space of `W^s_{X₁}(b)` at `φ y` is everything exactly when `ind b = 0`.
  have hspan {y : M} {b : M'} (hy : φ y ∈ hX₁.flow.stableSet b) :
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y)) = ⊤ ↔
        manifoldMorseIndex 𝓘(ℝ, E') f₁ b = 0 := by
    have hn := hX₁.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hy
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq (by omega)⟩
    rw [h, finrank_top] at hn
    -- The tangent space of `M'` at `φ y` is the model space `E'`.
    change Module.finrank ℝ E' + _ = Module.finrank ℝ E' at hn
    omega
  rw [isMorseSmaleMap_iff]
  refine ⟨fun h y b hy ↦ (hspan hy).1 (top_unique ?_), fun h a b y hy ↦ ?_⟩
  · rw [← h ⟨(hX₀.unstableSet_flow_of_subsingleton y).symm ▸ mem_singleton y, hy⟩]
    refine sup_le (fun z hz ↦ ?_) le_rfl
    -- The image of the zero tangent space of `M` is zero.
    obtain ⟨v, -, rfl⟩ := Submodule.mem_map.1 hz
    rw [show v = 0 from Subsingleton.elim (α := E) v 0]
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).map_zero ▸ zero_mem _
  · rw [(hspan hy.2).2 (h y b hy.2), sup_top_eq]

/-- *The inclusion of minima is Morse–Smale.* Let {lean}`M` be modelled on a zero-dimensional space.
A map $`\varphi : M \to M'` sending every point to a critical point of index $`0` of {lean}`f₁`,
such as the inclusion of a minimum of {lean}`f₁`, is Morse–Smale for every pseudo-gradient
{lean}`X₀` on {lean}`M` and every pseudo-gradient {lean}`X₁` adapted to {lean}`f₁`: a critical point
lies only on its own stable manifold. -/
theorem isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hφ : ∀ y, φ y ∈ criticalPoints 𝓘(ℝ, E') f₁)
    (hind : ∀ y, manifoldMorseIndex 𝓘(ℝ, E') f₁ (φ y) = 0) : IsMorseSmaleMap hX₀ hX₁ φ :=
  (isMorseSmaleMap_iff_of_subsingleton hX₀ hX₁).2 fun y _ hy ↦
    hX₁.eq_of_mem_stableSet_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 (hφ y)) hy ▸ hind y

end Subsingleton

namespace IsMorseSmaleMap

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- The subspace of the tangent vectors of $`W^u_{X_0}(a)` at {lean}`y` that the derivative of
{lean}`φ` carries into the tangent space of $`W^s_{X_1}(b)` has dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b)` at a point where {lean}`φ` is transverse: it is the
kernel of the onto map from the tangent space of $`W^u_{X_0}(a)`, of dimension
$`\operatorname{ind}(a)`, to the quotient by the tangent space of $`W^s_{X_1}(b)`, of dimension
$`\operatorname{ind}(b)`. -/
private theorem finrank_inf_comap_add_manifoldMorseIndex (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    Module.finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y))).comap
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E')) +
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  have hrn := Submodule.finrank_inf_comap_add_finrank_quotient_of_map_sup_eq_top
    (W := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)) (h hy)
  rwa [hX₁.finrank_quotient_span_mtangentConeAt_stableSet hy.2,
    hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hy.1] at hrn

/-- *The index does not increase along a Morse–Smale map.* If $`W^u_{X_0}(a)` meets
$`\varphi^{-1} W^s_{X_1}(b)`, then the index of {lean}`b` for {lean}`f₁` is at most the index of
{lean}`a` for {lean}`f₀`. -/
theorem manifoldMorseIndex_le (h : IsMorseSmaleMap hX₀ hX₁ φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hne : (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b).Nonempty) :
    manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  obtain ⟨y, hy⟩ := hne
  have := h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy
  omega

/-- For a Morse–Smale map {lean}`φ`, $`W^u_{X_0}(a)` and $`\varphi^{-1} W^s_{X_1}(b)` are disjoint
when the index of {lean}`a` for {lean}`f₀` is smaller than the index of {lean}`b` for {lean}`f₁`. -/
theorem unstableSet_inter_preimage_stableSet_eq_empty (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E') f₁ b) :
    hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hne ↦ (h.manifoldMorseIndex_le hf₀ hne).not_gt hab

/-- *Slice charts of the intersection.* For a Morse–Smale map {lean}`φ` of class $`C^1`, near each
point {lean}`y` of $`W^u_{X_0}(a) \cap \varphi^{-1} W^s_{X_1}(b)` a chart of the maximal $`C^1`
atlas of {lean}`M` flattens this intersection onto the subspace of the tangent vectors of
$`W^u_{X_0}(a)` at {lean}`y` that the derivative of {lean}`φ` carries into the tangent space of
$`W^s_{X_1}(b)` at {lean}`φ y`.

The intersection is the transverse cut of $`W^u_{X_0}(a)` by the zero set of the normal coordinates
of $`W^s_{X_1}(b)` along {lean}`φ`. -/
theorem exists_isSliceChart_unstableSet_inter_preimage_stableSet (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
      IsSliceChart q ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y))).comap
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E) : Set E)
        (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) := by
  obtain ⟨hyu, hys⟩ := hy
  obtain ⟨L₁, q₁, -, hyq₁, hq₁, hs₁⟩ :=
    hX₀.exists_isSliceChart_unstableSet hf₀ (hX₀.mfderiv_eq_zero_of_mem_unstableSet hyu) hyu
  obtain ⟨L₂, ψ, -, hyψ, hψ, hs₂⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hys) hys
  exact exists_isSliceChart_inter_preimage_of_map_sup_eq_top le_rfl hφ
    (IsManifold.maximalAtlas_subset_of_le (by simp) hq₁) hs₁ hyq₁
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) hs₂ hyψ hys (h ⟨hyu, hys⟩)

/-- *The tangent space of the intersection.* For a Morse–Smale map {lean}`φ` of class $`C^1`, at
each point {lean}`y` of $`W^u_{X_0}(a) \cap \varphi^{-1} W^s_{X_1}(b)` the tangent cone of the
intersection spans the subspace of the tangent vectors of $`W^u_{X_0}(a)` that the derivative of
{lean}`φ` carries into the tangent space of $`W^s_{X_1}(b)`. -/
theorem span_mtangentConeAt_unstableSet_inter_preimage_stableSet (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y))).comap
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') := by
  obtain ⟨hyu, hys⟩ := hy
  obtain ⟨L₁, q₁, -, hyq₁, hq₁, hs₁⟩ :=
    hX₀.exists_isSliceChart_unstableSet hf₀ (hX₀.mfderiv_eq_zero_of_mem_unstableSet hyu) hyu
  obtain ⟨L₂, ψ, -, hyψ, hψ, hs₂⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hys) hys
  exact span_mtangentConeAt_inter_preimage_of_map_sup_eq_top le_rfl hφ
    (IsManifold.maximalAtlas_subset_of_le (by simp) hq₁) hs₁ hyq₁ hyu
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) hs₂ hyψ hys (h ⟨hyu, hys⟩)

/-- *The intersection has dimension the index difference.* For a Morse–Smale map {lean}`φ` of class
$`C^1`, the tangent space of $`W^u_{X_0}(a) \cap \varphi^{-1} W^s_{X_1}(b)` at each of its points
has dimension $`\operatorname{ind}(a) - \operatorname{ind}(b)`, the indices being taken for
{lean}`f₀` and {lean}`f₁`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    Module.finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) y)) +
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  rw [h.span_mtangentConeAt_unstableSet_inter_preimage_stableSet hf₀ hφ hy]
  exact h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy

/-- *The intersection is a manifold.* For a Morse–Smale map {lean}`φ` of class $`C^1`, if
$`W^u_{X_0}(a)` meets $`\varphi^{-1} W^s_{X_1}(b)`, then their intersection carries a $`C^1`
manifold structure, modelled on a subspace of dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b)`, with its subspace topology and a $`C^1` inclusion
into {lean}`M`. -/
theorem exists_unstableSet_inter_preimage_stableSet_isManifold (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hne : (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b).Nonempty) :
    ∃ L : Submodule ℝ E,
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a ∧
      ∃ C : ChartedSpace L ↥(hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b), letI := C
        IsManifold 𝓘(ℝ, L) 1 ↥(hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) 1
          (Subtype.val : ↥(hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) → M) := by
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨_, h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy₀,
    exists_isManifold_of_finrankSubspaceCharts fun y hy ↦ ?_⟩
  obtain ⟨q, hyq, hq, hs⟩ := h.exists_isSliceChart_unstableSet_inter_preimage_stableSet hf₀ hφ hy
  refine ⟨q, _, hyq, fun w hw ↦ contMDiffAt_of_mem_maximalAtlas hq hw,
    fun w hw ↦ contMDiffAt_symm_of_mem_maximalAtlas hq hw, fun w hw ↦ hs.mem_iff hw, ?_⟩
  have h₀ := h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy₀
  have h₁ := h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy
  omega

/-- *The unbroken continuation trajectories along a Morse–Smale map form a manifold.* Let {lean}`φ`
be a Morse–Smale map of class $`C^1` for the pseudo-gradients {lean}`X₀` and {lean}`X₁`. Then the
interior of the continuation space $`N(p, r)` along {lean}`φ`, its unbroken configurations, is a
topological manifold modelled on $`\mathbb{R}^d`,
$`d + \operatorname{ind}(r) = \operatorname{ind}(p)`: it is a copy of
$`W^u_{X_0}(p) \cap \varphi^{-1} W^s_{X_1}(r)`. When
$`\operatorname{ind}(p) < \operatorname{ind}(r)` it is empty, and every {lean}`d` serves. -/
theorem nonempty_chartedSpace_compl_morseContinuationSpaceBoundary {φ : C(M, M')}
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {ι : Type*}
    (c₀ c₁ : ι → ℝ) {p : M} {r : M'} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ p) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ) := by
  obtain ⟨Φ, -⟩ := exists_homeomorph_compl_morseContinuationSpaceBoundary (hX₀ := hX₀) (φ := φ)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) p r
  by_cases hne : (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r).Nonempty
  · obtain ⟨L, hL, C, -⟩ := h.exists_unstableSet_inter_preimage_stableSet_isManifold hf₀ hφ hne
    have hdL : Module.finrank ℝ L = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      have := hd (h.manifoldMorseIndex_le hf₀ hne)
      omega
    -- Change the model of the intersection from `L` to `ℝᵈ`, and carry its charts to the unbroken
    -- configurations.
    let := C
    let := ChartedSpace.ofFinrankEq (𝕜 := ℝ)
      ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) hdL
    exact ⟨Φ.symm.chartedSpace⟩
  · -- Without continuation trajectories from `p` to `r`, every configuration is broken.
    have : IsEmpty ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) :=
      ⟨fun w ↦ hne ⟨w, w.property⟩⟩
    have : IsEmpty ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ := Φ.isEmpty
    exact ⟨ChartedSpace.empty _ _⟩

end IsMorseSmaleMap

/-! ### Along a homotopy -/

section Homotopy

open unitInterval

variable {Ψ : ℝ → M → M'} {z : ℝ × M}

/-- *The Morse–Smale condition for a homotopy* $`\Psi : \mathbb{R} \to M \to M'` and
pseudo-gradients {lean}`X₀` on {lean}`M` and {lean}`X₁` on {lean}`M'`: at each point
$`z = (\lambda, y)` with $`0 < \lambda < 1`, $`y` in the unstable manifold of a point $`a` for
{lean}`X₀` and $`\Psi(\lambda, y)` in the stable manifold of a point $`b` for {lean}`X₁`, the
derivative of $`(\lambda, y) \mapsto \Psi(\lambda, y)` carries $`\mathbb{R} \times T_y W^u_{X_0}(a)`
onto a subspace which, together with the tangent space of $`W^s_{X_1}(b)` at $`\Psi(\lambda, y)`,
spans the tangent space of {lean}`M'`. The restriction of $`(\lambda, y) \mapsto \Psi(\lambda, y)`
to $`(0, 1) \times W^u_{X_0}(a)` is then transverse to $`W^s_{X_1}(b)`. The single maps
$`\Psi(\lambda)` need not be Morse–Smale, since the parameter direction contributes. -/
def IsParametrizedMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Ψ : ℝ → M → M') : Prop :=
  ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃z : ℝ × M⦄,
    z ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b →
      (((⊤ : Submodule ℝ ℝ).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) z).toLinearMap :
          Submodule ℝ E') ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Ψ z.1 z.2)) = ⊤

/-- The unfolding of {name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`. -/
theorem isParametrizedMorseSmaleMap_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ ↔
      ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃z : ℝ × M⦄,
        z ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b →
          (((⊤ : Submodule ℝ ℝ).prod
              (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
                (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) z).toLinearMap :
              Submodule ℝ E') ⊔
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Ψ z.1 z.2)) = ⊤ :=
  Iff.rfl

/-- *A Morse–Smale family of pairs is a Morse–Smale homotopy.* The family is transverse at the
parameters $`0 \le \lambda \le 1`, the homotopy only at $`0 < \lambda < 1`. -/
theorem IsParametrizedMorseSmalePair.isParametrizedMorseSmaleMap
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Ψ) : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ :=
  fun _ _ _ hz ↦ h.map_sup_span_mtangentConeAt_eq_top
    (mem_parametrizedPairSlice.2 ⟨Ioo_subset_Icc_self hz.1.1, hz.1.2, hz.2⟩)

/-- *The edges of a family with transverse edges are Morse–Smale maps.* If {lean}`Ψ` has transverse
edges and $`(\lambda, y) \mapsto \Psi(\lambda, y)` is differentiable over the edge $`\lambda = l`,
for $`l = 0` or $`l = 1`, then {lean}`Ψ l` is a Morse–Smale map: on the vectors $`(0, v)` the
derivative of $`(\lambda, y) \mapsto \Psi(\lambda, y)` is that of {lean}`Ψ l`. -/
theorem HasTransverseEdges.isMorseSmaleMap {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : HasTransverseEdges hX₀ hX₁ Ψ) {l : ℝ}
    (hl : l = 0 ∨ l = 1)
    (hΨ : ∀ y, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) (l, y)) :
    IsMorseSmaleMap hX₀ hX₁ (Ψ l) := by
  intro a b y hy
  refine eq_top_iff.2 ((h.map_sup_span_mtangentConeAt_eq_top
    (mem_parametrizedPairSlice_of_edge hl hy) hl).symm.le.trans (sup_le_sup_right ?_ _))
  -- On the vectors `(0, v)` the derivative of `(λ, y) ↦ Ψ λ y` is that of `Ψ l`.
  rintro _ ⟨⟨μ, v⟩, hv, rfl⟩
  obtain rfl : μ = 0 := (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 hv).1
  exact ⟨v, (Submodule.mem_prod.1 hv).2, ((hΨ y).mfderiv_uncurry_apply_zero_mk v).symm⟩

namespace IsParametrizedMorseSmaleMap

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- *A Morse–Smale homotopy with Morse–Smale ends is a Morse–Smale family of pairs.* If the ends
{lean}`Ψ 0` and {lean}`Ψ 1` of a Morse–Smale homotopy are Morse–Smale maps and
$`(\lambda, y) \mapsto \Psi(\lambda, y)` is differentiable at the parameters $`\lambda = 0` and
$`\lambda = 1`, then {lean}`Ψ` is transverse at all parameters $`0 \le \lambda \le 1`: at the ends,
the derivative of $`(\lambda, y) \mapsto \Psi(\lambda, y)` on the vectors $`(0, v)` is that of
$`\Psi(\lambda)`. -/
theorem isParametrizedMorseSmalePair (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ)
    (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0)) (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1))
    (hΨ : ∀ z : ℝ × M, z.1 = 0 ∨ z.1 = 1 →
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) z) :
    IsParametrizedMorseSmalePair hX₀ hX₁ Ψ := by
  refine isParametrizedMorseSmalePair_iff.2 ?_
  rintro a b ⟨l, y⟩ hz
  obtain ⟨hl, hya, hyb⟩ := mem_parametrizedPairSlice.1 hz
  by_cases hl' : l ∈ Ioo 0 1
  · exact h ⟨⟨hl', hya⟩, hyb⟩
  have he : l = 0 ∨ l = 1 := by
    by_contra hne
    exact hl' ⟨hl.1.lt_of_ne fun h ↦ hne (Or.inl h.symm), hl.2.lt_of_ne fun h ↦ hne (Or.inr h)⟩
  have hm : IsMorseSmaleMap hX₀ hX₁ (Ψ l) := by
    rcases he with rfl | rfl
    exacts [h0, h1]
  -- On the vectors `(0, v)` the derivative of `(λ, y) ↦ Ψ λ y` is that of `Ψ l`.
  refine eq_top_iff.2 ((hm ⟨hya, hyb⟩).symm.le.trans (sup_le_sup_right ?_ _))
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨(0, v), Submodule.mem_prod.2 ⟨Submodule.mem_top, hv⟩,
    (hΨ (l, y) he).mfderiv_uncurry_apply_zero_mk v⟩

/-- *The index rises by at most one along a Morse–Smale homotopy.* If some $`(\lambda, y)` with
$`0 < \lambda < 1` and $`y \in W^u_{X_0}(a)` has $`\Psi(\lambda, y) \in W^s_{X_1}(b)`, then the
index of {lean}`b` for {lean}`f₁` is at most one more than the index of {lean}`a` for {lean}`f₀`. -/
theorem manifoldMorseIndex_le_add_one (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hne : (Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b).Nonempty) :
    manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 := by
  obtain ⟨z, hz⟩ := hne
  exact hX₀.manifoldMorseIndex_le_add_one_of_map_sup_eq_top hf₀ (F := uncurry Ψ) hz.1.2 hz.2 (h hz)

/-- For a Morse–Smale homotopy {lean}`Ψ`, no $`(\lambda, y)` with $`0 < \lambda < 1` and
$`y \in W^u_{X_0}(a)` has $`\Psi(\lambda, y) \in W^s_{X_1}(b)` when the index of {lean}`b` for
{lean}`f₁` exceeds that of {lean}`a` for {lean}`f₀` by more than one. -/
theorem Ioo_prod_unstableSet_inter_preimage_stableSet_eq_empty
    (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 < manifoldMorseIndex 𝓘(ℝ, E') f₁ b) :
    Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hne ↦ (h.manifoldMorseIndex_le_add_one hf₀ hne).not_gt hab

/-- *The parametrized intersection along a Morse–Smale homotopy is a manifold.* For a Morse–Smale
homotopy {lean}`Ψ` with $`(\lambda, y) \mapsto \Psi(\lambda, y)` of class $`C^1`, the pairs
$`(\lambda, y)` with $`0 < \lambda < 1`, $`y \in W^u_{X_0}(a)` and
$`\Psi(\lambda, y) \in W^s_{X_1}(b)` form, if there are any, a $`C^1` manifold modelled on a
subspace of dimension $`\operatorname{ind}(a) - \operatorname{ind}(b) + 1`, with a $`C^1` inclusion
into $`\mathbb{R} \times M`. -/
theorem exists_Ioo_prod_unstableSet_inter_preimage_stableSet_isManifold
    (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
    (hne : (Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b).Nonempty) :
    ∃ L : Submodule ℝ (ℝ × E),
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E') f₁ b =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
      ∃ C : ChartedSpace L
          ↥(Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b), letI := C
        IsManifold 𝓘(ℝ, L) 1
          ↥(Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b) ∧
        ContMDiff 𝓘(ℝ, L) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (Subtype.val :
          ↥(Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet b) → ℝ × M) :=
  hX₀.exists_Ioo_prod_unstableSet_inter_preimage_stableSet_isManifold_of_map_sup_eq_top hf₀ hΨ
    (fun _ hz ↦ h hz) hne

/-- *The unbroken parametrized trajectories along a Morse–Smale homotopy form a manifold.* Let
$`\Phi : [0, 1] \times M \to M'` be a homotopy that agrees on $`[0, 1] \times M` with a Morse–Smale
homotopy {lean}`Ψ` of class $`C^1`. Then the interior of the parametrized space from {lean}`p` to
{lean}`r` along {lean}`Φ`, its configurations with parameter in $`(0, 1)` and with neither
half-trajectory broken, is a topological manifold modelled on $`\mathbb{R}^d`,
$`d + \operatorname{ind}(r) = \operatorname{ind}(p) + 1`: it is a copy of the pairs $`(\lambda, y)`
with $`0 < \lambda < 1`, $`y \in W^u_{X_0}(p)` and $`\Psi(\lambda, y) \in W^s_{X_1}(r)`. When
$`\operatorname{ind}(p) + 1 < \operatorname{ind}(r)` it is empty, and every {lean}`d` serves. -/
theorem nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary {Φ : C(I × M, M')}
    (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ) (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {ι : Type*} (c₀ c₁ : ι → ℝ) {p : M} {r : M'} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ) := by
  obtain ⟨Θ, -⟩ := exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry
    (hX₀ := hX₀) (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hΨΦ p r
  let S := Ioo 0 1 ×ˢ hX₀.flow.unstableSet p ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet r
  by_cases hne : S.Nonempty
  · obtain ⟨L, hL, C, -⟩ :=
      h.exists_Ioo_prod_unstableSet_inter_preimage_stableSet_isManifold hf₀ hΨ hne
    have hdL : Module.finrank ℝ L = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      have := hd (h.manifoldMorseIndex_le_add_one hf₀ hne)
      omega
    -- Change the model of the intersection from `L` to `ℝᵈ`, and carry its charts to the unbroken
    -- configurations.
    let := C
    let := ChartedSpace.ofFinrankEq (𝕜 := ℝ) ↥S hdL
    exact ⟨Θ.symm.chartedSpace⟩
  · -- Without parametrized trajectories from `p` to `r`, every configuration lies on the
    -- boundary.
    have : IsEmpty ↥S := ⟨fun w ↦ hne ⟨w, w.property⟩⟩
    have : IsEmpty ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ := Θ.isEmpty
    exact ⟨ChartedSpace.empty _ _⟩

end IsParametrizedMorseSmaleMap

end Homotopy

end IsAdaptedPseudoGradient

end TauCeti
