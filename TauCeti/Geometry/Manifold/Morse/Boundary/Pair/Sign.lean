/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
import TauCeti.Data.Set.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Signed counts for a Morse–Smale pair of pseudo-gradients

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them, and suppose that the pair $`(X_0, X_1)` is
Morse–Smale ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`). For a critical point $`p` of
$`f_0` and a critical point $`q` of $`f_1` of the same index, the intersection
$`W^u_{X_0}(p) \cap W^s_{X_1}(q)` is zero-dimensional, and finite when $`X_0` and $`X_1` are
moreover Morse–Smale. For a continuation from $`X_0` to $`X_1`, the coefficients of the mod-two
continuation map count the points of $`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))` for the
transition diffeomorphism $`\Phi` of the slab
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transition")}`TauCeti.IsContinuationField.eventually_morseContinuationCoeff_eq_ncard_inter_preimage`),
and $`\Phi^{-1} (W^s_{X_1}(q))` is the stable manifold of $`\Phi^{-1} q` for the pullback of $`X_1`
by $`\Phi`, a pseudo-gradient adapted to $`f_1 \circ \Phi`; that pullback is not constructed here.
This file counts the points of these intersections with signs, which is what a continuation map over
$`\mathbb{Z}` needs.

Fix Morse charts $`\varphi_p` at $`p`, in which $`X_0` is linear, and $`\varphi_q` at $`q`, in which
$`X_1` is linear, and orientations $`\operatorname{op}` and $`\operatorname{oq}` of their spaces
$`V_p` and $`V_q` of coordinates of negative weight; these are orientations of the unstable
manifolds of $`X_0` at $`p` and of $`X_1` at $`q`. At a point $`y` of
$`W^u_{X_0}(p) \cap W^s_{X_1}(q)`:

* the unstable frame $`F_p = \operatorname{unstableFrame}(\varphi_p, y) : V_p \to T_y M` of $`X_0`
  carries $`\operatorname{op}` to the tangent space of $`W^u_{X_0}(p)` at $`y`;
* the normal coordinates $`N_q = \operatorname{stableNormal}(\varphi_q, y) : T_y M \to V_q` of
  $`X_1` carry the normal space of $`W^s_{X_1}(q)` at $`y` onto $`V_q`, oriented by
  $`\operatorname{oq}`.

The *comparison map* $`N_q \circ F_p : V_p \to V_q`
({forward}`TauCeti.IsAdaptedPseudoGradient.pairComparison`) is an isomorphism when
$`\operatorname{ind}(p) = \operatorname{ind}(q)`
({forward}`TauCeti.IsAdaptedPseudoGradient.bijective_pairComparison`): the two manifolds are
transverse at $`y` and of complementary dimensions, so they meet only in $`0` at the level of
tangent spaces. The *sign* of $`y` ({forward}`TauCeti.IsAdaptedPseudoGradient.pairSign`), the sign
{name}`Orientation.linearMapSign` of the comparison map, is $`+1` if this isomorphism carries
$`\operatorname{op}` to $`\operatorname{oq}`, and $`-1` otherwise: $`y` counts positively when a
positive basis of $`T_y W^u_{X_0}(p)` projects to a positive basis of the normal space of
$`W^s_{X_1}(q)`. Unlike the signs of the trajectories counted by the Morse boundary
({name}`TauCeti.IsAdaptedPseudoGradient.trajectorySign`), there is no flow direction to split off,
since the intersection is not invariant under a flow. The *signed count*
{forward}`TauCeti.IsAdaptedPseudoGradient.signedPairCount` sums the signs over the intersection.

The signs have the expected properties:

* every point of the intersection has sign $`\pm1`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.pairSign_eq_one_or_eq_neg_one`), so the signed count
  reduces modulo two to the number of points
  ({forward}`TauCeti.IsAdaptedPseudoGradient.intCast_signedPairCount`);
* reversing either orientation reverses every sign
  ({forward}`TauCeti.IsAdaptedPseudoGradient.pairSign_neg_left`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.pairSign_neg_right`);
* the signs do not depend on the Morse charts, only on the orientations of the unstable manifolds
  which the charts induce ({forward}`TauCeti.IsAdaptedPseudoGradient.pairSign_map_negativeChange`);
* for the pair $`(X, X)` and the same chart and orientation at both ends, the critical point $`p`
  itself, the only point of $`W^u(p) \cap W^s(p)`, has sign $`1`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.pairSign_self`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.signedPairCount_self`).

Given orientation data $`\mathfrak{o}_0` and $`\mathfrak{o}_1`, the signed counts are the
coefficients ({forward}`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff`) of an $`R`-linear map
({forward}`TauCeti.IsAdaptedPseudoGradient.signedPairMap`) from the free $`R`-module on the critical
points of $`f_0` to that on the critical points of $`f_1`, for any ring $`R`. It preserves the Morse
index, is compatible with every change of coefficients along an additive map
({forward}`TauCeti.IsAdaptedPseudoGradient.mapRange_signedPairMap`), and reversing the orientations
at the critical points of sets $`S_0` and $`S_1` conjugates it by the involutions
{name}`Finsupp.signReversal` ({forward}`TauCeti.IsAdaptedPseudoGradient.signedPairMap_reverse`). For
a Morse–Smale pair of Morse–Smale pseudo-gradients its coefficients reduce modulo two to the numbers
of points of the intersections
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.intCast_signedPairCoeff`), and for the
pair $`(X, X)` with the same orientation data at both ends it is the identity
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedPairMap_self`). Whether it commutes
with the integral Morse boundaries is reduced to signed counts of broken configurations in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation`. In
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap` these counts are
shown to agree using the oriented ends of the one-dimensional intersections
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign`),
so the map commutes with the integral Morse boundaries
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedPairMap`).

## Main definitions

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairComparison)}`pairComparison`: the comparison
  map $`V_p \to V_q` at a point of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairSign)}`pairSign`: the sign of such a point.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedPairCount)}`signedPairCount`: the number
  of points of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` counted with signs.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedPairCoeff)}`signedPairCoeff`: the signed
  count, or $`0` unless $`\operatorname{ind}(p) = \operatorname{ind}(q)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedPairMap)}`signedPairMap`: the induced
  linear map between the free modules on the critical points.

## Main results

* {forward (full := TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison)}`surjective_pairComparison`:
  for a Morse–Smale pair the comparison map is onto at the points of
  $`W^u_{X_0}(p) \cap W^s_{X_1}(q)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.bijective_pairComparison)}`bijective_pairComparison`:
  the comparison map is an isomorphism at the points of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` when
  $`\operatorname{ind}(p) = \operatorname{ind}(q)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairSign_eq_one_or_eq_neg_one)}`pairSign_eq_one_or_eq_neg_one`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.intCast_signedPairCount)}`intCast_signedPairCount`:
  the signs are $`\pm1`, and the signed count reduces modulo two to the number of points.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.manifoldMorseIndex_eq_of_bijective_pairComparison)}`manifoldMorseIndex_eq_of_bijective_pairComparison`:
  where the comparison map is an isomorphism, the two critical points have the same index.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.exists_pairSign_eq_and_map_eq)}`exists_pairSign_eq_and_map_eq`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.pairSign_eq_of_map_eq)}`pairSign_eq_of_map_eq`:
  where the comparison map is an isomorphism, the sign is the unit by which it scales the target
  orientation; the second reads it off any linear equivalence agreeing with the comparison map.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairSign_neg_left)}`pairSign_neg_left`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.pairSign_neg_right)}`pairSign_neg_right`:
  reversing an orientation reverses the signs.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairSign_map_negativeChange)}`pairSign_map_negativeChange`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedPairCount_map_negativeChange)}`signedPairCount_map_negativeChange`:
  the signs and the signed count do not depend on the Morse charts.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.pairSign_self)}`pairSign_self`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedPairCount_self)}`signedPairCount_self`:
  for a single pseudo-gradient, a critical point counts once, with sign $`1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.mapRange_signedPairMap)}`mapRange_signedPairMap`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedPairMap_reverse)}`signedPairMap_reverse`:
  change of coefficients and of orientations.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.intCast_signedPairCoeff)}`IsMorseSmalePair.intCast_signedPairCoeff`:
  the mod-two reduction of the coefficients.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedPairMap_self)}`IsMorseSmale.signedPairMap_self`:
  for a single Morse–Smale pseudo-gradient, the map is the identity.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds and signed
  counts) and §4.1 (continuation maps and their coefficients over $`\mathbb{Z}`).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f f₀ f₁ : M → ℝ} {X X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The comparison map and the sign of a point -/

section Sign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁) {p q : M}
  (φp : MorseChart E f₀ p) (φq : MorseChart E f₁ q)

/-- The *comparison map* of a pair at a point {lean}`y`: it sends $`v` in the space of coordinates
of negative weight of the Morse chart {lean}`φp` of {lean}`f₀` to the normal coordinates of
$`W^s_{X_1}(q)`, read in the Morse chart {lean}`φq` of {lean}`f₁`, of the vector of the unstable
frame of $`W^u_{X_0}(p)` on $`v`. -/
noncomputable def pairComparison (y : M) :
    ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φq.weight i < 0} → ℝ) :=
  (hX₁.stableNormal φq y).comp (hX₀.unstableFrame φp y)

/-- The comparison map is the normal coordinates of the unstable frame. -/
@[simp]
theorem pairComparison_apply (y : M) (v : {i // φp.weight i < 0} → ℝ) :
    hX₀.pairComparison hX₁ φp φq y v = hX₁.stableNormal φq y (hX₀.unstableFrame φp y v) :=
  (rfl)

/-- The *sign of a point* {lean}`y` of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)`, for orientations
{lean}`op` and {lean}`oq` of the unstable manifolds of {lean}`X₀` at {lean}`p` and of {lean}`X₁` at
{lean}`q`, of the same dimension: the sign {name}`Orientation.linearMapSign` of the comparison map,
that is, $`1` when it is an isomorphism carrying {lean}`op` to {lean}`oq`, $`-1` when it is an
isomorphism reversing them, and $`0` when it is not an isomorphism. The last case does not happen on
the intersection when the pair is Morse–Smale, {lean}`f₀` is Morse and the pseudo-gradients are
linear in the charts ({forward}`TauCeti.IsAdaptedPseudoGradient.bijective_pairComparison`). -/
noncomputable def pairSign
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) (y : M) : ℤ :=
  op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
    (hX₀.pairComparison hX₁ φp φq y).toLinearMap

/-- The sign of a point is the sign of the comparison map, with the target orientation reindexed
by the index of the source. -/
theorem pairSign_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) (y : M) :
    hX₀.pairSign hX₁ φp φq op oq hpq y =
      op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
        (hX₀.pairComparison hX₁ φp φq y).toLinearMap :=
  (rfl)

/-- The number of points of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` counted with their signs. When
infinitely many points of the intersection have nonzero sign, this is the junk value $`0`. For a
Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions, the intersection is
finite ({name}`IsMorseSmalePair.finite_unstableSet_inter_stableSet`). -/
noncomputable def signedPairCount
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) : ℤ :=
  ∑ᶠ y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q, hX₀.pairSign hX₁ φp φq op oq hpq y

/-- The defining formula of the signed count. -/
theorem signedPairCount_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.signedPairCount hX₁ φp φq op oq hpq =
      ∑ᶠ y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q, hX₀.pairSign hX₁ φp φq op oq hpq y :=
  (rfl)

variable {hX₀ hX₁ φp φq}
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q}

open scoped Classical in
/-- Where the comparison map is an isomorphism, the sign compares the orientation it carries
{lean}`op` to with {lean}`oq`. -/
theorem pairSign_of_bijective {y : M} (h : Bijective (hX₀.pairComparison hX₁ φp φq y)) :
    hX₀.pairSign hX₁ φp φq op oq hpq y =
      if Orientation.map _ (LinearEquiv.ofBijective (hX₀.pairComparison hX₁ φp φq y).toLinearMap h)
          op = Orientation.reindex ℝ _ (finCongr hpq.symm) oq then 1 else -1 :=
  Orientation.linearMapSign_of_bijective h

/-- Where the comparison map is not an isomorphism, the sign is $`0`. -/
theorem pairSign_of_not_bijective {y : M} (h : ¬Bijective (hX₀.pairComparison hX₁ φp φq y)) :
    hX₀.pairSign hX₁ φp φq op oq hpq y = 0 :=
  Orientation.linearMapSign_of_not_bijective h

/-- *The sign of a point is $`\pm1`* wherever the comparison map is an isomorphism. -/
theorem pairSign_eq_one_or_eq_neg_one_of_bijective {y : M}
    (h : Bijective (hX₀.pairComparison hX₁ φp φq y)) :
    hX₀.pairSign hX₁ φp φq op oq hpq y = 1 ∨ hX₀.pairSign hX₁ φp φq op oq hpq y = -1 :=
  Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective h

/-- *An isomorphism comparison map joins critical points of the same index*: its source and
target have the dimensions $`\operatorname{ind}(p)` and $`\operatorname{ind}(q)`. -/
theorem manifoldMorseIndex_eq_of_bijective_pairComparison {y : M}
    (h : Bijective (hX₀.pairComparison hX₁ φp φq y)) :
    manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q := by
  rw [← φp.finrank_negativeWeight_fun, ← φq.finrank_negativeWeight_fun]
  exact (LinearEquiv.ofBijective (hX₀.pairComparison hX₁ φp φq y).toLinearMap h).finrank_eq

/-- *The sign as a unit.* Where the comparison map is an isomorphism, it carries {lean}`op` to
{lean}`oq`, reindexed, scaled by a unit sign $`u`, and the sign of the point is $`u`. -/
theorem exists_pairSign_eq_and_map_eq {y : M} (h : Bijective (hX₀.pairComparison hX₁ φp φq y)) :
    ∃ u : ℤˣ, hX₀.pairSign hX₁ φp φq op oq hpq y = u ∧
      Orientation.map _ (LinearEquiv.ofBijective (hX₀.pairComparison hX₁ φp φq y).toLinearMap h)
          op =
        Units.map (Int.castRingHom ℝ).toMonoidHom u •
          Orientation.reindex ℝ _ (finCongr hpq.symm) oq :=
  Orientation.exists_linearMapSign_eq_and_map_eq
    (hpq ▸ φq.card_fin_manifoldMorseIndex_eq_finrank) h

/-- *Reading off the sign.* If a linear equivalence {lean}`L` agrees with the comparison map and
carries {lean}`op` to {lean}`oq`, reindexed, scaled by a unit sign {lean}`u`, the sign of the point
is {lean}`u`. -/
theorem pairSign_eq_of_map_eq {y : M}
    (L : ({i // φp.weight i < 0} → ℝ) ≃ₗ[ℝ] ({i // φq.weight i < 0} → ℝ))
    (hL : ∀ v, L v = hX₀.pairComparison hX₁ φp φq y v) {u : ℤˣ}
    (hu : Orientation.map _ L op =
      Units.map (Int.castRingHom ℝ).toMonoidHom u •
        Orientation.reindex ℝ _ (finCongr hpq.symm) oq) :
    hX₀.pairSign hX₁ φp φq op oq hpq y = u :=
  Orientation.linearMapSign_eq_of_map_eq L hL hu

/-- *Reversing the orientation at the source reverses the sign.* -/
@[simp]
theorem pairSign_neg_left (y : M) :
    hX₀.pairSign hX₁ φp φq (-op) oq hpq y = -hX₀.pairSign hX₁ φp φq op oq hpq y :=
  Orientation.linearMapSign_neg_left
    (hpq ▸ φq.card_fin_manifoldMorseIndex_eq_finrank)

/-- *Reversing the orientation at the target reverses the sign.* -/
@[simp]
theorem pairSign_neg_right (y : M) :
    hX₀.pairSign hX₁ φp φq op (-oq) hpq y = -hX₀.pairSign hX₁ φp φq op oq hpq y := by
  rw [pairSign_def, pairSign_def, Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right
    (hpq ▸ φq.card_fin_manifoldMorseIndex_eq_finrank)

/-- Reversing the orientation at the source reverses the signed count. -/
@[simp]
theorem signedPairCount_neg_left :
    hX₀.signedPairCount hX₁ φp φq (-op) oq hpq = -hX₀.signedPairCount hX₁ φp φq op oq hpq := by
  simp only [signedPairCount_def, pairSign_neg_left, finsum_neg_distrib]

/-- Reversing the orientation at the target reverses the signed count. -/
@[simp]
theorem signedPairCount_neg_right :
    hX₀.signedPairCount hX₁ φp φq op (-oq) hpq = -hX₀.signedPairCount hX₁ φp φq op oq hpq := by
  simp only [signedPairCount_def, pairSign_neg_right, finsum_neg_distrib]

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-- *The comparison map of a Morse–Smale pair is onto.* At every point {lean}`y` of
$`W^u_{X_0}(p) \cap W^s_{X_1}(q)`, the comparison map $`V_p \to V_q` is surjective: every vector of
$`V_q` is the normal coordinates of a tangent vector at {lean}`y`, which splits along the transverse
sum $`T W^u_{X_0}(p) + T W^s_{X_1}(q)`, and the normal coordinates vanish on the second summand
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_stableNormal_comp_unstableFrame`). -/
theorem surjective_pairComparison (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {y : M} (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) :
    Surjective (hX₀.pairComparison hX₁ φp φq y) :=
  hX₀.surjective_stableNormal_comp_unstableFrame hφp hφq hf₀ hy
    (h.span_mtangentConeAt_sup_eq_top hy)

/-- *The comparison map is an isomorphism on a rigid intersection.* Let $`(X_0, X_1)` be a
Morse–Smale pair, {lean}`f₀` Morse, and {lean}`p`, {lean}`q` critical points of {lean}`f₀` and
{lean}`f₁` with $`\operatorname{ind}(p) = \operatorname{ind}(q)`, with Morse charts in which
{lean}`X₀` and {lean}`X₁` are linear. At every point {lean}`y` of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)`,
the comparison map $`V_p \to V_q` is bijective: it is onto
({name}`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison`) between spaces of the same
dimension. -/
theorem bijective_pairComparison (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {y : M}
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) :
    Bijective (hX₀.pairComparison hX₁ φp φq y) := by
  have hs := surjective_pairComparison hφp hφq h hf₀ hy
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [φp.finrank_negativeWeight_fun, φq.finrank_negativeWeight_fun, hpq]

/-- *The sign of a point of a rigid intersection is $`\pm1`.* -/
theorem pairSign_eq_one_or_eq_neg_one (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {y : M} (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) :
    hX₀.pairSign hX₁ φp φq op oq hpq y = 1 ∨ hX₀.pairSign hX₁ φp φq op oq hpq y = -1 :=
  pairSign_eq_one_or_eq_neg_one_of_bijective (bijective_pairComparison hφp hφq h hf₀ hpq hy)

/-- *The signed count reduces to the number of points modulo two.* For a Morse–Smale pair of
Morse–Smale pseudo-gradients adapted to Morse functions, the signed count of
$`W^u_{X_0}(p) \cap W^s_{X_1}(q)`, for $`\operatorname{ind}(p) = \operatorname{ind}(q)`, is its
number of points modulo two. -/
theorem intCast_signedPairCount (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) :
    (hX₀.signedPairCount hX₁ φp φq op oq hpq : ZMod 2) =
      ((hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).ncard : ZMod 2) := by
  rw [signedPairCount_def]
  exact intCast_finsum_mem_eq_ncard_of_eq_one_or_eq_neg_one
    (h.finite_unstableSet_inter_stableSet h₀ h₁ hf₀ hf₁ hpq.le) fun _ hy ↦
      pairSign_eq_one_or_eq_neg_one hφp hφq h hf₀ hy

end Sign

/-! ### A single pseudo-gradient -/

section Self

variable {hX : IsAdaptedPseudoGradient f X} {x : M} {φ : MorseChart E f x}
  (hφ : ∀ y ∈ φ.toChart.source,
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

/-- *The comparison map at a critical point is the identity*, for a single pseudo-gradient and
the same Morse chart at both ends: the normal coordinates invert the unstable frame there. -/
theorem pairComparison_self : hX.pairComparison hX φ φ x = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun c ↦ hX.stableNormal_unstableFrame_self hφ c

/-- *A critical point counts with sign $`1`* in $`W^u(x) \cap W^s(x)`, for a single pseudo-gradient
and the same chart and orientation at both ends. -/
theorem pairSign_self
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) :
    hX.pairSign hX φ φ o o rfl x = 1 := by
  have h := pairSign_eq_of_map_eq (hX₀ := hX) (hX₁ := hX) (op := o) (oq := o) (hpq := rfl)
    (LinearEquiv.refl ℝ _)
    (fun v ↦ by rw [pairComparison_self hφ, LinearEquiv.refl_apply, ContinuousLinearMap.id_apply])
    (u := 1)
    (by rw [Orientation.map_refl, finCongr_refl, Orientation.reindex_refl]; simp)
  exact h.trans Units.val_one

/-- *The signed count of a critical point to itself is $`1`*, for a single pseudo-gradient and the
same chart and orientation at both ends: $`W^u(x) \cap W^s(x)` is the critical point {lean}`x`
alone. -/
theorem signedPairCount_self
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) :
    hX.signedPairCount hX φ φ o o rfl = 1 := by
  rw [signedPairCount_def, hX.unstableSet_inter_stableSet_self φ.toMorseBottChart.mfderiv_self,
    finsum_mem_singleton, pairSign_self hφ]

end Self

/-! ### Changing the Morse charts -/

section ChartChange

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p q : M}
  {φp φp' : MorseChart E f₀ p} {φq φq' : MorseChart E f₁ q}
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

/-- *The comparison map in other Morse charts.* At a point of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)`,
replacing the Morse charts {lean}`φp` and {lean}`φq` by {lean}`φp'` and {lean}`φq'` composes the
comparison map with the changes of negative coordinates at both ends. -/
theorem pairComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y : M}
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) (v : {i // φp.weight i < 0} → ℝ) :
    hX₀.pairComparison hX₁ φp' φq' y (φp.negativeChange φp' v) =
      φq.negativeChange φq' (hX₀.pairComparison hX₁ φp φq y v) := by
  rw [pairComparison_apply, pairComparison_apply, unstableFrame_negativeChange hφp hφp' hf₀ hy.1,
    negativeChange_stableNormal hφq hφq' hy.2]

/-- *The sign of a point does not depend on the Morse charts.* At a point of
$`W^u_{X_0}(p) \cap W^s_{X_1}(q)`, the sign for the orientations {lean}`op` and {lean}`oq` in the
charts {lean}`φp` and {lean}`φq` is the sign in the charts {lean}`φp'` and {lean}`φq'` for the
orientations transported along the changes of negative coordinates. -/
theorem pairSign_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {y : M}
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) :
    hX₀.pairSign hX₁ φp' φq' (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φq.negativeChange φq') oq) hpq y =
      hX₀.pairSign hX₁ φp φq op oq hpq y := by
  rw [pairSign_def, pairSign_def, ← Orientation.map_reindex]
  exact Orientation.linearMapSign_map_map _ _
    (pairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hy)

/-- *The signed count does not depend on the Morse charts*: it is unchanged when the Morse
charts are changed and the orientations of their coordinates of negative weight are transported
along the changes of negative coordinates. -/
theorem signedPairCount_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.signedPairCount hX₁ φp' φq' (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φq.negativeChange φq') oq) hpq =
      hX₀.signedPairCount hX₁ φp φq op oq hpq := by
  rw [signedPairCount_def, signedPairCount_def]
  exact finsum_mem_congr rfl fun y hy ↦
    pairSign_map_negativeChange hφp hφp' hφq hφq' hf₀ op oq hpq hy

end ChartChange

/-! ### The signed pair map between Morse chains -/

section Map

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) {hX : IsAdaptedPseudoGradient f X}

/-- The coefficient of the critical point {lean}`q` of {lean}`f₁` in the image of the critical point
{lean}`p` of {lean}`f₀` under the signed pair map:
{name}`TauCeti.IsAdaptedPseudoGradient.signedPairCount` when
$`\operatorname{ind}(p) = \operatorname{ind}(q)`, and $`0` otherwise. For a Morse–Smale pair of
Morse–Smale pseudo-gradients adapted to Morse functions, this is the number of points of
$`W^u_{X_0}(p) \cap W^s_{X_1}(q)` counted with their signs. -/
noncomputable def signedPairCoeff (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) : ℤ :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q then
    hX₀.signedPairCount hX₁ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₀.orientation p) (𝔬₁.orientation q) hpq
  else 0

variable {hX₀ hX₁ 𝔬₀ 𝔬₁}

/-- For critical points of the same index, the coefficient is the signed count. -/
theorem signedPairCoeff_of_morseIndex_eq {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q =
      hX₀.signedPairCount hX₁ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₀.orientation p) (𝔬₁.orientation q)
        hpq :=
  dite_eq_left hpq

/-- The coefficient vanishes between critical points of different indices. -/
@[simp]
theorem signedPairCoeff_eq_zero_of_morseIndex_ne {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q = 0 :=
  dite_eq_right hpq

/-- *The signed pair map preserves the index*: a nonzero coefficient joins critical points of the
same index. -/
theorem morseIndex_eq_of_signedPairCoeff_ne_zero {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} (hpq : hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q := by
  by_contra h
  exact hpq (signedPairCoeff_eq_zero_of_morseIndex_ne h)

/-- *Reversing orientations changes the signs of the coefficients.* Reversing the orientations of
{lean}`𝔬₀` at the critical points of {lean}`S₀` and those of {lean}`𝔬₁` at the critical points of
{lean}`S₁` multiplies the coefficient of {lean}`q` in the image of {lean}`p` by $`-1` for
$`p \in S_0` and by $`-1` for $`q \in S_1`. -/
theorem signedPairCoeff_reverse (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀)) [DecidablePred (· ∈ S₀)]
    (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)]
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.signedPairCoeff hX₁ (𝔬₀.reverse S₀) (𝔬₁.reverse S₁) p q =
      (if p ∈ S₀ then -1 else 1) * (if q ∈ S₁ then -1 else 1) *
        hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
  · rw [signedPairCoeff_of_morseIndex_eq hpq, signedPairCoeff_of_morseIndex_eq hpq,
      MorseOrientation.reverse_orientation, MorseOrientation.reverse_orientation]
    by_cases hp : p ∈ S₀ <;> by_cases hq : q ∈ S₁ <;>
      simp [hp, hq, MorseOrientation.reverse_chart]
  · simp [hpq]

/-- *The mod-two reduction of the coefficients.* For a Morse–Smale pair of Morse–Smale
pseudo-gradients adapted to Morse functions, the coefficient of {lean}`q` in the image of {lean}`p`,
for $`\operatorname{ind}(p) = \operatorname{ind}(q)`, is the number of points of
$`W^u_{X_0}(p) \cap W^s_{X_1}(q)` modulo two, whatever the orientations. -/
theorem IsMorseSmalePair.intCast_signedPairCoeff (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q : ZMod 2) =
      ((hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).ncard : ZMod 2) := by
  rw [signedPairCoeff_of_morseIndex_eq hpq]
  exact intCast_signedPairCount (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q) h h₀ h₁ hf₀
    hf₁

open scoped Classical in
/-- *For a single Morse–Smale pseudo-gradient, the coefficients form the identity matrix*, with
the same orientation data at both ends: a critical point counts once in its own image, and the
unstable manifold of a critical point misses the stable manifolds of the other critical points of
the same index. -/
theorem IsMorseSmale.signedPairCoeff_self {𝔬 : MorseOrientation f X} (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.signedPairCoeff hX 𝔬 𝔬 p q = if p = q then 1 else 0 := by
  by_cases hpq : p = q
  · subst hpq
    rw [signedPairCoeff_of_morseIndex_eq rfl, signedPairCount_self (𝔬.coord_mfderiv_chart p)]
    simp
  simp only [hpq, ↓reduceIte]
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q
  · rw [signedPairCoeff_of_morseIndex_eq hind, signedPairCount_def,
      h.unstableSet_inter_stableSet_eq_empty hf (Subtype.coe_injective.ne hpq) hind.le,
      finsum_mem_empty]
  · exact signedPairCoeff_eq_zero_of_morseIndex_ne hind

variable (hX₀ hX₁ 𝔬₀ 𝔬₁) in
/-- *The signed pair map with coefficients in a ring {lean}`R`.* The {lean}`R`-linear map from the
free module on the critical points of {lean}`f₀` to that on the critical points of {lean}`f₁`
sending a critical point $`p` to the sum of the critical points $`q` with
$`\operatorname{ind}(q) = \operatorname{ind}(p)`, each weighted by {name}`signedPairCoeff`. For a
Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions, that weight is the
number of points of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` counted with their signs. -/
noncomputable def signedPairMap (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (R : Type*) [Ring R] :
    (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap R (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁)

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R]

/-- The coefficient of {lean}`q` in the image of a chain {lean}`c` is the sum over the critical
points $`p` of $`c(p)` times the coefficient {name}`signedPairCoeff` of {lean}`q` in the image of
$`p`. -/
theorem signedPairMap_apply (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R)
    (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R c q =
      c.sum fun p a ↦ a * (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_apply _ c q

/-- The coefficient of {lean}`q` in the image of $`a \cdot p` is {lean}`a` times the coefficient
{name}`signedPairCoeff` of {lean}`q` in the image of {lean}`p`. -/
@[simp]
theorem signedPairMap_single_apply (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (a : R) :
    hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R (Finsupp.single p a) q =
      a * (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_single_apply _ p a q

/-- *Change of coefficients.* An additive map $`g : R \to R'`, for instance a ring homomorphism,
applied to the coefficients of the chains, intertwines the signed pair maps with coefficients in
{lean}`R` and in {lean}`R'`: the coefficients are integers, and {lean}`g` commutes with integer
multiples. -/
theorem mapRange_signedPairMap {R' F : Type*} [Ring R'] [FunLike F R R']
    [AddMonoidHomClass F R R'] (g : F) (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R) :
    Finsupp.mapRange g (map_zero g) (hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R c) =
      hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R' (Finsupp.mapRange g (map_zero g) c) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.mapRange_intMatrixMap _ g c

/-- *Reversing orientations conjugates the signed pair map.* The signed pair map for the
orientations reversed at the critical points of {lean}`S₀` and {lean}`S₁` is the original map
composed on both sides with the involutions {name}`Finsupp.signReversal` negating the coefficients
on {lean}`S₀` and on {lean}`S₁`. -/
theorem signedPairMap_reverse (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀)) [DecidablePred (· ∈ S₀)]
    (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)] :
    hX₀.signedPairMap hX₁ (𝔬₀.reverse S₀) (𝔬₁.reverse S₁) hf₁ R =
      (Finsupp.signReversal R S₁).toLinearMap ∘ₗ hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R ∘ₗ
        (Finsupp.signReversal R S₀).toLinearMap :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_eq_signReversal_comp _ S₀ S₁ (signedPairCoeff_reverse S₀ S₁)

/-- *For a single Morse–Smale pseudo-gradient, the signed pair map is the identity*, with the
same orientation data at both ends. -/
theorem IsMorseSmale.signedPairMap_self {𝔬 : MorseOrientation f X} (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) : hX.signedPairMap hX 𝔬 𝔬 hf R = LinearMap.id := by
  classical
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  rw [signedPairMap_single_apply, h.signedPairCoeff_self hf, LinearMap.id_apply,
    Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

end Map

end IsAdaptedPseudoGradient

end TauCeti
