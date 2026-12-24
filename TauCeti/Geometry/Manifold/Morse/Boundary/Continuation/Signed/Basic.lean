/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex
public import TauCeti.Geometry.Manifold.Morse.Boundary.PullbackSign
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral continuation map

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them, and orientation data
$`\mathfrak{o}_0 : \operatorname{MorseOrientation}(f_0, X_0)` and
$`\mathfrak{o}_1 : \operatorname{MorseOrientation}(f_1, X_1)` orienting their unstable manifolds. A
continuation from $`X_0` to $`X_1` along a smooth field $`V` on $`M \times \mathbb{R}` has a
transition diffeomorphism $`\Phi`, given by {name}`TauCeti.continuationTransition` applied to $`C`,
the hypothesis hVs, $`a` and $`b` of $`M`, for very negative $`a` and very positive $`b`, and its
trajectories from $`(p, 0)` to $`(q, 1)` correspond to the points of
$`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))`
({name}`TauCeti.IsContinuationField.eventually_morseContinuationSlice_eq_preimage_mpullback`). This
file counts these points with signs, which defines the continuation map over $`\mathbb{Z}`, and over
any ring.

For any diffeomorphism $`\Phi` of $`M`, $`\Phi^{-1} (W^s_{X_1}(q))` is the stable manifold of
$`\Phi^{-1} q` for the pullback $`\Phi^* X_1`, a pseudo-gradient adapted to $`f_1 \circ \Phi`
({name}`TauCeti.IsAdaptedPseudoGradient.mpullback`), and $`\mathfrak{o}_1` pulls back along $`\Phi`
to orientation data for $`(f_1 \circ \Phi, \Phi^* X_1)` ({name}`TauCeti.MorseOrientation.pullback`).
The coefficient of $`q` in the image of $`p`
({forward}`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff`) is the signed count
{name}`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff` of the pair $`(X_0, \Phi^* X_1)` at $`p` and
$`\Phi^{-1} q`, and the *integral continuation map*
({forward}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) is the linear map with these
coefficients. Equivalently, it is the signed pair map of $`(X_0, \Phi^* X_1)` followed by the
bijection of critical points $`\Phi^{-1} q \mapsto q`
({forward}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap_eq_comp_signedPairMap`).

* *Mod-two reduction.* When $`(X_0, \Phi^* X_1)` is a Morse–Smale pair of Morse–Smale
  pseudo-gradients, the coefficients reduce modulo two to the numbers of points of
  $`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.intCast_signedContinuationCoeff`). For
  a transverse continuation, the integral continuation map along the transition diffeomorphism from
  $`a` to $`b`, with coefficients in {lean}`ZMod 2`, is the mod-two continuation map
  {name}`TauCeti.morseContinuationMap` once $`a` is very negative and $`b` very positive
  ({forward}`TauCeti.IsTransverseContinuation.eventually_signedContinuationMap_eq_morseContinuationMap`).
* *The chain-map criterion.* The diffeomorphism $`\Phi` intertwines the integral Morse boundaries of
  $`(f_1 \circ \Phi, \Phi^* X_1)` and of $`(f_1, X_1)`
  ({name}`TauCeti.IsAdaptedPseudoGradient.domLCongr_comp_signedMorseBoundary_pullback`), so the
  integral continuation map commutes with the integral Morse boundaries exactly when the signed pair
  map of $`(X_0, \Phi^* X_1)` does, that is, exactly when its configurations broken at the source
  and at the target have the same signed counts
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_eq_iff)}`IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_eq_iff`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). These counts agree, by the oriented
  ends of the one-dimensional intersections, so the integral continuation map is a chain map
  ({module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.ChainMap`).
* *Augmentations.* When $`(X_0, \Phi^* X_1)` is a Morse–Smale pair of pseudo-gradients adapted to
  Morse functions, the integral continuation map commutes with the augmentations of $`f_0` and of
  $`f_1`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseAugmentation_comp_signedContinuationMap)}`IsMorseSmalePair.signedMorseAugmentation_comp_signedContinuationMap`
  and its applied form
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseAugmentation_signedContinuationMap)}`IsMorseSmalePair.signedMorseAugmentation_signedContinuationMap`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`), since the signed pair map does and the
  bijection of critical points $`\Phi^{-1} q \mapsto q` preserves the augmentation signs. For a
  transverse continuation this holds along the transition diffeomorphism from $`a` to $`b` once $`a`
  is very negative and $`b` very positive
  ({forward (full := TauCeti.IsTransverseContinuation.eventually_signedMorseAugmentation_comp_signedContinuationMap)}`eventually_signedMorseAugmentation_comp_signedContinuationMap`,
  in the namespace {name}`TauCeti.IsTransverseContinuation`).
* *Coefficients and orientations.* The map is compatible with every change of coefficients along an
  additive map ({forward}`TauCeti.IsAdaptedPseudoGradient.mapRange_signedContinuationMap`), and
  reversing the orientations at the critical points of sets $`S_0` and $`S_1` conjugates it by the
  involutions {name}`Finsupp.signReversal`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap_reverse`). Since it preserves the
  index, it commutes with every change of signs depending only on the index, such as the Koszul
  signs $`(-1)^{\operatorname{ind}(p)}`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.signEquiv_comp_signedContinuationMap`).

The map is defined for every diffeomorphism $`\Phi`. For all sufficiently negative $`a` and
sufficiently positive $`b`, the transition diffeomorphisms of a continuation give the same mod-two
map, namely {name}`TauCeti.morseContinuationMap`; that they give the same integral map too is
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Endpoints")}`TauCeti.IsContinuationField.eventually_signedContinuationMap_continuationTransition_eq`,
in {module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Endpoints`.

## Main definitions

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff)}`signedContinuationCoeff`:
  the signed count of the points of $`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedContinuationMap)}`signedContinuationMap`:
  the induced linear map between the free modules on the critical points.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps, defined by a time-dependent
  pseudo-gradient, with coefficients over $`\mathbb{Z}`).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Filter Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The coefficients -/

section Coeff

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)

/-- The coefficient of the critical point {lean}`q` of {lean}`f₁` in the image of the critical point
{lean}`p` of {lean}`f₀` under the integral continuation map along the diffeomorphism {lean}`Φ`: the
signed count {name}`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff` of the pair
$`(X_0, \Phi^* X_1)` at {lean}`p` and {lean}`Φ⁻¹ q`, for the orientation data {lean}`𝔬₁` pulled back
along {lean}`Φ`. When $`\operatorname{ind}(p) = \operatorname{ind}(q)` and $`(X_0, \Phi^* X_1)` is a
Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions, it counts the finitely
many points of $`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))` with signs; it is $`0` when
$`\operatorname{ind}(p) \ne \operatorname{ind}(q)`. -/
noncomputable def signedContinuationCoeff (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) : ℤ :=
  hX₀.signedPairCoeff (hX₁.mpullback Φ) 𝔬₀
    (𝔬₁.pullback (σ := Φ) rfl (Φ.mfderiv_apply_mpullback (by simp) X₁)) p
    ((criticalPointsEquivOfComp (σ := Φ) (f' := f₁) rfl).symm q)

/-- The coefficient is the signed pair coefficient of $`(X_0, \Phi^* X_1)` at {lean}`p` and
{lean}`Φ⁻¹ q`.
-/
theorem signedContinuationCoeff_def (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q =
      hX₀.signedPairCoeff (hX₁.mpullback Φ) 𝔬₀
        (𝔬₁.pullback (σ := Φ) rfl (Φ.mfderiv_apply_mpullback (by simp) X₁)) p
        ((criticalPointsEquivOfComp (σ := Φ) (f' := f₁) rfl).symm q) :=
  (rfl)

variable {hX₀ hX₁ Φ}

/-- The coefficient vanishes between critical points of different indices. -/
@[simp]
theorem signedContinuationCoeff_eq_zero_of_morseIndex_ne {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q = 0 := by
  rw [signedContinuationCoeff_def]
  exact signedPairCoeff_eq_zero_of_morseIndex_ne
    (by rwa [(𝔬₁.chart q).manifoldMorseIndex_criticalPointsEquivOfComp_symm (σ := Φ) rfl])

/-- *The integral continuation map preserves the index*: a nonzero coefficient joins critical
points of the same index. -/
theorem morseIndex_eq_of_signedContinuationCoeff_ne_zero {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} (hpq : hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q := by
  by_contra h
  exact hpq (signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ h)

/-- *Reversing orientations changes the signs of the coefficients.* Reversing the orientations of
{lean}`𝔬₀` at the critical points of {lean}`S₀` and those of {lean}`𝔬₁` at the critical points of
{lean}`S₁` multiplies the coefficient of {lean}`q` in the image of {lean}`p` by $`-1` for
$`p \in S_0` and by $`-1` for $`q \in S_1`. -/
theorem signedContinuationCoeff_reverse (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀))
    [DecidablePred (· ∈ S₀)] (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)]
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.signedContinuationCoeff hX₁ (𝔬₀.reverse S₀) (𝔬₁.reverse S₁) Φ p q =
      (if p ∈ S₀ then -1 else 1) * (if q ∈ S₁ then -1 else 1) *
        hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q := by
  rw [signedContinuationCoeff_def, MorseOrientation.pullback_reverse, signedPairCoeff_reverse,
    signedContinuationCoeff_def]
  simp

/-- *The mod-two reduction of the coefficients.* If $`(X_0, \Phi^* X_1)` is a Morse–Smale pair of
Morse–Smale pseudo-gradients adapted to Morse functions, the coefficient of {lean}`q` in the image
of {lean}`p`, for $`\operatorname{ind}(p) = \operatorname{ind}(q)`, is the number of points of
$`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))` modulo two, whatever the orientations. -/
theorem IsMorseSmalePair.intCast_signedContinuationCoeff
    (h : IsMorseSmalePair hX₀ (hX₁.mpullback Φ)) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    (hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q : ZMod 2) =
      ((hX₀.flow.unstableSet p ∩ Φ ⁻¹' hX₁.flow.stableSet q).ncard : ZMod 2) := by
  rw [signedContinuationCoeff_def, h.intCast_signedPairCoeff h₀
    (h₁.pullback (Φ.mfderiv_apply_mpullback (by simp) X₁)) hf₀
    (hf₁.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph)
    (by rwa [(𝔬₁.chart q).manifoldMorseIndex_criticalPointsEquivOfComp_symm (σ := Φ) rfl]),
    stableSet_mpullback, coe_criticalPointsEquivOfComp_symm_apply, Diffeomorph.apply_symm_apply]

end Coeff

/-! ### The integral continuation map -/

section Map

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)

/-- *The integral continuation map* along a diffeomorphism {lean}`Φ` of {lean}`M`, with coefficients
in a ring {lean}`R`: the {lean}`R`-linear map from the free module on the critical points of
{lean}`f₀` to that on the critical points of {lean}`f₁` sending a critical point $`p` to the sum of
the critical points $`q` with $`\operatorname{ind}(q) = \operatorname{ind}(p)`, each weighted by
{name}`signedContinuationCoeff`. When $`(X_0, \Phi^* X_1)` is a Morse–Smale pair of Morse–Smale
pseudo-gradients adapted to Morse functions, that weight is the number of points of
$`W^u_{X_0}(p) \cap \Phi^{-1} (W^s_{X_1}(q))` counted with signs. For the transition diffeomorphism
{name}`TauCeti.continuationTransition` (applied to $`C`, hVs, $`a` and $`b`) of a continuation
field, with $`a` very negative and $`b` very positive, these points correspond to the continuation
trajectories from $`(p, 0)` to $`(q, 1)`.
-/
noncomputable def signedContinuationMap (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (R : Type*) [Ring R] :
    (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap R (hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ)

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R]

/-- The coefficient of {lean}`q` in the image of a chain {lean}`c` is the sum over the critical
points $`p` of $`c(p)` times the coefficient {name}`signedContinuationCoeff` of {lean}`q` in the
image of $`p`. -/
theorem signedContinuationMap_apply (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R)
    (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R c q =
      c.sum fun p a ↦ a * (hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_apply _ c q

/-- The coefficient of {lean}`q` in the image of $`a \cdot p` is {lean}`a` times the coefficient
{name}`signedContinuationCoeff` of {lean}`q` in the image of {lean}`p`. -/
@[simp]
theorem signedContinuationMap_single_apply (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (a : R) :
    hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R (Finsupp.single p a) q =
      a * (hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_single_apply _ p a q

/-- *The integral continuation map is a transported signed pair map*: the signed pair map of
$`(X_0, \Phi^* X_1)`, for the orientation data {lean}`𝔬₁` pulled back along {lean}`Φ`, followed by
the bijection $`\Phi^{-1} q \mapsto q` from the critical points of $`f_1 \circ \Phi` to those of
{lean}`f₁`. -/
theorem signedContinuationMap_eq_comp_signedPairMap :
    hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      (Finsupp.domLCongr (criticalPointsEquivOfComp (σ := Φ) (f' := f₁) rfl)).toLinearMap ∘ₗ
        hX₀.signedPairMap (hX₁.mpullback Φ) 𝔬₀
          (𝔬₁.pullback (σ := Φ) rfl (Φ.mfderiv_apply_mpullback (by simp) X₁))
          (hf₁.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph) R := by
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  simp [Finsupp.domLCongr_apply, signedContinuationCoeff_def]

/-- *Change of coefficients.* An additive map $`g : R \to R'`, for instance a ring homomorphism,
applied to the coefficients of the chains, intertwines the integral continuation maps with
coefficients in {lean}`R` and in {lean}`R'`. -/
theorem mapRange_signedContinuationMap {R' F : Type*} [Ring R'] [FunLike F R R']
    [AddMonoidHomClass F R R'] (g : F) (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R) :
    Finsupp.mapRange g (map_zero g) (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R c) =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R' (Finsupp.mapRange g (map_zero g) c) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.mapRange_intMatrixMap _ g c

/-- *Reversing orientations conjugates the integral continuation map.* The map for the orientations
reversed at the critical points of {lean}`S₀` and {lean}`S₁` is the original map composed on both
sides with the involutions {name}`Finsupp.signReversal` negating the coefficients on {lean}`S₀` and
on {lean}`S₁`. -/
theorem signedContinuationMap_reverse (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀))
    [DecidablePred (· ∈ S₀)] (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)] :
    hX₀.signedContinuationMap hX₁ (𝔬₀.reverse S₀) (𝔬₁.reverse S₁) Φ hf₁ R =
      (Finsupp.signReversal R S₁).toLinearMap ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ
        (Finsupp.signReversal R S₀).toLinearMap :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_eq_signReversal_comp _ S₀ S₁ (signedContinuationCoeff_reverse 𝔬₀ 𝔬₁ S₀ S₁)

/-- *The integral continuation map commutes with signs depending on the index.* For signs
$`\varepsilon n \in \mathbb{Z}^x` indexed by the Morse index, multiplying each critical point $`p`
by $`\varepsilon(\operatorname{ind}(p))` commutes with the integral continuation map, which
preserves the index. With $`\varepsilon n = (-1)^n`, these are the Koszul signs of the integral
Morse boundary of a product. -/
theorem signEquiv_comp_signedContinuationMap (ε : ℕ → ℤˣ) :
    (Finsupp.signEquiv (A := R) R
        fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦ ε (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)).toLinearMap ∘ₗ
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ
        (Finsupp.signEquiv (A := R) R
          fun p : criticalPoints 𝓘(ℝ, E) f₀ ↦ ε (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)).toLinearMap := by
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signEquiv_apply,
    Finsupp.signEquiv_single, signedContinuationMap_single_apply]
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
  · rw [hpq, smul_mul_assoc]
  · simp [signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ hpq]

variable {hX₀ hX₁ 𝔬₀ 𝔬₁ Φ}

/-- *The integral continuation map is a chain map exactly when broken configurations cancel.* Let
$`(X_0, \Phi^* X_1)` be a Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse
functions. The integral continuation map along {lean}`Φ` with coefficients in a ring {lean}`R`
commutes with the integral Morse boundaries of $`(f_0, X_0)` and $`(f_1, X_1)` exactly when, between
any critical point $`p` of {lean}`f₀` and any critical point $`r` of $`f_1 \circ \Phi`, the
configurations of the pair $`(X_0, \Phi^* X_1)` broken at the source and at the target have the same
signed counts in {lean}`R`.
-/
theorem IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_eq_iff
    (h : IsMorseSmalePair hX₀ (hX₁.mpullback Φ)) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) (f₁ ∘ Φ)),
        ((∑ᶠ x ∈ hX₀.morseTargetBrokenPairSet (hX₁.mpullback Φ) p r,
          hX₀.targetBrokenPairSign (hX₁.mpullback Φ) 𝔬₀
            (𝔬₁.pullback (σ := Φ) rfl (Φ.mfderiv_apply_mpullback (by simp) X₁)) p r x : ℤ) : R) =
          ((∑ᶠ x ∈ hX₀.morseSourceBrokenPairSet (hX₁.mpullback Φ) p r,
            hX₀.sourceBrokenPairSign (hX₁.mpullback Φ) 𝔬₀
              (𝔬₁.pullback (σ := Φ) rfl (Φ.mfderiv_apply_mpullback (by simp) X₁)) p r x : ℤ) :
            R) := by
  have hΦ := Φ.mfderiv_apply_mpullback (by simp) X₁
  have hf₁' := hf₁.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph
  set D : (criticalPoints 𝓘(ℝ, E) (f₁ ∘ Φ) →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) :=
    (Finsupp.domLCongr (criticalPointsEquivOfComp (σ := Φ) (f' := f₁) rfl)).toLinearMap
  set P := hX₀.signedPairMap (hX₁.mpullback Φ) 𝔬₀ (𝔬₁.pullback (σ := Φ) rfl hΦ) hf₁' R
  -- The bijection of critical points intertwines the boundaries of `Φ^* X₁` and of `X₁`, so both
  -- sides of the equation are `D` applied to the two sides of the equation for `P`.
  have hD : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ D =
      D ∘ₗ (hX₁.mpullback Φ).signedMorseBoundary (𝔬₁.pullback (σ := Φ) rfl hΦ) hf₁' R :=
    (domLCongr_comp_signedMorseBoundary_pullback rfl (hX₁.mpullback Φ) hX₁ hΦ 𝔬₁ hf₁ R).symm
  rw [signedContinuationMap_eq_comp_signedPairMap, ← LinearMap.comp_assoc, hD,
    LinearMap.comp_assoc, LinearMap.comp_assoc]
  rw [LinearMap.cancel_left (Finsupp.domLCongr _).injective]
  exact h.signedMorseBoundary_comp_signedPairMap_eq_iff h₀ (h₁.pullback hΦ) hf₀ hf₁'

/-- *The integral continuation map commutes with the augmentations.* If $`(X_0, \Phi^* X_1)` is a
Morse–Smale pair of pseudo-gradients adapted to Morse functions, the integral continuation map along
{lean}`Φ` with coefficients in a ring {lean}`R`, followed by the augmentation of {lean}`f₁` for
{lean}`𝔬₁`, is the augmentation of {lean}`f₀` for {lean}`𝔬₀`. -/
theorem IsMorseSmalePair.signedMorseAugmentation_comp_signedContinuationMap
    (h : IsMorseSmalePair hX₀ (hX₁.mpullback Φ)) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    𝔬₁.signedMorseAugmentation R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      𝔬₀.signedMorseAugmentation R := by
  rw [signedContinuationMap_eq_comp_signedPairMap, ← LinearMap.comp_assoc,
    MorseOrientation.signedMorseAugmentation_comp_domLCongr]
  exact h.signedMorseAugmentation_comp_signedPairMap _ _ hf₀
    (hf₁.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph) R

/-- *The augmentation of the image of a chain under the integral continuation map* is the
augmentation of the chain. The applied form of
{name}`IsMorseSmalePair.signedMorseAugmentation_comp_signedContinuationMap`. -/
@[simp]
theorem IsMorseSmalePair.signedMorseAugmentation_signedContinuationMap
    (h : IsMorseSmalePair hX₀ (hX₁.mpullback Φ)) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R) :
    𝔬₁.signedMorseAugmentation R (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R c) =
      𝔬₀.signedMorseAugmentation R c := by
  rw [← LinearMap.comp_apply, h.signedMorseAugmentation_comp_signedContinuationMap hf₁ hf₀]

end Map

end IsAdaptedPseudoGradient

/-! ### The integral continuation map of a transverse continuation -/

namespace IsTransverseContinuation

variable {C : ℝ} {V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (hT : IsTransverseContinuation C V hX₀ hX₁) (hV : IsContinuationField X₀ X₁ C V) (hC : 0 < C)
  (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
    fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
include hT hV hC

/-- *The integral continuation map reduces modulo two to the mod-two continuation map.* For a
transverse smooth continuation field at rate $`C > 0` between Morse–Smale pseudo-gradients adapted
to Morse functions, and any orientation data, the integral continuation map along the transition
diffeomorphism from $`a` to $`b`, with coefficients in {lean}`ZMod 2`, is the mod-two continuation
map {name}`TauCeti.morseContinuationMap` for all sufficiently negative $`a` and sufficiently
positive $`b`. -/
theorem eventually_signedContinuationMap_eq_morseContinuationMap (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ (ZMod 2) =
        morseContinuationMap f₀ hf₁ V := by
  filter_upwards [(isTransverseContinuation_iff_eventually_isMorseSmalePair hVs).1 hT,
    hV.eventually_morseContinuationCoeff_eq_ncard_inter_preimage hX₀ hX₁ hC
      (hVs.of_le (by simp))] with a ha ha'
  filter_upwards [ha, ha'] with b hb hb'
  refine Finsupp.lhom_ext fun p c ↦ Finsupp.ext fun q ↦ ?_
  rw [IsAdaptedPseudoGradient.signedContinuationMap_single_apply,
    morseContinuationMap_single_apply]
  congr 1
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
  · rw [hb.intCast_signedContinuationCoeff 𝔬₀ 𝔬₁ h₀ h₁ hf₀ hf₁ hpq, hb' p q hpq,
      coe_continuationTransition]
  · rw [IsAdaptedPseudoGradient.signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ hpq,
      morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne hpq, Int.cast_zero]

omit hV hC in
/-- *The integral continuation map of a transverse continuation commutes with the augmentations.*
For a transverse smooth continuation between pseudo-gradients adapted to Morse functions, and any
orientation data, the integral continuation map along the transition diffeomorphism from $`a` to
$`b`, followed by the augmentation of {lean}`f₁`, is the augmentation of {lean}`f₀`, for all
sufficiently negative $`a` and sufficiently positive $`b`. -/
theorem eventually_signedMorseAugmentation_comp_signedContinuationMap (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (R : Type*) [Ring R] :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      𝔬₁.signedMorseAugmentation R ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R =
        𝔬₀.signedMorseAugmentation R := by
  filter_upwards [(isTransverseContinuation_iff_eventually_isMorseSmalePair hVs).1 hT] with a ha
  filter_upwards [ha] with b hb
  exact IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseAugmentation_comp_signedContinuationMap
    (hf₁ := hf₁) (h := hb) (hf₀ := hf₀)

end IsTransverseContinuation

end TauCeti
