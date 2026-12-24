/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morse–Smale condition for a pair of pseudo-gradients

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M` of dimension $`n`,
and $`X_0`, $`X_1` pseudo-gradients adapted to them. The pair $`(X_0, X_1)` is *Morse–Smale*
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`) when, for all critical points $`a` of
$`f_0` and $`b` of $`f_1`, the unstable manifold $`W^u_{X_0}(a)` and the stable manifold
$`W^s_{X_1}(b)` meet transversally. For $`X_0 = X_1` this is the Morse–Smale condition
({forward}`TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_self_iff`).

This is the transversality condition of continuation maps. A continuation from $`(f_0, X_0)` to
$`(f_1, X_1)` follows the time-dependent flow of a family of vector fields interpolating between
$`X_0` and $`X_1`. A continuation trajectory from a critical point $`p` of $`f_0` to a critical
point $`q` of $`f_1` starts on $`W^u_{X_0}(p)` when the interpolation begins, and ends on
$`W^s_{X_1}(q)` when it is over. Carrying $`X_1` back along the transition diffeomorphism of the
interpolation window gives a pseudo-gradient adapted to $`f_1` composed with that diffeomorphism,
whose stable manifolds are the preimages of those of $`X_1`. The continuation trajectories from $`p`
to $`q` then correspond to the points of $`W^u_{X_0}(p) \cap W^s(q)` for the transported field, and
the continuation is transverse when the transported pair is Morse–Smale. Unlike the trajectories
between critical points of one function, these trajectories are not invariant under a translation of
time, so the intersection is not divided by an action of $`\mathbb{R}`, and its expected dimension
is $`\operatorname{ind}(p) - \operatorname{ind}(q)` rather than
$`\operatorname{ind}(p) - \operatorname{ind}(q) - 1`. The identification of continuation
trajectories with these intersections is
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse")}`TauCeti.IsContinuationField.eventually_morseContinuationSlice_eq_preimage_mpullback`.

For a Morse–Smale pair the following hold, for critical points $`a` of $`f_0` and $`b` of $`f_1`:

* *Dimension.* $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` is flattened near each of its points by a chart of
  the maximal atlas, and is a smooth manifold of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.exists_unstableSet_inter_stableSet_isManifold)}`IsMorseSmalePair.exists_unstableSet_inter_stableSet_isManifold`).
  In particular it is empty unless $`\operatorname{ind}(b) \le \operatorname{ind}(a)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.manifoldMorseIndex_le)}`IsMorseSmalePair.manifoldMorseIndex_le`),
  and discrete when $`\operatorname{ind}(a) = \operatorname{ind}(b)`.
* *Breaking.* If $`X_0` and $`X_1` are moreover Morse–Smale, a limit of points of
  $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` lies in $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` with $`a = p` or
  $`\operatorname{ind}(a) < \operatorname{ind}(p)`, and $`b = q` or
  $`\operatorname{ind}(q) < \operatorname{ind}(b)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.exists_mem_unstableSet_inter_stableSet_of_mem_closure)}`IsMorseSmalePair.exists_mem_unstableSet_inter_stableSet_of_mem_closure`).
* *Finiteness.* Hence when $`\operatorname{ind}(p) \le \operatorname{ind}(q)` the intersection is
  finite
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.finite_unstableSet_inter_stableSet)}`IsMorseSmalePair.finite_unstableSet_inter_stableSet`).
  For the pair transported by the transition diffeomorphism of a continuation, its points give the
  counts of the continuation map between Morse complexes
  ({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse")}`TauCeti.IsContinuationField.eventually_morseContinuationCoeff_eq_ncard_mpullback`),
  and the continuation slices are finite
  ({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse")}`TauCeti.IsTransverseContinuation.finite_morseContinuationSlice`).
* *One-dimensional ends.* When $`\operatorname{ind}(p) = \operatorname{ind}(q) + 1`, the
  intersection is one-dimensional, and its closure adds only once-broken configurations: a
  trajectory of $`X_0` from $`p` to a critical point $`a` with
  $`\operatorname{ind}(a) = \operatorname{ind}(q)`, followed by a point of
  $`W^u_{X_0}(a) \cap W^s_{X_1}(q)`, or a point of $`W^u_{X_0}(p) \cap W^s_{X_1}(b)` with
  $`\operatorname{ind}(b) = \operatorname{ind}(p)`, followed by a trajectory of $`X_1` from $`b` to
  $`q`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.closure_unstableSet_inter_stableSet_subset)}`IsMorseSmalePair.closure_unstableSet_inter_stableSet_subset`).
  These are the two kinds of broken trajectories that pair up in the proof that a continuation map
  is a chain map.

Reversing both fields exchanges their roles: if $`(X_0, X_1)` is Morse–Smale then so is
$`(-X_1, -X_0)`
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.neg)}`IsMorseSmalePair.neg`), as
for the continuation along the reversed path.

When every critical point of $`f_0` and of $`f_1` has index $`0` or $`n`, as on a manifold of
dimension $`1`, the only intersections that can fail to be transverse are those of a point
$`W^u_{X_0}(a)`, for $`a` of index $`0`, with a point $`W^s_{X_1}(b)`, for $`b` of index $`n`. So
the pair is Morse–Smale as soon as no critical point of index $`0` of $`f_0` is a critical point of
index $`n` of $`f_1`
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.of_manifoldMorseIndex_eq_zero_or_eq_finrank)}`IsMorseSmalePair.of_manifoldMorseIndex_eq_zero_or_eq_finrank`).

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair)}`IsMorseSmalePair`: the
  Morse–Smale condition for a pair of pseudo-gradients.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_iff)}`isMorseSmalePair_iff` and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_self_iff)}`isMorseSmalePair_self_iff`:
  its unfolding, and the case of a single pseudo-gradient.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_stableSet_eq_neg)}`unstableSet_inter_stableSet_eq_neg`:
  reversing both fields exchanges the unstable and stable sets in an intersection.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.neg)}`IsMorseSmalePair.neg`:
  reversing the pair.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.of_manifoldMorseIndex_eq_zero_or_eq_finrank)}`IsMorseSmalePair.of_manifoldMorseIndex_eq_zero_or_eq_finrank`:
  when all critical points have index $`0` or $`n`, the pair is Morse–Smale unless a minimum of
  $`f_0` is a maximum of $`f_1`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.of_finrank_eq_one)}`IsMorseSmalePair.of_finrank_eq_one`:
  in dimension one, a pair of adapted pseudo-gradients is Morse–Smale unless a critical point of
  index $`0` of the first function is one of index $`1` of the second.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.exists_isSliceChart_unstableSet_inter_stableSet)}`IsMorseSmalePair.exists_isSliceChart_unstableSet_inter_stableSet`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.span_mtangentConeAt_unstableSet_inter_stableSet)}`IsMorseSmalePair.span_mtangentConeAt_unstableSet_inter_stableSet`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex)}`IsMorseSmalePair.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex`:
  the intersection is flattened onto the intersection of the tangent spaces, of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.exists_unstableSet_inter_stableSet_isManifold)}`IsMorseSmalePair.exists_unstableSet_inter_stableSet_isManifold`:
  the intersection is a smooth manifold of dimension
  $`\operatorname{ind}(a) - \operatorname{ind}(b)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.manifoldMorseIndex_le)}`IsMorseSmalePair.manifoldMorseIndex_le`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.unstableSet_inter_stableSet_eq_empty)}`IsMorseSmalePair.unstableSet_inter_stableSet_eq_empty`:
  the index cannot increase.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.isDiscrete_unstableSet_inter_stableSet)}`IsMorseSmalePair.isDiscrete_unstableSet_inter_stableSet`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.isClosed_unstableSet_inter_stableSet)}`IsMorseSmalePair.isClosed_unstableSet_inter_stableSet`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.finite_unstableSet_inter_stableSet)}`IsMorseSmalePair.finite_unstableSet_inter_stableSet`:
  when the index does not drop, the intersection is discrete, closed and finite.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.exists_mem_unstableSet_inter_stableSet_of_mem_closure)}`IsMorseSmalePair.exists_mem_unstableSet_inter_stableSet_of_mem_closure`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.closure_unstableSet_inter_stableSet_subset)}`IsMorseSmalePair.closure_unstableSet_inter_stableSet_subset`:
  limits of points of the intersection break.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps, the transversality of the
  time-dependent flow, and the dimension $`\operatorname{ind}(p) - \operatorname{ind}(q)` of their
  moduli spaces).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Section 2.2 (the Smale condition) and Chapter 3 (compactness of spaces of trajectories).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f f₀ f₁ : M → ℝ} {X X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {a b p q y : M}

namespace IsAdaptedPseudoGradient

/-- *The Morse–Smale condition for a pair of pseudo-gradients* {lean}`X₀`, adapted to {lean}`f₀`,
and {lean}`X₁`, adapted to {lean}`f₁`: for all points $`a` and $`b`, the unstable manifold of $`a`
for {lean}`X₀` and the stable manifold of $`b` for {lean}`X₁` meet transversally at each common
point $`y`, that is, their tangent spaces at $`y` span the tangent space of {lean}`M`. The condition
only concerns critical points $`a` of {lean}`f₀` and $`b` of {lean}`f₁`, since the other unstable
and stable manifolds are empty. -/
def IsMorseSmalePair (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) : Prop :=
  ∀ ⦃a b y : M⦄, y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b →
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤

/-- The unfolding of {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`. -/
theorem isMorseSmalePair_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsMorseSmalePair hX₀ hX₁ ↔ ∀ ⦃a b y : M⦄, y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤ :=
  Iff.rfl

/-- *A single pseudo-gradient.* The pair $`(X, X)` is Morse–Smale exactly when {lean}`X` is. -/
@[simp]
theorem isMorseSmalePair_self_iff (hX : IsAdaptedPseudoGradient f X) :
    IsMorseSmalePair hX hX ↔ hX.IsMorseSmale :=
  ⟨fun h ↦ IsMorseSmale.of_forall fun _ _ _ _ _ hy ↦ h hy,
    fun h _ _ _ hy ↦ h.span_mtangentConeAt_sup_eq_top hy⟩

/-- *Reversing both fields in an intersection.* Reversing {lean}`X₀` and {lean}`X₁` exchanges
unstable and stable sets: $`W^u_{X_0}(a) \cap W^s_{X_1}(b) = W^u_{-X_1}(b) \cap W^s_{-X_0}(a)`. -/
theorem unstableSet_inter_stableSet_eq_neg (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (a b : M) :
    hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b =
      (hX₁.neg hf₁).flow.unstableSet b ∩ (hX₀.neg hf₀).flow.stableSet a := by
  rw [← hX₁.stableSet_eq_unstableSet_neg hf₁, ← hX₀.unstableSet_eq_stableSet_neg hf₀, inter_comm]

namespace IsMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- *The pointwise elimination rule for {name}`IsMorseSmalePair`.* For a Morse–Smale pair, at a
point {lean}`y` of $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` the tangent spaces of $`W^u_{X_0}(a)` and
$`W^s_{X_1}(b)` span the tangent space of {lean}`M`. -/
theorem span_mtangentConeAt_sup_eq_top (h : IsMorseSmalePair hX₀ hX₁)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤ :=
  h hy

/-- *Extremal indices and distinct extrema force the Morse–Smale condition for a pair.* If every
critical point of {lean}`f₀` and of {lean}`f₁` has Morse index $`0` or $`n`, and no critical point
of index $`0` of {lean}`f₀` is a critical point of index $`n` of {lean}`f₁`, then $`(X_0, X_1)` is a
Morse–Smale pair: an unstable manifold of index $`n` and a stable manifold of index $`0` are open,
and the remaining unstable and stable manifolds are single critical points. -/
theorem of_manifoldMorseIndex_eq_zero_or_eq_finrank (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind₀ : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ x = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ x = Module.finrank ℝ E)
    (hind₁ : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₁ x = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 ∨ manifoldMorseIndex 𝓘(ℝ, E) f₁ x = Module.finrank ℝ E)
    (hne : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ x = 0 → manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₁ x = 0 → manifoldMorseIndex 𝓘(ℝ, E) f₁ x ≠ Module.finrank ℝ E) :
    IsMorseSmalePair hX₀ hX₁ := by
  intro a b y hy
  have ha := hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1
  have hb := hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2
  have hu := hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hy.1
  have hs := hX₁.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hy.2
  rcases hind₀ a ha with ha0 | han
  · rcases hind₁ b hb with hb0 | hbn
    · rw [Submodule.eq_top_of_finrank_eq (by omega : Module.finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y)) = Module.finrank ℝ E), sup_top_eq]
    · -- Both manifolds are single critical points, which would have to coincide.
      have hya : y = a := by
        simpa [hX₀.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf₀ ha ha0] using hy.1
      have hyb : y = b := by
        simpa [hX₁.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank hb hbn] using hy.2
      subst hya
      subst hyb
      exact (hne y ha ha0 hb hbn).elim
  · rw [Submodule.eq_top_of_finrank_eq (hu.trans han), top_sup_eq]

/-- *Morse–Smale pairs in dimension one.* On a manifold of dimension $`1`, pseudo-gradients
{lean}`X₀` and {lean}`X₁` adapted to Morse functions {lean}`f₀` and {lean}`f₁` form a Morse–Smale
pair as soon as no critical point of index $`0` of {lean}`f₀` is a critical point of index $`1` of
{lean}`f₁`; for instance when {lean}`f₀` and {lean}`f₁` have no common critical point. -/
theorem of_finrank_eq_one (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hE : Module.finrank ℝ E = 1)
    (hne : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ x = 0 → manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₁ x = 0 → manifoldMorseIndex 𝓘(ℝ, E) f₁ x ≠ Module.finrank ℝ E) :
    IsMorseSmalePair hX₀ hX₁ :=
  .of_manifoldMorseIndex_eq_zero_or_eq_finrank hf₀
    (fun x _ ↦ manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one hE f₀ x)
    (fun x _ ↦ manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one hE f₁ x) hne

/-- *Reversing a Morse–Smale pair.* If $`(X_0, X_1)` is a Morse–Smale pair of pseudo-gradients
adapted to Morse functions {lean}`f₀` and {lean}`f₁`, then $`(-X_1, -X_0)`, adapted to
$`(-f_1, -f_0)`, is a Morse–Smale pair: reversing the flows exchanges unstable and stable manifolds.
-/
theorem neg (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) : IsMorseSmalePair (hX₁.neg hf₁) (hX₀.neg hf₀) := by
  intro a b y hy
  rw [← hX₀.unstableSet_inter_stableSet_eq_neg hX₁ hf₀ hf₁] at hy
  rw [← hX₁.stableSet_eq_unstableSet_neg hf₁, ← hX₀.unstableSet_eq_stableSet_neg hf₀, sup_comm]
  exact h hy

/-- *Transverse intersections for a pair are embedded submanifolds.* For a Morse–Smale pair, near
each point {lean}`y` of $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` a chart of the maximal atlas flattens this
intersection onto the intersection of the tangent spaces of $`W^u_{X_0}(a)` and $`W^s_{X_1}(b)` at
{lean}`y`. -/
theorem exists_isSliceChart_unstableSet_inter_stableSet (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) :
          Submodule ℝ E) : Set E) (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) :=
  hX₀.exists_unstableSet_inter_stableSet_chart hX₁ hf₀ hy (h hy)

/-- *The tangent space of a transverse intersection for a pair.* For a Morse–Smale pair, the
tangent space of $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` at each of its points is the intersection of the
tangent spaces of $`W^u_{X_0}(a)` and $`W^s_{X_1}(b)`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) :=
  hX₀.span_mtangentConeAt_unstableSet_inter_stableSet hX₁ hf₀ hy (h hy)

/-- *The intersection for a pair has dimension the index difference.* For a Morse–Smale pair, the
tangent space of $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` at each of its points has dimension
$`\operatorname{ind}(a) - \operatorname{ind}(b)`, the indices being taken for {lean}`f₀` and
{lean}`f₁`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) :
    Module.finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a :=
  hX₀.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hX₁ hf₀ hy
    (h hy)

/-- *Intersections for a pair are manifolds.* For a Morse–Smale pair, if $`W^u_{X_0}(a)` meets
$`W^s_{X_1}(b)`, then their intersection carries a smooth manifold structure, modelled on a subspace
of dimension $`\operatorname{ind}(a) - \operatorname{ind}(b)`, with its subspace topology and a
smooth inclusion into {lean}`M`. -/
theorem exists_unstableSet_inter_stableSet_isManifold (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hne : (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b).Nonempty) :
    ∃ L : Submodule ℝ E,
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a ∧
      ∃ C : ChartedSpace L ↥(hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b), letI := C
        IsManifold 𝓘(ℝ, L) ∞ ↥(hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) ∞
          (Subtype.val : ↥(hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) → M) :=
  hX₀.exists_unstableSet_inter_stableSet_isManifold hX₁ hf₀ (fun _ hy ↦ h hy) hne

/-- *The index does not increase along a transverse pair.* For a Morse–Smale pair, if
$`W^u_{X_0}(a)` meets $`W^s_{X_1}(b)`, then the index of {lean}`b` for {lean}`f₁` is at most the
index of {lean}`a` for {lean}`f₀`. -/
theorem manifoldMorseIndex_le (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hne : (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b).Nonempty) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  obtain ⟨y, hy⟩ := hne
  have := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hf₀ hy
  omega

/-- For a Morse–Smale pair, $`W^u_{X_0}(a)` and $`W^s_{X_1}(b)` are disjoint when the index of
{lean}`a` for {lean}`f₀` is smaller than the index of {lean}`b` for {lean}`f₁`. -/
theorem unstableSet_inter_stableSet_eq_empty (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₁ b) :
    hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hne ↦ (h.manifoldMorseIndex_le hf₀ hne).not_gt hab

/-- *Rigid intersections for a pair are discrete.* For a Morse–Smale pair, if the index of {lean}`a`
for {lean}`f₀` is at most the index of {lean}`b` for {lean}`f₁`, then
$`W^u_{X_0}(a) \cap W^s_{X_1}(b)` is discrete. -/
theorem isDiscrete_unstableSet_inter_stableSet (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b) :
    IsDiscrete (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) := by
  refine isDiscrete_of_forall_exists_isSliceChart_zero (F := E) fun y hy ↦ ?_
  -- The intersection is zero-dimensional, so the chart at `y` flattens it onto the point `0`.
  have hdim :=
    h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hf₀ hy
  obtain ⟨q, hyq, -, hq⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet hf₀ hy
  have h0 : Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) y)) = 0 := by
    omega
  rw [← h.span_mtangentConeAt_unstableSet_inter_stableSet hf₀ hy,
    Submodule.finrank_eq_zero.1 h0, Submodule.bot_coe] at hq
  exact ⟨q, hyq, hq⟩

/-- *Limits of points of an intersection for a pair break.* Let $`(X_0, X_1)` be a Morse–Smale pair
of Morse–Smale pseudo-gradients. A limit {lean}`y` of points of $`W^u_{X_0}(p) \cap W^s_{X_1}(q)`
lies in $`W^u_{X_0}(a) \cap W^s_{X_1}(b)` for points $`a` and $`b` with
$`\operatorname{ind}(b) \le \operatorname{ind}(a)`, where $`a = p` or
$`\operatorname{ind}(a) < \operatorname{ind}(p)`, and $`b = q` or
$`\operatorname{ind}(q) < \operatorname{ind}(b)`, the indices being taken for {lean}`f₀` at $`a`,
{lean}`p` and for {lean}`f₁` at $`b`, {lean}`q`. -/
theorem exists_mem_unstableSet_inter_stableSet_of_mem_closure (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hy : y ∈ closure (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q)) :
    ∃ a b, y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b ∧
      (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f₁ q < manifoldMorseIndex 𝓘(ℝ, E) f₁ b) ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  -- The backward orbit of `y` for `X₀` and its forward orbit for `X₁` converge to critical points.
  obtain ⟨a, -, hya⟩ := hX₀.exists_tendsto_atBot y
  obtain ⟨b, -, hyb⟩ := hX₁.exists_tendsto_atTop y
  have hya : y ∈ hX₀.flow.unstableSet a := Flow.mem_unstableSet.2 hya
  have hyb : y ∈ hX₁.flow.stableSet b := Flow.mem_stableSet.2 hyb
  refine ⟨a, b, ⟨hya, hyb⟩, or_iff_not_imp_left.2 fun hap ↦ ?_, or_iff_not_imp_left.2 fun hbq ↦ ?_,
    h.manifoldMorseIndex_le hf₀ ⟨y, hya, hyb⟩⟩
  · exact h₀.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf₀ hap
      ⟨y, closure_mono inter_subset_left hy, hya⟩
  · exact h₁.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₁ hbq
      ⟨y, closure_mono inter_subset_right hy, hyb⟩

/-- *Rigid intersections for a pair are closed.* Let $`(X_0, X_1)` be a Morse–Smale pair of
Morse–Smale pseudo-gradients. If the index of {lean}`p` for {lean}`f₀` is at most the index of
{lean}`q` for {lean}`f₁`, then $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` is closed. -/
theorem isClosed_unstableSet_inter_stableSet (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    IsClosed (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  -- A limit can break neither at the source nor at the target: either would leave the index
  -- strictly lower at the source than at the target.
  obtain ⟨a, b, hy', hap, hbq, hba⟩ :=
    h.exists_mem_unstableSet_inter_stableSet_of_mem_closure h₀ h₁ hf₀ hf₁ hy
  obtain rfl : a = p := hap.resolve_right fun hlt ↦ by rcases hbq with rfl | hbq <;> omega
  obtain rfl : b = q := hbq.resolve_right fun hlt ↦ by omega
  exact hy'

/-- *Rigid intersections for a pair are finite.* Let $`(X_0, X_1)` be a Morse–Smale pair of
Morse–Smale pseudo-gradients. If the index of {lean}`p` for {lean}`f₀` is at most the index of
{lean}`q` for {lean}`f₁`, then $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` is finite. By
{name}`unstableSet_inter_stableSet_eq_empty` it is empty unless the indices are equal. For the pair
transported by the transition diffeomorphism of a continuation, these intersections give the counts
of the continuation map between Morse complexes
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse")}`TauCeti.IsContinuationField.eventually_morseContinuationCoeff_eq_ncard_mpullback`).
-/
theorem finite_unstableSet_inter_stableSet (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).Finite :=
  (h.isClosed_unstableSet_inter_stableSet h₀ h₁ hf₀ hf₁ hind).isCompact.finite
    (h.isDiscrete_unstableSet_inter_stableSet hf₀ hind)

/-- *The ends of one-dimensional intersections for a pair are once broken.* Let $`(X_0, X_1)` be a
Morse–Smale pair of Morse–Smale pseudo-gradients, and
$`\operatorname{ind}(p) = \operatorname{ind}(q) + 1`, for {lean}`f₀` at {lean}`p` and {lean}`f₁` at
{lean}`q`. Besides $`W^u_{X_0}(p) \cap W^s_{X_1}(q)` itself, its closure meets only

* the intersections $`W^u_{X_0}(a) \cap W^s_{X_1}(q)` for the points {lean}`a` with
  $`\operatorname{ind}(a) = \operatorname{ind}(q)` reached by a trajectory of {lean}`X₀` from
  {lean}`p`, and
* the intersections $`W^u_{X_0}(p) \cap W^s_{X_1}(b)` for the points $`b` with
  $`\operatorname{ind}(b) = \operatorname{ind}(p)` from which a trajectory of {lean}`X₁` runs to
  {lean}`q`. -/
theorem closure_unstableSet_inter_stableSet_subset (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1) :
    closure (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) ⊆
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) ∪
        (⋃ a ∈ {a | manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ q ∧
            (hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a).Nonempty},
          hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet q) ∪
        (⋃ b ∈ {b | manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p ∧
            (hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q).Nonempty},
          hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) := by
  intro y hy
  obtain ⟨a, b, hy', hap, hbq, hba⟩ :=
    h.exists_mem_unstableSet_inter_stableSet_of_mem_closure h₀ h₁ hf₀ hf₁ hy
  have hyU : y ∈ closure (hX₀.flow.unstableSet p) := closure_mono inter_subset_left hy
  have hyS : y ∈ closure (hX₁.flow.stableSet q) := closure_mono inter_subset_right hy
  simp only [mem_union, mem_iUnion₂, mem_ofPred_eq, exists_prop]
  -- At most one end breaks, since the index can only drop at the source and rise at the target,
  -- and the indices of `p` and `q` differ by one.
  rcases hap with rfl | hap
  · rcases hbq with rfl | hbq
    · exact Or.inl (Or.inl hy')
    · have hbq' : b ≠ q := by rintro rfl; omega
      refine Or.inr ⟨b, ⟨by omega, ?_⟩, hy'⟩
      exact h₁.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet
        hf₁ hbq' (by omega) ⟨y, hyS, hy'.2⟩
  · rcases hbq with rfl | hbq
    · have hap' : a ≠ p := by rintro rfl; omega
      refine Or.inl (Or.inr ⟨a, ⟨by omega, ?_⟩, hy'⟩)
      exact h₀.nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet
        hf₀ hap' (by omega) ⟨y, hyU, hy'.1⟩
    · omega

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
