/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Transversality
import TauCeti.Dynamics.Flow.TangentCone
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morse–Smale condition for a negative-gradient flow

Let $`E` be a real Hilbert space and $`f : E \to \mathbb{R}` a function whose gradient is globally
Lipschitz, so that the negative-gradient flow {name}`TauCeti.negativeGradientFlow` of $`f` and $`hf`
exists for all time. The results on transverse intersections and level slices of connecting
trajectories ({module}`TauCeti.Analysis.Calculus.Morse.Transversality`, the trajectory-space file)
take transversality of the unstable set of $`p` and the stable set of $`q` at a point $`y` as a
hypothesis. The predicate and its elementary API need only completeness of $`E`; the consequences
drawn from it assume $`E` finite-dimensional.

{forward}`TauCeti.IsMorseSmale` of $`f` and $`hf` states that this transversality holds at every
common point of the unstable set of every nondegenerate critical point $`p` and the stable set of
every nondegenerate critical point $`q`. It is the global transversality hypothesis (of type
{forward}`TauCeti.IsMorseSmale` of $`f` and $`hf`) of the results on breaking of trajectories,
compactness of trajectory spaces and the mod-two Morse boundary. For a Morse function (all of
whose critical points are nondegenerate), this is the classical Morse–Smale condition. It is a plain
predicate: the regularity of $`f` is a separate hypothesis of the statements that use it.

## Main declarations

* {forward}`TauCeti.IsMorseSmale` of $`f` and $`hf`: the unstable set of each nondegenerate critical
  point $`p` and the stable set of each nondegenerate critical point $`q` are transverse at each of
  their common points.
* {forward}`TauCeti.IsMorseSmale.of_forall` and {forward}`TauCeti.IsMorseSmale.transverse_at`: its
  introduction and pointwise elimination rules.
* {forward}`TauCeti.isMorseSmale_congr`: the predicate does not depend on the Lipschitz witness.
* {forward}`TauCeti.IsMorseSmale.of_forall_exists_negativeGradientFlow`: for a $`C^2` function it
  suffices to check transversality at one point of each connecting trajectory.
* {forward}`TauCeti.IsMorseSmale.morseIndex_lt`: for a Morse–Smale function, a trajectory between
  two different nondegenerate critical points runs from higher to strictly lower Morse index.
* {forward}`TauCeti.IsMorseSmale.unstableSet_inter_stableSet_eq_empty`: consequently no trajectory
  runs from $`p` to a different nondegenerate critical point $`q` with
  $`\operatorname{morseIndex}(f, p) \le \operatorname{morseIndex}(f, q)`.
* {forward}`TauCeti.not_isMorseSmale_of_eqOn`: a $`C^2` function agreeing with $`f` on an open set
  containing such a trajectory of $`f` and its two ends is not Morse–Smale.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 2 (the Morse–Smale condition).
-/

public section

open scoped Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- *The Morse–Smale condition.* For a function {lean}`f` with {lean}`K`-Lipschitz gradient, the
unstable set of each nondegenerate critical point $`p` and the stable set of each nondegenerate
critical point $`q` of the negative-gradient flow are transverse at each common point $`y`: the
spans of their tangent cones at $`y` together span the whole space. (When {lean}`E` is
finite-dimensional and {lean}`f` is $`C^2`, these sets are $`C^1` manifolds near $`y`, by the slice
charts {name}`IsNondegenerateCriticalPoint.exists_unstableSet_chart` and
{name}`IsNondegenerateCriticalPoint.exists_stableSet_chart`, and these spans are their tangent
spaces.) -/
def IsMorseSmale (f : E → ℝ) {K : ℝ≥0} (hf : LipschitzWith K (∇ f)) : Prop :=
  ∀ ⦃p q y : E⦄, IsNondegenerateCriticalPoint f p → IsNondegenerateCriticalPoint f q →
    y ∈ Flow.unstableSet (negativeGradientFlow f hf) p →
    y ∈ Flow.stableSet (negativeGradientFlow f hf) q →
    Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) = ⊤

/-- *The introduction rule for {name}`IsMorseSmale`.* A function is Morse–Smale once, at every point
{lean}`y` of $`W^u(p) \cap W^s(q)` for nondegenerate critical points {lean}`p` and {lean}`q`, the
spans of the tangent cones of the unstable set of {lean}`p` and the stable set of {lean}`q` together
span the whole space. -/
theorem IsMorseSmale.of_forall {f : E → ℝ} {K : ℝ≥0} {hf : LipschitzWith K (∇ f)}
    (h : ∀ ⦃p q y : E⦄, IsNondegenerateCriticalPoint f p → IsNondegenerateCriticalPoint f q →
      y ∈ Flow.unstableSet (negativeGradientFlow f hf) p ∩
        Flow.stableSet (negativeGradientFlow f hf) q →
      Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊔
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) = ⊤) :
    IsMorseSmale f hf :=
  fun _ _ _ hp hq hyu hys ↦ h hp hq ⟨hyu, hys⟩

/-- *The pointwise elimination rule for {name}`IsMorseSmale`.* For a Morse–Smale function, at a
point {lean}`y` of $`W^u(p) \cap W^s(q)`, for nondegenerate critical points {lean}`p` and {lean}`q`,
the spans of the tangent cones of the unstable set of {lean}`p` and the stable set of {lean}`q`
together span the whole space. -/
theorem IsMorseSmale.transverse_at {f : E → ℝ} {K : ℝ≥0} {hf : LipschitzWith K (∇ f)}
    (h : IsMorseSmale f hf) {p q y : E} (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q)
    (hy : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p ∩
      Flow.stableSet (negativeGradientFlow f hf) q) :
    Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) = ⊤ :=
  h hp hq hy.1 hy.2

/-- *Independence of the Lipschitz witness.* The Morse–Smale condition does not depend on the
Lipschitz bound used to define the negative-gradient flow. -/
theorem isMorseSmale_congr (f : E → ℝ) {K K' : ℝ≥0} (hf : LipschitzWith K (∇ f))
    (hf' : LipschitzWith K' (∇ f)) : IsMorseSmale f hf ↔ IsMorseSmale f hf' := by
  unfold IsMorseSmale
  rw [negativeGradientFlow_congr f hf hf']

/-- *One point per trajectory suffices.* For a $`C^2` function, the Morse–Smale condition holds as
soon as, on the trajectory through each point {lean}`y` of $`W^u(p) \cap W^s(q)`, the unstable set
of {lean}`p` and the stable set of {lean}`q` are transverse at some point $`\varphi_t y`:
transversality propagates along trajectories. -/
theorem IsMorseSmale.of_forall_exists_negativeGradientFlow {f : E → ℝ} {K : ℝ≥0}
    {hf : LipschitzWith K (∇ f)} (hfs : ContDiff ℝ 2 f)
    (h : ∀ ⦃p q y : E⦄, IsNondegenerateCriticalPoint f p → IsNondegenerateCriticalPoint f q →
      y ∈ Flow.unstableSet (negativeGradientFlow f hf) p ∩
        Flow.stableSet (negativeGradientFlow f hf) q → ∃ t,
      Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p)
          (negativeGradientFlow f hf t y)) ⊔
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q)
          (negativeGradientFlow f hf t y)) = ⊤) :
    IsMorseSmale f hf :=
  .of_forall fun _ _ _ hp hq hy ↦ by
    obtain ⟨t, ht⟩ := h hp hq hy
    exact (_root_.Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff
      (Flow.isInvariant_unstableSet _ _) (Flow.isInvariant_stableSet _ _)
      (differentiable_negativeGradientFlow_apply f hf hfs (-t) _)
      (differentiable_negativeGradientFlow_apply f hf hfs t _)).1 ht

variable [FiniteDimensional ℝ E] {f : E → ℝ} {K : ℝ≥0} {hf : LipschitzWith K (∇ f)} {p q y : E}

/-- *The Morse index drops along trajectories.* For a $`C^2` Morse–Smale function, a trajectory of
the negative-gradient flow from a nondegenerate critical point {lean}`p` to a different
nondegenerate critical point {lean}`q` forces {lean}`morseIndex f q < morseIndex f p`. -/
theorem IsMorseSmale.morseIndex_lt (h : IsMorseSmale f hf) (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hfs : ContDiff ℝ 2 f) (hpq : p ≠ q)
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q) :
    morseIndex f q < morseIndex f p :=
  hp.morseIndex_lt_of_mem_unstableSet_inter_stableSet hq hfs hf hpq hyu hys
    (h.transverse_at hp hq ⟨hyu, hys⟩)

/-- *No trajectories up the index.* For a $`C^2` Morse–Smale function, the unstable set of a
nondegenerate critical point {lean}`p` does not meet the stable set of a different nondegenerate
critical point {lean}`q` whose Morse index is at least that of {lean}`p`. -/
theorem IsMorseSmale.unstableSet_inter_stableSet_eq_empty (h : IsMorseSmale f hf)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hfs : ContDiff ℝ 2 f) (hpq : p ≠ q) (hind : morseIndex f p ≤ morseIndex f q) :
    Flow.unstableSet (negativeGradientFlow f hf) p ∩
      Flow.stableSet (negativeGradientFlow f hf) q = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hy ↦
    (h.morseIndex_lt hp hq hfs hpq hy.1 hy.2).not_ge hind

/-- *A trajectory that a perturbation misses obstructs the Morse–Smale condition.* Let {lean}`y` lie
on a trajectory of the negative-gradient flow of {lean}`f` from a nondegenerate critical point
{lean}`p` to a different nondegenerate critical point {lean}`q` with
$`\operatorname{ind}(p) \le \operatorname{ind}(q)`. If a $`C^2` function {lean}`g` with Lipschitz
gradient agrees with {lean}`f` on an open set containing {lean}`p`, {lean}`q` and the whole orbit of
{lean}`y`, then {lean}`g` is not Morse–Smale. -/
theorem not_isMorseSmale_of_eqOn {g : E → ℝ} {K' : ℝ≥0} (hgs : ContDiff ℝ 2 g)
    (hg : LipschitzWith K' (∇ g)) {U : Set E} (hU : IsOpen U) (hfg : Set.EqOn g f U)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q) (hpq : p ≠ q)
    (hind : morseIndex f p ≤ morseIndex f q)
    (hy : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p ∩
      Flow.stableSet (negativeGradientFlow f hf) q)
    (hpU : p ∈ U) (hqU : q ∈ U) (hyU : ∀ t, negativeGradientFlow f hf t y ∈ U) :
    ¬IsMorseSmale g hg := by
  have hev : ∀ x ∈ U, g =ᶠ[nhds x] f := fun x hx ↦ Filter.eventually_of_mem (hU.mem_nhds hx) hfg
  have hgrad : ∀ τ, ∇ g (negativeGradientFlow f hf τ y) = ∇ f (negativeGradientFlow f hf τ y) :=
    fun τ ↦ (hev _ (hyU τ)).gradient_eq
  have hyu := (mem_unstableSet_negativeGradientFlow_iff_of_gradient_eq hg hf
    fun τ _ ↦ hgrad τ).2 hy.1
  have hys := (mem_stableSet_negativeGradientFlow_iff_of_gradient_eq hg hf
    fun τ _ ↦ hgrad τ).2 hy.2
  intro hMS
  have hind' : morseIndex g p ≤ morseIndex g q := by
    rwa [morseIndex_congr_of_eventuallyEq (hev p hpU),
      morseIndex_congr_of_eventuallyEq (hev q hqU)]
  have h := hMS.unstableSet_inter_stableSet_eq_empty
    (hp.congr_of_eventuallyEq (hev p hpU).symm) (hq.congr_of_eventuallyEq (hev q hqU).symm) hgs
    hpq hind'
  exact (Set.eq_empty_iff_forall_notMem.1 h) y ⟨hyu, hys⟩

end TauCeti
