/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Tail.InfinitePi
public import TauCeti.Probability.Process.Tail.ProperAction
public import Mathlib.Dynamics.Ergodic.Action.Basic
import TauCeti.Algebra.Group.Action.End
import TauCeti.Probability.Ergodic.Bernoulli.Mixing.Basic
import TauCeti.Probability.ProductMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Ergodicity of Bernoulli product measures under group actions

Let a group $`\Gamma` act on a set $`\iota` and on configurations $`\omega : \iota \to S` by
$`(g \cdot \omega) i = \omega (g^{-1} \cdot i)` (Mathlib's {name}`arrowAction`). The Bernoulli
product measure $`\nu^{\otimes\iota}` of a probability measure $`\nu` on $`S` is invariant under
this action, since each $`g` permutes the coordinates. If every finite set of indices can be moved
off every finite set, for instance if $`\Gamma` is infinite and acts properly, then the action is
weakly mixing ({name}`TauCeti.Probability.weakMixingSMul_arrowAction_infinitePi_const`), hence
ergodic. When $`\iota` is countable, the same hypothesis also makes every almost invariant event
almost surely a tail event ({name}`TauCeti.Probability.exists_measurableSet_tailEvents_ae_eq`), so
by Kolmogorov's zero-one law it is null or conull.

## Main results

* {forward}`TauCeti.Probability.measurePreserving_infinitePi_comp_inv_smul`: $`\nu^{\otimes\iota}`
  is invariant.
* {forward}`TauCeti.Probability.eventuallyEmptyOrUniv_infinitePi_const`: an almost invariant event
  is null or conull for a Bernoulli product measure.
* {forward}`TauCeti.Probability.ergodicSMul_arrowAction_infinitePi_const`: the action
  {name}`arrowAction` is ergodic, and
  {forward}`TauCeti.Probability.ergodicSMul_arrowAction_infinitePi_const_of_proper` for a proper
  action of an infinite group.
* {forward}`TauCeti.Probability.ergodicSMul_arrowAction_self_infinitePi_const`: the Bernoulli action
  $`(g \cdot x)(h) = x(g^{-1} \cdot h)` of an infinite group $`\Gamma` on $`\Gamma \to S` is
  ergodic. This action is the shift by $`g^{-1}`
  ({name (scope := "TauCeti.Dynamics.SymbolicDynamics.Shift")}`SymbolicDynamics.FullShift.arrowAction_smul_eq_mulShift`).
* {forward}`TauCeti.Probability.ergodicSMul_arrowAction_multiplicative_infinitePi_const`: for an
  infinite additive group $`\Lambda`, the Bernoulli action of {forward_lean}`Multiplicative Λ` on
  $`\Lambda \to S` is ergodic. This action is the shift by $`-\operatorname{toAdd}(g)`
  ({name (scope := "TauCeti.Dynamics.SymbolicDynamics.Shift")}`SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift`).

For the finitely supported permutations of $`\mathbb{N}` acting on $`\mathbb{N} \to \alpha`,
Hewitt–Savage gives the same conclusion:
{name (scope := "TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Ergodic")}`TauCeti.Probability.ergodicSMul_infinitePi_const`.

## References

* S. Sheffield, _Random surfaces_, Astérisque 304 (2005), Section 3.2, Lemma 3.2.1.
* H.-O. Georgii, _Gibbs measures and phase transitions_ (2nd ed., 2011), Chapter 14.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace TauCeti

namespace Probability

variable {ι Γ S : Type*} [Group Γ] [MulAction Γ ι] [MeasurableSpace S] {ν : Measure S}
  [IsProbabilityMeasure ν]

/-- *Bernoulli product measures are invariant*: for a probability measure {lean}`ν`, each
$`g : \Gamma` permutes the coordinates, so $`\omega \mapsto (i \mapsto \omega (g^{-1} \cdot i))`
preserves $`\nu^{\otimes\iota}`. -/
theorem measurePreserving_infinitePi_comp_inv_smul (g : Γ) :
    MeasurePreserving (fun (ω : ι → S) i => ω (g⁻¹ • i)) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => ν) :=
  measurePreserving_infinitePi_comp_of_injective (fun _ => ν) (MulAction.injective g⁻¹)

/-- *Bernoulli product measures are ergodic*, stated with almost invariant events. Let a group
{lean}`Γ` act on a countable set {lean}`ι` so that every finite set can be moved off every finite
set, and on configurations by $`(g \cdot \omega) i = \omega (g^{-1} \cdot i)`. For a probability
measure {lean}`ν`, every null-measurable event that is almost invariant under this action is null or
conull for the product measure $`\nu^{\otimes\iota}`. -/
theorem eventuallyEmptyOrUniv_infinitePi_const [Countable ι]
    (hmove : ∀ F Λ : Finset ι, ∃ g : Γ, ∀ i ∈ F, g • i ∉ Λ) {A : Set (ι → S)}
    (hA : NullMeasurableSet A (Measure.infinitePi fun _ => ν))
    (hAg : ∀ g : Γ, (fun (ω : ι → S) i => ω (g⁻¹ • i)) ⁻¹' A =ᵐ[Measure.infinitePi fun _ => ν] A) :
    EventuallyEmptyOrUniv A (ae (Measure.infinitePi fun _ => ν)) := by
  obtain ⟨T, hT, hTA⟩ := exists_measurableSet_tailEvents_ae_eq hmove
    measurePreserving_infinitePi_comp_inv_smul hA hAg
  refine (eventuallyEmptyOrUniv_iff.2 ?_).congr hTA
  rcases infinitePi_eq_zero_or_one_of_measurableSet_tailEvents (P := fun _ => ν) hT with h | h
  · exact Or.inr (ae_iff.2 (by simpa using h))
  · exact Or.inl ((mem_ae_iff_prob_eq_one (tailEvents_le_pi _ hT)).2 h)

/-- *Bernoulli product measures are ergodic.* Let a group {lean}`Γ` act on a set {lean}`ι` so that
every finite set can be moved off every finite set. For a probability measure {lean}`ν` on
{lean}`S`, the action $`(g \cdot \omega) i = \omega (g^{-1} \cdot i)` of {lean}`Γ` on $`\iota \to S`
(Mathlib's {name}`arrowAction`) is ergodic for the product measure $`\nu^{\otimes\iota}`. -/
theorem ergodicSMul_arrowAction_infinitePi_const
    (hmove : ∀ F Λ : Finset ι, ∃ g : Γ, ∀ i ∈ F, g • i ∉ Λ) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    ErgodicSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) := by
  let := arrowAction (G := Γ) (A := ι) (B := S)
  have : MeasurableConstSMul Γ (ι → S) := measurableConstSMul_of_smul_apply arrowAction_smul_apply
  exact (weakMixingSMul_arrowAction_infinitePi_const hmove).ergodicSMul

/-- *Bernoulli product measures are ergodic under proper actions.* If an infinite group {lean}`Γ`
acts properly on a set {lean}`ι` (for finite $`F, F' \subseteq \iota`, only finitely many $`g` move
a point of $`F` into $`F'`), then the action {name}`arrowAction` is ergodic for
$`\nu^{\otimes\iota}`. -/
theorem ergodicSMul_arrowAction_infinitePi_const_of_proper [Infinite Γ]
    (hproper : ∀ F F' : Finset ι, {g : Γ | ∃ i ∈ F, g • i ∈ F'}.Finite) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    ErgodicSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) :=
  ergodicSMul_arrowAction_infinitePi_const (exists_forall_smul_notMem_of_proper hproper)

/-- *The Bernoulli action of an infinite group is ergodic.* For a probability measure {lean}`ν` on
{lean}`S`, the action $`(g \cdot x)(h) = x(g^{-1} \cdot h)` of an infinite group {lean}`Γ` on
$`\Gamma \to S` is ergodic for the Bernoulli measure $`\nu^{\otimes\Gamma}`. -/
theorem ergodicSMul_arrowAction_self_infinitePi_const [Infinite Γ] :
    letI := arrowAction (G := Γ) (A := Γ) (B := S)
    ErgodicSMul Γ (Γ → S) (Measure.infinitePi fun _ => ν) :=
  ergodicSMul_arrowAction_infinitePi_const exists_forall_smul_notMem_self

/-- *The Bernoulli action of an infinite additive group is ergodic.* For an additive group {lean}`Λ`
acting on itself by translation, and a probability measure {lean}`ν` on {lean}`S`, the action
$`(g \cdot x)(n) = x(-\operatorname{toAdd}(g) + n)` of {lean}`Multiplicative Λ` on $`\Lambda \to S`
is ergodic for $`\nu^{\otimes\Lambda}`, when {lean}`Λ` is infinite. -/
theorem ergodicSMul_arrowAction_multiplicative_infinitePi_const {Λ : Type*} [AddGroup Λ]
    [Infinite Λ] :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := S)
    ErgodicSMul (Multiplicative Λ) (Λ → S) (Measure.infinitePi fun _ => ν) :=
  ergodicSMul_arrowAction_infinitePi_const_of_proper finite_setOf_exists_multiplicative_smul_mem

end Probability

end TauCeti
