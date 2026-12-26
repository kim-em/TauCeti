/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.LocallyConstant.CompactSupport.Dirac
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirac distribution at a fixed point

Let a group $`G` act on a topological space $`X` by homeomorphisms, and let $`x_0 \in X` be fixed by
every element of $`G`. Translating a test function does not change its value at $`x_0`, so the Dirac
distribution $`\delta_{x_0}` on $`C_c^{\infty}(X, k)`
({name}`LocallyConstant.compactlySupported.evalₗ`) is invariant under the contragredient of the
translation representation {name}`TauCeti.compactlySupportedRep`. Consequently, over a field, a
multiple of $`\delta_{x_0}` is an eigenvector of the contragredient for a linear character $`\chi`
only if it vanishes or $`\chi = 1`.

Combined with the classification of distributions supported at a point of a Hausdorff space
({name}`LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`),
this describes the $`\chi`-eigendistributions supported at a fixed point: they are the multiples of
$`\delta_{x_0}` for $`\chi = 1`, and $`0` otherwise. For the scalar action of the multiplicative
group of a nonarchimedean local field on its Schwartz–Bruhat space, with fixed point $`0`, these are
Tate's eigendistributions supported at $`0`.

## Main results

* {forward}`TauCeti.evalₗ_mem_invariants_dual_compactlySupportedRep`: $`\delta_{x_0}` is invariant.
* {forward}`TauCeti.evalₗ_mem_charEigenspace_dual_compactlySupportedRep_iff`: in an l-space,
  $`\delta_{x_0}` is a $`\chi`-eigenvector exactly when $`\chi = 1`.
* {forward}`TauCeti.charEigenspace_dual_compactlySupportedRep_inf_span_evalₗ_eq_bot_of_ne_one`: for
  $`\chi \ne 1`, no nonzero multiple of $`\delta_{x_0}` is a $`\chi`-eigenvector.

## References

* S. S. Kudla, _Tate's thesis_, in _An introduction to the Langlands program_, Birkhäuser, 2003,
  Chapter 6, §3, pp. 115–116.
-/

public section

open LocallyConstant.compactlySupported

namespace TauCeti

variable {k G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {x : X}

/-- *The Dirac distribution at a fixed point is invariant*: if every $`g \in G` fixes {lean}`x`,
then $`\delta_x` is invariant under the contragredient of the translation representation. -/
theorem evalₗ_mem_invariants_dual_compactlySupportedRep [CommRing k]
    (hx : ∀ g : G, g • x = x) :
    evalₗ k k x ∈ (compactlySupportedRep k G X k).dual.invariants := by
  refine fun g => LinearMap.ext fun f => ?_
  simp [Module.Dual.transpose_apply, hx]

variable [Field k]

/-- *No eigendistribution with nontrivial character at a fixed point.* If every $`g \in G` fixes
{lean}`x` and $`\chi \ne 1`, then the only multiple of $`\delta_x` that is a {lean}`χ`-eigenvector
of the contragredient of the translation representation is $`0`. -/
theorem charEigenspace_dual_compactlySupportedRep_inf_span_evalₗ_eq_bot_of_ne_one
    (hx : ∀ g : G, g • x = x) {χ : G →* kˣ} (hχ : χ ≠ 1) :
    (compactlySupportedRep k G X k).dual.charEigenspace χ ⊓ (k ∙ evalₗ k k x) = ⊥ := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hχ
  refine (Submodule.eq_bot_iff _).2 fun T hT => ?_
  obtain ⟨hTχ, hTδ⟩ := Submodule.mem_inf.1 hT
  -- `T` is a multiple of `δ_x`, hence invariant, and also a `χ(g)`-eigenvector of `g`.
  have hinv := (Submodule.span_singleton_le_iff_mem _ _).2
    (evalₗ_mem_invariants_dual_compactlySupportedRep hx) hTδ g
  have heig := (Representation.mem_charEigenspace_iff _ χ).1 hTχ g
  have h1 : (χ g : k) • T = (1 : k) • T := by rw [one_smul, ← heig, hinv]
  by_contra hT0
  exact hg (Units.ext (smul_left_injective k hT0 h1))

/-- In an l-space, the Dirac distribution at a point {lean}`x` fixed by {lean}`G` is a
{lean}`χ`-eigenvector of the contragredient of the translation representation exactly when {lean}`χ`
is trivial. -/
theorem evalₗ_mem_charEigenspace_dual_compactlySupportedRep_iff [T2Space X]
    [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X] (hx : ∀ g : G, g • x = x)
    {χ : G →* kˣ} :
    evalₗ k k x ∈ (compactlySupportedRep k G X k).dual.charEigenspace χ ↔ χ = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hχ
    -- `δ_x ≠ 0`, as `δ_x` is surjective onto `k`.
    obtain ⟨f, hf⟩ := evalₗ_surjective (R := k) (M := k) x 1
    have h0 := (Submodule.eq_bot_iff _).1
      (charEigenspace_dual_compactlySupportedRep_inf_span_evalₗ_eq_bot_of_ne_one hx hχ) _
      (Submodule.mem_inf.2 ⟨h, Submodule.mem_span_singleton_self _⟩)
    simp [h0] at hf
  · rw [h, Representation.charEigenspace_one]
    exact evalₗ_mem_invariants_dual_compactlySupportedRep hx

end TauCeti
