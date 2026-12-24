/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import Mathlib.Topology.Compactness.CountablyCompact
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Reparametrization
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.ContinuousMap.UnparametrizedMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Unparametrized maps of the projective line

Let $`\mathbb{k}` be a proper nontrivially normed field, such as $`\mathbb{C}`, and $`X` a
metrizable space. The group $`\operatorname{PSL}(2, \mathbb{k})` of Möbius transformations acts on
the nonconstant continuous maps $`u : \operatorname{OnePoint}(\mathbb{k}) \to X`
({name}`TauCeti.NonconstantMap` ({name}`OnePoint` 𝕜) X, with the compact-open topology) by
reparametrization, $`g \cdot u = u \circ (g^{-1} \cdot \cdot)`. This file shows that this action is
*proper*, so that the spaces {name}`TauCeti.UnparametrizedMap` PSL(2, 𝕜) ({name}`OnePoint` 𝕜) X of
unparametrized maps and {name}`TauCeti.MarkedUnparametrizedMap` PSL(2, 𝕜) ({name}`OnePoint` 𝕜) X of
one-marked unparametrized maps are Hausdorff. For $`\mathbb{k} = \mathbb{C}` these are the spaces of
unparametrized and one-marked continuous spheres in $`X`; the moduli spaces of unparametrized
pseudoholomorphic spheres are subsets of them. The action, its continuity and the evaluation and
forgetful maps on the orbit spaces hold for any group acting on any space and are in
{module}`TauCeti.Topology.ContinuousMap.UnparametrizedMap`; properness is what is specific to Möbius
transformations.

For compact sets $`U` and $`V` of maps, the Möbius transformations $`g` with $`g \cdot U \cap V`
nonempty form a compact set. This rests on the sequential properness of the reparametrization action
({forward}`OnePoint.exists_tendsto_psl_of_smul_eq`, from
{name}`OnePoint.exists_tendsto_psl_of_tendsto`): a sequence $`g n` with $`g n \cdot u n = v n`,
$`u n \to u_0` and $`v n \to v_0` cannot escape to infinity, since otherwise $`v_0` would be
constant, so a subsequence converges. The space of maps is metrizable, so sequences suffice to
detect compact sets in it, and $`\operatorname{PSL}(2, \mathbb{k})` is second countable, so
sequential compactness implies compactness there.

The action on pairs $`g \cdot (u, z) = (g \cdot u, g \cdot z)` of a map and a point of the
projective line is then proper too, because a proper action times a continuous one is proper
({name}`TauCeti.properSMul_prod`), so both orbit spaces are Hausdorff
({name}`t2Space_quotient_mulAction_of_properSMul`).

Freeness of the action on maps with an injective point is
{name}`Matrix.ProjectiveSpecialLinearGroup.eq_of_forall_apply_smul_eq_apply_smul`. The properness
proved here passes to every invariant subspace with the subspace topology
({name}`Topology.IsEmbedding.properSMul`). The sequential statement
{forward}`OnePoint.exists_tendsto_psl_of_smul_eq` also applies to sequences converging in any finer
topology, such as a $`C^{\infty}` topology on pseudoholomorphic spheres.

## Main results

* {forward}`OnePoint.exists_tendsto_psl_of_smul_eq`: the sequential properness of the
  reparametrization action.
* {forward}`OnePoint.instProperSMulNonconstantMap`: the reparametrization action on nonconstant maps
  into a metrizable space is proper, so {name}`TauCeti.UnparametrizedMap` PSL(2, 𝕜)
  ({name}`OnePoint` 𝕜) X and {name}`TauCeti.MarkedUnparametrizedMap` PSL(2, 𝕜) ({name}`OnePoint` 𝕜)
  X are Hausdorff.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012 (the moduli spaces of unparametrized and
  marked spheres and their evaluation maps).
-/

public section

open Filter Function Topology TopologicalSpace
open TauCeti (NonconstantMap)
open scoped MatrixGroups Pointwise

namespace OnePoint

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [DecidableEq 𝕜]
  [TopologicalSpace X]

/-- *Sequential properness of the reparametrization action.* If $`g n \cdot u n = v n` with
$`u n \to u_0` and $`v n \to v_0`, then a subsequence of $`g n` converges, to some $`g_0` with
$`g_0 \cdot u_0 = v_0`. -/
theorem exists_tendsto_psl_of_smul_eq [T2Space X] {u v : ℕ → NonconstantMap (OnePoint 𝕜) X}
    {u₀ v₀ : NonconstantMap (OnePoint 𝕜) X} {g : ℕ → PSL(2, 𝕜)} (hu : Tendsto u atTop (𝓝 u₀))
    (hv : Tendsto v atTop (𝓝 v₀)) (huv : ∀ n, g n • u n = v n) :
    ∃ (φ : ℕ → ℕ) (g₀ : PSL(2, 𝕜)), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g₀) ∧
      g₀ • u₀ = v₀ := by
  -- Apply the properness theorem for maps to the inverses `(g n)⁻¹`, along which `u n`
  -- reparametrizes to `v n`.
  obtain ⟨φ, h₀, hφ, hconv, hh₀⟩ := exists_tendsto_psl_of_tendsto (g := fun n ↦ (g n)⁻¹)
    (u := fun n ↦ u n) (u₀ := u₀) (v₀ := v₀)
    (fun y ↦ (ContinuousEval.continuous_eval.tendsto (u₀, y)).comp
      ((hu.comp tendsto_fst).prodMk_nhds tendsto_snd))
    (fun z ↦ by
      simpa [comp_def, ← huv] using
        (ContinuousEval.continuous_eval.tendsto (v₀, z)).comp (hv.prodMk_nhds tendsto_const_nhds))
    (map_continuous v₀) v₀.exists_apply_ne
  refine ⟨φ, h₀⁻¹, hφ, by simpa [comp_def] using hconv.inv, NonconstantMap.ext fun z ↦ ?_⟩
  simp [hh₀]

/-- *The reparametrization action on nonconstant maps into a metrizable space is proper.* For
compact sets $`U` and $`V` of maps, the Möbius transformations $`g` with $`g \cdot U \cap V`
nonempty form a sequentially compact, hence compact, subset of the second countable group
$`\operatorname{PSL}(2, \mathbb{k})`. -/
instance instProperSMulNonconstantMap [MetrizableSpace X] :
    ProperSMul PSL(2, 𝕜) (NonconstantMap (OnePoint 𝕜) X) := by
  refine MulAction.properSMul_iff_isCompact_setOfPred_inter_nonempty.2 fun {U V} hU hV ↦ ?_
  refine IsCountablyCompact.isCompact (IsSeqCompact.isCountablyCompact fun g hg ↦ ?_)
  -- Pick `u n ∈ U` with `g n • u n ∈ V`, then pass to a subsequence along which both converge.
  choose u hu hgu using fun n ↦ (hg n : ((g n • U) ∩ V).Nonempty)
  choose u' hu' hu'u using hu
  obtain ⟨u₀, hu₀, φ₁, hφ₁, hconv₁⟩ := hU.tendsto_subseq hu'
  obtain ⟨v₀, hv₀, φ₂, hφ₂, hconv₂⟩ := hV.tendsto_subseq fun n ↦ hgu (φ₁ n)
  obtain ⟨φ₃, g₀, hφ₃, hconv₃, hg₀⟩ := exists_tendsto_psl_of_smul_eq
    (g := g ∘ φ₁ ∘ φ₂) (u := u' ∘ φ₁ ∘ φ₂) (hconv₁.comp hφ₂.tendsto_atTop) hconv₂
    fun n ↦ hu'u (φ₁ (φ₂ n))
  exact ⟨g₀, ⟨v₀, ⟨u₀, hu₀, hg₀⟩, hv₀⟩, φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), hconv₃⟩

end OnePoint
