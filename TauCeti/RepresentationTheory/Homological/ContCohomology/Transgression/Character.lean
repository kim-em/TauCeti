/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ConjInvariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DiscreteTransgression
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending characters through the transgression

Let $`N` be a normal subgroup of a topological group $`G` and $`M` a topological $`G`-module on
which $`G` acts trivially. Then $`H^1(N, M)` is the group of continuous homomorphisms $`N \to M`
({name}`TauCeti.ContCohomology.H1EquivOfSmulEqSelf`), restriction from $`H^1(G, M)` is restriction
of homomorphisms
({name (full := TauCeti.ContCohomology.H1EquivOfSmulEqSelf_explicitRes1)}`H1EquivOfSmulEqSelf_explicitRes1`),
and the invariant restrictions are the characters that extend to $`G`
({name (full := TauCeti.ContCohomology.mem_range_explicitResConj1_iff_exists_extension)}`mem_range_explicitResConj1_iff_exists_extension`).
Exactness of the five-term sequence at $`H^1(N, M)^{G / N}` therefore reads: a conjugation-invariant
continuous character $`\chi : N \to M` extends to a continuous character of $`G` exactly when its
transgression vanishes
({forward (full := TauCeti.ContCohomology.transgressionOfLifts_eq_zero_iff_exists_extension)}`transgressionOfLifts_eq_zero_iff_exists_extension`),
in particular for the transgression of a closed normal subgroup of a profinite group
({forward (full := TauCeti.ContCohomology.transgression_eq_zero_iff_exists_extension)}`transgression_eq_zero_iff_exists_extension`).
For a discrete group every homomorphism is continuous, and the criterion is about abstract
characters
({forward (full := TauCeti.ContCohomology.discreteTransgression_eq_zero_iff_exists_extension)}`discreteTransgression_eq_zero_iff_exists_extension`).
If $`N` is a retract of the discrete group $`G`, as for a direct factor, every character of $`N`
extends through the retraction, and the transgression vanishes
({forward (full := TauCeti.ContCohomology.discreteTransgression_eq_zero_of_retraction)}`discreteTransgression_eq_zero_of_retraction`).

## Main results

* {forward}`TauCeti.ContCohomology.transgressionOfLifts_eq_zero_iff_exists_extension`: an invariant
  character of $`N` has vanishing transgression exactly when it extends to $`G`.
* {forward}`TauCeti.ContCohomology.transgression_eq_zero_iff_exists_extension`: the same for a
  closed normal subgroup of a profinite group and a discrete module.
* {forward}`TauCeti.ContCohomology.discreteTransgression_eq_zero_iff_exists_extension`: the same for
  a discrete group, with abstract characters.
* {forward}`TauCeti.ContCohomology.discreteTransgression_eq_zero_of_retraction`: the transgression
  with trivial coefficients vanishes on a retract.
-/

public section

namespace TauCeti.ContCohomology

universe u v

section Extension

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
  (hlift : ∀ c : Z1 N M, (c : H1 N M) ∈ H1ConjInvariants G M N →
    ∃ f : G → M, IsTransgressionLift (c : N → M) f)

/-- *Characters extend exactly when their transgression vanishes.* For trivial coefficients, a
conjugation-invariant class of $`H^1(N, M)`, that is an invariant continuous character
$`\chi : N \to M`, has vanishing transgression exactly when $`\chi` is the restriction of a
continuous character $`G \to M`. -/
theorem transgressionOfLifts_eq_zero_iff_exists_extension (y : H1ConjInvariants G M N) :
    transgressionOfLifts G M N hlift y = 0 ↔
      ∃ ψ : G →ₜ* Multiplicative M, ψ.comp (ContinuousMonoidHom.subgroupSubtype N) =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) := by
  rw [← AddMonoidHom.mem_ker, ← fiveTerm_exact_H1N_transgressionOfLifts G M N hlift,
    mem_range_explicitResConj1_iff_exists_extension htriv]

end Extension

section Profinite

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- *Characters of a profinite group extend exactly when their transgression vanishes.* For a closed
normal subgroup {lean}`N` of a profinite group {lean}`G` and a discrete module {lean}`M` with
trivial action, a conjugation-invariant continuous character $`\chi : N \to M` has vanishing
transgression exactly when $`\chi` is the restriction of a continuous character $`G \to M`. -/
theorem transgression_eq_zero_iff_exists_extension (hN : IsClosed (N : Set G))
    (y : H1ConjInvariants G M N) :
    transgression G M N hN y = 0 ↔
      ∃ ψ : G →ₜ* Multiplicative M, ψ.comp (ContinuousMonoidHom.subgroupSubtype N) =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) := by
  rw [← AddMonoidHom.mem_ker, ← fiveTerm_exact_H1N G M N hN,
    mem_range_explicitResConj1_iff_exists_extension htriv]

end Profinite

section Discrete

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)

/-- *Characters of a discrete group extend exactly when their transgression vanishes.* For a
discrete group {lean}`G` and trivial coefficients, a conjugation-invariant class of $`H^1(N, M)`,
that is an invariant character $`\chi : N \to M`, has vanishing transgression exactly when $`\chi`
is the restriction of a character $`G \to M`. -/
theorem discreteTransgression_eq_zero_iff_exists_extension (y : H1ConjInvariants G M N) :
    discreteTransgression G M N y = 0 ↔
      ∃ ψ : G →* Multiplicative M, ∀ n : N, ψ n =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) n := by
  rw [← AddMonoidHom.mem_ker, ← fiveTerm_exact_H1N_of_discreteTopology,
    mem_range_explicitResConj1_iff_exists_extension htriv]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, fun n ↦ ?_⟩
    simpa [ContinuousMonoidHom.subgroupSubtype_apply] using DFunLike.congr_fun hψ n
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun n ↦ ?_⟩
    simpa [ContinuousMonoidHom.subgroupSubtype_apply] using hψ n

include htriv in
/-- *The transgression vanishes on a retract.* If the normal subgroup {lean}`N` of a discrete group
{lean}`G` is a retract of {lean}`G`, that is {lean}`r : G →* N` restricts to the identity on
{lean}`N`, then every conjugation-invariant class of $`H^1(N, M)` with trivial coefficients has
vanishing transgression: the character it represents extends to {lean}`G` through {lean}`r`. -/
theorem discreteTransgression_eq_zero_of_retraction (r : G →* N) (hr : ∀ n : N, r n = n)
    (y : H1ConjInvariants G M N) : discreteTransgression G M N y = 0 :=
  (discreteTransgression_eq_zero_iff_exists_extension htriv y).2
    ⟨(Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)
      (y : H1 N M))).toMonoidHom.comp r, fun n ↦ by simp [hr]⟩

end Discrete

end TauCeti.ContCohomology
