/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Extend
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality in degree two makes $`H^2` right exact

Let $`0 \to A \to B \to C \to 0` be a short exact sequence of discrete $`G`-modules with $`B` killed
by a prime $`p`, and let $`N` be a discrete $`G`-module. Tate's duality map in degree two,
$`\alpha_2 : H^2(G, M) \to \operatorname{Hom}(H^0(G, M'), H^2(G, N))` with
$`M' = \operatorname{InternalHom}(G, M, N)` ({name}`TauCeti.ContCohomology.dualityMap2`), is natural
in $`M`: $`\alpha_2(f_*(b)) = \alpha_2(b) \circ f^*`, where $`f^* : H^0(G, C') \to H^0(G, B')` is
precomposition with $`f = \operatorname{proj}`. If $`\alpha_2` is surjective on $`B` and injective
on $`C`, then $`H^2(G, B) \to H^2(G, C)` is surjective.

The argument is the one of Serre's exposé, §9.1: $`f^*` is injective because $`f` is surjective, and
$`H^0(G, B')` is killed by $`p`, so every functional on $`H^0(G, C')` extends along $`f^*` to a
functional on $`H^0(G, B')` ({name}`AddMonoidHom.exists_comp_eq_of_injective`). Given
$`y \in H^2(G, C)`, extend $`\alpha_2 y` to $`\psi`, lift $`\psi` to $`b \in H^2(G, B)` by
surjectivity, and compare $`\alpha_2(f_*(b)) = \psi \circ f^* = \alpha_2(y)`; injectivity gives
$`f_*(b) = y`.

The statement is made both on the explicit cocycle model
({forward_lean (ns := TauCeti.ContCohomology.DiscreteShortExact)}`explicitCoeff2`) and on the
canonical coefficient map {name}`TauCeti.ContinuousCohomology.coeffMap` in degree two, which is the
form consumed by Tate's criterion
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension")}`TauCeti.IsProP.cohomologicalDimensionAt_le_of_forall_coeffMap_proj_surjective`:
perfect duality in degree two on the finite modules killed by $`p` bounds the cohomological
dimension of a pro-$`p` group by $`2`.

## Main results

* {forward}`TauCeti.ContCohomology.DiscreteShortExact.explicitCoeff2_proj_surjective_of_dualityMap2`:
  if $`\alpha_2` is surjective on $`B` and injective on $`C`, then $`H^2(G, B) \to H^2(G, C)` is
  surjective, on the explicit model.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_surjective_of_dualityMap2`: the
  same for the canonical coefficient map in degree two.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.1.
-/

public section

namespace TauCeti.ContCohomology

universe u uG uA uB uC uN

section Explicit

variable {G : Type uG} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type uB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    [ContinuousSMul G N]
  {p : ℕ} [Fact p.Prime]

/-- *Duality in degree two makes $`H^2` right exact*, on the explicit model. For a short exact
sequence $`0 \to A \to B \to C \to 0` of discrete {lean}`G`-modules with {lean}`B` killed by a prime
{lean}`p`, if Tate's duality map
$`\alpha_2 : H^2(G, M) \to \operatorname{Hom}(H^0(G, \operatorname{InternalHom}(G, M, N)), H^2(G, N))`
is surjective for $`M = B` and injective for $`M = C`, then $`H^2(G, B) \to H^2(G, C)` is
surjective.
-/
theorem DiscreteShortExact.explicitCoeff2_proj_surjective_of_dualityMap2 (hB : ∀ b : B, p • b = 0)
    (hsurj : Function.Surjective (dualityMap2 G B N))
    (hinj : Function.Injective (dualityMap2 G C N)) :
    Function.Surjective
      (explicitCoeff2 G B S.projDistribMulActionHom continuous_of_discreteTopology) := by
  intro y
  -- `f^* : H⁰(G, C') → H⁰(G, B')` is injective, because `f = proj` is surjective.
  have hf : Function.Surjective S.projDistribMulActionHom :=
    fun c ↦ (S.proj_surjective c).imp fun _ hb ↦ (S.projDistribMulActionHom_apply _).trans hb
  have hι : Function.Injective
      (explicitCoeff0 G (InternalHom G C N) (InternalHom.precomp G S.projDistribMulActionHom)) :=
    fun φ φ' h ↦ Subtype.ext (InternalHom.precomp_injective hf
      (by simpa only [coe_explicitCoeff0] using congrArg Subtype.val h))
  -- `H⁰(G, B')` is killed by `p`, because `B` is.
  have hB' : ∀ x : H0 G (InternalHom G B N), p • x = 0 := fun x ↦ Subtype.ext <| by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    exact InternalHom.ext (AddMonoidHom.ext fun b ↦ by simp [← map_nsmul, hB])
  -- Extend `α₂ y` along `f^*` to `ψ`, and lift `ψ` to `b ∈ H²(G, B)`.
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_comp_eq_of_injective hB' hι (dualityMap2 G C N y)
  obtain ⟨b, hb⟩ := hsurj ψ
  refine ⟨b, hinj (AddMonoidHom.ext fun φ ↦ ?_)⟩
  -- `α₂ (f_* b) φ = ⟨φ, f_* b⟩ = ⟨f^* φ, b⟩ = α₂ b (f^* φ) = ψ (f^* φ) = α₂ y φ`.
  rw [dualityMap2_eq_explicitDualityPairing02, explicitDualityPairing02_explicitCoeff2,
    ← dualityMap2_eq_explicitDualityPairing02, hb, ← hψ, AddMonoidHom.comp_apply]

end Explicit

section Canonical

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    [ContinuousSMul G N]
  {p : ℕ} [Fact p.Prime]

/-- *Duality in degree two makes $`H^2` right exact*, for the canonical coefficient map. For a short
exact sequence $`0 \to A \to B \to C \to 0` of discrete {lean}`G`-modules with {lean}`B` killed by a
prime {lean}`p`, if Tate's duality map $`\alpha_2` is surjective for $`M = B` and injective for
$`M = C`, then the canonical $`H^2(G, B) \to H^2(G, C)` is surjective. This is the hypothesis of
Tate's criterion
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension")}`TauCeti.IsProP.cohomologicalDimensionAt_le_of_forall_coeffMap_proj_surjective`
in degree $`2`. -/
theorem DiscreteShortExact.coeffMap_proj_surjective_of_dualityMap2 (hB : ∀ b : B, p • b = 0)
    (hsurj : Function.Surjective (dualityMap2 G B N))
    (hinj : Function.Injective (dualityMap2 G C N)) :
    Function.Surjective (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2) := by
  intro y
  obtain ⟨b, hb⟩ := S.explicitCoeff2_proj_surjective_of_dualityMap2 N hB hsurj hinj
    ((explicitH2AddEquivContinuousCohomology G C).symm y)
  refine ⟨explicitH2AddEquivContinuousCohomology G B b, ?_⟩
  rw [← S.ofDiscreteModuleMap_projDistribMulActionHom,
    explicitH2AddEquivContinuousCohomology_coeffMap, hb, AddEquiv.apply_symm_apply]

end Canonical

end TauCeti.ContCohomology
