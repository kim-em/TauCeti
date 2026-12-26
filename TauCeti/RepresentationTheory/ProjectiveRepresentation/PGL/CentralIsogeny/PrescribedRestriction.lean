/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.PrescribedRestriction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.DetSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting through $`G_D` with a prescribed restriction

Let $`q`, a group homomorphism from $`G` to $`\operatorname{PGL}_\iota(R)`,, $`N` a normal subgroup
of $`G` and $`\rho_N`, a group homomorphism from $`N` to $`G_D`, a lift of $`q` on $`N` with
$`A \rho_N(n) A^{-1} = \rho_N(\gamma n \gamma^{-1})` for every $`\gamma \in G`, every $`A \in G_D`
over $`q \gamma` and every $`n \in N`. If $`o_D(q) = 0`, then $`q` has a lift $`\rho`, a group
homomorphism from $`G` to $`G_D`
({name (scope := "TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.CentralIsogeny")}`TauCeti.detLiftObstruction_eq_zero_iff`),
and for every such lift $`\rho|_N = \chi \cdot \rho_N` for a unique character $`\chi` from $`N` to
$`\mu_D`; this $`\chi` is invariant under conjugation by $`G`, and some lift of $`q` restricts to
$`\rho_N` exactly when $`\chi` extends to a homomorphism from $`G` to $`\mu_D`
({forward}`TauCeti.existsUnique_detSubgroup_restrictionCharacter`). For a discrete group $`G`, this
happens exactly when the transgression of the class of $`\chi` vanishes
({forward}`TauCeti.exists_detSubgroup_lift_restrict_eq_iff_discreteTransgression_eq_zero`). Both are
the results of {module}`TauCeti.GroupTheory.GroupExtension.PrescribedRestriction` for the extension
{name}`TauCeti.detSubgroupExtension` of $`\iota` and $`D`.

## Main results

* {forward}`TauCeti.existsUnique_detSubgroup_restrictionCharacter`: *lifting through $`G_D` with a
  prescribed restriction.*
* {forward}`TauCeti.exists_detSubgroup_lift_restrict_eq_iff_discreteTransgression_eq_zero`: *for a
  discrete group, the transgression criterion.*

## References

* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

open scoped MatrixGroups

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Type*} [CommRing R]
  [IsRootableBy Rˣ ℕ] (D : Subgroup Rˣ) {G : Type*} [Group G] (q : G →* PGL(ι, R))
  {N : Subgroup G} [N.Normal] {ρN : N →* detSubgroup ι D} {ρ : G →* detSubgroup ι D}

/-- *Lifting through $`G_D` with a prescribed restriction.* If {lean}`ρN` lifts {lean}`q`
equivariantly on {lean}`N` and {lean}`ρ` lifts {lean}`q` (such a lift exists exactly when
$`o_D(q) = 0`), there is a unique character $`\chi` from $`N` to $`\mu_D` with
$`\rho(n) = \chi(n) \cdot \rho_N(n)`; it is invariant under conjugation by {lean}`G`, and some lift
of {lean}`q` restricts to {lean}`ρN` exactly when $`\chi` extends to a homomorphism from $`G` to
$`\mu_D`. -/
theorem existsUnique_detSubgroup_restrictionCharacter
    (hρN : (detSubgroupExtension ι D).IsEquivariantLiftOn q ρN)
    (hρ : (detSubgroupToPGL ι D).comp ρ = q) :
    ∃! χ : N →* detSubgroupKernel ι D,
      (∀ n : N, ρ n = detSubgroupKernelToDetSubgroup ι D (χ n) * ρN n) ∧
      (∀ (γ : G) (n : N), χ (MulAut.conjNormal γ n) = χ n) ∧
      ((∃ ρ' : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ' = q ∧ ρ'.comp N.subtype = ρN) ↔
        ∃ ψ : G →* detSubgroupKernel ι D, ∀ n : N, ψ n = χ n) := by
  have hS := range_detSubgroupExtension_inl_le_center ι D
  rw [← detSubgroupExtension_rightHom] at hρ ⊢
  rw [← detSubgroupExtension_inl]
  refine ⟨_, ⟨GroupExtension.restrictionCharacter_spec hS hρN.rightHom_comp hρ,
    GroupExtension.restrictionCharacter_conjNormal hS hρ hρN,
    GroupExtension.exists_lift_restrict_eq_iff hS hρN.rightHom_comp hρ⟩, fun χ hχ => ?_⟩
  exact GroupExtension.restrictionCharacter_unique hS hρN.rightHom_comp hρ hχ.1

/-- *For a discrete group {lean}`G`, some lift of {lean}`q` to $`G_D` restricts to {lean}`ρN`
exactly when the transgression of the class of the character $`\chi` of
{name}`TauCeti.existsUnique_detSubgroup_restrictionCharacter` vanishes.* -/
theorem exists_detSubgroup_lift_restrict_eq_iff_discreteTransgression_eq_zero
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace (Additive (detSubgroupKernel ι D))]
    [IsTopologicalAddGroup (Additive (detSubgroupKernel ι D))]
    [DistribMulAction G (Additive (detSubgroupKernel ι D))]
    [ContinuousSMul G (Additive (detSubgroupKernel ι D))]
    (htriv : ∀ (g : G) (m : Additive (detSubgroupKernel ι D)), g • m = m)
    (hρN : (detSubgroupExtension ι D).IsEquivariantLiftOn q ρN)
    (hρ : (detSubgroupToPGL ι D).comp ρ = q) :
    (∃ ρ' : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ' = q ∧ ρ'.comp N.subtype = ρN) ↔
      ContCohomology.discreteTransgression G (Additive (detSubgroupKernel ι D)) N
        (GroupExtension.restrictionCharacterClass (range_detSubgroupExtension_inl_le_center ι D)
          (ℓ := ρ) (by rwa [detSubgroupExtension_rightHom]) htriv hρN) = 0 := by
  rw [← detSubgroupExtension_rightHom] at hρ ⊢
  exact GroupExtension.exists_lift_restrict_eq_iff_discreteTransgression_eq_zero _ hρ htriv hρN

end TauCeti
