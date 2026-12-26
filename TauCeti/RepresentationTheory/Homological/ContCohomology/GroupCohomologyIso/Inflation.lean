/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Rep.OfDistribMulAction

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Inflation and restriction against Mathlib's {name}`groupCohomology`

Let $`N` be a normal subgroup of a discrete group $`G` and $`M` a $`G`-module, and write $`A` for
{name}`Rep.ofDistribMulAction` applied to $`\mathbb{Z}`, $`G` and $`M`. Mathlib's
inflation-restriction sequence {name}`groupCohomology.HInfRes` for $`A`, $`N` and $`n` runs

```
Hⁿ(G ⧸ N, A.quotientToInvariants N) → Hⁿ(G, A) → Hⁿ(N, Rep.res N.subtype A)
```

and the explicit five-term sequence of the TauCeti.ContCohomology namespace runs
$`H^n(G / N, M^N) \to H^n(G, M) \to H^n(N, M)` for $`n = 1, 2`. The coefficients $`M^N` of the
explicit quotient cohomology are {name}`FixedPoints.addSubgroup` applied to $`N` and $`M`, while
Mathlib's are the invariants of the restriction of $`A` to $`N` with the representation
{name}`Representation.quotientToInvariants`; both are the same elements of $`M`
({name}`TauCeti.fixedPointsAddEquivQuotientToInvariants`, in
{module}`TauCeti.RepresentationTheory.Rep.OfDistribMulAction`). Along this identification,
{name (full := TauCeti.ContCohomology.explicitH1AddEquivGroupCohomology)}`explicitH1AddEquivGroupCohomology`
and
{name (full := TauCeti.ContCohomology.explicitH2AddEquivGroupCohomology)}`explicitH2AddEquivGroupCohomology`
identify the explicit cohomology of $`G / N` with Mathlib's
({forward}`TauCeti.ContCohomology.explicitH1QuotientIsoGroupCohomology`,
{forward}`TauCeti.ContCohomology.explicitH2QuotientIsoGroupCohomology`), and the comparisons carry
explicit inflation {forward_lean (ns := TauCeti.ContCohomology)}`explicitInfl1`,
{forward_lean (ns := TauCeti.ContCohomology)}`explicitInfl2` to Mathlib's
{name (full := CategoryTheory.ShortComplex.f)}`f` of
{name (full := groupCohomology.HInfRes)}`HInfRes` for $`A`, $`N` and $`n`. Restriction is compared,
for any subgroups matched along a compatible pair, by
{name}`TauCeti.ContCohomology.explicitH1AddEquivGroupCohomology_explicitRes1` and
{name}`TauCeti.ContCohomology.explicitH2AddEquivGroupCohomology_explicitRes2`.

## Main definitions

* {forward}`TauCeti.ContCohomology.explicitH1QuotientIsoGroupCohomology` and
  {forward}`TauCeti.ContCohomology.explicitH2QuotientIsoGroupCohomology`: the explicit
  $`H^n(G / N, M^N)` is Mathlib's $`H^n` of $`G / N` with coefficients
  {name}`Rep.quotientToInvariants` of $`A` and $`N`.

## Main results

* {forward}`TauCeti.ContCohomology.explicitH1IsoGroupCohomology_explicitInfl1` and
  {forward}`TauCeti.ContCohomology.explicitH2IsoGroupCohomology_explicitInfl2`: the comparisons
  carry explicit inflation to Mathlib's inflation.
-/

public section

open CategoryTheory groupCohomology

namespace TauCeti.ContCohomology

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

attribute [local instance] TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology

/-- *Explicit $`H^1(G / N, M^N)` is Mathlib's $`H^1` of $`G / N` with coefficients
{name}`Rep.quotientToInvariants` of $`A` and $`N`*, along
{name}`fixedPointsAddEquivQuotientToInvariants`. -/
noncomputable def explicitH1QuotientIsoGroupCohomology :
    H1 (G ⧸ N) (FixedPoints.addSubgroup N M) ≃+
      groupCohomology ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) 1 :=
  explicitH1AddEquivGroupCohomology (.refl (G ⧸ N)) (fixedPointsAddEquivQuotientToInvariants M N)
    (fixedPointsAddEquivQuotientToInvariants_smul M N)

/-- *Explicit $`H^2(G / N, M^N)` is Mathlib's $`H^2` of $`G / N` with coefficients
{name}`Rep.quotientToInvariants` of $`A` and $`N`*, along
{name}`fixedPointsAddEquivQuotientToInvariants`. -/
noncomputable def explicitH2QuotientIsoGroupCohomology :
    H2 (G ⧸ N) (FixedPoints.addSubgroup N M) ≃+
      groupCohomology ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) 2 :=
  explicitH2AddEquivGroupCohomology (.refl (G ⧸ N)) (fixedPointsAddEquivQuotientToInvariants M N)
    (fixedPointsAddEquivQuotientToInvariants_smul M N)

/-- {name}`explicitH1QuotientIsoGroupCohomology` is the compatible-pair comparison along the
identity of $`G / N` and {name}`fixedPointsAddEquivQuotientToInvariants`. -/
theorem explicitH1QuotientIsoGroupCohomology_def :
    explicitH1QuotientIsoGroupCohomology G M N =
      explicitH1AddEquivGroupCohomology (.refl (G ⧸ N))
        (fixedPointsAddEquivQuotientToInvariants M N)
        (fixedPointsAddEquivQuotientToInvariants_smul M N) := (rfl)

/-- {name}`explicitH2QuotientIsoGroupCohomology` is the compatible-pair comparison along the
identity of $`G / N` and {name}`fixedPointsAddEquivQuotientToInvariants`. -/
theorem explicitH2QuotientIsoGroupCohomology_def :
    explicitH2QuotientIsoGroupCohomology G M N =
      explicitH2AddEquivGroupCohomology (.refl (G ⧸ N))
        (fixedPointsAddEquivQuotientToInvariants M N)
        (fixedPointsAddEquivQuotientToInvariants_smul M N) := (rfl)

/-- {name}`explicitH1QuotientIsoGroupCohomology` sends the class of a cocycle {lean}`z` to the class
of {lean}`z` read in the invariants. -/
theorem explicitH1QuotientIsoGroupCohomology_mk (z : Z1 (G ⧸ N) (FixedPoints.addSubgroup N M))
    (c : cocycles₁ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N))
    (hc : ∀ q, c q = fixedPointsAddEquivQuotientToInvariants M N ((z : G ⧸ N → _) q)) :
    explicitH1QuotientIsoGroupCohomology G M N (z : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      H1π _ c :=
  explicitH1AddEquivGroupCohomology_mk (.refl (G ⧸ N))
    (fixedPointsAddEquivQuotientToInvariants M N)
    (fixedPointsAddEquivQuotientToInvariants_smul M N) z c hc

/-- {name}`explicitH2QuotientIsoGroupCohomology` sends the class of a cocycle {lean}`z` to the class
of {lean}`z` read in the invariants. -/
theorem explicitH2QuotientIsoGroupCohomology_mk (z : Z2 (G ⧸ N) (FixedPoints.addSubgroup N M))
    (c : cocycles₂ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N))
    (hc : ∀ q, c q = fixedPointsAddEquivQuotientToInvariants M N
      ((z : (G ⧸ N) × (G ⧸ N) → _) (q.1, q.2))) :
    explicitH2QuotientIsoGroupCohomology G M N (z : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      H2π _ c :=
  explicitH2AddEquivGroupCohomology_mk (.refl (G ⧸ N))
    (fixedPointsAddEquivQuotientToInvariants M N)
    (fixedPointsAddEquivQuotientToInvariants_smul M N) z c hc

/-- *Explicit inflation in degree one is Mathlib's inflation*: the comparisons carry
{name}`explicitInfl1` to {name (full := CategoryTheory.ShortComplex.f)}`f` of
{name (full := groupCohomology.HInfRes)}`groupCohomology.HInfRes` for $`A`, $`N` and $`1`. -/
theorem explicitH1IsoGroupCohomology_explicitInfl1
    (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitH1IsoGroupCohomology G M (explicitInfl1 G M N x) =
      (HInfRes (Rep.ofDistribMulAction ℤ G M) N 1).f
        (explicitH1QuotientIsoGroupCohomology G M N x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    let c : cocycles₁ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) :=
      ⟨fun q ↦ fixedPointsAddEquivQuotientToInvariants M N ((z : G ⧸ N → _) q),
        (mem_cocycles₁_iff _).2 fun g h ↦ by
          rw [(mem_Z1_iff.1 z.property).2 g h, map_add,
            fixedPointsAddEquivQuotientToInvariants_smul]⟩
    rw [explicitH1QuotientIsoGroupCohomology_mk G M N z c (fun _ ↦ rfl), HInfRes_f,
      H1π_comp_map_apply, explicitInfl1_mk, explicitH1IsoGroupCohomology_mk]
    refine congrArg _ (cocycles₁_ext fun g ↦ ?_)
    rw [TauCeti.groupCohomology.mapCocycles₁_apply, Z1AddEquivCocycles₁_coe, cocyclesMap1_apply]
    simp only [Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.subtype_apply,
      Rep.res_obj_ρ, ConcreteCategory.hom_ofHom, QuotientGroup.mk'_apply]
    -- `quotientToInvariants_lift` is the abbreviation `Submodule.subtype`.
    exact (fixedPointsAddEquivQuotientToInvariants_apply_coe M N _).symm

/-- *Explicit inflation in degree two is Mathlib's inflation*: the comparisons carry
{name}`explicitInfl2` to {name (full := CategoryTheory.ShortComplex.f)}`f` of
{name (full := groupCohomology.HInfRes)}`groupCohomology.HInfRes` for $`A`, $`N` and $`2`. -/
theorem explicitH2IsoGroupCohomology_explicitInfl2
    (x : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitH2IsoGroupCohomology G M (explicitInfl2 G M N x) =
      (HInfRes (Rep.ofDistribMulAction ℤ G M) N 2).f
        (explicitH2QuotientIsoGroupCohomology G M N x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    let c : cocycles₂ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) :=
      ⟨_, (mem_cocycles₂_iff_of_equiv (.refl (G ⧸ N))
        (fixedPointsAddEquivQuotientToInvariants M N)
        (fixedPointsAddEquivQuotientToInvariants_smul M N) z).2 (mem_Z2_iff.1 z.property).2⟩
    rw [explicitH2QuotientIsoGroupCohomology_mk G M N z c (fun _ ↦ rfl), HInfRes_f,
      H2π_comp_map_apply, explicitInfl2_mk, explicitH2IsoGroupCohomology_mk]
    refine congrArg _ (cocycles₂_ext fun g h ↦ ?_)
    rw [TauCeti.groupCohomology.mapCocycles₂_apply, Z2AddEquivCocycles₂_coe, cocyclesMap2_apply]
    simp only [Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.subtype_apply,
      Rep.res_obj_ρ, ConcreteCategory.hom_ofHom, QuotientGroup.mk'_apply]
    -- `quotientToInvariants_lift` is the abbreviation `Submodule.subtype`.
    exact (fixedPointsAddEquivQuotientToInvariants_apply_coe M N _).symm

end TauCeti.ContCohomology
