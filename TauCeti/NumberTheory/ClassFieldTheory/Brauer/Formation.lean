/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Inflation from the layers of the units formation into the Brauer group

For a field $`K` with separable closure $`K^s` and absolute Galois group
$`G_K = \operatorname{Gal}(K^s/K)`, the layers $`V \triangleleft G_K` of the formation
{name}`TauCeti.ClassFieldTheory.unitsFormation` of $`K` are the finite layers of the Brauer group
$`\operatorname{Br} K = H^2(G_K, (K^s)^x)`. This file gives *the finite-layer description of the
Brauer group* for this formation: the second cohomology of the layer $`V \triangleleft G_K` of an
open normal subgroup $`V` inflates into $`\operatorname{Br} K`
({forward (full := TauCeti.ClassFieldTheory.brInfl)}`brInfl`); the inflation is injective
({forward (full := TauCeti.ClassFieldTheory.brInfl_injective)}`brInfl_injective`), and every Brauer
class is inflated from some layer
({forward (full := TauCeti.ClassFieldTheory.exists_brInfl_eq)}`exists_brInfl_eq`). This is the map
through which the invariant of the Brauer group is to be transported to the finite layers.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.layerBrLevelEquiv` of $`V`: the second cohomology of the layer
  $`V \triangleleft G_K` as the explicit $`H^2(G_K / V, ((K^s)^x)^V)` of the finite level $`V`.
* {forward}`TauCeti.ClassFieldTheory.brInfl` of $`V`: inflation from the layer
  $`V \triangleleft G_K` into $`\operatorname{Br} K`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.brInfl_injective`: inflation from a layer into
  $`\operatorname{Br} K` is injective.
* {forward}`TauCeti.ClassFieldTheory.brInfl_H2π`: on the class of a layer cocycle, inflation is the
  Brauer class of the inflated cocycle on $`G_K`.
* {forward}`TauCeti.ClassFieldTheory.exists_brInfl_eq`: every Brauer class is inflated from a layer.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §1.
* J.-P. Serre, _Local Fields_, Chapter X, §1.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.groupCohomology ContCohomology

variable {K : Type} [Field K]

/-! ### Inflation from the layers of open normal subgroups into the Brauer group -/

section Inflation

variable (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))

/-- The level of {lean}`V` in {lean}`unitsFormation K`, read through the coefficient dictionary, is
the subgroup of $`(K^s)^x` fixed by {lean}`V`. -/
private theorem map_level_unitsFormation :
    ((unitsFormation K).level V.toOpenSubgroup).toAddSubgroup.map
        (unitsCoeffEquivUnitsFormation K).symm =
      FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K) := by
  ext y
  rw [← AddEquiv.toAddMonoidHom_eq_coe, AddSubgroup.mem_map_equiv, AddEquiv.symm_symm,
    Submodule.mem_toAddSubgroup, Formation.mem_level, FixedPoints.mem_addSubgroup, Subtype.forall]
  refine forall₂_congr fun v _ => ?_
  rw [← unitsCoeffEquivUnitsFormation_smul, (unitsCoeffEquivUnitsFormation K).injective.eq_iff]
  rfl

/-- The coefficient module of the layer $`V \triangleleft G_K` is the fixed points of {lean}`V` in
$`(K^s)^x`. -/
private def ofOpenNormalRepEquiv :
    ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)).V ≃ₗ[ℤ]
      FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K) :=
  (LinearEquiv.ofEq _ _ (congrArg (unitsFormation K).level (NormalLayer.top_ofOpenNormal V))).trans
    (((unitsCoeffEquivUnitsFormation K).symm.addSubgroupMap _).trans
      (AddEquiv.addSubgroupCongr (map_level_unitsFormation V))).toIntLinearEquiv

private theorem ofOpenNormalRepEquiv_apply_coe
    (x : ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)).V) :
    ((ofOpenNormalRepEquiv V x : FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K)) :
      UnitsCoeff K) = (unitsCoeffEquivUnitsFormation K).symm
        ((x : (unitsFormation K).level (NormalLayer.ofOpenNormal V).top) :
          (unitsFormation K).toRep.V) :=
  by
    rw [ofOpenNormalRepEquiv, LinearEquiv.trans_apply, AddEquiv.coe_toIntLinearEquiv,
      AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply,
      AddEquiv.coe_addSubgroupMap_apply, LinearEquiv.coe_ofEq_apply]

/-- *The second cohomology of the layer $`V \triangleleft G_K` is that of the finite level
{lean}`V`*: Mathlib's $`H^2(G_K / V, ((K^s)^x)^V)` of the layer, carried along
{name}`NormalLayer.galOfOpenNormalEquiv`, is the explicit $`H^2` of the discrete finite level by
{name}`TauCeti.ContCohomology.explicitH2IsoGroupCohomology`. The coefficient modules are the same
subgroup of $`(K^s)^x`, the level of {lean}`V`. -/
def layerBrLevelEquiv :
    (NormalLayer.ofOpenNormal V).H (unitsFormation K) 2 ≃+
      H2 (AbsoluteGaloisGroup K ⧸ V.toSubgroup)
        (FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K)) :=
  (groupCohomology.mapIso (NormalLayer.galOfOpenNormalEquiv V) (ofOpenNormalRepEquiv V)
    (fun g => by
      induction g using QuotientGroup.induction_on with
      | H u =>
        refine LinearMap.ext fun x =>
          Subtype.ext ((ofOpenNormalRepEquiv_apply_coe V _).trans ?_)
        rw [NormalLayer.rep_ρ_mk_apply_coe, LinearMap.comp_apply,
          NormalLayer.galOfOpenNormalEquiv_mk]
        refine ((AddEquiv.symm_apply_eq _).2 ?_).trans (congrArg
          (fun y : UnitsCoeff K => (u : AbsoluteGaloisGroup K) • y)
          (ofOpenNormalRepEquiv_apply_coe V x).symm)
        rw [unitsCoeffEquivUnitsFormation_smul, AddEquiv.apply_symm_apply])
    2).toLinearEquiv.toAddEquiv.trans
    (explicitH2IsoGroupCohomology _ _).symm

/-- *Inflation from the layer $`V \triangleleft G_K` into the Brauer group*
$`\operatorname{Br} K = H^2(G_K, (K^s)^x)`: the identification {name}`layerBrLevelEquiv` of the
layer's $`H^2` with the level of {lean}`V`, followed by {name}`brLevelInfl`. It is injective
({forward}`brInfl_injective`), and every Brauer class is inflated from some layer
({forward}`exists_brInfl_eq`). -/
def brInfl : (NormalLayer.ofOpenNormal V).H (unitsFormation K) 2 →+ Br K :=
  (brLevelInfl V).comp (layerBrLevelEquiv V).toAddMonoidHom

/-- {lean}`brInfl V` is {name}`brLevelInfl` after the identification {name}`layerBrLevelEquiv`. -/
@[simp]
theorem brInfl_apply (x : (NormalLayer.ofOpenNormal V).H (unitsFormation K) 2) :
    brInfl V x = brLevelInfl V (layerBrLevelEquiv V x) :=
  (rfl)

/-- *Inflation from a layer into the Brauer group is injective*, by Hilbert 90 for {lean}`V`
({name}`brLevelInfl_injective`). -/
theorem brInfl_injective : Function.Injective (brInfl V) :=
  (brLevelInfl_injective V).comp (layerBrLevelEquiv V).injective

/-- Inflation of the explicit class of a layer cocycle pulled back along a compatible pair that
inverts
{name (full := TauCeti.ClassFieldTheory.NormalLayer.galOfOpenNormalEquiv)}`galOfOpenNormalEquiv` on
Galois groups and is the coefficient dictionary on values. -/
private theorem explicitInfl2_explicitH2IsoGroupCohomology_symm_H2π
    (f : AbsoluteGaloisGroup K ⧸ V.toSubgroup →* (NormalLayer.ofOpenNormal V).Gal)
    (φ : Rep.res f ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)) ⟶
      Rep.ofDistribMulAction ℤ (AbsoluteGaloisGroup K ⧸ V.toSubgroup)
        (FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K)))
    (hf : ∀ q, f q = (NormalLayer.galOfOpenNormalEquiv V).symm q)
    (hφ : ∀ x, (φ.hom x : FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K)) =
      ofOpenNormalRepEquiv V x)
    (c : cocycles₂ ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)))
    (z : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (hz : ∀ g h : AbsoluteGaloisGroup K,
      (z : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (g, h) =
        (unitsCoeffEquivUnitsFormation K).symm
          (c ((NormalLayer.galOfOpenNormalEquiv V).symm (g : AbsoluteGaloisGroup K ⧸ V.toSubgroup),
            (NormalLayer.galOfOpenNormalEquiv V).symm (h : AbsoluteGaloisGroup K ⧸ V.toSubgroup)) :
            (unitsFormation K).level (NormalLayer.ofOpenNormal V).top)) :
    explicitInfl2 _ (UnitsCoeff K) V.toSubgroup ((explicitH2IsoGroupCohomology _ _).symm
      (H2π _ (mapCocycles₂ f φ c))) = (z : H2 _ _) := by
  rw [explicitH2IsoGroupCohomology_symm_H2π, explicitInfl2_mk]
  refine congrArg _ (Subtype.ext (funext fun p =>
    (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ p.1 p.2).trans ?_))
  rw [Z2AddEquivCocycles₂_symm_coe, TauCeti.groupCohomology.mapCocycles₂_apply]
  refine (congrArg Subtype.val (hφ _)).trans ?_
  rw [ofOpenNormalRepEquiv_apply_coe, hf, hf, Subgroup.quotientMkContinuousMonoidHom_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply, hz]

/-- *Inflation into the Brauer group on cocycle classes.* {lean}`brInfl V` sends the class of a
$`2`-cocycle {lean}`c` of the layer $`V \triangleleft G_K` to the Brauer class of every continuous
$`2`-cocycle {lean}`z` on $`G_K` whose value at $`(g, h)` is the value of {lean}`c` at the classes
of $`g` and $`h` in $`G_K / V`, read in $`(K^s)^x`. -/
theorem brInfl_H2π (c : cocycles₂ ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)))
    (z : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (hz : ∀ g h : AbsoluteGaloisGroup K,
      (z : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (g, h) =
        (unitsCoeffEquivUnitsFormation K).symm
          (c ((NormalLayer.galOfOpenNormalEquiv V).symm (g : AbsoluteGaloisGroup K ⧸ V.toSubgroup),
            (NormalLayer.galOfOpenNormalEquiv V).symm (h : AbsoluteGaloisGroup K ⧸ V.toSubgroup)) :
            (unitsFormation K).level (NormalLayer.ofOpenNormal V).top)) :
    brInfl V (H2π _ c) = unitsRepH2Equiv K (z : H2 _ _) := by
  rw [brInfl_apply, brLevelInfl_apply]
  refine congrArg (unitsRepH2Equiv K) (Eq.trans (congrArg (fun y => explicitInfl2 _ (UnitsCoeff K)
    V.toSubgroup ((explicitH2IsoGroupCohomology _ _).symm y)) (groupCohomology.H2π_comp_map_apply
      (NormalLayer.galOfOpenNormalEquiv V).symm.toMonoidHom _ c))
    -- The pair is the one defining `layerBrLevelEquiv`, so both hypotheses hold by definition.
    (explicitInfl2_explicitH2IsoGroupCohomology_symm_H2π V _ _ (fun _ => rfl) (fun _ => rfl) c z
      hz))

variable (K) in
/-- *Every Brauer class is inflated from a layer* $`V \triangleleft G_K` of the formation of units
({name}`exists_brLevelInfl_eq`). -/
theorem exists_brInfl_eq (x : Br K) :
    ∃ (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
      (y : (NormalLayer.ofOpenNormal V).H (unitsFormation K) 2), brInfl V y = x := by
  obtain ⟨V, y, rfl⟩ := exists_brLevelInfl_eq x
  exact ⟨V, (layerBrLevelEquiv V).symm y, by rw [brInfl_apply, AddEquiv.apply_symm_apply]⟩

variable {V} in
/-- If the trivial subgroup is open, its layer contains every Brauer class. -/
theorem brInfl_surjective_of_toSubgroup_eq_bot
    (hV : V.toSubgroup = ⊥) : Function.Surjective (brInfl V) := by
  intro x
  obtain ⟨U, y, hy⟩ := exists_brLevelInfl_eq x
  have hVU : V ≤ U := by
    intro g hg
    have hg' : g ∈ V.toSubgroup := hg
    have hg1 : g = 1 := by simpa [hV] using hg'
    rw [hg1]
    exact one_mem U
  refine ⟨(layerBrLevelEquiv V).symm
    (explicitFiniteQuotientTransition2 _ (UnitsCoeff K) U V hVU y), ?_⟩
  rw [brInfl_apply, AddEquiv.apply_symm_apply,
    brLevelInfl_explicitFiniteQuotientTransition2 hVU, hy]

end Inflation

end TauCeti.ClassFieldTheory
