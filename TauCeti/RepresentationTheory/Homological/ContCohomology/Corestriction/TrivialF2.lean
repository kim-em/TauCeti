/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2
import scripts.DocRoles

set_option doc.verso true

/-!
# Corestriction with trivial $`\mathbb{F}_2` coefficients

For an open subgroup $`U` of finite index in a profinite group $`G`, all-degree corestriction
{name}`TauCeti.ContinuousCohomology.corestriction` is stated for the coefficient object
$`\operatorname{ofDiscreteModule}(\mathbb{Z}, U, M)` of a discrete $`G`-module $`M`. With $`M` the
carrier of the trivial $`\mathbb{F}_2` object, both ends of that map are the trivial $`\mathbb{F}_2`
objects $`\operatorname{trivialF2}(U)` and $`\operatorname{trivialF2}(G)`, but only up to
propositional equalities of coefficient objects. This file reads corestriction through those
equalities, giving the map $`H^n(U, \mathbb{F}_2) \longrightarrow H^n(G, \mathbb{F}_2)` that pairs
with the trivial-coefficient restriction {name}`TauCeti.trivialF2ResMap`, and transports the
identity $`\operatorname{cor} \circ \operatorname{res} = [G : U]`.

## Main definitions

* {forward}`TauCeti.trivialF2CorMap`: corestriction
  $`H^n(U, \mathbb{F}_2) \longrightarrow H^n(G, \mathbb{F}_2)` with trivial coefficients.

## Main results

* {forward}`TauCeti.ofDiscreteModule_subgroup_trivialF2`: over a subgroup $`U`, the coefficient
  dictionary recovers the trivial $`\mathbb{F}_2` object of $`U`.
* {forward}`TauCeti.trivialF2ResMap_comp_trivialF2CorMap`,
  {forward}`TauCeti.trivialF2CorMap_trivialF2ResMap`: restriction followed by corestriction is
  multiplication by the index $`[G : U]`.
* {forward}`TauCeti.trivialF2ResMap_explicitH1AddEquivContinuousCohomology`,
  {forward}`TauCeti.trivialF2ResMap_explicitH2AddEquivContinuousCohomology`: in degrees one and two,
  restriction is explicit restriction of cocycles.
* {forward}`TauCeti.trivialF2CorMap_explicitH1AddEquivContinuousCohomology`,
  {forward}`TauCeti.trivialF2CorMap_explicitH2AddEquivContinuousCohomology`: in degrees one and two,
  corestriction is the explicit transversal formula on cocycles.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.5.7).
-/

public section

namespace TauCeti

open CategoryTheory

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [U.FiniteIndex] in
/-- Over a subgroup {lean}`U`, the coefficient object of the carrier of {lean}`trivialF2 G` is
{lean}`trivialF2 U`: it is the restriction of
{lean}`ofDiscreteModule ℤ G (trivialF2 G).V = trivialF2 G` ({name}`res_ofDiscreteModule`,
{name}`ofDiscreteModule_trivialF2`, {name}`res_trivialF2_hom`). This types the transport of an
operation stated for $`\operatorname{ofDiscreteModule}(\mathbb{Z}, U, M)`, such as corestriction, to
trivial $`\mathbb{F}_2` coefficients. -/
-- Not `@[simp]`: this is an equation between objects, used to type transports rather than to
-- rewrite inside them.
theorem ofDiscreteModule_subgroup_trivialF2 :
    ofDiscreteModule ℤ U (trivialF2 G).V = trivialF2 U := by
  rw [← res_ofDiscreteModule, ofDiscreteModule_trivialF2, res_trivialF2_hom]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [U.FiniteIndex] in
/-- Transport along {name}`ofDiscreteModule_subgroup_trivialF2` preserves the underlying
{lean}`ZMod 2` value. -/
theorem trivialF2Equiv_eqToHom_ofDiscreteModule_subgroup_trivialF2
    (x : (ofDiscreteModule ℤ U (trivialF2 G).V).V) :
    trivialF2Equiv U (eqToHom (ofDiscreteModule_subgroup_trivialF2 G U) x) =
      trivialF2Equiv G x := by
  rw [TopRep.eqToHom_hom_apply]
  exact trivialF2Equiv_cast G (H := U) _ x

/-- *Corestriction with trivial $`\mathbb{F}_2` coefficients*,
$`H^n(U, \mathbb{F}_2) \longrightarrow H^n(G, \mathbb{F}_2)`, for an open finite-index subgroup
{lean}`U` of a profinite group {lean}`G`: all-degree corestriction
{name}`TauCeti.ContinuousCohomology.corestriction` at the carrier of {lean}`trivialF2 G`, read
through the identifications of both coefficient objects with the trivial $`\mathbb{F}_2` objects. -/
noncomputable def trivialF2CorMap (n : ℕ) :
    continuousCohomology n (trivialF2 U) ⟶ continuousCohomology n (trivialF2 G) :=
  eqToHom (congrArg (continuousCohomology n) (ofDiscreteModule_subgroup_trivialF2 G U).symm) ≫
    ContinuousCohomology.corestriction U (trivialF2 G).V hU n ≫
      eqToHom (congrArg (continuousCohomology n) (ofDiscreteModule_trivialF2 G))

/-- The defining equation of corestriction with trivial $`\mathbb{F}_2` coefficients. -/
theorem trivialF2CorMap_def (n : ℕ) :
    trivialF2CorMap G U hU n =
      eqToHom (congrArg (continuousCohomology n) (ofDiscreteModule_subgroup_trivialF2 G U).symm) ≫
        ContinuousCohomology.corestriction U (trivialF2 G).V hU n ≫
          eqToHom (congrArg (continuousCohomology n) (ofDiscreteModule_trivialF2 G)) :=
  (rfl)

/-- *$`\operatorname{cor} \circ \operatorname{res} = [G : U]` with trivial $`\mathbb{F}_2`
coefficients*, in every degree (NSW (1.5.7)). -/
theorem trivialF2ResMap_comp_trivialF2CorMap (n : ℕ) :
    trivialF2ResMap G U n ≫ trivialF2CorMap G U hU n =
      U.index • 𝟙 (continuousCohomology n (trivialF2 G)) := by
  -- Generalize the target coefficient object, so that its identification with
  -- `ofDiscreteModule ℤ G (trivialF2 G).V` can be substituted away; the claim is then the general
  -- identity `res_comp_corestriction`.
  have key : ∀ (X : TopRep ℤ G) (hX : ofDiscreteModule ℤ G (trivialF2 G).V = X),
      ContinuousCohomology.res U X n ≫
          eqToHom (congrArg (fun Z => continuousCohomology n (TopRep.res U.subtype Z))
            hX.symm) ≫
          ContinuousCohomology.corestriction U (trivialF2 G).V hU n ≫
            eqToHom (congrArg (continuousCohomology n) hX) =
        U.index • 𝟙 (continuousCohomology n X) := by
    rintro X rfl
    simp only [eqToHom_refl, Category.id_comp]
    -- Not `rw [Category.comp_id]`: the middle objects `TopRep.res U.subtype (ofDiscreteModule …)`
    -- and `ofDiscreteModule ℤ U …` agree only by unfolding (`res_ofDiscreteModule`), so the goal
    -- is not type-correct at the transparency `rw` abstracts at.
    exact (congrArg (ContinuousCohomology.res U _ n ≫ ·) (Category.comp_id _)).trans
      (ContinuousCohomology.res_comp_corestriction U (trivialF2 G).V hU n)
  rw [trivialF2ResMap_def, trivialF2CorMap_def, Category.assoc, eqToHom_trans_assoc]
  exact key _ (ofDiscreteModule_trivialF2 G)

/-- *$`\operatorname{cor}(\operatorname{res}(x)) = [G : U] \cdot x`* with trivial $`\mathbb{F}_2`
coefficients, for every class $`x \in H^n(G, \mathbb{F}_2)`. -/
@[simp]
theorem trivialF2CorMap_trivialF2ResMap (n : ℕ)
    (x : continuousCohomology n (trivialF2 G)) :
    trivialF2CorMap G U hU n (trivialF2ResMap G U n x) = U.index • x := by
  have h := ConcreteCategory.congr_hom (trivialF2ResMap_comp_trivialF2CorMap G U hU n) x
  simp only [ConcreteCategory.comp_apply] at h
  exact h

omit [CompactSpace G] [TotallyDisconnectedSpace G] [U.FiniteIndex] in
open ContCohomology in
/-- *Degree-one restriction with trivial $`\mathbb{F}_2` coefficients is explicit restriction of
cocycles.* A class of $`H^1(G, \mathbb{F}_2)` presented by an explicit cocycle valued in the carrier
of {lean}`trivialF2 G` is sent to the class of its restriction
{name}`TauCeti.ContCohomology.explicitRes1` to {lean}`U`, both read in continuous cohomology through
the identifications of the coefficient objects with the trivial $`\mathbb{F}_2` objects. -/
theorem trivialF2ResMap_explicitH1AddEquivContinuousCohomology (x : H1 G (trivialF2 G).V) :
    trivialF2ResMap G U 1
        ((eqToHom (congrArg (continuousCohomology 1) (ofDiscreteModule_trivialF2 G))).hom
          (explicitH1AddEquivContinuousCohomology G (trivialF2 G).V x)) =
      (eqToHom (congrArg (continuousCohomology 1) (ofDiscreteModule_subgroup_trivialF2 G U))).hom
        (explicitH1AddEquivContinuousCohomology U (trivialF2 G).V (explicitRes1 G _ U x)) := by
  let φ := ContinuousMonoidHom.subgroupSubtype U
  have hf (s : U) (m : (trivialF2 G).V) :
      AddMonoidHom.id (trivialF2 G).V (φ s • m) = s • AddMonoidHom.id (trivialF2 G).V m :=
    rfl
  -- The carrier identification is stated as a term rather than by rewriting: `m` lives in
  -- `(trivialF2 G).V` but is transported out of `ofDiscreteModule ℤ U (trivialF2 G).V`, so the
  -- goal is only type-correct up to unfolding and `rw` cannot abstract it.
  have hmap := eqToHom_comp_trivialF2Map φ (ofDiscreteModule_trivialF2 G)
    (ofDiscreteModule_subgroup_trivialF2 G U) (AddMonoidHom.id (trivialF2 G).V) hf
    (fun m ↦ (trivialF2Equiv_eqToHom_ofDiscreteModule_subgroup_trivialF2 G U m).trans
      (congrArg (trivialF2Equiv G) (eqToHom_ofDiscreteModule_trivialF2_apply G m).symm)) 1
  have happ := ConcreteCategory.congr_hom hmap
    (explicitH1AddEquivContinuousCohomology G (trivialF2 G).V x)
  have hnat := explicitH1AddEquivContinuousCohomology_map G (trivialF2 G).V U
    (trivialF2 G).V φ (AddMonoidHom.id (trivialF2 G).V) hf x
  rw [trivialF2Map_subgroupSubtype, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hnat, ← explicitRes1_eq_explicitMap1] at happ
  exact happ

omit [CompactSpace G] [TotallyDisconnectedSpace G] [U.FiniteIndex] in
open ContCohomology in
/-- *Degree-two restriction with trivial $`\mathbb{F}_2` coefficients is explicit restriction of
cocycles.* A class of $`H^2(G, \mathbb{F}_2)` presented by an explicit cocycle valued in the carrier
of {lean}`trivialF2 G` is sent to the class of its restriction
{name}`TauCeti.ContCohomology.explicitRes2` to {lean}`U`, both read in continuous cohomology through
the identifications of the coefficient objects with the trivial $`\mathbb{F}_2` objects. -/
theorem trivialF2ResMap_explicitH2AddEquivContinuousCohomology [LocallyCompactSpace G]
    [LocallyCompactSpace U] (x : H2 G (trivialF2 G).V) :
    trivialF2ResMap G U 2
        ((eqToHom (congrArg (continuousCohomology 2) (ofDiscreteModule_trivialF2 G))).hom
          (explicitH2AddEquivContinuousCohomology G (trivialF2 G).V x)) =
      (eqToHom (congrArg (continuousCohomology 2) (ofDiscreteModule_subgroup_trivialF2 G U))).hom
        (explicitH2AddEquivContinuousCohomology U (trivialF2 G).V (explicitRes2 G _ U x)) := by
  let φ := ContinuousMonoidHom.subgroupSubtype U
  have hf (s : U) (m : (trivialF2 G).V) :
      AddMonoidHom.id (trivialF2 G).V (φ s • m) = s • AddMonoidHom.id (trivialF2 G).V m :=
    rfl
  -- As in degree one, the carrier identification is stated as a term: `m` lives in
  -- `(trivialF2 G).V` but is transported out of `ofDiscreteModule ℤ U (trivialF2 G).V`.
  have hmap := eqToHom_comp_trivialF2Map φ (ofDiscreteModule_trivialF2 G)
    (ofDiscreteModule_subgroup_trivialF2 G U) (AddMonoidHom.id (trivialF2 G).V) hf
    (fun m ↦ (trivialF2Equiv_eqToHom_ofDiscreteModule_subgroup_trivialF2 G U m).trans
      (congrArg (trivialF2Equiv G) (eqToHom_ofDiscreteModule_trivialF2_apply G m).symm)) 2
  have happ := ConcreteCategory.congr_hom hmap
    (explicitH2AddEquivContinuousCohomology G (trivialF2 G).V x)
  have hnat := explicitH2AddEquivContinuousCohomology_map G (trivialF2 G).V U
    (trivialF2 G).V φ (AddMonoidHom.id (trivialF2 G).V) hf x
  rw [trivialF2Map_subgroupSubtype, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hnat, ← explicitRes2_eq_explicitMap2] at happ
  exact happ

open ContCohomology in
/-- *Degree-one corestriction with trivial $`\mathbb{F}_2` coefficients is the explicit transversal
formula.* A class of $`H^1(U, \mathbb{F}_2)` presented by an explicit cocycle valued in the carrier
of {lean}`trivialF2 G` is sent to the class of its explicit corestriction
{name}`TauCeti.ContCohomology.explicitCor1`, both read in continuous cohomology through the
identifications of the coefficient objects with the trivial $`\mathbb{F}_2` objects. -/
theorem trivialF2CorMap_explicitH1AddEquivContinuousCohomology (x : H1 U (trivialF2 G).V) :
    trivialF2CorMap G U hU 1
        ((eqToHom (congrArg (continuousCohomology 1) (ofDiscreteModule_subgroup_trivialF2 G U))).hom
          (explicitH1AddEquivContinuousCohomology U (trivialF2 G).V x)) =
      (eqToHom (congrArg (continuousCohomology 1) (ofDiscreteModule_trivialF2 G))).hom
        (explicitH1AddEquivContinuousCohomology G (trivialF2 G).V
          (explicitCor1 G (trivialF2 G).V U hU x)) := by
  rw [trivialF2CorMap_def, ← ConcreteCategory.comp_apply, ← Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, ConcreteCategory.comp_apply,
    ContinuousCohomology.explicitH1AddEquivContinuousCohomology_corestriction]

open ContCohomology in
/-- *Degree-two corestriction with trivial $`\mathbb{F}_2` coefficients is the explicit transversal
formula*, under the degree-two comparison and the canonical coefficient identifications. -/
theorem trivialF2CorMap_explicitH2AddEquivContinuousCohomology (x : H2 U (trivialF2 G).V) :
    let _ : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
    trivialF2CorMap G U hU 2
        ((eqToHom (congrArg (continuousCohomology 2) (ofDiscreteModule_subgroup_trivialF2 G U))).hom
          (explicitH2AddEquivContinuousCohomology U (trivialF2 G).V x)) =
      (eqToHom (congrArg (continuousCohomology 2) (ofDiscreteModule_trivialF2 G))).hom
        (explicitH2AddEquivContinuousCohomology G (trivialF2 G).V
          (explicitCor2 G (trivialF2 G).V U hU x)) := by
  let _ : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  dsimp only
  rw [trivialF2CorMap_def, ← ConcreteCategory.comp_apply, ← Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, ConcreteCategory.comp_apply,
    ContinuousCohomology.explicitH2AddEquivContinuousCohomology_corestriction]

end TauCeti
