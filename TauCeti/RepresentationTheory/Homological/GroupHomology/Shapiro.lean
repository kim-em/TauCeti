/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Homological.Resolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse of Shapiro's isomorphism in homology is the corestriction of the unit

For a subgroup $`S \le G` and an $`S`-representation $`A`, Mathlib's homological Shapiro isomorphism
{name}`groupHomology.indIso` $`A` $`n`, an isomorphism
$`H_n(G, \operatorname{Ind}_S^G A) \cong H_n(S, A)`, is constructed through
$`\operatorname{Tor}`: it compares the bar resolution of $`S` with the restriction to $`S` of the
bar resolution of $`G`. This file identifies its inverse with an explicit map. It is the
change-of-group map

$`H_n(S, A) \longrightarrow H_n(G, \operatorname{Ind}_S^G A)`

along $`S \le G`, induced by the unit
$`A \longrightarrow \operatorname{Res}_S \operatorname{Ind}_S^G A`, $`a \mapsto 1 \otimes a`, of
induction–restriction. On inhomogeneous chains it sends $`a \cdot (s_1, \ldots, s_n)` to
$`(1 \otimes a) \cdot (s_1, \ldots, s_n)`.

The explicit form is what makes Shapiro's isomorphism usable against the rest of Mathlib's
functoriality: its inverse is a {name}`groupHomology.map`, so it composes with corestriction and
coefficient maps by {name}`groupHomology.map_comp`. In particular, corestriction from $`S` to $`G`
becomes the map induced by the counit
$`\operatorname{Ind}_S^G \operatorname{Res}_S B \longrightarrow B`, which is what gives the
homological transfer the normalization $`\operatorname{cor} \circ \operatorname{res} = [G : S]`.

This is the homological counterpart of
{name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro")}`TauCeti.groupCohomology.coindIso_hom`.

## Main results

* {forward}`TauCeti.groupHomology.indIso_inv`: the {name (full := CategoryTheory.Iso.inv)}`inv` of
  {name (full := groupHomology.indIso)}`indIso` $`A` $`n` is
  the map {name}`groupHomology.map` along {name}`Subgroup.subtype` $`S \to G` induced in degree
  $`n` by the component at $`A` of the {name (full := CategoryTheory.Adjunction.unit)}`unit` of
  {name}`Rep.indResAdjunction`.
* {forward}`TauCeti.groupHomology.indIso_inv_comp_map`: read through Shapiro's isomorphism, the map
  induced by a morphism out of $`\operatorname{Ind}_S^G A` is induced by the unit followed by that
  morphism.
* {forward}`TauCeti.groupHomology.indIso_inv_comp_map_counit`: read through Shapiro's isomorphism,
  corestriction from $`S` to $`G` is the map induced by the counit
  $`\operatorname{Ind}_S^G \operatorname{Res}_S B \longrightarrow B`.
* {forward}`TauCeti.groupHomology.indIso_inv_naturality`,
  {forward}`TauCeti.groupHomology.indIso_hom_naturality`: Shapiro's isomorphism is natural in the
  coefficients.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §6 (Shapiro's lemma) and Chapter III, §8.
-/

public section

open CategoryTheory Finsupp Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

universe u

variable {k G : Type u} [CommRing k] [Group G]
  (S : Subgroup G) (A : Rep.{u} k S)

/-- The chain-level form of {forward}`indIso_inv`: going from inhomogeneous chains of {lean}`S` to
the bar complex of {lean}`S`, along the bar resolution to the restricted bar complex of {lean}`G`,
across the induction–coinvariants identification, and back to inhomogeneous chains of {lean}`G`
sends $`a \cdot (s_1, \ldots, s_n)` to $`(1 \otimes a) \cdot (s_1, \ldots, s_n)`. -/
private theorem shapiroChains :
    (inhomogeneousChainsIso A).hom ≫
      (((coinvariantsTensor k S).obj A).mapHomologicalComplex _).map
        (TauCeti.Rep.barComplex.resChainMap (k := k) S.subtype) ≫
      (NatIso.mapHomologicalComplex (coinvariantsTensorIndNatIso S.subtype A).symm _).hom.app
        (barComplex k G) ≫
      -- Universes pinned: an unsolved `max ?w u u = u` makes this statement slow to elaborate.
      (inhomogeneousChainsIso (ind.{u, u, u, u} S.subtype A)).inv =
    chainsMap S.subtype ((indResAdjunction.{u, u, u, u} k S.subtype).unit.app A) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (lhom_ext fun x a => ?_)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    inhomogeneousChainsIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.symm_hom, Iso.symm_inv,
    LinearEquiv.toModuleIso_inv, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    Functor.mapHomologicalComplex_map_f,
    TauCeti.Rep.barComplex.resChainMap_f, NatIso.mapHomologicalComplex_hom_app_f,
    coinvariantsTensorIndNatIso_inv_app]
  erw [finsuppToCoinvariantsTensorFree_single (A := A) x a]
  simp only [Functor.mapHomologicalComplex_obj_X, Functor.postcompose₂_obj_obj_obj_obj,
    MonoidalCategory.curriedTensor_obj_obj, coinvariantsFunctor_obj_carrier, tensor_V, tensor_ρ,
    Functor.postcompose₂_obj_obj_obj_map, MonoidalCategory.curriedTensor_obj_map,
    coinvariantsFunctor_map_hom, hom_whiskerLeft, Representation.Coinvariants.map_mk,
    Representation.IntertwiningMap.lTensor_apply]
  rw [chainsMap_f_single, TauCeti.Rep.barComplex.resHom_single, map_one,
    coinvariantsTensorIndInv_mk_tmul_indMk, coinvariantsTensorMk_apply]
  refine (coinvariantsTensorFreeToFinsupp_mk_tmul_single _ _ _ _ _).trans ?_
  simp [indResAdjunction, indResHomEquiv]

/-- *The inverse of Shapiro's isomorphism in homology is corestriction of the unit.* The inverse of
the isomorphism $`H_n(G, \operatorname{Ind}_S^G A) \cong H_n(S, A)` of {name}`groupHomology.indIso`
is the change-of-group map along $`S \le G` induced by the unit
$`A \longrightarrow \operatorname{Res}_S \operatorname{Ind}_S^G A`, $`a \mapsto 1 \otimes a`, of
induction–restriction. -/
theorem indIso_inv (n : ℕ) :
    (indIso S A n).inv =
      -- Universes pinned: an unsolved `max ?w u u = u` makes this statement slow to elaborate.
      map S.subtype ((indResAdjunction.{u, u, u, u} k S.subtype).unit.app A) n := by
  -- The comparison, through `Tor`, of the bar resolution of `S` with the restricted bar resolution
  -- of `G` is the map induced on homology by the chain map between them.
  -- `resFunctor` is pinned: with `k` and its universe left open, instance search for the
  -- restricted resolution first fails slowly.
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 _)
    (barResolution k S)
    ((resFunctor.{u} (k := k) S.subtype).mapProjectiveResolution (barResolution k G))
    (TauCeti.Rep.barComplex.resChainMap S.subtype)
    ((TauCeti.Rep.barComplex.resChainMap_f_zero_comp_π S.subtype).trans
      (Category.comp_id _).symm) ((coinvariantsTensor k S).obj A) n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hmap :
      (((coinvariantsTensor k S).obj A).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n).map
          (TauCeti.Rep.barComplex.resChainMap S.subtype) =
        HomologicalComplex.homologyMap
          ((((coinvariantsTensor k S).obj A).mapHomologicalComplex _).map
            (TauCeti.Rep.barComplex.resChainMap S.subtype)) n := by
    rw [CategoryTheory.Functor.comp_map, HomologicalComplex.homologyFunctor_map]
  -- `indIso` is by definition the homology of the Shapiro chain isomorphism preceded by that
  -- comparison and by the identification of inhomogeneous chains with the bar complex. Mathlib's
  -- definition resolves the trivial representation of `S` both by `barResolution k S` and by the
  -- restriction of `barResolution k G`, so its intermediate objects have two syntactic forms and
  -- rewriting inside it is not type-correct; the steps below are applied as terms instead. The
  -- explicit universes on `ind` avoid a slow universe unification (as in Mathlib's `indIso`).
  -- Neither the comparison nor the unfolding of `indIso` is stated as a `have`: elaborating
  -- those long composites re-checks the two resolutions' objects against each other.
  refine (congrArg (fun t => HomologicalComplex.homologyMap
    (inhomogeneousChainsIso A).hom n ≫ t ≫ HomologicalComplex.homologyMap
      ((NatIso.mapHomologicalComplex (coinvariantsTensorIndNatIso S.subtype A).symm _).hom.app
        (barComplex k G) ≫ (inhomogeneousChainsIso (ind.{u, u, u, u} S.subtype A)).inv) n)
    ((Iso.inv_comp_eq _).2 (hnat.trans (congrArg (_ ≫ ·) hmap)))).trans ?_
  exact ((congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n).symm).trans
    (HomologicalComplex.homologyMap_comp _ _ n).symm).trans
    (congrArg (HomologicalComplex.homologyMap · n) (shapiroChains S A))

/-- *Maps out of an induced representation through Shapiro's lemma.* For a morphism
$`f : \operatorname{Ind}_S^G A \longrightarrow B` of {lean}`G`-representations, the inverse of
Shapiro's isomorphism $`H_n(G, \operatorname{Ind}_S^G A) \cong H_n(S, A)` followed by the map
induced by {lean}`f` is the change-of-group map along $`S \le G` induced by the unit
$`A \longrightarrow \operatorname{Res}_S \operatorname{Ind}_S^G A` followed by {lean}`f`. -/
@[reassoc]
theorem indIso_inv_comp_map {B : Rep.{u} k G} (f : ind.{u, u, u, u} S.subtype A ⟶ B) (n : ℕ) :
    (indIso S A n).inv ≫ map (MonoidHom.id G) f n =
      map S.subtype ((indResAdjunction.{u, u, u, u} k S.subtype).unit.app A ≫
        (resFunctor S.subtype).map f) n := by
  rw [indIso_inv]
  exact (map_comp (C := B) S.subtype (MonoidHom.id G)
    ((indResAdjunction.{u, u, u, u} k S.subtype).unit.app A) f n).symm

/-- *Corestriction through Shapiro's lemma.* For a {lean}`G`-representation {lean}`B`, the inverse
of Shapiro's isomorphism
$`H_n(G, \operatorname{Ind}_S^G \operatorname{Res}_S B) \cong H_n(S, \operatorname{Res}_S B)`
followed by the map induced by the counit
$`\operatorname{Ind}_S^G \operatorname{Res}_S B \longrightarrow B` of induction–restriction is
corestriction $`H_n(S, \operatorname{Res}_S B) \longrightarrow H_n(G, B)`. -/
@[reassoc]
theorem indIso_inv_comp_map_counit (B : Rep.{u} k G) (n : ℕ) :
    (indIso S (res S.subtype B) n).inv ≫
        map (MonoidHom.id G) ((indResAdjunction k S.subtype).counit.app B) n =
      map S.subtype (𝟙 (res S.subtype B)) n := by
  rw [indIso_inv, ← map_comp, (indResAdjunction k S.subtype).right_triangle_components B]
  -- `(MonoidHom.id G).comp S.subtype` is `S.subtype` by definition.
  rfl

/-- *The inverse of Shapiro's isomorphism is natural in the coefficients*: for a morphism
$`\varphi : A \longrightarrow B` of {lean}`S`-representations, it intertwines the maps induced by
{lean}`φ` and by $`\operatorname{Ind}_S^G \varphi`. -/
@[reassoc]
theorem indIso_inv_naturality {B : Rep.{u} k S} (φ : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id S) φ n ≫ (indIso S B n).inv =
      (indIso S A n).inv ≫ map (MonoidHom.id G) ((indFunctor k S.subtype).map φ) n := by
  rw [indIso_inv, indIso_inv, ← map_comp, ← map_comp]
  -- Comparing the underlying linear maps through `map_congr` avoids unifying the free universe
  -- of `indResAdjunction` against `map`'s arguments, which costs seconds.
  refine map_congr rfl ?_ n
  exact congrArg (·.hom.toLinearMap) ((indResAdjunction k S.subtype).unit.naturality φ)

/-- *Shapiro's isomorphism is natural in the coefficients*: {name}`indIso_inv_naturality` for
{lean}`(indIso S A n).hom`. -/
@[reassoc]
theorem indIso_hom_naturality {B : Rep.{u} k S} (φ : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) ((indFunctor k S.subtype).map φ) n ≫ (indIso S B n).hom =
      (indIso S A n).hom ≫ map (MonoidHom.id S) φ n := by
  rw [← Iso.inv_comp_eq, ← indIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end TauCeti.groupHomology
