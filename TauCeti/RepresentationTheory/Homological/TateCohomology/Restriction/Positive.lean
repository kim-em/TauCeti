/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Agent
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction in positive Tate degrees

{module}`TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic` supplies
restriction in degree $`0`, in degree $`-1`, and in every degree at most $`-2`. This file supplies
the positive degrees, so that a restriction map

$$`\operatorname{tateCohomology}(M, r) \longrightarrow
  \operatorname{tateCohomology}(\operatorname{Rep.res}(H.\mathrm{subtype}, M), r)`

is now available in every integer degree $`r`.

In degrees $`\ge 1` the Tate complex is the complex of inhomogeneous cochains, so restriction is the
ordinary restriction of group cohomology, transported through Mathlib's comparison
{name}`TateCohomology.isoGroupCohomology`. On a cochain this is the formula already used by
{name}`groupCohomology.map`: a cochain $`c` on $`G` is pulled back to $`H` along the subgroup
inclusion, $`(h_1 \cdots h_n) \mapsto c (h_1 \cdots h_n)`, and composed with the identity on the
restricted coefficient module.

## Main definitions

* {forward}`TauCeti.TateCohomology.posRes`: restriction in Tate degree $`n + 1`, for
  $`n : \mathbb{N}`.

## Main results

* {forward}`TauCeti.TateCohomology.posRes_comp_isoGroupCohomology_hom`: positive-degree Tate
  restriction is the ordinary cohomological restriction {name}`groupCohomology.map` along
  {name}`Subgroup.subtype` of $`H`, read through Mathlib's comparison
  {name}`TateCohomology.isoGroupCohomology`.
* {forward}`TauCeti.TateCohomology.posRes_natural`: positive-degree Tate restriction is natural in
  the coefficient module, the discrete counterpart of
  {name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality")}`TauCeti.ContinuousCohomology.coeffMap_comp_res`.
* {forward}`TauCeti.TateCohomology.posRes_trans`: positive-degree Tate restriction is transitive
  along a tower of subgroups, the counterpart of
  {name (scope := "TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Trans")}`TauCeti.TateCohomology.negSuccRes_trans`,
  read off {name}`TauCeti.groupCohomology.map_subgroupOf_trans`.

One structural observation is worth recording, because it is not obvious from the statement of
{forward (full := TauCeti.TateCohomology.posRes_trans)}`posRes_trans`. Mathlib's {name}`Rep.res`
does *not* compose: for $`K \le H \le G` the composite
$`\operatorname{Rep.res}((K.\mathrm{subgroupOf}\ H).\mathrm{subtype},
\operatorname{Rep.res}(H.\mathrm{subtype}, M))` is not definitionally
$`\operatorname{Rep.res}(K.\mathrm{subtype}, M)`, and the two have different carrier types (the
type of $`K` viewed as a subgroup of $`H` via {name}`Subgroup.subgroupOf` versus $`\uparrow K`),
so that equality cannot even be stated as an equation of {name}`Rep`s. The composite is therefore
related to the single restriction only through the map along {name}`Subgroup.subgroupOfEquivOfLe`
applied to the hypothesis hKH : $`K \le H` built from
{name (scope := "TauCeti.Algebra.Group.Subgroup.Map")}`Subgroup.subtype_comp_subgroupOfEquivOfLe`
and
{name (scope := "TauCeti.RepresentationTheory.Rep.ChangeOfGroup")}`TauCeti.Rep.isIntertwiningMap_res_res`,
which is why the statement of {forward (full := TauCeti.TateCohomology.posRes_trans)}`posRes_trans`
carries that middle term.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter IV, §6 and Chapter XIV, §4.
* K. S. Brown, _Cohomology of Groups_, Chapter III, §9 and Chapter VI, §5.
-/

public noncomputable section

universe u

open CategoryTheory Rep Representation

namespace TauCeti.TateCohomology

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (M : Rep.{u} R G)
  (H : Subgroup G)

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

/-- *Restriction to a subgroup in Tate degree $`n + 1`, for $`n : \mathbb{N}`.* In positive degrees
the Tate complex is the complex of inhomogeneous cochains, so this is the ordinary restriction of
group cohomology {name}`groupCohomology.map` along {lean}`H.subtype`, transported through
Mathlib's comparison {name}`TateCohomology.isoGroupCohomology`. -/
def posRes (n : ℕ) :
    tateCohomology M ((n + 1 : ℕ)) ⟶ tateCohomology (Rep.res H.subtype M) ((n + 1 : ℕ)) :=
  (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app M ≫
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫
    (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).inv.app
      (Rep.res H.subtype M)

/-- *In positive degrees Tate restriction is the ordinary cohomological restriction* along
{lean}`H.subtype`, read through Mathlib's comparison {name}`TateCohomology.isoGroupCohomology`. -/
@[reassoc (attr := simp)]
theorem posRes_comp_isoGroupCohomology_hom (n : ℕ) :
    posRes M H n ≫
        (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).hom.app
          (Rep.res H.subtype M) =
      (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app M ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) := by
  -- The comparison maps are components of natural isomorphisms between semireducible functors,
  -- so the goal cannot be rewritten: `groupCohomology.map` lands in `groupCohomology`, while the
  -- components of `isoGroupCohomology` land in the objects of `groupCohomology.functor`, and the
  -- two agree only by unfolding that semireducible `def`. The goal is closed instead by cancelling
  -- the comparison isomorphism against its own inverse, as in
  -- `TauCeti.TateCohomology.negSuccRes_comp_negSuccIso_hom`.
  simp only [posRes]
  exact (Iso.eq_comp_inv ((_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).app
    (Rep.res H.subtype M))).1 (by rfl)

/-- *The key square for {forward}`posRes_natural`*: with the comparison isomorphism of each group
given as an argument, restriction of the map {lean}`f` along {lean}`H.subtype` is the restriction of
the restricted map {lean}`f` along {lean}`H.subtype`. -/
private theorem posRes_natural_key {N : Rep.{u} R G} (f : M ⟶ N) (n : ℕ)
    (iG : tateCohomology M ((n + 1 : ℕ)) ≅ groupCohomology M (n + 1))
    (iN : tateCohomology N ((n + 1 : ℕ)) ≅ groupCohomology N (n + 1))
    (jM : tateCohomology (Rep.res H.subtype M) ((n + 1 : ℕ)) ≅
      groupCohomology (Rep.res H.subtype M) (n + 1))
    (jN : tateCohomology (Rep.res H.subtype N) ((n + 1 : ℕ)) ≅
      groupCohomology (Rep.res H.subtype N) (n + 1))
    (rN : tateCohomology N ((n + 1 : ℕ)) ⟶ tateCohomology (Rep.res H.subtype N) ((n + 1 : ℕ)))
    (rM : tateCohomology M ((n + 1 : ℕ)) ⟶ tateCohomology (Rep.res H.subtype M) ((n + 1 : ℕ)))
    (hrN : rN = iN.hom ≫ groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype N)) (n + 1) ≫
      jN.inv)
    (hrM : rM = iG.hom ≫ groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫
      jM.inv)
    (hf : (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map f ≫ iN.hom
      = iG.hom ≫ groupCohomology.map (MonoidHom.id G) f (n + 1))
    (hg : (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map ((Rep.resFunctor H.subtype).map f)
      = jM.hom ≫ groupCohomology.map (MonoidHom.id ↥H) ((Rep.resFunctor H.subtype).map f) (n + 1)
        ≫ jN.inv)
    (hres : groupCohomology.map (MonoidHom.id G) f (n + 1) ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype N)) (n + 1) ≫ jN.inv
      = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫
        groupCohomology.map (MonoidHom.id ↥H) ((Rep.resFunctor H.subtype).map f) (n + 1) ≫
          jN.inv) :
    (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map f ≫ rN
      = rM ≫ (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map
          ((Rep.resFunctor H.subtype).map f) := by
  -- The comparison isomorphisms are taken as arguments typed with `tateCohomology` and
  -- `TauCeti.groupCohomology` rather than as the components of
  -- `TateCohomology.isoGroupCohomology`: that is what makes the square well typed at
  -- `.instances` transparency, and therefore rewritable, exactly as in `posRes_cancel_comparison`.
  rw [hrN, hrM, ← Category.assoc, ← Category.assoc, hf, hg]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← hres]

/-- *Positive-degree Tate restriction is natural in the coefficient module*: restricting along
{lean}`H.subtype` after a map of {lean}`G`-representations is restriction along the restricted map,
in Tate degree $`n + 1`. The discrete counterpart of
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality")}`TauCeti.ContinuousCohomology.coeffMap_comp_res`.
-/
@[reassoc]
theorem posRes_natural {N : Rep.{u} R G} (f : M ⟶ N) (n : ℕ) :
    (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map f ≫ posRes N H n
      = posRes M H n ≫ (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map
          ((Rep.resFunctor H.subtype).map f) := by
  -- The naturality of the two comparison isomorphisms, and of `TauCeti.groupCohomology.resNatTrans`
  -- for the two coefficient maps, restated with `TauCeti.groupCohomology` typing so that
  -- `posRes_natural_key` can rewrite with them: the components of
  -- `TateCohomology.isoGroupCohomology` land in `(TauCeti.groupCohomology.functor _ _ _).obj _`,
  -- which is not syntactically `TauCeti.groupCohomology`, so the `NatTrans` and `NatIso`
  -- naturality do not match the goal as stated.
  have hf : (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map f ≫
      (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app N =
      (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app M ≫
        groupCohomology.map (MonoidHom.id G) f (n + 1) :=
    NatTrans.naturality
      (self := (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom) f
  have hg : (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map ((Rep.resFunctor H.subtype).map f) =
      (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).hom.app (Rep.res H.subtype M)
        ≫ groupCohomology.map (MonoidHom.id ↥H) ((Rep.resFunctor H.subtype).map f) (n + 1) ≫
      (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).inv.app
        (Rep.res H.subtype N) :=
    (NatIso.naturality_2 (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1))
      ((Rep.resFunctor H.subtype).map f)).symm
  have hres : groupCohomology.map (MonoidHom.id G) f (n + 1) ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype N)) (n + 1) ≫
          (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).inv.app
            (Rep.res H.subtype N)
      = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫
        groupCohomology.map (MonoidHom.id ↥H) ((Rep.resFunctor H.subtype).map f) (n + 1) ≫
          (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).inv.app
            (Rep.res H.subtype N) :=
    congrArg (fun x => x ≫
      (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).inv.app (Rep.res H.subtype N))
      (NatTrans.naturality (groupCohomology.resNatTrans (k := R) H.subtype (n + 1)) f)
  exact posRes_natural_key M H f n
    (iG := (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).app M)
    (iN := (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).app N)
    (jM := (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).app (Rep.res H.subtype M))
    (jN := (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).app (Rep.res H.subtype N))
    (rN := posRes N H n) (rM := posRes M H n) (hrN := rfl) (hrM := rfl) hf hg hres

private theorem posRes_cancel_comparison {K H : Subgroup G} (hKH : K ≤ H) (n : ℕ)
    (iG : tateCohomology M ((n + 1 : ℕ)) ≅ groupCohomology M (n + 1))
    (iH : tateCohomology (Rep.res H.subtype M) ((n + 1 : ℕ)) ≅
      groupCohomology (Rep.res H.subtype M) (n + 1))
    (iKs : tateCohomology (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))
        ((n + 1 : ℕ)) ≅
      groupCohomology (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M)) (n + 1))
    (hkey : groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫
        (groupCohomology.map (K.subgroupOf H).subtype
            (𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) (n + 1) ≫
          groupCohomology.map (A := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))
            (B := Rep.res K.subtype M) ((Subgroup.subgroupOfEquivOfLe hKH).symm)
            (Rep.isIntertwiningMap_res_res M
              (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH)).ofRes (n + 1)) =
      groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype M)) (n + 1)) :
    (iG.hom ≫
        (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫ iH.inv)) ≫
        ((iH.hom ≫
            (groupCohomology.map (K.subgroupOf H).subtype
              (𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) (n + 1) ≫ iKs.inv)) ≫
          (iKs.hom ≫
            groupCohomology.map (A := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))
              (B := Rep.res K.subtype M) ((Subgroup.subgroupOfEquivOfLe hKH).symm)
              (Rep.isIntertwiningMap_res_res M
                (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH)).ofRes (n + 1))) =
      iG.hom ≫ groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype M)) (n + 1) := by
  simp only [Category.assoc]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, hkey]

/-- *Tate restriction in positive degrees is transitive along a tower of subgroups*
$`K \le H \le G`: restricting from {lean}`G` to {lean}`H` and then from {lean}`H` to {lean}`K` is
restriction from {lean}`G` to {lean}`K`, once {lean}`K.subgroupOf H` is identified with {lean}`K` by
the Tate map along {lean}`Subgroup.subgroupOfEquivOfLe hKH`. This is the positive-degree counterpart
of
{name (scope := "TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Trans")}`TauCeti.TateCohomology.negSuccRes_trans`.
-/
@[reassoc]
theorem posRes_trans {K H : Subgroup G} (hKH : K ≤ H) (n : ℕ) :
    posRes M H n ≫ posRes (Rep.res H.subtype M) (K.subgroupOf H) n ≫
        TateCohomology.map (Subgroup.subgroupOfEquivOfLe hKH) (Rep.isIntertwiningMap_res_res M
            (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH)).toRes
          ((n + 1 : ℕ)) = posRes M K n := by
  rw [← cancel_mono
    ((_root_.TateCohomology.isoGroupCohomology (G := K) (n + 1)).hom.app
      (Rep.res K.subtype M))]
  simp only [Category.assoc]
  rw [map_comp_isoGroupCohomology_hom _ (IsIntertwiningMap.ofRes (Rep.isIntertwiningMap_res_res M
    (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH))) (by simp)]
  simp only [posRes_comp_isoGroupCohomology_hom]
  exact posRes_cancel_comparison M hKH n
    ((_root_.TateCohomology.isoGroupCohomology (n + 1)).app M)
    ((_root_.TateCohomology.isoGroupCohomology (G := ↥H) (n + 1)).app (Rep.res H.subtype M))
    ((_root_.TateCohomology.isoGroupCohomology (G := ↥(K.subgroupOf H)) (n + 1)).app
      (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M)))
    (TauCeti.groupCohomology.map_subgroupOf_trans M hKH (n + 1))

end TauCeti.TateCohomology
