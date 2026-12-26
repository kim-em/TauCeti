/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Agent
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitivity of restriction in group cohomology

Restriction along a tower of subgroups $`K \le H \le G` is transitive: restriction of
$`H^{n+1}(G, M)` to $`H` and then to {name}`Subgroup.subgroupOf` of $`K` in $`H` (written
K.subgroupOf H) is restriction to $`K`, once {name}`Subgroup.subgroupOf` of $`K` in $`H` (written
K.subgroupOf H) is identified with $`K` by the change-of-group map along
{name}`Subgroup.subgroupOfEquivOfLe` applied to the hypothesis hKH that $`K \le H`. This lets the
cohomology of a small subgroup be computed in stages through an intermediate subgroup; it is what
makes Tate restriction in positive degrees
({name (scope := "TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Positive")}`TauCeti.TateCohomology.posRes`)
functorial along a tower of layers of a class formation.

The change-of-group map is unavoidable, because {name}`Rep.res` does not compose: for
$`K \le H \le G` the composite {name}`Rep.res` along the {name}`Subgroup.subtype` of K.subgroupOf H
({name}`Subgroup.subgroupOf` of $`K` in $`H`) applied to {name}`Rep.res` of $`M` along the subtype
of $`H` and the single restriction {name}`Rep.res` of $`M` along the {name}`Subgroup.subtype` of
$`K` are representations of groups with different carrier types (the carrier type of
{name}`Subgroup.subgroupOf` of $`K` in $`H` (K.subgroupOf H) and $`\uparrow K`), so the two cannot
even be compared as representations. The comparison morphism between them is built from
{name}`Subgroup.subtype_comp_subgroupOfEquivOfLe` and {name}`Rep.isIntertwiningMap_res_res`.

## Main results

* {forward}`TauCeti.groupCohomology.map_subgroupOf_trans`: restriction along a tower of subgroups is
  transitive, in every degree $`n` for $`n : \mathbb{N}`.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter IV, §6 and Chapter XIV, §4.
* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982), Chapter I,
  §5 for the composition law of the maps induced on cohomology by homomorphisms, and Chapter III, §9
  for the dual transitivity of the transfer in group homology
  ({name (scope := "TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Trans")}`TauCeti.groupHomology.transfer_trans`).
* Formally: Mathlib's {name}`groupCohomology.map` and its composition law
  {name}`groupCohomology.map_comp`, of
  {module}`Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality`, of which this is
  the case of two inclusions composed with a change of group; and Tau Ceti's
  {name}`Rep.isIntertwiningMap_res_res`, of
  {module}`TauCeti.RepresentationTheory.Rep.ChangeOfGroup`, which is what makes the two restrictions
  of $`M` agree along {name}`Subgroup.subgroupOfEquivOfLe`.
-/

public noncomputable section

universe u

open CategoryTheory Rep Representation

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {R G : Type u} [CommRing R] [Group G] (M : Rep.{u} R G)

/-- *Restriction along a tower of subgroups is transitive*: for $`K \le H \le G` and
$`n : \mathbb{N}`, the map $`H^n(G, M) \longrightarrow H^n(H, \operatorname{Res}_H M)` along
{lean}`H.subtype` followed by the map along {lean}`(K.subgroupOf H).subtype` and then the
change-of-group map along {lean}`Subgroup.subgroupOfEquivOfLe hKH` is restriction
$`H^n(G, M) \longrightarrow H^n(K, \operatorname{Res}_K M)` along {lean}`K.subtype`. Here
{lean}`K.subgroupOf H`, which is {lean}`K` viewed as a subgroup of {lean}`H`, is identified with
{lean}`K` by {lean}`Subgroup.subgroupOfEquivOfLe hKH`, under which the two restrictions of {lean}`M`
agree ({name}`Rep.isIntertwiningMap_res_res`). -/
@[reassoc]
theorem map_subgroupOf_trans {K H : Subgroup G} (hKH : K ≤ H) (n : ℕ) :
    map H.subtype (𝟙 (Rep.res H.subtype M)) n ≫
      map (K.subgroupOf H).subtype
        (𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) n ≫
      map (A := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))
        (B := Rep.res K.subtype M) ((Subgroup.subgroupOfEquivOfLe hKH).symm)
        (Rep.isIntertwiningMap_res_res M
          (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH)).ofRes n =
    map K.subtype (𝟙 (Rep.res K.subtype M)) n := by
  have h₁ := map_comp (A := M) (B := Rep.res H.subtype M)
      (C := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))
      (f := H.subtype) (g := (K.subgroupOf H).subtype)
      (φ := 𝟙 (Rep.res H.subtype M))
      (ψ := 𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) n
  have h₃ := map_comp (A := M)
      (B := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M)) (C := Rep.res K.subtype M)
      (f := H.subtype.comp (K.subgroupOf H).subtype)
      (g := (Subgroup.subgroupOfEquivOfLe hKH).symm)
      (φ := (Rep.resFunctor (K.subgroupOf H).subtype).map (𝟙 (Rep.res H.subtype M)))
      (ψ := (Rep.isIntertwiningMap_res_res M
        (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH)).ofRes) n
  rw [← Category.assoc, h₁.symm]
  have h₁' :
      map (H.subtype.comp (K.subgroupOf H).subtype)
          ((Rep.resFunctor (K.subgroupOf H).subtype).map (𝟙 (Rep.res H.subtype M))) n =
        map (H.subtype.comp (K.subgroupOf H).subtype)
          ((Rep.resFunctor (K.subgroupOf H).subtype).map (𝟙 (Rep.res H.subtype M)) ≫
            𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) n :=
    map_congr rfl (by ext x; simp) n
  rw [h₁'.symm, h₃.symm]
  have hg : (H.subtype.comp (K.subgroupOf H).subtype).comp
      (Subgroup.subgroupOfEquivOfLe hKH).symm = K.subtype := by
    rw [← Subgroup.subtype_comp_subgroupOfEquivOfLe hKH]
    ext x
    simp
  exact map_congr hg (by ext x; simp) n

end TauCeti.groupCohomology
