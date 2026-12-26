/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
import scripts.DocRoles

set_option doc.verso true

/-!
# The two Shapiro maps agree on compact groups

For a compact group $`G`, a subgroup $`U` and a smooth discrete $`U`-representation $`A`, there are
two Shapiro maps out of the cohomology of a module coinduced from $`U` to $`G`:

* the locally constant one, {name}`TauCeti.ContinuousCohomology.shapiroMapTopRep`, on
  {name}`TauCeti.coindTopRep` applied to $`R`, $`G`, $`U` and $`A`: restriction to $`U` followed by
  evaluation at $`1` ({name}`TauCeti.coindCounit`); it is an isomorphism for a closed subgroup of a
  profinite group ({name}`TauCeti.ContinuousCohomology.shapiroIsoTopRep`);
* the continuous-coinduction one, {name}`ContinuousCohomology.resMap` along ι applied to
  {name}`TopRep.coindEvalOne` for ι and A.obj, where $`\iota : U \to G` is the inclusion, on
  Mathlib's {name}`TopRep.coind` of ι and A.obj; it is an isomorphism for a subgroup of a locally
  compact group whose quotient map admits a continuous section
  ({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.LocallyCompact")}`TauCeti.ContinuousCohomology.coindShapiroIso`).

The coefficient isomorphism {name}`TauCeti.coindTopRepIsoCoind` between the two coinduced modules
carries one counit to the other ({name}`TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`).
Consequently, in every degree, the locally constant Shapiro map is the coefficient isomorphism
followed by the continuous-coinduction Shapiro map. For a closed subgroup of a profinite group,
where both maps are isomorphisms, the forward map of
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.LocallyCompact")}`TauCeti.ContinuousCohomology.coindShapiroIso`
is therefore the inverse coefficient isomorphism followed by the forward map of
{name (full := TauCeti.ContinuousCohomology.shapiroIsoTopRep)}`shapiroIsoTopRep`.

The argument follows
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Algebraic")}`TauCeti.ContinuousCohomology.coeffMap_topologicalCoindIsoAlgebraic_comp_algebraicShapiroMap`
in {module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Algebraic`,
which compares the locally constant Shapiro map with the one of algebraic coinduction in the same
way.

## Main results

* {forward}`TauCeti.ContinuousCohomology.coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne`:
  the locally constant Shapiro map
  {name (full := TauCeti.ContinuousCohomology.shapiroMapTopRep)}`shapiroMapTopRep` is the
  coefficient isomorphism followed by the continuous-coinduction Shapiro map
  {name}`ContinuousCohomology.resMap` along ι applied to {name}`TopRep.coindEvalOne` for ι and
  A.obj;
  {forward}`TauCeti.ContinuousCohomology.resMap_coindEvalOne_eq_coeffMap_inv_comp_shapiroMapTopRep`
  is the same statement solved for the continuous-coinduction Shapiro map.

## References

* P. Fust, _Continuous group cohomology and Ext-groups_, Münster J. Math. 15 (2022), 279–304,
  Lemma 2.1.
-/

public section

open CategoryTheory

/-! ### Comparison of the Shapiro maps -/

namespace TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : Subgroup G) (A : SmoothDiscreteTopRep.{u, v, v} R U)

/-- *The two Shapiro maps agree in every degree*: the locally constant Shapiro map
{name}`shapiroMapTopRep` is the coefficient isomorphism {name}`coindTopRepIsoCoind` followed by the
Shapiro map of continuous coinduction, {name}`_root_.ContinuousCohomology.resMap` along $`\iota`
applied to {name}`TopRep.coindEvalOne` for $`\iota` and {lean}`A.obj`, where $`\iota : U \to G` is
the inclusion. -/
@[reassoc]
theorem coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne (n : ℕ) :
    coeffMap (coindTopRepIsoCoind U A).hom n ≫
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype U)
        (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj) n =
      shapiroMapTopRep U A n := by
  have h := map_comp_coeffMap (ContinuousMonoidHom.subgroupSubtype U)
    (TopRep.ofHom (coindCounit R G U A))
    (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj)
    (coindTopRepIsoCoind U A).hom (𝟙 A.obj)
    ((coindTopRepIsoCoind_hom_comp_coindEvalOne U A).trans (Category.comp_id _).symm) n
  rw [coeffMap_id, Category.comp_id] at h
  rw [← h, shapiroMapTopRep_def]

/-- The Shapiro map of continuous coinduction is the inverse coefficient isomorphism
{name}`coindTopRepIsoCoind` followed by the locally constant Shapiro map {name}`shapiroMapTopRep`.
-/
theorem resMap_coindEvalOne_eq_coeffMap_inv_comp_shapiroMapTopRep (n : ℕ) :
    _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype U)
        (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj) n =
      coeffMap (coindTopRepIsoCoind U A).inv n ≫ shapiroMapTopRep U A n := by
  rw [← coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne, ← coeffMap_comp_assoc,
    Iso.inv_hom_id, coeffMap_id, Category.id_comp]

end TauCeti.ContinuousCohomology
