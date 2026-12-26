/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
public import TauCeti.RepresentationTheory.Induction.DimensionShift
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimension shifting in ordinary group cohomology

For a representation $`A` of a group $`G`, the upward dimension-shifting sequence

$`0 \to A \to \operatorname{Coind}_\bot^G A \to \operatorname{dimensionShiftUp}(A) \to 0`

has a middle term whose cohomology vanishes in every positive degree (Shapiro's lemma). Its
connecting homomorphism is therefore an isomorphism
$`H^{n+1}(G, \operatorname{dimensionShiftUp}(A)) \cong H^{n+2}(G, A)`, and surjective in the
remaining degree $`H^0(G, \operatorname{dimensionShiftUp}(A)) \longrightarrow H^1(G, A)`. The same
holds after restriction to any subgroup, so a vanishing hypothesis can be moved between degrees
simultaneously on all subgroups, which is what the inflation-restriction sequence needs.

Only the upward sequence appears here. The downward sequence has $`\operatorname{Ind}_\bot^G A` as
its middle term, which is acyclic for ordinary cohomology only when $`G` is finite; the downward
shift is therefore stated for Tate cohomology instead, in
{name (scope := "TauCeti.RepresentationTheory.Homological.TateCohomology.DimensionShift")}`TauCeti.TateCohomology.dimensionShiftDownIso`.

Each isomorphism below has Mathlib's {name}`groupCohomology.δ` as its forward map, so its naturality
is the existing naturality of $`\delta` and no abstract choice of isomorphism enters.

## Main definitions

* {forward}`TauCeti.groupCohomology.dimensionShiftUpIso`,
  {forward (full := TauCeti.groupCohomology.dimensionShiftUpResIso)}`dimensionShiftUpResIso`: the
  shift as an isomorphism, over $`G` and after restriction to a subgroup.

## Main statements

* {forward}`TauCeti.groupCohomology.dimensionShiftUpIso_hom`,
  {forward (full := TauCeti.groupCohomology.dimensionShiftUpResIso_hom)}`dimensionShiftUpResIso_hom`:
  the shift is Mathlib's connecting homomorphism {name}`groupCohomology.δ` of
  {name}`Rep.dimensionShiftUpSES`.
* {forward}`TauCeti.groupCohomology.isZero_dimensionShiftUp_iff`,
  {forward}`TauCeti.groupCohomology.isZero_res_dimensionShiftUp_iff`: the shift moves a vanishing
  hypothesis between degrees, which is the form the inflation-restriction sequence consumes.
* {forward}`TauCeti.groupCohomology.epi_δ_dimensionShiftUp_zero`,
  {forward}`TauCeti.groupCohomology.epi_δ_res_dimensionShiftUp_zero`: in the remaining degree the
  connecting homomorphism $`H^0(\operatorname{dimensionShiftUp}(A)) \longrightarrow H^1(A)` is only
  surjective, over $`G` and after restriction to a subgroup.

## References

* J. S. Milne, _Class Field Theory_, Chapter II, §1 (dimension shifting, 1.13).
* K. S. Brown, _Cohomology of Groups_, III §7.
* The same statements appear in
  [ClassFieldTheory/Cohomology/Functors/UpDown.lean](https://github.com/kbuzzard/ClassFieldTheory/blob/ccc3323c6750abca25b49b35106f54eb3a398509/ClassFieldTheory/Cohomology/Functors/UpDown.lean)
  in [kbuzzard/ClassFieldTheory](https://github.com/kbuzzard/ClassFieldTheory), commit
  [ccc3323c6750abca25b49b35106f54eb3a398509](https://github.com/kbuzzard/ClassFieldTheory/commit/ccc3323c6750abca25b49b35106f54eb3a398509)
  (Apache-2.0), as the source's lemma that the upward connecting map $`\delta` is an isomorphism,
  the source's lemma that the upward connecting map $`\delta` stays an isomorphism after
  restriction and the source's family of lemmas that $`\delta` is an epimorphism in degree zero;
  they are reimplemented here on Tau Ceti's upward dimension-shifting API and Mathlib's
  {name}`groupCohomology.δ`, with a different degree indexing and without that file's separate
  {name}`CategoryTheory.IsIso` declarations.
-/

public noncomputable section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

-- The sequence is presented through `ShortComplex.mk`, the exposed body of `dimensionShiftUpSES`,
-- so that its terms are visible in the statements. This is the presentation
-- `TauCeti.TateCohomology.dimensionShiftUpIso` uses.

/-- *Dimension shifting* as an isomorphism:
$`H^{n+1}(G, \operatorname{dimensionShiftUp}(A)) \cong H^{n+2}(G, A)`, the connecting homomorphism
of the coinduced sequence, whose middle term has vanishing cohomology in both degrees (Shapiro's
lemma). The forward map is Mathlib's {name}`δ`, so naturality is free; degree $`0` is only an
epimorphism, hence the indexing starts at $`n + 1`. -/
def dimensionShiftUpIso (n : ℕ) :
    groupCohomology (dimensionShiftUp A) (n + 1) ≅ groupCohomology A (n + 2) :=
  (map_cochainsFunctor_shortExact
    (X := ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
      (coindBotUnit_comp_dimensionShiftUpπ A))
    (dimensionShiftUpSES_shortExact A)).δIso
      (n + 1) (n + 2) rfl (isZero_coindBot_succ A.V n) (isZero_coindBot_succ A.V (n + 1))

/-- The dimension-shifting isomorphism is the connecting homomorphism. -/
@[simp]
theorem dimensionShiftUpIso_hom (n : ℕ) :
    (dimensionShiftUpIso A n).hom =
      δ (X := ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
          (coindBotUnit_comp_dimensionShiftUpπ A))
        (dimensionShiftUpSES_shortExact A)
        (n + 1) (n + 2) rfl := (rfl)

/-- Vanishing in degree $`n + 1` of an upward shift is vanishing in degree $`n + 2` of the
original module. This is the form in which the shift is consumed: it moves a vanishing
hypothesis between degrees. -/
@[simp]
theorem isZero_dimensionShiftUp_iff (n : ℕ) :
    IsZero (groupCohomology (dimensionShiftUp A) (n + 1)) ↔
      IsZero (groupCohomology A (n + 2)) :=
  (dimensionShiftUpIso A n).isZero_iff

/-- In the remaining degree the connecting homomorphism
$`H^0(G, \operatorname{dimensionShiftUp}(A)) \longrightarrow H^1(G, A)` is surjective: Shapiro's
lemma only gives vanishing of the coinduced middle term in positive degrees, so degree $`0` has the
input an epimorphism needs but not the second input an isomorphism would need. -/
theorem epi_δ_dimensionShiftUp_zero :
    Epi (δ (X := ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
        (coindBotUnit_comp_dimensionShiftUpπ A))
      (dimensionShiftUpSES_shortExact A) 0 1 rfl) :=
  epi_δ_of_isZero _ 0 (isZero_coindBot_succ A.V 0)

variable (S : Subgroup G)

/-- Dimension shifting after restriction to a subgroup, as an isomorphism:
$`H^{n+1}(S, \operatorname{dimensionShiftUp}(A)) \cong H^{n+2}(S, A)`. The forward map is Mathlib's
{name}`δ`, so naturality is free; degree $`0` is only an epimorphism, hence the indexing starts at
$`n + 1`. -/
def dimensionShiftUpResIso (n : ℕ) :
    groupCohomology (res S.subtype (dimensionShiftUp A)) (n + 1) ≅
      groupCohomology (res S.subtype A) (n + 2) :=
  (map_cochainsFunctor_shortExact
    (X := (ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
      (coindBotUnit_comp_dimensionShiftUpπ A)).map (resFunctor S.subtype))
    (dimensionShiftUpSES_res_shortExact A S.subtype)).δIso (n + 1) (n + 2) rfl
        (isZero_res_coindBot_succ S A.V n) (isZero_res_coindBot_succ S A.V (n + 1))

/-- The restricted dimension-shifting isomorphism is the connecting homomorphism. -/
@[simp]
theorem dimensionShiftUpResIso_hom (n : ℕ) :
    (dimensionShiftUpResIso A S n).hom =
      δ (X := (ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
          (coindBotUnit_comp_dimensionShiftUpπ A)).map (resFunctor S.subtype))
        (dimensionShiftUpSES_res_shortExact A S.subtype) (n + 1) (n + 2) rfl := (rfl)

/-- After restriction to a subgroup, vanishing in degree $`n + 1` of an upward shift is
vanishing in degree $`n + 2` of the original module. Together with the unrestricted form this
moves a vanishing hypothesis between degrees simultaneously on every subgroup. -/
@[simp]
theorem isZero_res_dimensionShiftUp_iff (n : ℕ) :
    IsZero (groupCohomology (res S.subtype (dimensionShiftUp A)) (n + 1)) ↔
      IsZero (groupCohomology (res S.subtype A) (n + 2)) :=
  (dimensionShiftUpResIso A S n).isZero_iff

/-- After restriction to a subgroup, the connecting homomorphism
$`H^0(S, \operatorname{dimensionShiftUp}(A)) \longrightarrow H^1(S, A)` is surjective: Shapiro's
lemma only gives vanishing of the coinduced middle term in positive degrees, so degree $`0` has the
input an epimorphism needs but not the second input an isomorphism would need. -/
theorem epi_δ_res_dimensionShiftUp_zero :
    Epi (δ (X := (ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
        (coindBotUnit_comp_dimensionShiftUpπ A)).map (resFunctor S.subtype))
      (dimensionShiftUpSES_res_shortExact A S.subtype) 0 1 rfl) :=
  epi_δ_of_isZero _ 0 (isZero_res_coindBot_succ S A.V 0)

end TauCeti.groupCohomology
