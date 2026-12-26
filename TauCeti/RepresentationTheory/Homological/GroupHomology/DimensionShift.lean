/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import TauCeti.RepresentationTheory.Induction.DimensionShift
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimension shifting in group homology after restriction to a subgroup

For a representation $`A` of a group $`G`, the downward dimension-shifting sequence

$`0 \to \operatorname{dimensionShiftDown}(A) \to \operatorname{Ind}_{\bot}^{G}(A) \to A \to 0`

has a middle term whose homology over any subgroup $`S` vanishes in every positive degree
({name}`groupHomology.isZero_res_indBot_succ`). Its connecting homomorphism is therefore an
isomorphism $`H_{n+2}(S, A) \cong H_{n+1}(S, \operatorname{dimensionShiftDown}(A))`, so a vanishing
hypothesis on $`S` can be moved between degrees. This is the homological counterpart of
{name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift")}`TauCeti.groupCohomology.dimensionShiftUpResIso`.

The isomorphism has Mathlib's {name}`groupHomology.δ` as its forward map, so its naturality is the
existing naturality of $`\delta` and no abstract choice of isomorphism enters.

## Main definitions

* {forward}`TauCeti.groupHomology.dimensionShiftDownResIso`: the shift after restriction to a
  subgroup, as an isomorphism.

## Main statements

* {forward}`TauCeti.groupHomology.dimensionShiftDownResIso_hom`: the shift is Mathlib's connecting
  homomorphism {name}`groupHomology.δ` of {name}`Rep.dimensionShiftDownSES` restricted to $`S`.
* {forward}`TauCeti.groupHomology.isZero_res_dimensionShiftDown_iff`: the shift moves a vanishing
  hypothesis between degrees.

## References

* K. S. Brown, _Cohomology of Groups_, III §7.
-/

public noncomputable section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (S : Subgroup G)

/-- Dimension shifting after restriction to a subgroup, as an isomorphism:
$`H_{n+2}(S, A) \cong H_{n+1}(S, \operatorname{dimensionShiftDown}(A))`. The forward map is
Mathlib's {name}`δ`, so naturality is free; in degree $`1` the connecting map is only a
monomorphism, hence the indexing starts at $`n + 2`. -/
def dimensionShiftDownResIso (n : ℕ) :
    groupHomology (res S.subtype A) (n + 2) ≅
      groupHomology (res S.subtype (dimensionShiftDown A)) (n + 1) :=
  (map_chainsFunctor_shortExact (dimensionShiftDownSES_res_shortExact A S.subtype)).δIso
    (n + 2) (n + 1) rfl (isZero_res_indBot_succ S A.V (n + 1)) (isZero_res_indBot_succ S A.V n)

/-- The restricted dimension-shifting isomorphism is the connecting homomorphism. -/
@[simp]
theorem dimensionShiftDownResIso_hom (n : ℕ) :
    (dimensionShiftDownResIso A S n).hom =
      δ (dimensionShiftDownSES_res_shortExact A S.subtype) (n + 2) (n + 1) rfl := (rfl)

/-- After restriction to a subgroup, vanishing in degree $`n + 1` of a downward shift is vanishing
in degree $`n + 2` of the original module. -/
@[simp]
theorem isZero_res_dimensionShiftDown_iff (n : ℕ) :
    IsZero (groupHomology (res S.subtype (dimensionShiftDown A)) (n + 1)) ↔
      IsZero (groupHomology (res S.subtype A) (n + 2)) :=
  (dimensionShiftDownResIso A S n).isZero_iff.symm

end TauCeti.groupHomology
