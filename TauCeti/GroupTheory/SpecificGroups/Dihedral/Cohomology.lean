/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Quotient.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Quotient.Inversion
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Second cohomology class of the dihedral rotation extension

Through {name}`Subgroup.exists_complement_iff_cohomologyClass_eq_zero` and the semidirect
decomposition $`\operatorname{DihedralGroup}(n) = C_n \rtimes C_2`
({name}`TauCeti.isComplement'_dihedralRotations_zpowers_sr`), the quotient extension class of
{forward_lean}`TauCeti.dihedralRotations n` in
$`H^2(\operatorname{DihedralGroup}(n) / \operatorname{dihedralRotations}(n), \operatorname{dihedralRotations}(n))`
vanishes at every $`n : \mathbb{N}` (including the infinite dihedral group at $`n = 0`, $`V_4` at
$`n = 2`, and $`D_8` at $`n = 4`).

Every reflection inverts the rotations, so through
$`\operatorname{DihedralGroup}(n) / C_n \simeq_{*} C_2` and the rotation coordinate
$`C_n \simeq_{*} \operatorname{ZMod}(n)` this cohomology is that of $`C_2` acting on
{forward_lean}`ZMod n` by negation ({forward}`TauCeti.dihedralRotationsGroupCohomologyIsoNeg`), and
there too the class is zero.

This is separated from {module}`TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic` so the subgroup
and recognition API of {name}`DihedralGroup` does not pull in group cohomology.

## Main definitions

* {forward}`TauCeti.dihedralRotationsGroupCohomologyIsoNeg`: the cohomology of the rotation quotient
  module of {forward_lean}`DihedralGroup n`, identified with that of $`C_2` acting on
  {forward_lean}`ZMod n` by negation.

## Main results

* {forward}`TauCeti.cohomologyClass_dihedralRotations_eq_zero`: the quotient extension class of
  {forward_lean (ns := TauCeti)}`dihedralRotations n` vanishes in $`H^2` for every
  $`n : \mathbb{N}`.
* {forward}`TauCeti.dihedralRotationsGroupCohomologyIsoNeg_def`: that identification is
  {name}`Subgroup.quotientGroupCohomologyIsoNeg` for a reflection and the rotation coordinate.
* {forward}`TauCeti.dihedralRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_eq_zero`: the class
  also vanishes in $`H^2(C_2, \operatorname{ZMod}(n))`.
-/

public section

open CategoryTheory

open scoped IsMulCommutative

namespace TauCeti

attribute [local instance] Subgroup.quotientConjugationAction

/-- The quotient extension class of the cyclic rotation subgroup in {lean}`DihedralGroup n` vanishes
in $`H^2` at every $`n : \mathbb{N}` (including $`D_8` at $`n = 4` and $`V_4` at $`n = 2`),
reflecting the semidirect decomposition $`\operatorname{DihedralGroup}(n) = C_n \rtimes C_2`. -/
theorem cohomologyClass_dihedralRotations_eq_zero (n : ℕ)
    (σ : (dihedralRotations n).quotientExtension.Section) (hσ : σ 1 = 1) :
    (GroupExtension.factorSet σ hσ
      (dihedralRotations n).quotientExtension_inducesAction).cohomologyClass = 0 :=
  ((dihedralRotations n).exists_complement_iff_cohomologyClass_eq_zero σ hσ).mp
    ⟨_, isComplement'_dihedralRotations_zpowers_sr 0⟩

/-- The cohomology of the quotient module of {lean}`DihedralGroup m` on its rotations, identified
with the cohomology of $`C_2` acting on {lean}`ZMod m` by negation through
$`\operatorname{DihedralGroup}(m) / C_m \simeq_{*} C_2` and the rotation coordinate
$`C_m \simeq_{*} \operatorname{ZMod}(m)`. -/
noncomputable def dihedralRotationsGroupCohomologyIsoNeg (m k : ℕ) :
    groupCohomology (Rep.ofMulDistribMulAction (DihedralGroup m ⧸ dihedralRotations m)
        (dihedralRotations m)) k ≅
      groupCohomology ((AddEquiv.neg (ZMod m)).cyclicRep (AddEquiv.iterate_neg_two _)) k :=
  Subgroup.quotientGroupCohomologyIsoNeg (index_dihedralRotations m)
    (sr_notMem_dihedralRotations 0)
    (fun _ hx ↦ conj_eq_inv_of_notMem_dihedralRotations (sr_notMem_dihedralRotations 0) hx)
    (dihedralRotationsMulEquiv m) k

/-- {name}`TauCeti.dihedralRotationsGroupCohomologyIsoNeg` is
{name}`Subgroup.quotientGroupCohomologyIsoNeg` for the reflection $`\operatorname{sr}(0)` and the
rotation coordinate {lean}`dihedralRotationsMulEquiv m`. -/
theorem dihedralRotationsGroupCohomologyIsoNeg_def (m k : ℕ) :
    dihedralRotationsGroupCohomologyIsoNeg m k =
      Subgroup.quotientGroupCohomologyIsoNeg (index_dihedralRotations m)
        (sr_notMem_dihedralRotations 0)
        (fun _ hx ↦ conj_eq_inv_of_notMem_dihedralRotations (sr_notMem_dihedralRotations 0) hx)
        (dihedralRotationsMulEquiv m) k :=
  (rfl)

/-- The class of the dihedral extension $`C_m \to \operatorname{DihedralGroup}(m) \to C_2` is zero
in $`H^2(C_2, \operatorname{ZMod}(m))`. -/
theorem dihedralRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_eq_zero (m : ℕ)
    (σ : (dihedralRotations m).quotientExtension.Section) (hσ : σ 1 = 1) :
    (dihedralRotationsGroupCohomologyIsoNeg m 2).hom (GroupExtension.factorSet σ hσ
      (dihedralRotations m).quotientExtension_inducesAction).cohomologyClass = 0 := by
  rw [cohomologyClass_dihedralRotations_eq_zero, map_zero]

end TauCeti
