/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Quotient.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Quotient.Inversion
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-splitting second cohomology classes of generalized quaternion groups

Through {name}`Subgroup.exists_complement_iff_cohomologyClass_eq_zero` and the non-complementability
results of {module}`TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic`, for every nonzero
$`n : \mathbb{N}` the cyclic rotation subgroup {forward_lean}`TauCeti.quaternionRotations n` in
{forward_lean}`QuaternionGroup n` has nonzero quotient extension class in $`H^2` (including $`C_4`
at $`n = 1` and $`Q_8` at $`n = 2`), and for $`n \ne 1` the order-two centre of
{forward_lean}`QuaternionGroup n` likewise has nonzero central extension class in $`H^2` (in
particular $`1 \to C_2 \to Q_8 \to V_4 \to 1` at $`n = 2`).

Every element outside the rotations inverts them, so through $`Q_{4n} / C_{2n} \simeq_{*} C_2` and
the rotation coordinate $`C_{2n} \simeq_{*} \operatorname{ZMod}(2 n)` the rotation cohomology is
that of $`C_2` acting on {forward_lean}`ZMod (2 * n)` by negation
({forward}`TauCeti.quaternionRotationsGroupCohomologyIsoNeg`), and there too the class is nonzero.

This is separated from {module}`TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic` so the
elementary subgroup and recognition API of {name}`QuaternionGroup` does not pull in group
cohomology.

## Main definitions

* {forward}`TauCeti.quaternionRotationsGroupCohomologyIsoNeg`: the cohomology of the rotation
  quotient module of {forward_lean}`QuaternionGroup n`, identified with that of $`C_2` acting on
  {forward_lean}`ZMod (2 * n)` by negation.

## Main results

* {forward}`TauCeti.cohomologyClass_quaternionRotations_ne_zero`: for nonzero $`n`, the rotation
  quotient extension class of {forward_lean}`QuaternionGroup n` is nonzero in $`H^2`.
* {forward}`TauCeti.cohomologyClass_center_quaternionGroup_ne_zero`: for $`n \ne 0` and $`n \ne 1`,
  the central quotient extension class of {forward_lean}`QuaternionGroup n` is nonzero in $`H^2`.
* {forward}`TauCeti.quaternionRotationsGroupCohomologyIsoNeg_def`: that identification is
  {name}`Subgroup.quotientGroupCohomologyIsoNeg` for $`\operatorname{xa}(0)` and the rotation
  coordinate.
* {forward}`TauCeti.quaternionRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_ne_zero`: for
  nonzero $`n`, so is the image of the rotation class in $`H^2(C_2, \operatorname{ZMod}(2 n))`.
-/

public section

open CategoryTheory

open scoped IsMulCommutative

namespace TauCeti

attribute [local instance] Subgroup.quotientConjugationAction

/-- For nonzero {lean}`n`, the quotient extension class of the cyclic rotation subgroup in
{lean}`QuaternionGroup n` is nonzero in $`H^2` (including $`C_4` at $`n = 1` and $`Q_8` at
$`n = 2`). -/
theorem cohomologyClass_quaternionRotations_ne_zero (n : ℕ) [NeZero n]
    (σ : (quaternionRotations n).quotientExtension.Section) (hσ : σ 1 = 1) :
    (GroupExtension.factorSet σ hσ
      (quaternionRotations n).quotientExtension_inducesAction).cohomologyClass ≠ 0 :=
  mt ((quaternionRotations n).exists_complement_iff_cohomologyClass_eq_zero σ hσ).mpr
    (not_exists_isComplement'_quaternionRotations n)

/-- For $`n \ne 0` and $`n \ne 1`, the central quotient extension of {lean}`QuaternionGroup n` by
its order-two centre has nonzero class in $`H^2` (in particular for $`Q_8` at $`n = 2`, where the
quotient is $`V_4`). -/
theorem cohomologyClass_center_quaternionGroup_ne_zero {n : ℕ} [NeZero n] (hn : n ≠ 1)
    (σ : (Subgroup.center (QuaternionGroup n)).quotientExtension.Section) (hσ : σ 1 = 1) :
    (GroupExtension.factorSet σ hσ
      (Subgroup.center (QuaternionGroup n)).quotientExtension_inducesAction).cohomologyClass ≠ 0 :=
  mt ((Subgroup.center (QuaternionGroup n)).exists_complement_iff_cohomologyClass_eq_zero
    σ hσ).mpr
    (not_exists_isComplement'_center_quaternionGroup hn)

/-- The cohomology of the quotient module of {forward_lean}`Q₄ₙ = QuaternionGroup n` on its
rotations, identified with the cohomology of $`C_2` acting on {lean}`ZMod (2 * n)` by negation
through $`Q_{4n} / C_{2n} \simeq_{*} C_2` and the rotation coordinate
$`C_{2n} \simeq_{*} \operatorname{ZMod}(2 n)`. -/
noncomputable def quaternionRotationsGroupCohomologyIsoNeg (n k : ℕ) :
    groupCohomology (Rep.ofMulDistribMulAction (QuaternionGroup n ⧸ quaternionRotations n)
        (quaternionRotations n)) k ≅
      groupCohomology ((AddEquiv.neg (ZMod (2 * n))).cyclicRep (AddEquiv.iterate_neg_two _)) k :=
  Subgroup.quotientGroupCohomologyIsoNeg (index_quaternionRotations n)
    (xa_notMem_quaternionRotations 0)
    (fun _ hx ↦ conj_eq_inv_of_notMem_quaternionRotations (xa_notMem_quaternionRotations 0) hx)
    (quaternionRotationsMulEquiv n) k

/-- {name}`TauCeti.quaternionRotationsGroupCohomologyIsoNeg` is
{name}`Subgroup.quotientGroupCohomologyIsoNeg` for the element $`\operatorname{xa}(0)` outside the
rotations and the rotation coordinate {lean}`quaternionRotationsMulEquiv n`. -/
theorem quaternionRotationsGroupCohomologyIsoNeg_def (n k : ℕ) :
    quaternionRotationsGroupCohomologyIsoNeg n k =
      Subgroup.quotientGroupCohomologyIsoNeg (index_quaternionRotations n)
        (xa_notMem_quaternionRotations 0)
        (fun _ hx ↦ conj_eq_inv_of_notMem_quaternionRotations (xa_notMem_quaternionRotations 0) hx)
        (quaternionRotationsMulEquiv n) k :=
  (rfl)

/-- For $`n \ne 0`, the class of the quaternion extension $`C_{2n} \to Q_{4n} \to C_2` is nonzero in
$`H^2(C_2, \operatorname{ZMod}(2 n))`. -/
theorem quaternionRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_ne_zero (n : ℕ) [NeZero n]
    (σ : (quaternionRotations n).quotientExtension.Section) (hσ : σ 1 = 1) :
    (quaternionRotationsGroupCohomologyIsoNeg n 2).hom (GroupExtension.factorSet σ hσ
      (quaternionRotations n).quotientExtension_inducesAction).cohomologyClass ≠ 0 :=
  (map_ne_zero_iff _ (quaternionRotationsGroupCohomologyIsoNeg n 2).toLinearEquiv.injective).2
    (cohomologyClass_quaternionRotations_ne_zero n σ hσ)

end TauCeti
