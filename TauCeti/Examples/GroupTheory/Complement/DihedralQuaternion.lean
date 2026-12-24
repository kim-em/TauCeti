/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Cohomology
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Cohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CyclicAutomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The dihedral and quaternion extensions of $`C_2` by $`C_{2n}`

The dihedral group {forward_lean}`D₄ₙ = DihedralGroup (2 * n)` and the generalized quaternion group
{forward_lean}`Q₄ₙ = QuaternionGroup n` both contain a cyclic subgroup of order $`2 \cdot n` and
index two, their rotations, and in both every element outside it inverts it. So the two quotient
extensions $`C_{2n} \to D_{4n} \to C_2` and $`C_{2n} \to Q_{4n} \to C_2` have the same kernel, the
same quotient and the same action, and their classes lie in one group:
$`H^2(C_2, \operatorname{ZMod}(2 \cdot n))`, the generator of $`C_2` acting by negation. Both
cohomology groups are identified with that one
({name}`TauCeti.dihedralRotationsGroupCohomologyIsoNeg`,
{name}`TauCeti.quaternionRotationsGroupCohomologyIsoNeg`), and this file shows that the two classes
are its two elements.

For the action by negation, $`H^2(C_2, T)` is the $`2`-torsion of $`T`
({name}`TauCeti.groupCohomologyEvenNegEquivTorsionBy`): the fixed points of $`x \mapsto -x` modulo
the image of the norm $`x + (-x) = 0`. For {forward_lean}`T = ZMod d` with $`d \ne 0` it therefore
has {forward_lean}`gcd 2 d` elements ({name}`TauCeti.natCard_groupCohomology_two_neg_zmod`), two of
them for $`d = 2 \cdot n`. The dihedral class is zero, since the reflections form a complement
({name}`TauCeti.dihedralRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_eq_zero`); the quaternion
class is not, since $`Q_{4n}` has a single involution, which is a rotation
({name}`TauCeti.quaternionRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_ne_zero`). So every
class is one of the two
({forward}`TauCeti.Examples.DihedralQuaternion.eq_dihedral_or_eq_quaternion`), and they differ
({forward}`TauCeti.Examples.DihedralQuaternion.dihedral_ne_quaternion`).

At $`n = 2` this is the comparison of $`D_8` and $`Q_8` over their cyclic subgroup of order four.
Here $`|N| = 4` and $`[G : N] = 2` are not coprime, so the comparison is not forced by orders, and
both extensions induce the same action, so the criterion
{name}`Subgroup.exists_complement_iff_cohomologyClass_eq_zero` separates them through the class and
not through the action.

## Main results

* {forward}`TauCeti.Examples.DihedralQuaternion.eq_dihedral_or_eq_quaternion`,
  {forward}`TauCeti.Examples.DihedralQuaternion.dihedral_ne_quaternion`: the two classes are the two
  elements of $`H^2(C_2, \operatorname{ZMod}(2 \cdot n))`.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §1 (the cohomology of a cyclic group) and Chapter IV, §3 (extensions with abelian
  kernel are classified by $`H^2`).
-/

public section

open CategoryTheory

open scoped IsMulCommutative

namespace TauCeti.Examples.DihedralQuaternion

attribute [local instance] Subgroup.quotientConjugationAction

/-- In $`H^2(C_2, \operatorname{ZMod}(2 \cdot n))` for the action by negation, with $`n \ne 0`, any
two nonzero classes are equal. -/
theorem eq_of_ne_zero_of_ne_zero {n : ℕ} [NeZero n]
    {x y : groupCohomology ((AddEquiv.neg (ZMod (2 * n))).cyclicRep
      (AddEquiv.iterate_neg_two _)) 2} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  have hcard := (natCard_groupCohomology_two_neg_zmod (2 * n)).trans (Nat.gcd_mul_right_right n 2)
  obtain ⟨z, -, hz⟩ := (Nat.card_eq_two_iff' 0).1 hcard
  exact (hz x hx).trans (hz y hy).symm

/-- *The two extensions of $`C_2` by $`C_{2n}` with the inversion action.* For $`n \ne 0`, every
class in $`H^2(C_2, \operatorname{ZMod}(2 \cdot n))`, the generator of $`C_2` acting by negation, is
the class of the dihedral extension $`C_{2n} \to D_{4n} \to C_2` or that of the quaternion extension
$`C_{2n} \to Q_{4n} \to C_2`. -/
theorem eq_dihedral_or_eq_quaternion (n : ℕ) [NeZero n]
    (σ : (dihedralRotations (2 * n)).quotientExtension.Section) (hσ : σ 1 = 1)
    (τ : (quaternionRotations n).quotientExtension.Section) (hτ : τ 1 = 1)
    (x : groupCohomology ((AddEquiv.neg (ZMod (2 * n))).cyclicRep
      (AddEquiv.iterate_neg_two _)) 2) :
    x = (dihedralRotationsGroupCohomologyIsoNeg (2 * n) 2).hom (GroupExtension.factorSet σ hσ
        (dihedralRotations (2 * n)).quotientExtension_inducesAction).cohomologyClass ∨
      x = (quaternionRotationsGroupCohomologyIsoNeg n 2).hom (GroupExtension.factorSet τ hτ
        (quaternionRotations n).quotientExtension_inducesAction).cohomologyClass := by
  rw [dihedralRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_eq_zero]
  exact (eq_or_ne x 0).imp_right fun hx ↦
    eq_of_ne_zero_of_ne_zero hx
      (quaternionRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_ne_zero n τ hτ)

/-- For $`n \ne 0`, the classes of the dihedral and quaternion extensions of $`C_2` by $`C_{2n}`
differ in $`H^2(C_2, \operatorname{ZMod}(2 \cdot n))`, the generator of $`C_2` acting by negation.
-/
theorem dihedral_ne_quaternion (n : ℕ) [NeZero n]
    (σ : (dihedralRotations (2 * n)).quotientExtension.Section) (hσ : σ 1 = 1)
    (τ : (quaternionRotations n).quotientExtension.Section) (hτ : τ 1 = 1) :
    (dihedralRotationsGroupCohomologyIsoNeg (2 * n) 2).hom (GroupExtension.factorSet σ hσ
        (dihedralRotations (2 * n)).quotientExtension_inducesAction).cohomologyClass ≠
      (quaternionRotationsGroupCohomologyIsoNeg n 2).hom (GroupExtension.factorSet τ hτ
        (quaternionRotations n).quotientExtension_inducesAction).cohomologyClass := by
  rw [dihedralRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_eq_zero]
  exact (quaternionRotationsGroupCohomologyIsoNeg_hom_cohomologyClass_ne_zero n τ hτ).symm

end TauCeti.Examples.DihedralQuaternion
