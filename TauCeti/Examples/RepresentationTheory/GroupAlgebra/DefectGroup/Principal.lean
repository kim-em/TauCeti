/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.PrincipalBlock
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Principal

set_option doc.verso true

/-!
# The route to the Sylow defect groups on $`\mathbb{F}_2[S_3]`

The principal block $`e_0 = 1 + \rho + \rho^2` of $`\mathbb{F}_2[S_3]` has augmentation
$`1 \cdot 1 + 1 \cdot 2 = 1 \ne 0`, so
{name}`TauCeti.isDefectGroup_iff_sylow_of_augmentation_ne_zero` makes its defect groups exactly the
Sylow $`2`-subgroups; the subgroup $`\langle s\rangle` of order $`2 = |S_3|_2` is one of them. The
other block $`\rho + \rho^2` has augmentation $`2 = 0`, and the criterion says nothing about it (its
defect group is $`1`).
-/

public section

namespace TauCeti.PrincipalBlockDefectExamples

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockExamples

/-- *The defect groups of $`1 + \rho + \rho^2` are the Sylow $`2`-subgroups of {name}`S₃`*, by the
augmentation criterion. -/
theorem isDefectGroup_blockOneS₃_iff_sylow {D : Subgroup S₃} :
    IsDefectGroup (ZMod 2) 2 (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) D ↔
      ∃ S : Sylow 2 S₃, D = S :=
  isDefectGroup_iff_sylow_of_augmentation_ne_zero blockOneS₃.property
    (by rw [augmentation_blockOneS₃]; exact one_ne_zero)

/-- $`|S_3|_2 = 2^1`: the exponent of $`2` in $`|S_3| = 3! = 6` is $`1`, as $`2 \mid 6` while
$`2^2 \nmid 6`. -/
theorem factorization_card_two : (Nat.card S₃).factorization 2 = 1 := by
  rw [Nat.card_perm, Nat.card_fin, Nat.factorization_def _ Nat.prime_two]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- The subgroup $`\langle s\rangle` has order $`2 = |S_3|_2`. -/
theorem card_zpowers_s : Nat.card (Subgroup.zpowers s) = 2 ^ (Nat.card S₃).factorization 2 := by
  rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide), factorization_card_two,
    pow_one]

/-- $`\langle s\rangle` is a defect group of $`1 + \rho + \rho^2`: it is a Sylow $`2`-subgroup. -/
theorem isDefectGroup_blockOneS₃_zpowers_s :
    IsDefectGroup (ZMod 2) 2 (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) (Subgroup.zpowers s) :=
  isDefectGroup_blockOneS₃_iff_sylow.2 ⟨Sylow.ofCard _ card_zpowers_s, (Sylow.coe_ofCard _ _).symm⟩

/-- The criterion does not apply to `ρ + ρ²`: its augmentation is `2 = 0`. -/
example : augmentation (ZMod 2) S₃ (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃) = 0 :=
  augmentation_blockTwoS₃

end TauCeti.PrincipalBlockDefectExamples
