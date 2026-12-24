/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.DefectGroup.Principal
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.TraceMinimality
public import TauCeti.GroupTheory.Perm.FinThree.Complement
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.NormalPSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The defects of the blocks of $`S_3`, and the normal $`p`-subgroup route

The Checks of {name}`TauCeti.blockDefect` and of the route to $`O_p(G)` on
{forward_lean}`S₃ = Equiv.Perm (Fin 3)`, with $`\rho` the $`3`-cycle {lean}`finRotate 3`.

* At $`p = 2`, the principal block $`1 + \rho + \rho^2` of $`\mathbb{F}_2[S_3]` has defect $`1`: its
  defect groups are the Sylow $`2`-subgroups, of order $`2 = 2^1`. The block
  $`\rho + \rho^2 = \operatorname{Tr}_1^{S_3}(\rho)` has defect $`0`: the trivial subgroup is
  minimal with $`\rho + \rho^2 \in \operatorname{Tr}_1^{S_3}(\mathbb{F}_2[S_3])`, so it is the
  defect group.
* At $`p = 3`, the alternating group $`Q = A_3 = \langle\rho\rangle \cong C_3` is a normal
  $`3`-subgroup of $`S_3`, so it lies in every defect group of the single block $`1` of
  $`\mathbb{F}_3[S_3]` ($`\operatorname{Br}_Q(1) = 1 \ne 0`). As $`|S_3|_3 = 3`, the defect group is
  $`A_3` itself, and the defect of the block is $`1`.
-/

public section

namespace TauCeti.Examples.BlockDefectSymmetric

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockDefectExamples
  TauCeti.GroupAlgebraTraceMinimalityExamples

/-! ## $`p = 2` -/

/-- *The principal block of $`\mathbb{F}_2[S_3]` has defect $`1`*: its defect groups are the Sylow
$`2`-subgroups, of order $`2 = 2^1`. -/
theorem blockDefect_blockOneS₃ :
    blockDefect 2 (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) = 1 := by
  rw [← factorization_card_two]
  exact isBlockIdempotent_blockOneS₃.blockDefect_eq_iff_forall_sylow.2 fun S =>
    isDefectGroup_blockOneS₃_iff_sylow.2 ⟨S, rfl⟩

/-- The trivial subgroup is a defect group of the block $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]`: it
is minimal with $`\rho + \rho^2 \in \operatorname{Tr}_1^{S_3}(\mathbb{F}_2[S_3])`, as
$`\rho + \rho^2 = \operatorname{Tr}_1^{S_3}(\rho)`. -/
theorem isDefectGroup_blockTwoS₃_bot :
    IsDefectGroup (ZMod 2) 2 (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃) ⊥ :=
  isBlockIdempotent_blockTwoS₃.isDefectGroup_iff_minimal.2
    ⟨⟨_, relTrace_bot_top_of_ρ.trans coe_blockTwoS₃.symm⟩, fun _ _ _ => bot_le⟩

/-- *The block $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]` has defect $`0`.* -/
theorem blockDefect_blockTwoS₃ :
    blockDefect 2 (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃) = 0 :=
  isBlockIdempotent_blockTwoS₃.blockDefect_eq_zero_iff.2 isDefectGroup_blockTwoS₃_bot

/-! ### $`p = 3` -/

/-- The identity $`1` is a block of $`\mathbb{F}_3[S_3]`, the only one. -/
theorem isBlockIdempotent_one_zmod_three :
    IsBlockIdempotent (1 : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃)) :=
  (isBlockIdempotent_iff_eq_one_zmod_three_s₃ 1).2 rfl

/-- *The normal $`3`-subgroup route on {name}`S₃`.* The normal $`3`-subgroup
$`A_3 = \langle\rho\rangle` lies in every defect group of the block $`1` of $`\mathbb{F}_3[S_3]`. -/
theorem alternatingGroup_le_of_isDefectGroup {D : Subgroup S₃}
    (hD : IsDefectGroup (ZMod 3) 3 (1 : MonoidAlgebra (ZMod 3) S₃) D) :
    alternatingGroup (Fin 3) ≤ D :=
  isBlockIdempotent_one_zmod_three.le_of_isDefectGroup_of_isPGroup_of_normal
    isPGroup_three_alternatingGroup_fin_three hD

/-- *The defect group of the block of $`\mathbb{F}_3[S_3]` is
$`A_3 = \langle\rho\rangle \cong C_3`*: it contains the Sylow $`3`-subgroup $`A_3`, which is maximal
among $`3`-subgroups. -/
theorem isDefectGroup_one_zmod_three_iff {D : Subgroup S₃} :
    IsDefectGroup (ZMod 3) 3 (1 : MonoidAlgebra (ZMod 3) S₃) D ↔ D = alternatingGroup (Fin 3) := by
  have hmax {D : Subgroup S₃}
      (hD : IsDefectGroup (ZMod 3) 3 (1 : MonoidAlgebra (ZMod 3) S₃) D) :
      D = alternatingGroup (Fin 3) :=
    (coe_alternatingGroupSylowThree ▸ alternatingGroupSylowThree.maximal_isPGroup).eq_of_ge
      hD.isPGroup (alternatingGroup_le_of_isDefectGroup hD)
  refine ⟨hmax, ?_⟩
  rintro rfl
  obtain ⟨D, hD⟩ := exists_isDefectGroup 3 (one_ne_zero : (1 : MonoidAlgebra (ZMod 3) S₃) ≠ 0)
  rwa [← hmax hD]

/-- *The block of $`\mathbb{F}_3[S_3]` has defect $`1`*: its defect group $`A_3` has order
$`3 = 3^1`. -/
theorem blockDefect_one_zmod_three :
    blockDefect 3 (1 : MonoidAlgebra (ZMod 3) S₃) = 1 :=
  blockDefect_eq_of_forall_card (isDefectGroup_one_zmod_three_iff.2 rfl) fun D hD => by
    rw [isDefectGroup_one_zmod_three_iff.1 hD, card_alternatingGroup_fin_three, pow_one]

end TauCeti.Examples.BlockDefectSymmetric
