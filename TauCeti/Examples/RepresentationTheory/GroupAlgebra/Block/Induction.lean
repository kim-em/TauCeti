/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Brauer.Projection
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.DefectGroup.Principal
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Induction
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup
import TauCeti.Algebra.Group.Subgroup.Centralizer
import TauCeti.Algebra.Group.Subgroup.ZPowers
import scripts.DocRoles

set_option doc.verso true

/-!
# Block induction and the Brauer correspondent on $`\mathbb{F}_2[S_3]`

Let $`s = (0\ 1)` and $`D = \langle s\rangle \le S_3`, of order $`2`. Then
$`N_{S_3}(D) = C_{S_3}(D) = D`, and $`\mathbb{F}_2[D]` has the single block $`1`
({name}`TauCeti.isBlockIdempotent_iff_eq_one_of_isPGroup`), of defect group
{forward (full := TauCeti.BlockInductionExamples.D)}`D`. With $`\rho` the $`3`-cycle
{lean}`finRotate 3`:

* the Brauer correspondent $`\operatorname{Br}_D(1 + \rho + \rho^2)` of the principal block
  $`1 + \rho + \rho^2` of $`\mathbb{F}_2[S_3]` is $`1`, and the block $`1` of $`\mathbb{F}_2[D]`
  induces $`1 + \rho + \rho^2`, so $`1` is the Brauer correspondent of the principal block;
* the block $`\rho + \rho^2` of defect zero has $`\operatorname{Br}_D(\rho + \rho^2) = 0`: its
  defect group $`1` is not {forward (full := TauCeti.BlockInductionExamples.D)}`D`.
-/

public section

namespace TauCeti.BlockInductionExamples

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockDefectExamples

/-- The subgroup $`D = \langle s\rangle` of order $`2`. -/
abbrev D : Subgroup S₃ := Subgroup.zpowers s

/-- The elements of $`D = \langle s\rangle` are $`1` and {name}`s`. -/
theorem mem_D_iff {g : S₃} : g ∈ D ↔ g = 1 ∨ g = s :=
  Subgroup.mem_zpowers_iff_of_sq_eq_one (by decide)

/-- $`D = \langle s\rangle` is a $`2`-group. -/
theorem isPGroup_D : IsPGroup 2 D :=
  IsPGroup.of_card card_zpowers_s

/-- $`C_{S_3}(D) = D`. -/
theorem centralizer_D : Subgroup.centralizer (D : Set S₃) = D := by
  ext g
  rw [Subgroup.mem_centralizer_zpowers_iff, mem_D_iff]
  revert g
  decide

/-- $`N_{S_3}(D) = D`: {name}`D` is self-normalizing. -/
theorem normalizer_D : Subgroup.normalizer (D : Set S₃) = D := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  have h := (Subgroup.mem_normalizer_iff.1 hg s).1 (Subgroup.mem_zpowers s)
  rw [mem_D_iff] at h ⊢
  clear hg
  revert g
  decide

/-- *The block of defect zero vanishes under $`\operatorname{Br}_D`*:
$`\operatorname{Br}_D(\rho + \rho^2) = 0`. This is the computation
$`\operatorname{Br}_P(r + r^2) = 0` of
{name}`TauCeti.Examples.BrauerProjectionS3.brauerProjection_x`. -/
theorem brauerCorrespondent_blockTwoS₃ :
    brauerCorrespondent centralizer_D.le (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃) = 0 := by
  rw [brauerCorrespondent_eq_zero_iff, coe_blockTwoS₃, of_apply, of_apply, pow_two]
  exact Examples.BrauerProjectionS3.brauerProjection_x _

/-- *The Brauer correspondent of the principal block*: $`\operatorname{Br}_D(1 + \rho + \rho^2) = 1`
in $`\mathbb{F}_2[D]`. -/
theorem brauerCorrespondent_blockOneS₃ :
    brauerCorrespondent centralizer_D.le (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) = 1 := by
  rw [coe_blockOneS₃, add_assoc, ← coe_blockTwoS₃, map_add, brauerCorrespondent_one,
    brauerCorrespondent_blockTwoS₃, add_zero]

/-- $`\operatorname{Br}_D(1 + \rho + \rho^2) = 1` in the centre of $`\mathbb{F}_2[D]`. -/
theorem centerBrauerCorrespondent_blockOneS₃ :
    centerBrauerCorrespondent centralizer_D.le Subgroup.le_normalizer blockOneS₃ = 1 :=
  Subtype.ext (by simpa using brauerCorrespondent_blockOneS₃)

/-- $`2` is not a unit of $`\mathbb{F}_2`. -/
private theorem not_isUnit_two : ¬IsUnit ((2 : ℕ) : ZMod 2) := by
  rw [ZMod.natCast_self]
  exact not_isUnit_zero

/-- $`\mathbb{F}_2[D]` has the single block $`1`. -/
theorem isBlockIdempotent_iff_eq_one_D {b : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) D)} :
    IsBlockIdempotent b ↔ b = 1 :=
  isBlockIdempotent_iff_eq_one_of_isPGroup not_isUnit_two isPGroup_D

/-- *$`1` is the Brauer correspondent of the principal block of $`\mathbb{F}_2[S_3]` at {name}`D`*:
the block $`1` of $`\mathbb{F}_2[D] = \mathbb{F}_2[N_{S_3}(D)]` induces the block
$`1 + \rho + \rho^2` of $`\mathbb{F}_2[S_3]`. -/
theorem isInducedBlock_one_blockOneS₃ :
    IsInducedBlock (ZMod 2) D.subtype D.subtype_injective 1 blockOneS₃ := by
  obtain ⟨B, hB, hchar⟩ :=
    (isBlockIdempotent_iff_eq_one_D.2 rfl).exists_isInducedBlock_apply_centerBrauerCorrespondent
      isPGroup_D le_rfl centralizer_D.le Subgroup.le_normalizer
      (φ := centerAugmentation (ZMod 2) D) (map_one _)
  obtain ⟨-, ψ, -, hψ, -⟩ := hB.exists_algHom
  have h1 : ψ blockOneS₃ = 1 := by
    rw [← hchar ψ hψ, centerBrauerCorrespondent_blockOneS₃, map_one]
  rwa [hB.isBlockIdempotent_right.eq_of_apply_eq_one ψ isBlockIdempotent_blockOneS₃ hψ h1] at hB

end TauCeti.BlockInductionExamples
