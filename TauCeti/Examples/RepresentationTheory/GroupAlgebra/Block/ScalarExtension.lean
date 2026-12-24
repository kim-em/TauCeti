/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.PrincipalBlock
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter.ScalarExtension
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.ScalarExtension

set_option doc.verso true

/-!
# Blocks of $`S_3` and $`C_3` in characteristic $`2` under scalar extension

Blocks of $`S_3` and $`C_3` in characteristic $`2` stay blocks along
$`\mathbb{F}_4 \subseteq \overline{\mathbb{F}_2}`, where $`\mathbb{F}_4` splits $`S_3` and all its
subgroups.

* *$`S_3`.* The blocks $`e_0 = 1 + \rho + \rho^2` and $`e_1 = \rho + \rho^2` of $`\mathbb{F}_2[S_3]`
  have central characters: the augmentation for $`e_0`, with values $`(1, 0, 1)` on the class sums
  of $`1`, of the $`3`-cycles and of the transpositions, and for $`e_1` the character with values
  $`(1, 1, 0)`, by which the class sums act on the line
  $`Z(\mathbb{F}_2[S_3]) e_1 = \mathbb{F}_2 e_1`. So over every field $`K` of characteristic $`2`
  the images of $`e_0` and $`e_1` in $`K[S_3]` are blocks with central characters taking these
  values, and along every field homomorphism $`K \to K'`, for instance
  $`\mathbb{F}_4 \to \overline{\mathbb{F}_2}`, they stay blocks. The class sums do not act on $`e_0`
  by scalars: $`Z(\mathbb{F}_2[S_3]) e_0` is $`2`-dimensional.
* *$`C_3`.* Over a field $`K` of characteristic $`2` containing a root $`\alpha` of $`X^2 + X + 1`,
  for instance $`\mathbb{F}_4`, the blocks $`1 + r + r^2`, $`1 + \alpha^2 r + \alpha r^2` and
  $`1 + \alpha r + \alpha^2 r^2` of $`K[C_3]` have central characters ($`r \mapsto 1`,
  $`r \mapsto \alpha`, $`r \mapsto \alpha^2`), so they stay blocks along every $`K \to K'`. The
  first is the principal block, whose central character is the augmentation.
* *Against it*, $`\mathbb{F}_2` splits $`S_3` but not $`C_3`: the block $`r + r^2` of
  $`\mathbb{F}_2[C_3]` maps to the sum of the last two blocks of $`\mathbb{F}_4[C_3]`
  ({name}`TauCeti.GroupAlgebraBlockExamples.not_isBlockIdempotent_centerMapRingHom_r_add_r_sq`), so
  without the splitting of $`H` a block of $`k[H]` need not stay a block.
-/

public section

namespace TauCeti.Examples.BlockScalarExtension

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockExamples

/-! ## {name}`S₃` -/

/-- The augmentation of a class sum of $`\mathbb{F}_2[S_3]` is its size mod $`2`: $`1`, $`0`, $`1`
on the classes of $`1`, of the $`3`-cycles and of the transpositions. -/
theorem centerAugmentation_classSumCenter (g : S₃) :
    centerAugmentation (ZMod 2) S₃ (classSumCenter (ConjClasses.mk g)) =
      if g ≠ 1 ∧ g * g * g = 1 then 0 else 1 := by
  rw [centerAugmentation_apply, classSumCenter_coe, classSum_eq_sum, map_sum]
  simp only [of_apply, augmentation_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  revert g
  decide +kernel

/-- Each class sum of $`\mathbb{F}_2[S_3]` acts on the block $`\rho + \rho^2` by $`1`, $`1`, $`0` on
the classes of $`1`, of the $`3`-cycles and of the transpositions. -/
theorem blockTwoS₃_mul_classSumCenter (g : S₃) :
    blockTwoS₃ * classSumCenter (ConjClasses.mk g) =
      (if g ≠ 1 ∧ g * g = 1 then 0 else 1 : ZMod 2) • blockTwoS₃ := by
  refine Subtype.ext (ext (Finsupp.ext fun h ↦ ?_))
  rw [Subalgebra.coe_mul, coeff_mul_eq_sum, Subalgebra.coe_smul, coeff_smul_apply,
    coeff_blockTwoS₃, classSumCenter_coe]
  simp only [classSum_coeff, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, smul_eq_mul]
  revert g h
  decide +kernel

variable {K K' : Type*} [Field K] [Field K']

/-- The class sums act on $`\rho + \rho^2` by scalars. -/
theorem exists_blockTwoS₃_mul_classSumCenter (C : ConjClasses S₃) :
    ∃ c : ZMod 2, blockTwoS₃ * classSumCenter C = c • blockTwoS₃ := by
  obtain ⟨g, rfl⟩ := C.exists_rep
  exact ⟨_, blockTwoS₃_mul_classSumCenter g⟩

/-- The class sums act on each image of $`\rho + \rho^2` by scalars. -/
theorem exists_centerMapRingHom_blockTwoS₃_mul_classSumCenter (f : ZMod 2 →+* K)
    (C : ConjClasses S₃) :
    ∃ c : K, centerMapRingHom S₃ f blockTwoS₃ * classSumCenter C =
      c • centerMapRingHom S₃ f blockTwoS₃ :=
  exists_centerMapRingHom_mul_classSumCenter f exists_blockTwoS₃_mul_classSumCenter C

/-- The augmentation is the central character of $`1 + \rho + \rho^2` over every {lean}`K`: it takes
the value {lean}`f 1 = 1` at its image. -/
theorem centerAugmentation_centerMapRingHom_blockOneS₃ (f : ZMod 2 →+* K) :
    centerAugmentation K S₃ (centerMapRingHom S₃ f blockOneS₃) = 1 := by
  rw [centerAugmentation_centerMapRingHom, centerAugmentation_apply, augmentation_blockOneS₃,
    map_one]

/-- Over every field {lean}`K` of characteristic $`2`, the image of $`1 + \rho + \rho^2` is a block
of $`K[S_3]`. -/
theorem isBlockIdempotent_centerMapRingHom_blockOneS₃ (f : ZMod 2 →+* K) :
    IsBlockIdempotent (centerMapRingHom S₃ f blockOneS₃) :=
  isBlockIdempotent_blockOneS₃.centerMapRingHom f
    (by rw [centerAugmentation_apply, augmentation_blockOneS₃])

/-- Over every field {lean}`K` of characteristic $`2`, the image of $`\rho + \rho^2` is a block of
$`K[S_3]`. -/
theorem isBlockIdempotent_centerMapRingHom_blockTwoS₃ (f : ZMod 2 →+* K) :
    IsBlockIdempotent (centerMapRingHom S₃ f blockTwoS₃) :=
  isBlockIdempotent_blockTwoS₃.centerMapRingHom_of_forall_exists_mul_classSumCenter f
    exists_blockTwoS₃_mul_classSumCenter

/-- *The central character of $`1 + \rho + \rho^2` over a field {lean}`K` of characteristic $`2`*,
the augmentation, takes the values $`1`, $`0`, $`1` on the class sums of $`1`, of the $`3`-cycles
and of the transpositions. -/
theorem centerAugmentation_classSumCenter_of_charP [CharP K 2] (g : S₃) :
    centerAugmentation K S₃ (classSumCenter (ConjClasses.mk g)) =
      if g ≠ 1 ∧ g * g * g = 1 then 0 else 1 := by
  rw [← centerMapRingHom_classSumCenter (ZMod.castHom (dvd_refl 2) K),
    centerAugmentation_centerMapRingHom,
    centerAugmentation_classSumCenter]
  split_ifs <;> simp

/-- *The central character of $`\rho + \rho^2` over {lean}`K`* takes the values $`1`, $`1`, $`0` on
the class sums of $`1`, of the $`3`-cycles and of the transpositions. -/
theorem exists_algHom_centerMapRingHom_blockTwoS₃_eq_one_and_classSumCenter (f : ZMod 2 →+* K) :
    ∃ φ : Subalgebra.center K (MonoidAlgebra K S₃) →ₐ[K] K,
      φ (centerMapRingHom S₃ f blockTwoS₃) = 1 ∧ ∀ g : S₃,
        φ (classSumCenter (ConjClasses.mk g)) = if g ≠ 1 ∧ g * g = 1 then 0 else 1 := by
  have hb := isBlockIdempotent_centerMapRingHom_blockTwoS₃ f
  obtain ⟨φ, hφ1, hφ⟩ := hb.exists_algHom_of_forall_exists_mul_classSumCenter
    (exists_centerMapRingHom_blockTwoS₃_mul_classSumCenter f)
  refine ⟨φ, hφ1, fun g ↦ (apply_eq_of_mul_eq_smul hb.ne_zero hφ
    (centerMapRingHom_mul_classSumCenter f (blockTwoS₃_mul_classSumCenter g))).trans ?_⟩
  split_ifs <;> simp

/-- *The blocks of $`K[S_3]` stay blocks.* For fields {lean}`K`, {lean}`K'` of characteristic $`2`,
for instance $`\mathbb{F}_4 \subseteq \overline{\mathbb{F}_2}`, the blocks $`1 + \rho + \rho^2` and
$`\rho + \rho^2` of $`K[S_3]` map to blocks of $`K'[S_3]`, since both blocks have central characters
over {lean}`K`. -/
theorem isBlockIdempotent_centerMapRingHom_blockS₃ (f : ZMod 2 →+* K) (f' : K →+* K') :
    IsBlockIdempotent (centerMapRingHom S₃ f' (centerMapRingHom S₃ f blockOneS₃)) ∧
      IsBlockIdempotent (centerMapRingHom S₃ f' (centerMapRingHom S₃ f blockTwoS₃)) :=
  ⟨(isBlockIdempotent_centerMapRingHom_blockOneS₃ f).centerMapRingHom f'
      (centerAugmentation_centerMapRingHom_blockOneS₃ f),
    IsBlockIdempotent.centerMapRingHom_of_forall_exists_mul_classSumCenter f'
      (isBlockIdempotent_centerMapRingHom_blockTwoS₃ f)
      (exists_centerMapRingHom_blockTwoS₃_mul_classSumCenter f)⟩

/-! ### {name}`C₃` -/

section C₃

variable {α : K}

/-- Over a field of characteristic $`2`, $`1 + r + r^2` is the principal block of $`K[C_3]`. -/
private theorem toCenter_one_add_r_add_r_sq [CharP K 2] :
    toCenter (1 + of K C₃ r + of K C₃ (r ^ 2)) = principalBlockIdempotent K C₃ :=
  Subtype.ext ((coe_toCenter _).trans (coe_principalBlockIdempotent_c₃ K).symm)

/-- *The blocks of $`K[C_3]` stay blocks.* Over a field {lean}`K` of characteristic $`2` containing
a root {lean}`α` of $`X^2 + X + 1`, for instance $`\mathbb{F}_4`, the blocks $`1 + r + r^2`,
$`1 + \alpha^2 r + \alpha r^2` and $`1 + \alpha r + \alpha^2 r^2` of $`K[C_3]` map to blocks of
$`K'[C_3]` along every {lean}`f : K →+* K'`, for instance
$`\mathbb{F}_4 \to \overline{\mathbb{F}_2}`: {name}`r` acts on them by $`1`, {lean}`α`, $`\alpha^2`,
so they have central characters. -/
theorem isBlockIdempotent_centerMapRingHom_blockC₃ [CharP K 2] (hα : α ^ 2 + α + 1 = 0)
    (f : K →+* K') :
    IsBlockIdempotent (centerMapRingHom C₃ f (toCenter (1 + of K C₃ r + of K C₃ (r ^ 2)))) ∧
      IsBlockIdempotent (centerMapRingHom C₃ f (toCenter (eOne α))) ∧
      IsBlockIdempotent (centerMapRingHom C₃ f (toCenter (eTwo α))) :=
  ⟨by
    rw [toCenter_one_add_r_add_r_sq]
    exact (isBlockIdempotent_principalBlockIdempotent K C₃).centerMapRingHom f
      (centerAugmentation_principalBlockIdempotent K C₃),
    (isBlockIdempotent_eOne hα).centerMapRingHom_of_forall_exists_mul_classSumCenter f
      (exists_mul_classSumCenter_of_mul_of_eq_smul _ fun g ↦ by
        rw [coe_toCenter]; exact eOne_mul_of hα g),
    (isBlockIdempotent_eTwo hα).centerMapRingHom_of_forall_exists_mul_classSumCenter f
      (exists_mul_classSumCenter_of_mul_of_eq_smul _ fun g ↦ by
        rw [coe_toCenter]; exact eTwo_mul_of hα g)⟩

end C₃

/-- *$`\mathbb{F}_4 \subseteq \overline{\mathbb{F}_2}`.* There is a root $`\alpha \in \mathbb{F}_4`
of $`X^2 + X + 1` such that the three blocks $`1 + r + r^2`, $`1 + \alpha^2 r + \alpha r^2` and
$`1 + \alpha r + \alpha^2 r^2` of $`\mathbb{F}_4[C_3]` stay blocks of
$`\overline{\mathbb{F}_2}[C_3]`; and the two blocks of $`\mathbb{F}_4[S_3]` stay blocks of
$`\overline{\mathbb{F}_2}[S_3]`. -/
theorem exists_isBlockIdempotent_centerMapRingHom_galoisField_two_two_algebraicClosure :
    ∃ α : GaloisField 2 2, α ^ 2 + α + 1 = 0 ∧
      IsBlockIdempotent (centerMapRingHom C₃ (algebraMap _ (AlgebraicClosure (GaloisField 2 2)))
          (toCenter (1 + of (GaloisField 2 2) C₃ r + of (GaloisField 2 2) C₃ (r ^ 2)))) ∧
      IsBlockIdempotent (centerMapRingHom C₃ (algebraMap _ (AlgebraicClosure (GaloisField 2 2)))
          (toCenter (eOne α))) ∧
      IsBlockIdempotent (centerMapRingHom C₃ (algebraMap _ (AlgebraicClosure (GaloisField 2 2)))
          (toCenter (eTwo α))) ∧
      IsBlockIdempotent (centerMapRingHom S₃ (algebraMap _ (AlgebraicClosure (GaloisField 2 2)))
          (centerMapRingHom S₃ (ZMod.castHom (dvd_refl 2) (GaloisField 2 2)) blockOneS₃)) ∧
      IsBlockIdempotent (centerMapRingHom S₃ (algebraMap _ (AlgebraicClosure (GaloisField 2 2)))
          (centerMapRingHom S₃ (ZMod.castHom (dvd_refl 2) (GaloisField 2 2)) blockTwoS₃)) := by
  obtain ⟨α, hα⟩ := exists_sq_add_self_add_one_eq_zero_galoisField_two_two
  exact ⟨α, hα, isBlockIdempotent_centerMapRingHom_blockC₃ hα _ |>.1,
    isBlockIdempotent_centerMapRingHom_blockC₃ hα _ |>.2.1,
    isBlockIdempotent_centerMapRingHom_blockC₃ hα _ |>.2.2,
    isBlockIdempotent_centerMapRingHom_blockS₃ _ _ |>.1,
    isBlockIdempotent_centerMapRingHom_blockS₃ _ _ |>.2⟩

end TauCeti.Examples.BlockScalarExtension
