/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Quaternion.ComplexMatrix
public import TauCeti.RepresentationTheory.ImageAlgebra
import TauCeti.RepresentationTheory.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# The image algebra of the two-dimensional representation of $`Q_8` over subfields of $`\mathbb{R}`

Let $`\rho : Q_8 \to \operatorname{GL}_2(\mathbb{C})` be the two-dimensional irreducible
representation of the quaternion group ({name}`TauCeti.quaternionGroupTwoRep`) and $`k` a field. Its
character takes the values $`2`, $`-2` and $`0`, so its character field $`k(\rho)` is $`k` itself.
In quaternion coordinates $`\rho(g)` is the complex matrix of a unit quaternion
({name}`TauCeti.quaternionGroupTwoMatrix_eq_toComplexMatrix`), and $`1, i, j, k` are images of group
elements. So when $`k` is a subfield of $`\mathbb{R}`, for instance $`\mathbb{Q}` or $`\mathbb{R}`,
the image algebra $`B(\rho)`, the $`k`-span of $`\rho(Q_8)`, lies in the image of Hamilton's
quaternions $`\mathbb{H}` under the injective algebra map $`\mathbb{H} \to M_2(\mathbb{C})`
({name}`Quaternion.toComplexEnd`), and over $`\mathbb{R}` it is that image. Hence $`B(\rho)` has no
zero divisors and is a division algebra, which is not a matrix algebra over $`k(\rho)`: the Schur
index is $`s(\rho) = 2` and the Brauer class $`\beta(\rho)` is nontrivial although all traces are
rational. So a definition of $`\beta` that is trivial whenever the traces are real would be wrong.

## Main results

* {forward}`TauCeti.Examples.QuaternionImageAlgebra.characterField_eq_bot`: $`k(\rho) = k`.
* {forward}`TauCeti.Examples.QuaternionImageAlgebra.mem_range_toComplexEnd`: over a subfield of
  $`\mathbb{R}`, every element of $`B(\rho)` is the image of a real quaternion.
* {forward}`TauCeti.Examples.QuaternionImageAlgebra.restrictScalars_imageAlgebra_eq_range`: over
  $`\mathbb{R}`, $`B(\rho)` is the image of $`\mathbb{H}`.
* {forward}`TauCeti.Examples.QuaternionImageAlgebra.imageAlgebraEquivQuaternion`: over
  $`\mathbb{R}`, $`B(\rho) \simeq_{\mathbb{R}\text{-alg}} \mathbb{H}`.
* {forward}`TauCeti.Examples.QuaternionImageAlgebra.schurIndex_eq_two`: $`s(\rho) = 2` over a
  subfield of $`\mathbb{R}`.
* {forward}`TauCeti.Examples.QuaternionImageAlgebra.brauerClass_ne_one`: $`\beta(\rho) \ne 1` over a
  subfield of $`\mathbb{R}`.
-/

public section

open QuaternionGroup
open scoped Quaternion

namespace TauCeti.Examples.QuaternionImageAlgebra

/-- The image of $`\rho` spans $`\operatorname{End}_{\mathbb{C}}(\mathbb{C}^2)`, since $`\rho` is
irreducible over the algebraically closed field $`\mathbb{C}`. -/
instance instFactSpanRangeQuaternionGroupTwoRep :
    Fact (Submodule.span ℂ (Set.range quaternionGroupTwoRep) = ⊤) :=
  ⟨Representation.span_range_eq_top_of_isIrreducible isIrreducible_quaternionGroupTwoRep⟩

/-- *The character field is {lean}`k`*: the character values $`2`, $`-2`, $`0` are integers. -/
theorem characterField_eq_bot (k : Type*) [Field k] [Algebra k ℂ] :
    quaternionGroupTwoRep.characterField k = ⊥ := by
  refine le_bot_iff.mp ((Representation.characterField_le_iff _ _ _).mpr fun g ↦ ?_)
  rw [character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix]
  split_ifs
  · exact ofNat_mem _ 2
  · exact neg_mem (ofNat_mem _ 2)
  · exact zero_mem _

/-- *Over a subfield of $`\mathbb{R}`, the image algebra lies in the image of $`\mathbb{H}`*: every
element of the {lean}`k`-span of the $`\rho(g)` is {forward_lean}`Quaternion.toComplexEnd q` for a
real quaternion $`q`. -/
theorem mem_range_toComplexEnd {k : Type*} [Field k] [Algebra k ℝ] [Algebra k ℂ]
    [IsScalarTower k ℝ ℂ] {x : Module.End ℂ (Fin 2 → ℂ)}
    (hx : x ∈ quaternionGroupTwoRep.imageAlgebra k) : x ∈ Quaternion.toComplexEnd.range := by
  -- `B(ρ)` is the `k(ρ)`-span of the `ρ(g)`, and `k(ρ) = k`.
  have hx' : x ∈ Submodule.span (quaternionGroupTwoRep.characterField k)
      (Set.range quaternionGroupTwoRep) := by
    rw [← Representation.toSubmodule_imageAlgebra, Subalgebra.mem_toSubmodule]
    exact hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact ⟨_, toComplexEnd_quaternionGroupTwoToQuaternion g⟩
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    have hc : (c : ℂ) ∈ (⊥ : IntermediateField k ℂ) := characterField_eq_bot k ▸ c.property
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hc
    rw [← algebraMap_smul ℂ c y, IntermediateField.algebraMap_apply, ← hr,
      IsScalarTower.algebraMap_apply k ℝ ℂ, algebraMap_smul]
    exact Subalgebra.smul_mem _ hy (algebraMap k ℝ r)

/-- *Over $`\mathbb{R}`, the image algebra is the image of $`\mathbb{H}`.* -/
theorem restrictScalars_imageAlgebra_eq_range :
    (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ = Quaternion.toComplexEnd.range := by
  apply le_antisymm
  · exact fun x hx ↦ mem_range_toComplexEnd ((Subalgebra.mem_restrictScalars _).mp hx)
  · intro x hx
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hx
    have hmem (g : QuaternionGroup 2) :
        Quaternion.toComplexEnd (quaternionGroupTwoToQuaternion g) ∈
          (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ := by
      rw [toComplexEnd_quaternionGroupTwoToQuaternion]
      exact Representation.apply_mem_imageAlgebra _ _ g
    -- `1`, `i`, `j`, `k` are the images of `a 0`, `a 1`, `xa 0`, `xa 3`.
    rw [quaternion_eq_combination_quaternionGroupTwoToQuaternion q]
    simp only [map_add, map_smul]
    exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ (hmem _) _)
      (Subalgebra.smul_mem _ (hmem _) _)) (Subalgebra.smul_mem _ (hmem _) _))
      (Subalgebra.smul_mem _ (hmem _) _)

/-- *The image algebra is Hamilton's quaternions*:
$`B(\rho) \simeq_{\mathbb{R}\text{-alg}} \mathbb{H}`. -/
noncomputable def imageAlgebraEquivQuaternion :
    (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ ≃ₐ[ℝ] ℍ[ℝ] :=
  (Subalgebra.equivOfEq _ _ restrictScalars_imageAlgebra_eq_range).trans
    (AlgEquiv.ofInjective Quaternion.toComplexEnd Quaternion.toComplexEnd_injective).symm

/-- The inverse of {name}`imageAlgebraEquivQuaternion` sends {lean}`q` to
{lean}`Quaternion.toComplexEnd q`. -/
@[simp]
theorem coe_imageAlgebraEquivQuaternion_symm_apply (q : ℍ[ℝ]) :
    ((imageAlgebraEquivQuaternion.symm q : _) : Module.End ℂ (Fin 2 → ℂ)) =
      Quaternion.toComplexEnd q := by
  simp [imageAlgebraEquivQuaternion]

/-- {lean}`imageAlgebraEquivQuaternion x` is the quaternion whose image in
$`\operatorname{End}_{\mathbb{C}}(\mathbb{C}^2)` is {lean}`x`. -/
@[simp]
theorem toComplexEnd_imageAlgebraEquivQuaternion
    (x : (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ) :
    Quaternion.toComplexEnd (imageAlgebraEquivQuaternion x) = x := by
  rw [← coe_imageAlgebraEquivQuaternion_symm_apply, AlgEquiv.symm_apply_apply]

/-- Over a subfield of $`\mathbb{R}`, the image algebra has no zero divisors, as it lies in a copy
of $`\mathbb{H}`. -/
instance instNoZeroDivisorsImageAlgebra (k : Type*) [Field k] [Algebra k ℝ] [Algebra k ℂ]
    [IsScalarTower k ℝ ℂ] : NoZeroDivisors (quaternionGroupTwoRep.imageAlgebra k) :=
  have : NoZeroDivisors Quaternion.toComplexEnd.range :=
    (AlgEquiv.ofInjective _ Quaternion.toComplexEnd_injective).symm.toMulEquiv.noZeroDivisors ℍ[ℝ]
  -- The inclusion `B(ρ) → toComplexEnd.range` is injective and multiplicative.
  Function.Injective.noZeroDivisors
    (fun x ↦ (⟨x, mem_range_toComplexEnd x.property⟩ : Quaternion.toComplexEnd.range))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) rfl fun _ _ ↦ rfl

/-- *The Schur index over a subfield of $`\mathbb{R}` is $`2`*: $`B(\rho)` is a division algebra,
not a matrix algebra over $`k(\rho)`. -/
theorem schurIndex_eq_two (k : Type*) [Field k] [Algebra k ℝ] [Algebra k ℂ]
    [IsScalarTower k ℝ ℂ] : quaternionGroupTwoRep.schurIndex k = 2 := by
  rw [Representation.schurIndex_eq_finrank_of_noZeroDivisors, Module.finrank_fin_fun]

/-- *The Brauer class over a subfield of $`\mathbb{R}` is nontrivial* although every trace of
$`\rho` is rational. -/
theorem brauerClass_ne_one (k : Type*) [Field k] [Algebra k ℝ] [Algebra k ℂ]
    [IsScalarTower k ℝ ℂ] : quaternionGroupTwoRep.brauerClass k ≠ 1 := by
  rw [ne_eq, Representation.brauerClass_eq_one_iff_schurIndex_eq_one, schurIndex_eq_two]
  decide

/-! ### Checks -/

/-- Over `ℚ` the Schur index is `2`. -/
example : quaternionGroupTwoRep.schurIndex ℚ = 2 :=
  schurIndex_eq_two ℚ

/-- Over `ℚ` the Brauer class is nontrivial. -/
example : quaternionGroupTwoRep.brauerClass ℚ ≠ 1 :=
  brauerClass_ne_one ℚ

/-- Over `ℝ` the Brauer class is nontrivial. -/
example : quaternionGroupTwoRep.brauerClass ℝ ≠ 1 :=
  brauerClass_ne_one ℝ

end TauCeti.Examples.QuaternionImageAlgebra
