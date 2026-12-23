/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Analysis.Normed.Algebra.Unitization.LeftAction
import Mathlib.Analysis.CStarAlgebra.Multiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# C⋆-algebra structure of the left-action unitization and right-action C⋆-norms

For a seminormed star algebra $`A` with faithful right multiplication ($`A^{\mathrm{op}}` acting
faithfully on $`A` ({name}`FaithfulSMul`)), the left-action unitization
{name}`Unitization.LeftAction` of $`A` over $`\mathbb{k}` (defined in
{module}`TauCeti.Analysis.Normed.Algebra.Unitization.LeftAction` as the subtype of the range of
{name}`Unitization.lift` applied to {name}`NonUnitalAlgHom.Lmul`) carries a transported
{name}`StarRing` and {name}`StarModule` structure; left multiplication
{name}`Unitization.LeftAction.Lmul` is isometric when $`A` is regular, and
{name}`Unitization.starAlgEquivLeftAction` is a $`\star`-algebra equivalence onto
{name}`Unitization.LeftAction` when $`A` has no two-sided identity (isometric when $`A` is a
complete regular normed algebra).

Specializing to C⋆-algebras, this file shows:
* For any regular C⋆-algebra $`A` over a nontrivially normed field $`\mathbb{k}` (including every
  C⋆-algebra over a densely normed field, without assuming completeness, a star structure on
  $`\mathbb{k}`, or absence of an identity), Mathlib's {name}`DoubleCentralizer.norm_fst_eq_snd`
  expresses the minimal unitization norm via {name}`Unitization.rightAction`
  ({forward}`Unitization.norm_eq_sup_rightAction`). When $`A` is complete and has no two-sided
  identity, {name}`Unitization.rightAction` is an isometry.
* For any $`A` with {name}`CStarRing` structure over a densely normed star field $`\mathbb{k}`
  (without assuming completeness of $`A`, $`\mathbb{k}` being a {name}`CStarRing`, or absence of an
  identity), {name}`Unitization.LeftAction` satisfies the C⋆-identity
  (a {name}`CStarRing` instance) via {name}`Unitization.norm_splitMul_snd_sq`. When $`A`
  is a complex {name}`NonUnitalCStarAlgebra` (so both $`\mathbb{C}` and $`A` are complete and $`A`
  is regular), {name}`Unitization.LeftAction` over $`\mathbb{C}` is a unital
  {name}`CStarAlgebra` (and {name}`CommCStarAlgebra` in the commutative case).

## References

* B. Blackadar, _Operator Algebras_, Section II.1.2.
-/

public section

open ContinuousLinearMap
open scoped MultiplierAlgebra

namespace Unitization

section RightAction

/-- For any regular C⋆-algebra {lean}`A` over a nontrivially normed field {lean}`𝕜` (with or without
identity or completeness), the minimal unitization norm on {lean}`Unitization 𝕜 A` is the supremum
of {lean}`‖u.fst‖` and the operator norm of {lean}`Unitization.rightAction 𝕜 A u`. -/
theorem norm_eq_sup_rightAction {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [RegularNormedAlgebra 𝕜 A]
    (u : Unitization 𝕜 A) :
    ‖u‖ = ‖u.fst‖ ⊔ ‖rightAction 𝕜 A u‖ := by
  rw [norm_eq_sup]
  congr 1
  simpa [DoubleCentralizer.add_fst, DoubleCentralizer.add_snd, DoubleCentralizer.algebraMap_fst,
    DoubleCentralizer.algebraMap_snd, DoubleCentralizer.coe_fst, DoubleCentralizer.coe_snd,
    Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, rightAction_apply] using
    DoubleCentralizer.norm_fst_eq_snd (algebraMap 𝕜 𝓜(𝕜, A) u.fst + (u.snd : 𝓜(𝕜, A)))

/-- In a complete regular C⋆-algebra without a two-sided identity, the minimal unitization norm
of {lean}`u : Unitization 𝕜 A` equals the operator norm of {lean}`Unitization.rightAction 𝕜 A u`. -/
theorem norm_rightAction_eq_norm {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [RegularNormedAlgebra 𝕜 A] [CompleteSpace A]
    (hA : ¬ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b) (u : Unitization 𝕜 A) :
    ‖rightAction 𝕜 A u‖ = ‖u‖ := by
  rw [norm_eq_sup_rightAction]
  exact (max_eq_right (norm_fst_le_norm_rightAction hA u)).symm

/-- When a complete regular C⋆-algebra {lean}`A` has no two-sided identity,
{lean}`Unitization.rightAction 𝕜 A` is an isometry from {lean}`Unitization 𝕜 A` into
{lean}`A →L[𝕜] A`. -/
theorem isometry_rightAction {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [RegularNormedAlgebra 𝕜 A] [CompleteSpace A]
    (hA : ¬ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b) :
    Isometry (rightAction 𝕜 A) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_rightAction_eq_norm hA)

end RightAction

namespace LeftAction

/-- For any C⋆-algebra {lean}`A` over a densely normed star field {lean}`𝕜`, the operator-norm
subalgebra {lean}`LeftAction 𝕜 A` satisfies the C⋆-identity. -/
instance instCStarRing {𝕜 A : Type*} [DenselyNormedField 𝕜] [StarRing 𝕜]
    [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarModule 𝕜 A] :
    CStarRing (LeftAction 𝕜 A) where
  norm_mul_self_le T := by
    obtain ⟨u, hu⟩ := (AlgHom.mem_range _).mp T.property
    have hmul : lift (NonUnitalAlgHom.Lmul 𝕜 A) (star u * u) =
        ((star T * T : LeftAction 𝕜 A) : A →L[𝕜] A) := by
      rw [map_mul, Subalgebra.coe_mul, ← coe_star_of_eq hu, hu]
    simpa [← sq, AddSubgroupClass.coe_norm, ← hu, ← hmul, splitMul_apply] using
      norm_splitMul_snd_sq 𝕜 u

noncomputable instance instCStarAlgebra {A : Type*} [NonUnitalCStarAlgebra A] :
    CStarAlgebra (LeftAction ℂ A) where

noncomputable instance instCommCStarAlgebra {A : Type*} [NonUnitalCommCStarAlgebra A] :
    CommCStarAlgebra (LeftAction ℂ A) where

end LeftAction

end Unitization
