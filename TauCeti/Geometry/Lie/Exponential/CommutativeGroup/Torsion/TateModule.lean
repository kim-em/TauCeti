/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule.Snake
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Torsion.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate module of a commutative Lie group

For a preconnected commutative Lie group $`G` the exponential gives a short exact sequence
$`0 \to \Lambda \to \mathfrak{g} \to G \to 0` of abelian groups, with $`\Lambda` the exponential
lattice. Multiplication by a nonzero integer is bijective on the real vector space $`\mathfrak{g}`,
so the Tate module of a cokernel ({name}`TauCeti.tateModuleδEquiv`) identifies the $`p`-adic Tate
module of $`G` with the $`p`-adic completion $`\lim \Lambda / p^n\Lambda` of $`\Lambda`. A
compatible family of points $`\exp(\lambda_n / p^n)` goes to the family of classes of the
$`\lambda_n`. The lattice $`\Lambda` is finitely generated ({name}`TauCeti.finite_lieExpLattice`),
so for prime $`p` the Tate module is $`\mathbb{Z}_p \otimes \Lambda` as a $`\mathbb{Z}_p`-module
({name}`TauCeti.tateModuleδPadicEquiv`).

These are the inverse limits of the level-$`n` torsion isomorphisms
{name}`TauCeti.lieExpTorsionEquiv`.

## Main definitions

* {forward}`TauCeti.lieExpTateModuleEquiv`: $`T_p G \simeq \lim \Lambda / p^n\Lambda` for
  $`p \ne 0`.
* {forward}`TauCeti.lieExpTateModulePadicEquiv`: $`T_p G \simeq \mathbb{Z}_p \otimes \Lambda`, a
  $`\mathbb{Z}_p`-linear isomorphism, for prime $`p`.

## Main statements

* {forward}`TauCeti.lieExpTateModuleEquiv_apply_val`: if $`\exp X` is the $`n`-th level of $`x` and
  $`p^n X = \lambda \in \Lambda`, the $`n`-th component of the image of $`x` is the class of
  $`\lambda`.
* {forward}`TauCeti.proj_lieExpTateModuleEquiv_symm`: the $`n`-th level of the point with $`n`-th
  component $`[\lambda]` is $`\exp(\lambda / p^n)`.
* {forward}`TauCeti.lieExpTateModulePadicEquiv_symm_apply`: the inverse of the
  $`\mathbb{Z}_p`-linear form passes through the $`p`-adic completion of $`\Lambda`.

The Check for the circle is in
{module -checked}`TauCeti.Examples.Geometry.Lie.Exponential.CircleTorsion`.
-/

public section

noncomputable section

namespace TauCeti

open scoped ContDiff Manifold TensorProduct IsMulCommutative

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Completion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  [IsMulCommutative G] [PreconnectedSpace G] (p : ℕ)

variable (I G) in
/-- *The Tate module of a preconnected commutative Lie group is the {lean}`p`-adic completion of its
exponential lattice*, for $`p \ne 0`: {name}`TauCeti.tateModuleδEquiv` for
$`0 \to \Lambda \to \mathfrak{g} \to G \to 0`. -/
def lieExpTateModuleEquiv (hp : p ≠ 0) :
    TateModule p (Additive G) ≃+
      AdicCompletion (Ideal.span {(p : ℤ)}) (lieExpLattice (I := I) (G := G)) :=
  tateModuleδEquiv p exact_subtype_lieExpLattice (lieExpLattice (I := I) (G := G)).injective_subtype
    surjective_toIntLinearMap_lieExpAddMonoidHom
    (bijective_zsmul_of_ne_zero ℝ (Int.natCast_ne_zero.mpr hp))

/-- *The components of the Tate-module isomorphism*: if $`\exp X` is the {lean}`n`-th level of
{lean}`x` and $`p^n X = \lambda \in \Lambda`, then the {lean}`n`-th component of the image of
{lean}`x` is the class of $`\lambda`. -/
theorem lieExpTateModuleEquiv_apply_val (hp : p ≠ 0) (x : TateModule p (Additive G)) {n : ℕ}
    {X : LeftInvariantDerivation I G}
    (hX : Additive.ofMul (lieExp X) = (TateModule.proj n x : Additive G))
    {l : lieExpLattice (I := I) (G := G)}
    (hl : (l : LeftInvariantDerivation I G) = ((p ^ n : ℕ) : ℤ) • X) :
    (lieExpTateModuleEquiv I G p hp x).val n = Submodule.Quotient.mk l := by
  rw [lieExpTateModuleEquiv, tateModuleδEquiv_apply, tateModuleδ_apply_val]
  exact tateModuleLevelδ_eq p _ _ _ _
    (by rw [AddMonoidHom.coe_toIntLinearMap, lieExpAddMonoidHom_apply, hX]) hl

/-- *The inverse of the Tate-module isomorphism*: the {lean}`n`-th level of the point whose
{lean}`n`-th component is the class of $`\lambda \in \Lambda` is $`\exp(\lambda / p^n)`. -/
theorem proj_lieExpTateModuleEquiv_symm (hp : p ≠ 0)
    (c : AdicCompletion (Ideal.span {(p : ℤ)}) (lieExpLattice (I := I) (G := G))) {n : ℕ}
    {l : lieExpLattice (I := I) (G := G)} (hc : c.val n = Submodule.Quotient.mk l) :
    (TateModule.proj n ((lieExpTateModuleEquiv I G p hp).symm c) : Additive G) =
      Additive.ofMul (lieExp (((p ^ n : ℕ) : ℝ)⁻¹ • (l : LeftInvariantDerivation I G))) := by
  have hpn : (((p ^ n : ℕ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero n hp
  have hl : (l : LeftInvariantDerivation I G) =
      ((p ^ n : ℕ) : ℤ) • (((p ^ n : ℕ) : ℤ) : ℝ)⁻¹ • (l : LeftInvariantDerivation I G) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_inv_smul₀ hpn]
  rw [lieExpTateModuleEquiv, proj_tateModuleδEquiv_symm_eq_of_tateModuleLevelδ_eq p _ _ _ _ c
    (y := ⟨_, lieExp_inv_smul_mem_torsionBy (I := I) _ (by exact_mod_cast hpn) l⟩)
    ((tateModuleLevelδ_eq p _ _ _ _
      (by rw [AddMonoidHom.coe_toIntLinearMap, lieExpAddMonoidHom_apply]) hl).trans hc.symm)]
  simp only [Int.cast_natCast]

end Completion

section Padic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  [IsMulCommutative G] [PreconnectedSpace G] (p : ℕ) [Fact p.Prime]

variable (I G) in
/-- *The Tate module of a preconnected commutative Lie group is $`\mathbb{Z}_p \otimes \Lambda`*, as
a $`\mathbb{Z}_p`-module, for prime {lean}`p`: {name}`TauCeti.tateModuleδPadicEquiv` for
$`0 \to \Lambda \to \mathfrak{g} \to G \to 0`. -/
def lieExpTateModulePadicEquiv :
    TateModule p (Additive G) ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] lieExpLattice (I := I) (G := G) :=
  tateModuleδPadicEquiv p exact_subtype_lieExpLattice
    (lieExpLattice (I := I) (G := G)).injective_subtype
    surjective_toIntLinearMap_lieExpAddMonoidHom
    (bijective_zsmul_of_ne_zero ℝ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- {name}`PadicInt.tensorAdicCompletionEquiv` turns the $`\mathbb{Z}_p \otimes \Lambda` form into
the {lean}`p`-adic completion form {name}`TauCeti.lieExpTateModuleEquiv`. -/
@[simp]
theorem tensorAdicCompletionEquiv_lieExpTateModulePadicEquiv (x : TateModule p (Additive G)) :
    PadicInt.tensorAdicCompletionEquiv p _ (lieExpTateModulePadicEquiv I G p x) =
      lieExpTateModuleEquiv I G p (Fact.out : p.Prime).ne_zero x :=
  tensorAdicCompletionEquiv_tateModuleδPadicEquiv p _ _ _ _ x

/-- The inverse equivalence is {name}`PadicInt.tensorAdicCompletionEquiv` followed by the inverse of
{name}`TauCeti.lieExpTateModuleEquiv`. -/
theorem lieExpTateModulePadicEquiv_symm_apply (t : ℤ_[p] ⊗[ℤ] lieExpLattice (I := I) (G := G)) :
    (lieExpTateModulePadicEquiv I G p).symm t =
      (lieExpTateModuleEquiv I G p (Fact.out : p.Prime).ne_zero).symm
        (PadicInt.tensorAdicCompletionEquiv p _ t) :=
  tateModuleδPadicEquiv_symm_apply p _ _ _ _ t

end Padic

end TauCeti
