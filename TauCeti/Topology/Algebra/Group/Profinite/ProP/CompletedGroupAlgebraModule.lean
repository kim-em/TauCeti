/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CompactModule
import scripts.DocRoles

set_option doc.verso true

/-!
# Abelian pro-$`p` groups with a continuous action as modules over $`\mathbb{Z}_p[[\Gamma]]`

An abelian pro-$`p` group $`A` is a $`\mathbb{Z}_p`-module through the $`p`-adic power
({name}`TauCeti.IsProP.module`), and with its topology it is a compact $`\mathbb{Z}_p`-module in the
sense of {name}`TauCeti.IsCompactModule`. When a profinite group $`\Gamma` acts continuously on $`A`
by group automorphisms, the action is $`\mathbb{Z}_p`-linear, because a continuous homomorphism of
pro-$`p` groups commutes with $`p`-adic powers, so $`A` is a compact $`\mathbb{Z}_p`-module with a
continuous $`\Gamma`-action and the general construction of
{name}`TauCeti.IsCompactModule.completedGroupAlgebraModule` makes it a topological module over the
completed group algebra $`\mathbb{Z}_p[[\Gamma]]`, in which each $`\gamma : \Gamma` acts as it does
on $`A`.

This is the shape of Labute's relation module in the classification of Demushkin groups: for $`X`
the kernel of the orientation character on a free pro-$`p` group $`F`, the topological
abelianization $`E = X / (X, X)` is an abelian pro-$`p` group on which $`\Gamma = F / X` acts
continuously by conjugation, and the module structure over $`\Lambda = \mathbb{Z}_p[[\Gamma]]` used
in his Theorems 5 and 6 is the one constructed here (Labute, §4, p. 121).

## Main definitions

* {forward}`TauCeti.IsProP.completedGroupAlgebraModule`: the $`\mathbb{Z}_p[[\Gamma]]`-module
  structure on an abelian pro-$`p` group with a continuous action of a profinite group $`\Gamma`.

## Main results

* {forward}`TauCeti.IsProP.completedGroupAlgebraModule_of_smul`,
  {forward}`TauCeti.IsProP.isScalarTower_completedGroupAlgebraModule`,
  {forward}`TauCeti.IsProP.continuousSMul_completedGroupAlgebraModule`: the group elements act as
  $`\Gamma` does, the structure extends the $`\mathbb{Z}_p`-module structure, and it is topological.
* {forward}`TauCeti.IsProP.span_completedGroupAlgebraModule_eq_top`,
  {forward}`TauCeti.IsProP.module_finite_completedGroupAlgebraModule`: a finite set whose
  $`\Gamma`-orbit generates a dense subgroup of $`A` spans the module over
  $`\mathbb{Z}_p[[\Gamma]]`, so the module is finitely generated.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), §4, p. 121.
* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 5.3.
-/

public section

namespace TauCeti.IsProP

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A] [TopologicalSpace A]
  [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]

section Module

variable (Γ : Type*) [Group Γ] [MulDistribMulAction Γ A] [TopologicalSpace Γ] [CompactSpace Γ]
  [SeparatelyContinuousMul Γ] [ContinuousSMul Γ A]

/-- *An abelian pro-{lean}`p` group with a continuous action of a profinite group {lean}`Γ` is a
module over the completed group algebra $`\mathbb{Z}_p[[\Gamma]]`*, in which a group element acts as
it does on the group ({forward}`TauCeti.IsProP.completedGroupAlgebraModule_of_smul`). This is the
general construction {name}`TauCeti.IsCompactModule.completedGroupAlgebraModule` for the compact
$`\mathbb{Z}_p`-module {name}`TauCeti.IsProP.module`; the prime and the acting group are not
determined by {lean}`A`, so it is a definition rather than an instance, introduced with
{tactic}`letI := hA.completedGroupAlgebraModule Γ`. -/
@[instance_reducible]
noncomputable def completedGroupAlgebraModule (hA : IsProP p A) :
    Module (completedGroupAlgebra ℤ_[p] Γ) (Additive A) :=
  letI := hA.module
  letI := hA.smulCommClass_module (Γ := Γ)
  hA.isCompactModule.completedGroupAlgebraModule Γ

variable {Γ}

/-- *A group element acts as itself*: $`of \mathbb{Z}_p \Gamma \gamma \cdot x = \gamma \cdot x`. Not
a simp lemma: {tactic}`simp` already proves it through
{name}`TauCeti.IsCompactModule.completedGroupAlgebraModule_smul` and
{name}`TauCeti.IsCompactModule.completedSMul_of`, since the module structure is instance-reducible.
-/
theorem completedGroupAlgebraModule_of_smul (hA : IsProP p A) (γ : Γ) (x : Additive A) :
    letI := hA.completedGroupAlgebraModule Γ
    completedGroupAlgebra.of ℤ_[p] Γ γ • x = γ • x :=
  letI := hA.module
  letI := hA.smulCommClass_module (Γ := Γ)
  (hA.isCompactModule.completedGroupAlgebraModule_smul _ _).trans
    (hA.isCompactModule.completedSMul_of γ x)

variable (Γ)

/-- The $`\mathbb{Z}_p[[\Gamma]]`-module structure extends the $`\mathbb{Z}_p`-module structure
{name}`TauCeti.IsProP.module`. -/
theorem isScalarTower_completedGroupAlgebraModule (hA : IsProP p A) :
    letI := hA.module
    letI := hA.completedGroupAlgebraModule Γ
    IsScalarTower ℤ_[p] (completedGroupAlgebra ℤ_[p] Γ) (Additive A) :=
  letI := hA.module
  letI := hA.smulCommClass_module (Γ := Γ)
  hA.isCompactModule.isScalarTower_completedGroupAlgebraModule

/-- The $`\mathbb{Z}_p[[\Gamma]]`-module structure on an abelian pro-{lean}`p` group is topological.
-/
theorem continuousSMul_completedGroupAlgebraModule (hA : IsProP p A) :
    letI := hA.completedGroupAlgebraModule Γ
    ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) (Additive A) :=
  letI := hA.module
  letI := hA.smulCommClass_module (Γ := Γ)
  hA.isCompactModule.continuousSMul_completedGroupAlgebraModule

section FiniteGeneration

open scoped Pointwise

/-- *Generation over $`\mathbb{Z}_p[[\Gamma]]`.* If the {lean}`Γ`-orbit of a finite subset {lean}`T`
of an abelian pro-{lean}`p` group {lean}`A` generates a dense subgroup, then the additive classes of
the elements of {lean}`T` span {lean}`Additive A` over $`\mathbb{Z}_p[[\Gamma]]`. This is the
general
{name}`TauCeti.IsCompactModule.span_completedGroupAlgebraModule_eq_top_of_dense_closure_univ_smul`,
with the generation hypothesis read on the multiplicative group {lean}`A`, where its topology lives.
-/
theorem span_completedGroupAlgebraModule_eq_top (hA : IsProP p A) {T : Set A} (hT : T.Finite)
    (hgen : Dense (Subgroup.closure ((Set.univ : Set Γ) • T) : Set A)) :
    letI := hA.completedGroupAlgebraModule Γ
    Submodule.span (completedGroupAlgebra ℤ_[p] Γ) (Additive.ofMul '' T) = ⊤ := by
  let _ : Module ℤ_[p] (Additive A) := hA.module
  let _ : SMulCommClass Γ ℤ_[p] (Additive A) := hA.smulCommClass_module
  refine hA.isCompactModule.span_completedGroupAlgebraModule_eq_top_of_dense_closure_univ_smul Γ
    (hT.image _) ?_
  -- The orbit of the additive classes is the additive image of the orbit.
  rw [← Additive.ofMul_image_smul, Equiv.image_eq_preimage_symm, Additive.ofMul_symm_eq,
    ← Subgroup.toAddSubgroup_closure, Subgroup.dense_toAddSubgroup_iff]
  exact hgen

/-- *Finite generation over $`\mathbb{Z}_p[[\Gamma]]`.* If the {lean}`Γ`-orbit of a finite subset
{lean}`T` of an abelian pro-{lean}`p` group {lean}`A` generates a dense subgroup, then
{lean}`Additive A` is a finitely generated $`\mathbb{Z}_p[[\Gamma]]`-module, spanned by the classes
of the elements of {lean}`T` ({name}`TauCeti.IsProP.span_completedGroupAlgebraModule_eq_top`). -/
theorem module_finite_completedGroupAlgebraModule (hA : IsProP p A) {T : Set A} (hT : T.Finite)
    (hgen : Dense (Subgroup.closure ((Set.univ : Set Γ) • T) : Set A)) :
    letI := hA.completedGroupAlgebraModule Γ
    Module.Finite (completedGroupAlgebra ℤ_[p] Γ) (Additive A) :=
  letI := hA.completedGroupAlgebraModule Γ
  Module.finite_def.2
    (hA.span_completedGroupAlgebraModule_eq_top Γ hT hgen ▸ Submodule.fg_span (hT.image _))

end FiniteGeneration

end Module

end TauCeti.IsProP
