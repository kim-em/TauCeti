/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduction class of a representation

Let $`G` be a monoid, $`O` a commutative ring and $`k` a commutative $`O`-algebra, typically a
field. A representation $`\rho` of $`G` on an $`O`-module $`W` has a *reduction* $`k \otimes_O W`,
with $`G` acting on the second factor ({name}`Representation.baseChange`). When it is finitely
generated over $`k`, for instance because $`W` is finitely generated over $`O`, it has a class
({forward}`TauCeti.reductionK0`)

$$`[k \otimes_O W] \in G_0(k[G])`

in the exact Grothendieck group of finitely generated $`k[G]`-modules. Typical cases are
$`O = \mathbb{Z}`, where $`W` is an abelian group, and the residue field $`k` of a discrete
valuation ring $`O`.

## Main definitions

* {forward}`TauCeti.reductionK0`: the class in $`G_0(k[G])` of the reduction $`k \otimes_O W`.

## Main results

* {forward}`TauCeti.reductionK0_congr`: equivalent representations have equal reduction classes.
* {forward}`TauCeti.reductionK0_eq_zero_of_subsingleton`: the reduction class of a zero module is
  zero.
* {forward}`TauCeti.exactK0_of_asModuleFG_baseChange`: the reduction class is the class of the
  bundled module {name}`Representation.asModuleFG` of the base-changed representation.
-/

public section

namespace TauCeti

open TensorProduct
open scoped MonoidAlgebra

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Monoid G] {O : Type*} [CommRing O] [Algebra O k]

variable {W : Type u} [AddCommGroup W] [Module O W] [Module.Finite k (k ⊗[O] W)]

/-- *The reduction class* of a representation {lean}`ρ` of {lean}`G` on an {lean}`O`-module
{lean}`W` whose reduction $`k \otimes_O W` is finitely generated over {lean}`k`, for instance
because {lean}`W` is finitely generated over {lean}`O`: the class in $`G_0(k[G])` of its scalar
extension $`k \otimes_O W`, with {lean}`G` acting on the second factor. For $`O = \mathbb{Z}`,
{lean}`W` is an abelian group. -/
noncomputable def reductionK0 (ρ : Representation O G W) :
    ExactK0 (finiteModulesExactStructure k[G]) :=
  ExactK0.of (Representation.asModuleFG (Representation.baseChange k ρ))

/-- The reduction class is the class of the $`k[G]`-module of the base-changed representation. -/
theorem reductionK0_def (ρ : Representation O G W) :
    reductionK0 k ρ = ExactK0.of (FGModuleCat.of k[G] (Representation.baseChange k ρ).asModule) :=
  (rfl)

/-- The reduction class is the class of the bundled module of the base-changed
representation. -/
@[simp]
theorem exactK0_of_asModuleFG_baseChange (ρ : Representation O G W) :
    ExactK0.of (Representation.asModuleFG (Representation.baseChange k ρ)) =
      reductionK0 k ρ :=
  (rfl)

/-- Equivalent scalar extensions have equal reduction classes. -/
theorem reductionK0_congr_baseChange {W' : Type u} [AddCommGroup W'] [Module O W']
    [Module.Finite k (k ⊗[O] W')] {ρ : Representation O G W} {σ : Representation O G W'}
    (e : (Representation.baseChange k ρ).Equiv (Representation.baseChange k σ)) :
    reductionK0 k ρ = reductionK0 k σ := by
  rw [reductionK0_def, reductionK0_def]
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

/-- Equivalent representations have equal reduction classes. -/
theorem reductionK0_congr {W' : Type u} [AddCommGroup W'] [Module O W']
    [Module.Finite k (k ⊗[O] W')]
    {ρ : Representation O G W} {σ : Representation O G W'} (e : ρ.Equiv σ) :
    reductionK0 k ρ = reductionK0 k σ :=
  reductionK0_congr_baseChange k (e.baseChange k)

/-- The reduction class of a zero module is zero. -/
@[simp]
theorem reductionK0_eq_zero_of_subsingleton [Subsingleton W] (ρ : Representation O G W) :
    reductionK0 k ρ = 0 := by
  have : Subsingleton (Representation.baseChange k ρ).asModule :=
    (Representation.baseChange k ρ).asModuleEquiv.injective.subsingleton
  exact ExactK0.of_eq_zero_of_isZero <| CategoryTheory.Limits.IsZero.of_full_of_faithful_of_isZero
    (ModuleCat.isFG k[G]).ι _
      (ModuleCat.isZero_of_subsingleton
        (ModuleCat.of k[G] (Representation.baseChange k ρ).asModule))

section Prod

variable {W X : Type u} [AddCommGroup W] [Module O W] [AddCommGroup X] [Module O X]

/-- *The reduction class of a product.* The reduction of a direct sum (product) of two
representations has class the sum of the classes of the reductions. -/
theorem reductionK0_prod [Module.Finite k (k ⊗[O] W)] [Module.Finite k (k ⊗[O] X)]
    (ρ : Representation O G W) (σ : Representation O G X) :
    letI : Module.Finite k (k ⊗[O] (W × X)) :=
      Module.Finite.equiv (TensorProduct.prodRight O k k W X).symm
    reductionK0 k (ρ.prod σ) = reductionK0 k ρ + reductionK0 k σ := by
  let : Module.Finite k (k ⊗[O] (W × X)) :=
    Module.Finite.equiv (TensorProduct.prodRight O k k W X).symm
  rw [reductionK0_def, reductionK0_def, reductionK0_def, ← exactK0_fgModuleCat_prod]
  refine ExactK0.of_congr (LinearEquiv.toFGModuleCatIso (R := k[G])
    ((Representation.asModuleLinearEquivOfEquiv (Representation.baseChangeProdEquiv ρ σ)).trans
      (Representation.prodAsModuleEquiv _ _)))

end Prod

end TauCeti
