/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.Module.AuslanderReiten.TensorCokernel
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Defect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}^1` as a tensor product with the transpose

Let $`0 \to P_1 \to P_0 \to X \to 0` be a short exact sequence of left modules over a $`k`-algebra
$`A`, with $`P_0` and $`P_1` finitely generated projective, and let $`\operatorname{Tr} X` be the
Auslander--Reiten transpose of $`P_1 \to P_0`, a right $`A`-module. For every left $`A`-module $`M`,

$`\operatorname{Ext}^1_A(X, M) \simeq \operatorname{Tr} X \otimes_A M`

({forward}`TauCeti.transposeTensorEquivExt`), sending $`[\varphi] \otimes m` to the pushout of the
sequence along $`x \mapsto \varphi(x) \cdot m`, naturally in $`M`
({forward}`TauCeti.transposeTensorEquivExt_lTensor`). Taking $`M = A` gives a $`k`-linear
identification of $`\operatorname{Tr} X \otimes_A A` with $`\operatorname{Ext}^1_A(X, A)`. Both
sides are computed by the cokernel of restriction
$`\operatorname{Hom}_A(P_0, M) \to \operatorname{Hom}_A(P_1, M)`: the left by
{name}`TauCeti.homCokernelEquivExt`, the right by
{name}`LinearMap.auslanderReitenTransposeTensorEquivCokernel`. With the right action of $`A` on
$`\operatorname{Ext}^1_A(X, A)` through right multiplication on $`A`, the comparison gives the
resolution-free form $`\operatorname{Ext}^1_A(X, M) \simeq \operatorname{Ext}^1_A(X, A) \otimes_A M`
({name (scope := "TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.RegularExtTensor")}`TauCeti.regularExtTensorEquivExt`,
in {module -checked}`TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.RegularExtTensor`).

Over a hereditary Artin algebra every finitely generated module has such a resolution
({name (scope := "TauCeti.Algebra.Category.ModuleCat.Projective.Presentation.Dimension")}`TauCeti.FiniteProjectivePresentation.exists_injective_p_of_hasProjectiveDimensionLE_one`).
For the dual $`X = D A` of the regular module this gives, for each finitely generated module $`M`,
an equivalence $`\tau^{-} M \simeq \operatorname{Tr}(D A) \otimes_A M` with the inverse
Auslander--Reiten translate of $`M`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  University Press (1995), Section IV.2.
* J. Grant, _The Nakayama automorphism of a self-injective preprojective algebra_,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian
open scoped ModuleCat.Algebra

universe u v w

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable (k : Type w) [CommRing k] {A : Type u} [Ring A] [Algebra k A] [Small.{v} A]
  {S : ShortComplex (ModuleCat.{v} A)} (hS : S.ShortExact)
  [Module.Finite A S.X₁] [Module.Projective A S.X₁]
  [Module.Finite A S.X₂] [Module.Projective A S.X₂]

/-- *$`\operatorname{Ext}^1` is a tensor product with the transpose.* For a short exact sequence
$`0 \to P_1 \to P_0 \to X \to 0` of left {lean}`A`-modules with $`P_0` and $`P_1` finitely generated
projective, and a left {lean}`A`-module {lean}`M`, the tensor product of the Auslander--Reiten
transpose of $`P_1 \to P_0` with {lean}`M` is $`\operatorname{Ext}^1_A(X, M)`. The class of
$`[\varphi] \otimes m` goes to the pushout of the sequence along $`x \mapsto \varphi(x) \cdot m`
({forward}`TauCeti.transposeTensorEquivExt_tmul`). -/
noncomputable def transposeTensorEquivExt (M : ModuleCat.{v} A) :
    BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M ≃ₗ[k] Ext S.X₃ M 1 :=
  (LinearMap.auslanderReitenTransposeTensorEquivCokernel S.f.hom).trans
    ((ModuleCat.covariantDefectEquivHomQuotient k (LinearEquiv.refl A M) S.f).trans
      (homCokernelEquivExt k hS M))

/-- The class of $`[\varphi] \otimes m` is the pushout of the sequence along
$`x \mapsto \varphi(x) \cdot m`. -/
@[simp]
theorem transposeTensorEquivExt_tmul (M : ModuleCat.{v} A) (φ : Module.Dual A S.X₁) (m : M) :
    transposeTensorEquivExt k hS M
        (BalancedTensorProduct.tmul k A (AuslanderReitenTranspose.mk S.f.hom φ) m) =
      hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (φ.smulRight m))) (add_zero 1) := by
  have h : balancedDualTensorHom k A S.X₁ M (BalancedTensorProduct.tmul k A φ m) =
      φ.smulRight m := by
    ext x
    simp
  simp [transposeTensorEquivExt, h]

/-- The comparison is natural in the module {lean}`M`: tensoring with a morphism
$`g : M \longrightarrow M'` corresponds to pushing extensions forward along {lean}`g`. -/
theorem transposeTensorEquivExt_lTensor {M M' : ModuleCat.{v} A} (g : M ⟶ M')
    (z : BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M) :
    transposeTensorEquivExt k hS M'
        (BalancedTensorProduct.lTensor k (AuslanderReitenTranspose S.f.hom) g.hom z) =
      (transposeTensorEquivExt k hS M z).comp (Ext.mk₀ g) (add_zero 1) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x m =>
    induction x using AuslanderReitenTranspose.induction_on with
    | h φ =>
      have hg : ModuleCat.ofHom (φ.smulRight m) ≫ g = ModuleCat.ofHom (φ.smulRight (g m)) := by
        ext x
        simp
      simp [hg]
  | ha x y hx hy => simp only [map_add, hx, hy, Ext.add_comp]

end TauCeti
