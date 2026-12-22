/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.BaerSum
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Scalar
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Linear
import scripts.DocRoles

set_option doc.verso true

/-!
# Center-linearity of the extension class map

For a discrete module $`M` over a topological $`R`-algebra $`A`,
{forward}`TauCeti.DerivationExtension.extClassHom` applied to $`R` and $`M` sends a continuous
derivation $`\delta` to the class of its self-extension $`E_{\delta}(M)` in
$`\operatorname{Ext}^1(M, M)` in the category of discrete modules. The map is linear over the
algebraic center $`Z(A)` =
{forward_lean (ns := TauCeti.DerivationExtension)}`Subalgebra.center R A`. The center acts on the
category of discrete modules through its canonical inclusion into $`A`. Scaling the derivation by a
central element pushes the extension forward along multiplication by that element
({name (full := TauCeti.DerivationExtension.extClass_center_smul)}`extClass_center_smul` in
{module}`TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Scalar`).

{forward (full := TauCeti.DerivationExtension.extClass_center_smul')}`extClass_center_smul'`
expresses this compatibility as scalar multiplication on $`\operatorname{Ext}`, and
{forward (full := TauCeti.DerivationExtension.extClass_smul)}`extClass_smul` gives the base-ring
specialization. The central scaling law and
{name (full := TauCeti.DerivationExtension.extClass_add)}`extClass_add` from
{module}`TauCeti.Algebra.Category.ModuleCat.DerivationExtension.BaerSum` give the center-linearity
of {forward (full := TauCeti.DerivationExtension.extClassHom)}`extClassHom`. This map descends to
continuous outer derivations in the Outer file of DerivationExtension. For a continuous
center-linear family of derivations and a module with strict central character, the resulting class
map on parameters descends to the parameter fiber in the Fiber file of DerivationExtension.
-/

public section

namespace TauCeti.DerivationExtension

open CategoryTheory CategoryTheory.Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

-- Only the scalar-linear structures of `ModuleCat A` are needed: opening `ModuleCat.Algebra`
-- would also install restricted scalar module structures on every `A`-module, including `A`.
attribute [local instance] ModuleCat.Algebra.instLinear instLinearCenterDiscreteModules

universe u w

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [TopologicalSpace A]

section Smul

variable [SeparatelyContinuousAdd A] [SeparatelyContinuousMul A]

/-- The extension class of a centrally scaled continuous derivation is the corresponding
central multiple of its extension class. -/
theorem extClass_center_smul' (z : Subalgebra.center R A) {δ : derivationLieAlgebra R A}
    (hδ : Continuous (δ : Module.End R A))
    (M : (discreteModules.{max u w} A).FullSubcategory) :
    extClass (derivationLieAlgebra.continuous_center_smul z hδ) M = z • extClass hδ M := by
  refine Eq.trans ?_ (center_smul_ext_eq_comp_mk₀ z (extClass hδ M)).symm
  rw [extClass_def, extClass_def]
  exact extClass_center_smul z δ hδ M

/-- Scaling a continuous derivation by $`r : R` scales the self-extension class by {lean}`r` for
the {lean}`R`-linear structure of the category of discrete {lean}`A`-modules. -/
theorem extClass_smul (r : R) {δ : derivationLieAlgebra R A}
    (hδ : Continuous (δ : Module.End R A))
    (M : (discreteModules.{max u w} A).FullSubcategory) :
    extClass (derivationLieAlgebra.continuous_smul r hδ) M = r • extClass hδ M := by
  let z := algebraMap R (Subalgebra.center R A) r
  have hz : extClass (derivationLieAlgebra.continuous_smul r hδ) M =
      extClass (derivationLieAlgebra.continuous_center_smul z hδ) M := by
    apply extClass_eq_of_smul_eq
    intro a m
    simp [z, Algebra.smul_def]
  have hscalar : z • 𝟙 M = r • 𝟙 M := by
    ext m
    -- Both scalar actions use the same element algebraMap R A r on the target module.
    rfl
  rw [hz, extClass_center_smul' z hδ M]
  rw [Ext.smul_eq_comp_mk₀, Ext.smul_eq_comp_mk₀, hscalar]

end Smul

variable [IsTopologicalAddGroup A] [SeparatelyContinuousMul A] [ContinuousConstSMul R A]

open continuousDerivationLieAlgebra (continuous)

variable (R) in
/-- The extension class of the self-extension $`E_{\delta}(M)` of a discrete module {lean}`M`, as a
center-linear map $`\delta \mapsto [E_{\delta}(M)]` from the continuous derivations to
$`\operatorname{Ext}^1(M, M)`. -/
noncomputable def extClassHom (M : (discreteModules.{max u w} A).FullSubcategory) :
    continuousDerivationLieAlgebra R A →ₗ[Subalgebra.center R A] Ext.{max u w} M M 1 where
  toFun D := extClass (continuous D) M
  map_add' D E := extClass_add (continuous D) (continuous E) (continuous (D + E)) M
  map_smul' z D := by
    -- Expose the underlying derivation and the continuity witness stored by the center action.
    change extClass (derivationLieAlgebra.continuous_center_smul z (continuous D)) M =
      z • extClass (continuous D) M
    exact extClass_center_smul' z (continuous D) M

/-- The class map evaluates to the extension class of the self-extension. -/
@[simp]
theorem extClassHom_apply (M : (discreteModules.{max u w} A).FullSubcategory)
    (D : continuousDerivationLieAlgebra R A) :
    extClassHom R M D = extClass (continuous D) M :=
  (rfl)

end TauCeti.DerivationExtension
