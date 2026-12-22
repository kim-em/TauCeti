/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensoring on the left with a fixed element

For modules $`M` and $`N` over a commutative ring $`k` and an element $`z \in M`, the morphism
{forward}`TauCeti.ModuleCat.tensorMk` $`z : N \longrightarrow M \otimes N` sends $`v` to
$`z \otimes v`; it is Mathlib's {name}`TensorProduct.mk` applied to $`k`, $`M`, $`N` and $`z` as a
morphism of {name}`ModuleCat` $`k`. This file records how it interacts with the whiskerings of the
monoidal structure and that it is additive and $`k`-linear in $`z`, so that a calculation with
morphisms out of a tensor product evaluated at a fixed first factor stays in the category. Tensoring
on the right with a fixed element $`\alpha \in N`, $`c \mapsto c \otimes \alpha`, is the inverse
right unitor followed by whiskering $`a \mapsto a \cdot \alpha`
({forward}`TauCeti.ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply`).

For a functor $`\Phi : C \to \operatorname{ModuleCat}(S)` and $`m : M`,
$`\operatorname{tensorLeftMk}(m, \Phi)` is the corresponding natural transformation
$`\Phi \longrightarrow M \otimes_{S} \Phi` of underlying abelian-group functors, together with its
additivity ({forward}`CategoryTheory.Functor.tensorLeftMk_add`), scalar-linearity
({forward}`CategoryTheory.Functor.tensorLeftMk_smul`), and intertwining with
{name}`CategoryTheory.Functor.moduleScalarAction`
({forward}`CategoryTheory.Functor.moduleScalarAction_comp_tensorLeftMk`).
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.ModuleCat

variable {k : Type u} [CommRing k]

/-- Tensoring on the left with a fixed element $`z \in M`, as a morphism
$`N \longrightarrow M \otimes N`: Mathlib's {lean}`TensorProduct.mk k M N z` in {lean}`ModuleCat k`.
-/
noncomputable def tensorMk {M N : ModuleCat.{u} k} (z : M) : N ⟶ M ⊗ N :=
  ModuleCat.ofHom (TensorProduct.mk k M N z)

/-- {lean}`TauCeti.ModuleCat.tensorMk z` sends {lean}`v` to the pure tensor $`z \otimes v`. -/
@[simp]
lemma tensorMk_apply {M N : ModuleCat.{u} k} (z : M) (v : N) : tensorMk z v = z ⊗ₜ[k] v :=
  (rfl)

/-- Precomposing {lean}`TauCeti.ModuleCat.tensorMk z` with {lean}`g` is whiskering {lean}`g` on the
left. -/
@[reassoc]
lemma comp_tensorMk {M N N' : ModuleCat.{u} k} (z : M) (g : N' ⟶ N) :
    g ≫ tensorMk (N := N) z = tensorMk z ≫ (M ◁ g) := by
  ext v
  rfl

/-- Whiskering {lean}`g` on the right after {lean}`TauCeti.ModuleCat.tensorMk z` is tensoring with
{lean}`g z`. -/
@[reassoc (attr := simp)]
lemma tensorMk_whiskerRight {M M' N : ModuleCat.{u} k} (z : M) (g : M ⟶ M') :
    tensorMk (N := N) z ≫ (g ▷ N) = tensorMk (g z) := by
  ext v
  rfl

/-- {name}`TauCeti.ModuleCat.tensorMk` is additive in the fixed element. -/
lemma tensorMk_add {M N : ModuleCat.{u} k} (z z' : M) :
    tensorMk (N := N) (z + z') = tensorMk z + tensorMk z' := by
  ext v
  exact TensorProduct.add_tmul z z' v

/-- {name}`TauCeti.ModuleCat.tensorMk` is {lean}`k`-linear in the fixed element. -/
lemma tensorMk_smul {M N : ModuleCat.{u} k} (r : k) (z : M) :
    tensorMk (N := N) (r • z) = r • tensorMk z := by
  ext v
  exact TensorProduct.smul_tmul' r z v

/-- Tensoring on the right with a fixed element $`\alpha \in N`, $`c \mapsto c \otimes \alpha`, is
the inverse right unitor followed by whiskering the morphism $`k \longrightarrow N`,
$`a \mapsto a \cdot \alpha`. -/
lemma rightUnitor_inv_whiskerLeft_toSpanSingleton_apply {M N : ModuleCat.{u} k} (α : N) (c : M) :
    ((ρ_ M).inv ≫ (M ◁ ModuleCat.ofHom (LinearMap.toSpanSingleton k N α))) c = c ⊗ₜ[k] α := by
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.ofHom_apply,
    LinearMap.toSpanSingleton_apply_one]

end TauCeti.ModuleCat

namespace CategoryTheory.Functor

open TensorProduct

universe w v

variable {C : Type u} [Category.{v} C] {S : Type w} [CommRing S]

/-- The natural transformation $`\Phi \longrightarrow M \otimes_{S} \Phi` sending $`y` to
$`m \otimes y` on abelian groups. -/
noncomputable def tensorLeftMk {M : Type w} [AddCommGroup M] [Module S M] (m : M)
    (Φ : C ⥤ ModuleCat.{w} S) :
    Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      (Φ ⋙ tensorLeft (ModuleCat.of S M)) ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} where
  app c := AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ.obj c) m).toAddMonoidHom
  naturality _ _ f := by
    ext (x : Φ.obj _)
    simpa using (ModuleCat.MonoidalCategory.whiskerLeft_apply (ModuleCat.of S M) (Φ.map f) m x).symm

/-- Evaluation of {name}`tensorLeftMk` on an object is $`y \mapsto m \otimes_{S} y`. -/
@[simp]
theorem tensorLeftMk_app {M : Type w} [AddCommGroup M] [Module S M] (m : M)
    (Φ : C ⥤ ModuleCat.{w} S) (c : C) :
    (tensorLeftMk m Φ).app c =
      AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ.obj c) m).toAddMonoidHom := by rfl

/-- Pointwise evaluation of {name}`tensorLeftMk` on an element {lean}`y : Φ.obj c`. -/
theorem tensorLeftMk_app_apply {M : Type w} [AddCommGroup M] [Module S M] (m : M)
    (Φ : C ⥤ ModuleCat.{w} S) (c : C) (y : Φ.obj c) :
    ((tensorLeftMk m Φ).app c) y = (m ⊗ₜ[S] y : (Φ ⋙ tensorLeft (ModuleCat.of S M)).obj c) := by
  simp [tensorLeftMk_app]

/-- {lean}`tensorLeftMk m Φ` intertwines the scalar actions on {lean}`Φ` and $`M \otimes_{S} \Phi`.
-/
theorem moduleScalarAction_comp_tensorLeftMk {M : Type w} [AddCommGroup M] [Module S M]
    (s : S) (m : M) (Φ : C ⥤ ModuleCat.{w} S) :
    (moduleScalarAction Φ s).asHom ≫ tensorLeftMk m Φ =
      tensorLeftMk m Φ ≫ (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M)) s).asHom := by
  ext c (y : Φ.obj c)
  simp [ModuleCat.smul]

/-- {name}`tensorLeftMk` is additive in $`m : M`. -/
theorem tensorLeftMk_add {M : Type w} [AddCommGroup M] [Module S M]
    (m₁ m₂ : M) (Φ : C ⥤ ModuleCat.{w} S) :
    tensorLeftMk (m₁ + m₂) Φ = tensorLeftMk m₁ Φ + tensorLeftMk m₂ Φ := by
  ext c (y : Φ.obj c)
  simp

/-- Scaling {lean}`m` in {name}`tensorLeftMk` equals postcomposing with {name}`moduleScalarAction`.
-/
theorem tensorLeftMk_smul {M : Type w} [AddCommGroup M] [Module S M]
    (s : S) (m : M) (Φ : C ⥤ ModuleCat.{w} S) :
    tensorLeftMk (s • m) Φ =
      tensorLeftMk m Φ ≫ (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M)) s).asHom := by
  ext c (y : Φ.obj c)
  simp [ModuleCat.smul]

/-- {name}`tensorLeftMk` is natural with respect to morphisms {lean}`β : φ ⋙ Φ ⟶ Φ'` of coefficient
functors. -/
theorem whiskerLeft_tensorLeftMk_comp_moduleCoeffMap
    {C' : Type*} [Category C'] {M : Type w} [AddCommGroup M] [Module S M]
    {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S} {φ : C' ⥤ C}
    (m : M) (β : φ ⋙ Φ ⟶ Φ') :
    φ.whiskerLeft (tensorLeftMk m Φ) ≫
        moduleCoeffMap
          ((Functor.associator φ Φ (tensorLeft (ModuleCat.of S M))).inv ≫
            Functor.whiskerRight β (tensorLeft (ModuleCat.of S M))) =
      moduleCoeffMap β ≫ tensorLeftMk m Φ' := by
  ext c (y : Φ.obj (φ.obj c))
  simpa [moduleCoeffMap_app_apply, tensorLeftMk_app_apply] using
    ModuleCat.MonoidalCategory.whiskerLeft_apply (ModuleCat.of S M) (β.app c) m y

end CategoryTheory.Functor
