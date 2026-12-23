/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Evaluation
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The tensor product of $`\mathcal{O}_x`-modules on a scheme

The site-level symmetric monoidal structure on sheaves of modules
({module}`TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal`) specializes to a scheme
$`X` by taking the sheaf of commutative rings to be the structure sheaf of $`X`, so the tensor
product of $`\mathcal{O}_x`-modules is $`M \otimes N`.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.instMonoidalCategory` and
  {forward}`AlgebraicGeometry.Scheme.Modules.instSymmetricCategory` make
  {name}`AlgebraicGeometry.Scheme.Modules` of $`X` a symmetric monoidal category, with unit
  $`\mathcal{O}_x`; they are the site-level structures
  {name}`TauCeti.SheafOfModules.monoidalCategory` and
  {name}`TauCeti.SheafOfModules.symmetricCategory`;
* {forward}`AlgebraicGeometry.Scheme.Modules.instMonoidalClosed` makes tensoring an
  $`\mathcal{O}_x`-module on the left adjoint to its internal Hom functor;
* {forward}`AlgebraicGeometry.Scheme.Modules.instMonoidalPreadditive`: the tensor product of
  $`\mathcal{O}_x`-modules is additive in each variable;
* {forward}`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj` and
  {forward}`AlgebraicGeometry.Scheme.Modules.isMonoidal_isQuasicoherent`: tensor products of
  quasi-coherent $`\mathcal{O}_x`-modules are quasi-coherent, so quasi-coherence is a monoidal
  property of $`\mathcal{O}_x`-modules;
* {forward}`AlgebraicGeometry.Scheme.Modules.isFinitePresentation_tensorObj`: the tensor product of
  two finitely presented $`\mathcal{O}_x`-modules is finitely presented;
* {forward}`TauCeti.AlgebraicGeometry.isQuasicoherent_unit`,
  {forward}`TauCeti.AlgebraicGeometry.isQuasicoherent_structureSheaf`, and
  {forward}`TauCeti.AlgebraicGeometry.isFiniteType_unit`: the structure sheaf, viewed as a
  module over itself, is quasi-coherent and of finite type;
* {forward}`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorPow`: tensor powers of a
  quasi-coherent $`\mathcal{O}_x`-module are quasi-coherent;
* {forward}`AlgebraicGeometry.Scheme.Modules.sectionsFunctor` and
  {forward}`AlgebraicGeometry.Scheme.Modules.sectionsFunctorAdditive`: sections over an open as a
  lax braided monoidal, additive functor
  $`X.\mathrm{Modules} \to \mathrm{ModuleCat}(\Gamma(X, U))`;
* {forward}`AlgebraicGeometry.Scheme.Modules.sectionsFunctorPreservesLimitsOfSize`: it preserves
  limits.

-/

public section

namespace TauCeti

open AlgebraicGeometry

universe v w

noncomputable section

variable (X : Scheme.{v})

open CategoryTheory MonoidalCategory

/-- The monoidal category structure on $`\mathcal{O}_x`-modules: the tensor product sheafifies the
sectionwise tensor product, and the unit is the structure sheaf. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.instMonoidalCategory :
    MonoidalCategory X.Modules :=
  SheafOfModules.monoidalCategory X.sheaf

/-- Scalar multiplication on the monoidal unit is multiplication of regular functions. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.unit_smul_eq_mul
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(𝟙_ X.Modules, U)) :
    r • s = r * (show Γ(X, U) from s) := by
  -- The unit module has the structure sheaf as carrier; the `show` keeps multiplication
  -- in its ring of functions rather than seeking a ring structure on module sections.
  rfl

/-- The symmetric structure on the monoidal category of $`\mathcal{O}_x`-modules. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.instSymmetricCategory :
    SymmetricCategory X.Modules :=
  SheafOfModules.symmetricCategory X.sheaf

/-- The closed monoidal structure on $`\mathcal{O}_x`-modules: tensoring on the left is adjoint to
the internal Hom functor. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.instMonoidalClosed :
    MonoidalClosed X.Modules :=
  SheafOfModules.monoidalClosed X.sheaf

/-- The tensor product of $`\mathcal{O}_x`-modules is additive in each variable, since tensoring
with a fixed $`\mathcal{O}_x`-module is a left adjoint. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.instMonoidalPreadditive :
    MonoidalPreadditive X.Modules :=
  SheafOfModules.monoidalPreadditive X.sheaf

/-- A free $`\mathcal{O}_x`-module on any basis is flat: tensoring with it preserves finite limits.
-/
instance _root_.AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_tensorLeft_free
    (I : Type v) :
    Limits.PreservesFiniteLimits (tensorLeft (C := X.Modules) (_root_.SheafOfModules.free I)) :=
  SheafOfModules.preservesFiniteLimits_tensorLeft_free (R := X.sheaf) I

/-- The tensor product of two quasi-coherent $`\mathcal{O}_x`-modules is quasi-coherent. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] : (M ⊗ N).IsQuasicoherent :=
  SheafOfModules.isQuasicoherent_tensorObj (R := X.sheaf)

/-- Quasi-coherence is a monoidal property of $`\mathcal{O}_x`-modules, so quasi-coherent
$`\mathcal{O}_x`-modules form a monoidal full subcategory of {lean}`X.Modules`. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isMonoidal_isQuasicoherent :
    ObjectProperty.IsMonoidal (C := X.Modules)
      (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
  SheafOfModules.isMonoidal_isQuasicoherent (R := X.sheaf)

/-- The tensor product of two finitely presented $`\mathcal{O}_x`-modules is finitely presented. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isFinitePresentation_tensorObj (M N : X.Modules)
    [M.IsFinitePresentation] [N.IsFinitePresentation] : (M ⊗ N).IsFinitePresentation :=
  SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)

/-- The structure sheaf, viewed as a module over itself, is quasicoherent. -/
instance AlgebraicGeometry.isQuasicoherent_unit :
    (𝟙_ X.Modules).IsQuasicoherent :=
  @ObjectProperty.prop_unit X.Modules _ (Scheme.Modules.instMonoidalCategory X)
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (Scheme.Modules.isMonoidal_isQuasicoherent X).toContainsUnit

/-- The explicit structure-sheaf module is quasicoherent.
This instance also supports goals that do not use monoidal-unit notation. -/
instance AlgebraicGeometry.isQuasicoherent_structureSheaf :
    (_root_.SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
  AlgebraicGeometry.isQuasicoherent_unit X

/-- The structure sheaf, viewed as a module over itself, is of finite type. -/
instance AlgebraicGeometry.isFiniteType_unit :
    (𝟙_ X.Modules).IsFiniteType :=
  haveI : (𝟙_ X.Modules).IsFinitePresentation :=
    (SheafOfModules.isMonoidal_isFinitePresentation (R := X.sheaf)).prop_unit
  inferInstance

variable {X} in
/-- The tensor powers of a quasi-coherent $`\mathcal{O}_X`-module are quasi-coherent. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorPow (L : X.Modules)
    [L.IsQuasicoherent] (n : ℕ) : (tensorPow L n).IsQuasicoherent := by
  induction n with
  | zero => exact inferInstanceAs (𝟙_ X.Modules).IsQuasicoherent
  | succ n ih => exact inferInstanceAs (L ⊗ tensorPow L n).IsQuasicoherent

variable {X} in
/-- The sections over an open {lean}`U` of $`\mathcal{O}_x`-modules, as a functor to
$`\Gamma(X, U)`-modules. It is the evaluation at {lean}`U` of the underlying presheaves of modules,
and it is lax braided monoidal: its tensor map
$`\Gamma(M, U) \otimes_{\Gamma(X, U)} \Gamma(N, U) \longrightarrow \Gamma(M \otimes N, U)` is
induced by the unit of sheafification ({name}`TauCeti.SheafOfModules.forget_μ`). The image of $`M`
is definitionally $`\Gamma(M, U)`. -/
@[expose]
def _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctor (U : X.Opens) :
    X.Modules ⥤ ModuleCat.{v} Γ(X, U) :=
  (_root_.SheafOfModules.forget _ : X.Modules ⥤ PresheafOfModulesOfCommRing.{v} X.presheaf) ⋙
    PresheafOfModulesOfCommRing.evaluation (Opposite.op U)

variable {X} in
/-- Taking sections over an open subset is an additive functor (and in particular preserves zero
morphisms). -/
instance _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctorAdditive (U : X.Opens) :
    (Scheme.Modules.sectionsFunctor U).Additive where

variable {X} in
/-- Sections over an open are lax braided monoidal, as the composite of the lax braided inclusion
of sheaves of modules into presheaves of modules with the braided evaluation at the open. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctorLaxBraided (U : X.Opens) :
    (Scheme.Modules.sectionsFunctor U).LaxBraided :=
  letI F : X.Modules ⥤ PresheafOfModulesOfCommRing.{v} X.presheaf := _root_.SheafOfModules.forget _
  letI : F.LaxBraided := SheafOfModules.forgetLaxBraided X.sheaf
  inferInstanceAs (F ⋙ PresheafOfModulesOfCommRing.evaluation (Opposite.op U)).LaxBraided

variable {X} in
/-- The image of an $`\mathcal{O}_x`-module under the sections functor is its module of sections
over {lean}`U`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctor_obj (U : X.Opens) (M : X.Modules) :
    (Scheme.Modules.sectionsFunctor U).obj M = M.val.obj (Opposite.op U) :=
  rfl

variable {X} in
/-- The sections functor sends a morphism of $`\mathcal{O}_x`-modules to its component over
{lean}`U`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctor_map (U : X.Opens) {M N : X.Modules}
    (φ : M ⟶ N) : (Scheme.Modules.sectionsFunctor U).map φ = φ.val.app (Opposite.op U) :=
  rfl

variable {X} in
/-- On a section over {lean}`U`, the image of a morphism under the sections functor acts as the
morphism's component {name}`AlgebraicGeometry.Scheme.Modules.Hom.app` over {lean}`U`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctor_map_hom_apply (U : X.Opens)
    {M N : X.Modules} (φ : M ⟶ N) (s : Γ(M, U)) :
    ((Scheme.Modules.sectionsFunctor U).map φ).hom s = φ.app U s :=
  rfl

variable {X} in
/-- Taking sections over an open preserves limits of $`\mathcal{O}_x`-modules, in particular
kernels. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctorPreservesLimitsOfSize
    (U : X.Opens) : Limits.PreservesLimitsOfSize.{w, v} (Scheme.Modules.sectionsFunctor U) :=
  _root_.SheafOfModules.evaluationPreservesLimitsOfSize _ _

variable {X} in
/-- The sections over {lean}`U`, as a functor to abelian groups, send a morphism of
$`\mathcal{O}_x`-modules to its component
{name (full := AlgebraicGeometry.Scheme.Modules.Hom.app)}`Scheme.Modules.Hom.app` over {lean}`U`,
which is defined as this composite. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.forget₂_map_sectionsFunctor_map (U : X.Opens)
    {M N : X.Modules} (φ : M ⟶ N) :
    (forget₂ _ AddCommGrpCat).map ((Scheme.Modules.sectionsFunctor U).map φ) = φ.app U :=
  rfl

variable {X} in
/-- The unit comparison of the sections functor is the identity on regular functions. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsFunctor_ε
    (U : X.Opens) :
    Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) =
      𝟙 (ModuleCat.of Γ(X, U) Γ(X, U)) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{v} X.presheaf :=
    _root_.SheafOfModules.forget _
  let _ : F.LaxMonoidal := SheafOfModules.forgetLaxMonoidal X.sheaf
  -- Retype the forgetful functor over the commutative structure presheaf so that its
  -- monoidal structure is visible to instance search.
  change Functor.LaxMonoidal.ε
    (F ⋙ PresheafOfModulesOfCommRing.evaluation (Opposite.op U)) = _
  have hε : Functor.LaxMonoidal.ε F = 𝟙 _ := SheafOfModules.forget_ε X.sheaf
  rw [Functor.LaxMonoidal.comp_ε, hε]
  rfl

end

end TauCeti
