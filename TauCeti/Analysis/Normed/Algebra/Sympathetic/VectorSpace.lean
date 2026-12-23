/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Basic
public import TauCeti.LinearAlgebra.Pi

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Sympathetic Vector Spaces

Let $`C` be a normed field which is a $`\mathbb{Q}_p`-algebra. A _sympathetic Vector Space_ over
$`C` is a covariant functor from the category {name}`TauCeti.SympatheticAlgebra` (for $`p` and $`C`)
of sympathetic algebras to $`\mathbb{Q}_p`-vector spaces. These functors, with natural
transformations as morphisms, form an abelian category in which a short complex is short exact
exactly when it is short exact after evaluation at every sympathetic algebra
({name (scope := "TauCeti.Algebra.Homology.ShortComplex.ShortExact")}`CategoryTheory.ShortComplex.shortExact_iff_forall_evaluation`).
A Banach–Colmez space is the quotient, by a finite-dimensional constant Vector Space, of an
extension of some $`\mathbb{V}^d : \Lambda \mapsto \Lambda^d`
({forward}`TauCeti.SympatheticVectorSpace.affine`) by a finite-dimensional constant Vector Space.
The morphisms of Vector Spaces are only $`\mathbb{Q}_p`-linear: the $`C`-structure of $`\Lambda^d`
is not part of the functor.

## Main definitions

* {forward}`TauCeti.SympatheticVectorSpace` (for $`p` and $`C`): sympathetic Vector Spaces, the
  functors from sympathetic algebras to $`\mathbb{Q}_p`-vector spaces.
* {forward}`TauCeti.SympatheticVectorSpace.affineModule` (for $`p`, $`C` and $`d`): the functor
  $`\Lambda \mapsto \Lambda^d` to $`C`-modules, a continuous algebra map acting in every coordinate.
* {forward}`TauCeti.SympatheticVectorSpace.affine` (for $`p`, $`C` and $`d`): the sympathetic Vector
  Space $`\mathbb{V}^d : \Lambda \mapsto \Lambda^d`.

## Main results

* {forward}`TauCeti.SympatheticVectorSpace.isZero_affine_zero`: $`\mathbb{V}^0` is zero.
* {forward}`TauCeti.SympatheticVectorSpace.affineAddIso`:
  $`\mathbb{V}^{d + e} \cong \mathbb{V}^d \boxplus \mathbb{V}^e`, coordinatewise; its components are
  described by {forward}`TauCeti.SympatheticVectorSpace.affineAddIso_hom_app_fst`,
  {forward}`TauCeti.SympatheticVectorSpace.affineAddIso_hom_app_snd`,
  {forward}`TauCeti.SympatheticVectorSpace.inl_app_affineAddIso_inv_app` and
  {forward}`TauCeti.SympatheticVectorSpace.inr_app_affineAddIso_inv_app`.

## References

* P. Colmez, _Espaces de Banach de dimension finie_, J. Inst. Math. Jussieu 1 (2002), 331–439,
  §2.
* P. Colmez and W. Nizioł, *On the cohomology of $`p`-adic analytic spaces, II: The
  $`C_{\mathrm{st}}`-conjecture* (2025), §3.1.1.
-/

public section

universe u v

open CategoryTheory Limits

namespace TauCeti

variable (p : ℕ) (C : Type u) [NormedField C]

section

variable [Fact p.Prime]

/-- *Sympathetic Vector Spaces* over {lean}`C`: covariant functors from sympathetic
{lean}`C`-algebras to $`\mathbb{Q}_p`-vector spaces. Their morphisms are the natural
transformations, which are $`\mathbb{Q}_p`-linear at every sympathetic algebra. -/
abbrev SympatheticVectorSpace :=
  SympatheticAlgebra.{u, v} p C ⥤ ModuleCat.{v} ℚ_[p]

end

namespace SympatheticVectorSpace

/-- The functor $`\Lambda \mapsto \Lambda^d` from sympathetic algebras to {lean}`C`-modules: a
continuous algebra map acts in every coordinate. It is
{forward}`TauCeti.SympatheticVectorSpace.affine` (for $`p`, $`C` and $`d`) with its {lean}`C`-linear
structure. -/
@[simps]
abbrev affineModule (d : ℕ) : SympatheticAlgebra.{u, v} p C ⥤ ModuleCat.{v} C where
  obj Λ := ModuleCat.of C (Fin d → Λ)
  map f := ModuleCat.ofHom ((f.hom : _ →ₐ[C] _).toLinearMap.compLeft (Fin d))

/-- The coordinate splitting of $`\Lambda^{d + e}` into its first {lean}`d` and its last {lean}`e`
coordinates, as a biproduct bicone of {lean}`C`-module-valued functors. -/
private abbrev affineModuleBicone (d e : ℕ) :
    BinaryBicone (affineModule.{u, v} p C d) (affineModule.{u, v} p C e) where
  pt := affineModule p C (d + e)
  fst := { app Λ := ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.castAdd e)) }
  snd := { app Λ := ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.natAdd d)) }
  inl :=
    { app Λ := ModuleCat.ofHom
        ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inl C _ _)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp }
  inr :=
    { app Λ := ModuleCat.ofHom
        ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inr C _ _)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp }
  inl_fst := by ext; simp
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp

/-- The two coordinate projections of $`\Lambda^{d + e}`, followed by the matching inclusions, add
up to the identity. -/
private theorem affineModuleBicone_total (d e : ℕ) :
    (affineModuleBicone p C d e).fst ≫ (affineModuleBicone p C d e).inl +
      (affineModuleBicone p C d e).snd ≫ (affineModuleBicone p C d e).inr = 𝟙 _ := by
  refine NatTrans.ext <| funext fun Λ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

variable [Fact p.Prime] [Algebra ℚ_[p] C]

/-- *The sympathetic Vector Space $`\mathbb{V}^d`*: $`\Lambda \mapsto \Lambda^d` as a
$`\mathbb{Q}_p`-vector space, a continuous algebra map acting in every coordinate. -/
noncomputable abbrev affine (d : ℕ) : SympatheticVectorSpace.{u, v} p C :=
  affineModule p C d ⋙ ModuleCat.restrictScalars (algebraMap ℚ_[p] C)

variable {p C} in
/-- A continuous algebra map $`f : \Lambda \to \Lambda'` acts on $`\mathbb{V}^d` coordinatewise. -/
theorem affine_map_apply (d : ℕ) {Λ Λ' : SympatheticAlgebra.{u, v} p C} (f : Λ ⟶ Λ')
    (x : Fin d → Λ) (i : Fin d) :
    (((affine p C d).map f).hom x : Fin d → Λ') i = f.hom (x i) :=
  (rfl)

/-- $`\mathbb{V}^0` is the zero Vector Space. -/
theorem isZero_affine_zero : IsZero (affine.{u, v} p C 0) :=
  Functor.isZero _ fun Λ => (ModuleCat.restrictScalars _).map_isZero
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of C (Fin 0 → Λ)))

/-- *$`\mathbb{V}^{d + e} \cong \mathbb{V}^d \boxplus \mathbb{V}^e`*: the first {lean}`d` and the
last {lean}`e` coordinates split $`\Lambda^{d + e}` naturally in the sympathetic algebra $`\Lambda`.
-/
noncomputable def affineAddIso (d e : ℕ) :
    affine.{u, v} p C (d + e) ≅ affine.{u, v} p C d ⊞ affine.{u, v} p C e :=
  have := preservesBinaryBiproduct_of_preservesBiproduct
    ((Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{v} (algebraMap ℚ_[p] C)))
    (affineModule p C d) (affineModule p C e)
  biprod.uniqueUpToIso _ _ <| isBinaryBilimitOfPreserves
    ((Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{v} (algebraMap ℚ_[p] C)))
    (isBinaryBilimitOfTotal _ (affineModuleBicone_total p C d e))

/-- The first component of {name}`TauCeti.SympatheticVectorSpace.affineAddIso` keeps the first
{lean}`d` coordinates. -/
@[reassoc (attr := simp)]
theorem affineAddIso_hom_app_fst (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (affineAddIso p C d e).hom.app Λ ≫
        (biprod.fst : affine.{u, v} p C d ⊞ affine.{u, v} p C e ⟶ _).app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.castAdd e))) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

/-- The second component of {name}`TauCeti.SympatheticVectorSpace.affineAddIso` keeps the last
{lean}`e` coordinates. -/
@[reassoc (attr := simp)]
theorem affineAddIso_hom_app_snd (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (affineAddIso p C d e).hom.app Λ ≫
        (biprod.snd : affine.{u, v} p C d ⊞ affine.{u, v} p C e ⟶ _).app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.natAdd d))) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

/-- The inverse of {name}`TauCeti.SympatheticVectorSpace.affineAddIso` sends $`x \in \Lambda^d` in
the first summand to {name}`Fin.append` of $`x` and $`0`. -/
@[reassoc (attr := simp)]
theorem inl_app_affineAddIso_inv_app (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (biprod.inl : affine.{u, v} p C d ⟶ affine.{u, v} p C d ⊞ affine.{u, v} p C e).app Λ ≫
        (affineAddIso p C d e).inv.app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom
          ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inl C _ _)) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

/-- The inverse of {name}`TauCeti.SympatheticVectorSpace.affineAddIso` sends $`y \in \Lambda^e` in
the second summand to {name}`Fin.append` of $`0` and $`y`. -/
@[reassoc (attr := simp)]
theorem inr_app_affineAddIso_inv_app (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (biprod.inr : affine.{u, v} p C e ⟶ affine.{u, v} p C d ⊞ affine.{u, v} p C e).app Λ ≫
        (affineAddIso p C d e).inv.app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom
          ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inr C _ _)) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

end SympatheticVectorSpace

end TauCeti
