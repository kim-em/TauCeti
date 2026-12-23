/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of $`\mathcal{O}_x`-modules

The site-level closure properties of direct sums of sheaves of modules
({module}`TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod`) specialize to a scheme
$`X` by taking the sheaf of rings to be the structure sheaf of $`X`. Since
{name}`AlgebraicGeometry.Scheme.Modules` of $`X` carries its own category and abelian structures,
instance search does not find the site-level instances for the biproduct
{name}`CategoryTheory.Limits.biprod` $`M \boxplus N`, and they are restated here. This file also
specializes the zero and finite-product closure instances for finite presentation. These
specializations pre-elaborate the ringed-site hypotheses to stay within the default typeclass
search-size bound.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_biprod`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isFiniteType_biprod`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isFinitePresentation_biprod` and
  {forward}`AlgebraicGeometry.Scheme.Modules.isLocallyFree_biprod`: the direct sum of two
  quasi-coherent (respectively finite type, finitely presented, locally free)
  $`\mathcal{O}_x`-modules is again so. In particular, direct sums of finite locally free
  $`\mathcal{O}_x`-modules are finite locally free.
* {forward}`AlgebraicGeometry.Scheme.Modules.hasFiniteBiproducts`: $`\mathcal{O}_x`-modules have
  finite biproducts.
* {forward}`AlgebraicGeometry.Scheme.Modules.containsZero_isFinitePresentation`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isClosedUnderBinaryProducts_isFinitePresentation`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isClosedUnderFiniteProducts_isFinitePresentation` and
  {forward}`AlgebraicGeometry.Scheme.Modules.isFinitePresentation_biproduct`: finitely presented
  sheaves contain zero and are closed under binary products, finite products, and finite direct
  sums.
-/

public section

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry CategoryTheory Limits TauCeti

universe u

variable {X : Scheme.{u}} (M N : X.Modules)

/-- $`\mathcal{O}_x`-modules have finite biproducts, since they form an abelian category. -/
instance hasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts X.Modules :=
  inferInstanceAs (HasFiniteBiproducts (SheafOfModules X.ringCatSheaf))

/-- The direct sum of two quasi-coherent $`\mathcal{O}_x`-modules is quasi-coherent. -/
instance isQuasicoherent_biprod [M.IsQuasicoherent]
    [N.IsQuasicoherent] : (M ⊞ N).IsQuasicoherent :=
  SheafOfModules.isQuasicoherent_biprod (M := M) (N := N)

/-- The direct sum of two $`\mathcal{O}_x`-modules of finite type is of finite type. -/
instance isFiniteType_biprod [M.IsFiniteType]
    [N.IsFiniteType] : (M ⊞ N).IsFiniteType :=
  SheafOfModules.isFiniteType_biprod (M := M) (N := N)

/-- The direct sum of two finitely presented $`\mathcal{O}_x`-modules is finitely presented. -/
instance isFinitePresentation_biprod
    [M.IsFinitePresentation] [N.IsFinitePresentation] : (M ⊞ N).IsFinitePresentation :=
  SheafOfModules.isFinitePresentation_biprod (M := M) (N := N)

/-- The direct sum of two locally free $`\mathcal{O}_x`-modules is locally free. -/
instance isLocallyFree_biprod [M.IsLocallyFree]
    [N.IsLocallyFree] : (M ⊞ N).IsLocallyFree :=
  SheafOfModules.isLocallyFree_biprod (M := M) (N := N)

-- These specializations pre-elaborate the ringed-site hypotheses: synthesizing the site-level
-- instances directly for `X.ringCatSheaf` exceeds the default typeclass search size (128).
/-- The zero module sheaf is finitely presented. -/
instance containsZero_isFinitePresentation (X : Scheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).ContainsZero :=
  TauCeti.SheafOfModules.containsZero_isFinitePresentation (R := X.ringCatSheaf)

/-- Finitely presented sheaves are closed under binary products, computed as direct sums. -/
instance isClosedUnderBinaryProducts_isFinitePresentation (X : Scheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderBinaryProducts :=
  TauCeti.SheafOfModules.isClosedUnderBinaryProducts_isFinitePresentation (R := X.ringCatSheaf)

/-- Finitely presented sheaves are closed under finite products. -/
instance isClosedUnderFiniteProducts_isFinitePresentation (X : Scheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderFiniteProducts := .mk'

/-- A finite direct sum of finitely presented $`\mathcal{O}_x`-modules is finitely presented. -/
instance isFinitePresentation_biproduct {J : Type*} [Finite J] (F : J → X.Modules)
    [HasBiproduct F] [∀ j, (F j).IsFinitePresentation] :
    (⨁ F).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    (biproduct.isoProduct F).symm
    ((SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_product fun _ ↦ inferInstance)

end AlgebraicGeometry.Scheme.Modules
