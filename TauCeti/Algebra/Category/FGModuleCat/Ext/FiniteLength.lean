/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Module.LinearMap.FiniteLength
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.CategoryTheory.Exact.YonedaExt.Projective

set_option doc.verso true

/-!
# Finite length of $`\operatorname{Ext}^1` of finitely generated modules

In the abelian exact structure on {name}`FGModuleCat` of $`A` for a left Noetherian $`R`-algebra
$`A`, a projective presentation computes Yoneda $`\operatorname{Ext}^1(Z, W)` as a quotient of
$`\operatorname{Hom}(K, W)`, where $`K` is finitely generated. Thus finite length of $`W` over $`R`
suffices for finite length of $`\operatorname{Ext}^1(Z, W)` over $`R`.
-/

public section

namespace FGModuleCat

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

universe u v w

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- Over an algebra {lean}`A` that is left Noetherian, Yoneda $`\operatorname{Ext}^1(Z, W)` in
{lean}`FGModuleCat A` has finite length over the base ring if {lean}`W` does. -/
theorem isFiniteLength_ext1_of_isFiniteLength [IsNoetherianRing A] [Small.{w} A]
    (Z W : FGModuleCat.{w} A) (hW : IsFiniteLength R W.obj) :
    IsFiniteLength R ((ExactStructure.abelian (FGModuleCat.{w} A)).Ext1 Z W) :=
  ExactStructure.abelian_enoughProjectives.isFiniteLength_ext1 R Z W fun K ↦
    (InducedCategory.homLinearEquiv (R := R) ≪≫ₗ ModuleCat.homLinearEquiv).symm.isFiniteLength
      (isFiniteLength_linearMap K.obj W.obj hW)

variable (R) in
/-- Yoneda $`\operatorname{Ext}^1` in the category of finitely generated modules over an Artin
algebra has finite length over the base ring: every finitely generated module has finite length over
{lean}`R`. -/
theorem isFiniteLength_ext1 [IsArtinianRing R] [Module.Finite R A] [Small.{w} A]
    (M N : FGModuleCat.{w} A) :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    IsFiniteLength R ((ExactStructure.abelian _).Ext1 M N) :=
  letI : IsArtinianRing A := IsArtinianRing.of_finite R A
  isFiniteLength_ext1_of_isFiniteLength M N (isFiniteLength_of_finite_trans R A N.obj)

end FGModuleCat
