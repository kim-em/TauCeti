/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Derived global sections on an affine scheme

For a commutative ring $`A`, this file defines derived global sections
$`R\Gamma(\operatorname{Spec} A, -) : D(\mathcal{O}_{\operatorname{Spec} A}) \to D(A)` on unbounded
complexes ({forward}`TauCeti.AlgebraicGeometry.Coherent.derivedModuleSpecΓFunctor`), the right
derived functor of the global-section functor with values in $`A`-modules, computed on K-injective
replacements. The category of $`\mathcal{O}_{\operatorname{Spec} A}`-modules is Grothendieck
abelian, so these replacements exist.

Since $`M \mapsto \widetilde{M}` is exact and left adjoint to global sections, the functor it
induces on derived categories is left adjoint to $`R\Gamma(\operatorname{Spec} A, -)`
({forward}`TauCeti.AlgebraicGeometry.Coherent.tildeDerivedAdjunction`). This adjunction is an
equivalence onto the complexes with quasi-coherent cohomology,
{name (scope := "TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine")}`TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv`,
in {module -checked}`TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine`.
-/

public section

open CategoryTheory DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w w' u

variable (A : CommRingCat.{u}) [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- Derived global sections
$`R\Gamma(\operatorname{Spec} A, -) : D(\mathcal{O}_{\operatorname{Spec} A}) \to D(A)` on unbounded
complexes: the right derived functor of the global-section functor, computed on K-injective
replacements. -/
noncomputable abbrev derivedModuleSpecΓFunctor :
    DerivedCategory (Spec A).Modules ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (moduleSpecΓFunctor (R := A)).rightDerivedFunctor

/-- The derived adjunction $`(M \mapsto \widetilde{M}) \dashv R\Gamma(\operatorname{Spec} A, -)`
between $`D(A)` and $`D(\mathcal{O}_{\operatorname{Spec} A})`, derived from the adjunction between
$`M \mapsto \widetilde{M}` and global sections. -/
noncomputable def tildeDerivedAdjunction :
    (tilde.functor A).mapDerivedCategory ⊣ derivedModuleSpecΓFunctor A :=
  tilde.adjunction.mapDerivedCategoryAdjunction

/-- On a complex of modules, the derived unit followed by the derived-functor comparison is the unit
$`K \to \Gamma(\widetilde{K})` of $`(M \mapsto \widetilde{M}) \dashv \Gamma` on homotopy categories
followed by the comparison $`\Gamma(\widetilde{K}) \to R\Gamma(\widetilde{K})`. -/
@[reassoc]
lemma tildeDerivedAdjunction_unit_fac_app (K : HomotopyCategory (ModuleCat.{u} A) (.up ℤ)) :
    (tildeDerivedAdjunction A).unit.app (Qh.obj K) ≫
      (derivedModuleSpecΓFunctor A).map ((tilde.functor A).mapDerivedCategoryFactorsh.hom.app K) =
      Qh.map ((tilde.adjunction.mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        (moduleSpecΓFunctor (R := A)).rightDerivedFunctorUnith.app
          (((tilde.functor A).mapHomotopyCategory (.up ℤ)).obj K) :=
  tilde.adjunction.mapDerivedCategoryAdjunction_unit_fac_app K

/-- On a complex of sheaves, the comparison to derived global sections followed by the derived
counit is the identification of $`M \mapsto \widetilde{M}` on derived and homotopy categories
followed by the counit $`\widetilde{\Gamma(K)} \to K` on homotopy categories. -/
@[reassoc]
lemma tildeDerivedAdjunction_counit_fac_app (K : HomotopyCategory (Spec A).Modules (.up ℤ)) :
    (tilde.functor A).mapDerivedCategory.map
        ((moduleSpecΓFunctor (R := A)).rightDerivedFunctorUnith.app K) ≫
      (tildeDerivedAdjunction A).counit.app (Qh.obj K) =
      (tilde.functor A).mapDerivedCategoryFactorsh.hom.app
          (((moduleSpecΓFunctor (R := A)).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((tilde.adjunction.mapHomotopyCategory (.up ℤ)).counit.app K) :=
  tilde.adjunction.mapDerivedCategoryAdjunction_counit_fac_app K

end TauCeti.AlgebraicGeometry.Coherent
