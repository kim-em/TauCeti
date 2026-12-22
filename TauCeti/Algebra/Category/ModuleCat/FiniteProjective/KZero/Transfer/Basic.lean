/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The transfer on projective $`K_0` along a finite projective ring homomorphism: the ring-level part

Let $`f \colon R \to S` be a ring homomorphism of possibly noncommutative rings making $`S` a
finitely generated projective left $`R`-module. Restriction of scalars along $`f` then sends
finitely generated projective $`S`-modules to finitely generated projective $`R`-modules
({name}`RingHom.finiteProjectiveModulesRestrictScalars`), and it is additive, so it induces the
*transfer*

```
f_* : K₀(S) →+ K₀(R),   [M] ↦ [M viewed as an R-module through f],
```

on the split Grothendieck groups of finitely generated projective left modules.

This module is deliberately lightweight: it imports only
{module}`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange`, so consumers of the
transfer (such as restriction of projective modules for group algebras) do not pull in the ring
structure on $`K_0`. The projection formula for commutative rings, which does need that ring
structure, is in
{module -checked}`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.ProjectionFormula`.

## Main definitions

* {forward}`RingHom.finiteProjectiveModulesK0Restrict`: the transfer $`K_0(S) \to K_0(R)`, an
  additive homomorphism.

## Main results

* {forward}`RingHom.finiteProjectiveModulesK0Restrict_of`: the transfer sends the class of a module
  to the class of its restriction of scalars, and
  {forward}`RingHom.finiteProjectiveModulesK0Restrict_of_linearEquiv` to the class of any module
  isomorphic to it.
* {forward}`RingHom.finiteProjectiveModulesK0Restrict_id'` and
  {forward}`RingHom.finiteProjectiveModulesK0Restrict_comp'`: the transfer is contravariantly
  functorial, with {forward}`RingHom.finiteProjectiveModulesK0Restrict_id` and
  {forward}`RingHom.finiteProjectiveModulesK0Restrict_comp` their forms for the literal identity and
  composite.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, §2.8, for
  the transfer on $`K_0` along a ring homomorphism making $`S` a finitely generated projective
  $`R`-module, and Chapter V, §3.3, for the general transfer.
-/

public section

open CategoryTheory TauCeti

universe u

namespace RingHom

section Ring

variable {R S T : Type u} [Ring R] [Ring S] [Ring T] (f : R →+* S)
  (hfin : letI := f.toModule; Module.Finite R S)
  (hproj : letI := f.toModule; Module.Projective R S)

/-- *The transfer on projective $`K_0`.* A ring homomorphism {lean}`f : R →+* S` making {lean}`S` a
finitely generated projective {lean}`R`-module induces $`K_0(S) \to K_0(R)`, an additive
homomorphism, sending the class of a finitely generated projective {lean}`S`-module to the class of
the same module with scalars restricted along {lean}`f`. -/
noncomputable def finiteProjectiveModulesK0Restrict :
    SplitK0.{u} (finiteProjectiveModules S).FullSubcategory →+
      SplitK0.{u} (finiteProjectiveModules R).FullSubcategory :=
  SplitK0.map.{u, u} (f.finiteProjectiveModulesRestrictScalars hfin hproj)

@[simp]
theorem finiteProjectiveModulesK0Restrict_of (M : (finiteProjectiveModules S).FullSubcategory) :
    f.finiteProjectiveModulesK0Restrict hfin hproj (SplitK0.of.{u} M) =
      SplitK0.of.{u} ((f.finiteProjectiveModulesRestrictScalars hfin hproj).obj M) :=
  SplitK0.map_of.{u, u} _ M

/-- The transfer sends the class of {lean}`M` to the class of any finitely generated projective
{lean}`R`-module isomorphic to {lean}`M` with scalars restricted along {lean}`f`. -/
theorem finiteProjectiveModulesK0Restrict_of_linearEquiv
    (M : (finiteProjectiveModules S).FullSubcategory)
    (N : (finiteProjectiveModules R).FullSubcategory)
    (e : (ModuleCat.restrictScalars f).obj M.obj ≃ₗ[R] N.obj) :
    f.finiteProjectiveModulesK0Restrict hfin hproj (SplitK0.of.{u} M) = SplitK0.of.{u} N :=
  (f.finiteProjectiveModulesK0Restrict_of hfin hproj M).trans <| SplitK0.of_congr <|
    ObjectProperty.isoMk _
      ((f.finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).app M ≪≫ e.toModuleIso)

/-! ### Functoriality in the ring homomorphism

As for $`G_0`
({name (scope := "TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars")}`RingHom.finiteModulesK0Restrict_comp'`),
the primed forms take an equation of ring homomorphisms, so they apply to ring homomorphisms that
are only propositionally an identity or a composite. -/

/-- The transfer along a ring endomorphism equal to the identity is the identity. -/
theorem finiteProjectiveModulesK0Restrict_id' (f : R →+* R) (h : f = RingHom.id R)
    (hfin : letI := f.toModule; Module.Finite R R)
    (hproj : letI := f.toModule; Module.Projective R R) :
    f.finiteProjectiveModulesK0Restrict hfin hproj = AddMonoidHom.id _ :=
  SplitK0.hom_ext fun M ↦ f.finiteProjectiveModulesK0Restrict_of_linearEquiv hfin hproj M M
    (ModuleCat.restrictScalarsId'App f h M.obj).toLinearEquiv

/-- The transfer along the identity ring homomorphism is the identity. -/
@[simp]
theorem finiteProjectiveModulesK0Restrict_id
    (hfin : letI := (RingHom.id R).toModule; Module.Finite R R)
    (hproj : letI := (RingHom.id R).toModule; Module.Projective R R) :
    (RingHom.id R).finiteProjectiveModulesK0Restrict hfin hproj = AddMonoidHom.id _ :=
  finiteProjectiveModulesK0Restrict_id' _ rfl hfin hproj

/-- *Transfer in a tower.* The transfer along a ring homomorphism equal to a composite $`g \circ f`
is the composite of the transfers along {lean}`g` and along {lean}`f`, in the reverse order. -/
theorem finiteProjectiveModulesK0Restrict_comp' (g : S →+* T) (gf : R →+* T) (h : gf = g.comp f)
    (hgfin : letI := g.toModule; Module.Finite S T)
    (hgproj : letI := g.toModule; Module.Projective S T)
    (hgffin : letI := gf.toModule; Module.Finite R T)
    (hgfproj : letI := gf.toModule; Module.Projective R T) :
    gf.finiteProjectiveModulesK0Restrict hgffin hgfproj =
      (f.finiteProjectiveModulesK0Restrict hfin hproj).comp
        (g.finiteProjectiveModulesK0Restrict hgfin hgproj) :=
  SplitK0.hom_ext fun M ↦ by
    refine (gf.finiteProjectiveModulesK0Restrict_of_linearEquiv hgffin hgfproj M _
      (ModuleCat.restrictScalarsComp'App f g gf h M.obj ≪≫
        (ModuleCat.restrictScalars f).mapIso
          ((g.finiteProjectiveModulesRestrictScalarsCompιIso hgfin hgproj).app M).symm ≪≫
        ((f.finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).app _).symm).toLinearEquiv
      ).trans ?_
    rw [AddMonoidHom.comp_apply, finiteProjectiveModulesK0Restrict_of,
      finiteProjectiveModulesK0Restrict_of]

/-- *Transfer in a tower.* The transfer along a composite $`g \circ f` is the composite of the
transfers along {lean}`g` and along {lean}`f`, in the reverse order. -/
@[simp]
theorem finiteProjectiveModulesK0Restrict_comp (g : S →+* T)
    (hgfin : letI := g.toModule; Module.Finite S T)
    (hgproj : letI := g.toModule; Module.Projective S T)
    (hgffin : letI := (g.comp f).toModule; Module.Finite R T)
    (hgfproj : letI := (g.comp f).toModule; Module.Projective R T) :
    (g.comp f).finiteProjectiveModulesK0Restrict hgffin hgfproj =
      (f.finiteProjectiveModulesK0Restrict hfin hproj).comp
        (g.finiteProjectiveModulesK0Restrict hgfin hgproj) :=
  f.finiteProjectiveModulesK0Restrict_comp' hfin hproj g _ rfl hgfin hgproj hgffin hgfproj

end Ring

end RingHom
