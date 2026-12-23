/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing of $`\widetilde{M}` on basic opens of an affine scheme

For a commutative ring $`A` and an object $`M` of the derived category $`D(A)`, write
$`\widetilde{M}` for its image in $`D(\mathcal{O}_{\operatorname{Spec} A})` under the functor
induced by $`N \mapsto \widetilde{N}`; it is the object underlying the image of $`M` under the
functor of the equivalence
{name (scope := "TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine")}`TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv`
for $`A`
({name (scope := "TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine")}`TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv_functor_obj_obj`).
This file computes when the derived restriction of $`\widetilde{M}` to an open of
$`\operatorname{Spec} A` vanishes.

* {forward}`AlgebraicGeometry.Scheme.Opens.isZero_derivedRestrict_tilde_iff`: on any open $`W`, the
  derived restriction of $`\widetilde{M}` is zero exactly when the sheaves $`\widetilde{H^n(M)}`
  restrict to zero on $`W`. Restriction of module sheaves and $`N \mapsto \widetilde{N}` are exact
  functors, so the functors they induce on derived categories commute with cohomology, and an object
  of a derived category is zero exactly when its cohomology is.
* {forward (full := TauCeti.AlgebraicGeometry.Coherent.isZero_derivedRestrict_tilde_basicOpen_iff)}`isZero_derivedRestrict_tilde_basicOpen_iff`:
  the derived restriction of $`\widetilde{M}` to the basic open $`D(f)` is zero exactly when every
  element of every cohomology module $`H^n(M)` is killed by a power of $`f`, the power depending on
  the element ({name}`Module.IsTorsion'` for {name}`Submonoid.powers` of $`f`).
* {forward (full := TauCeti.AlgebraicGeometry.Coherent.isZero_derivedRestrict_tilde_iSup_basicOpen_iff)}`isZero_derivedRestrict_tilde_iSup_basicOpen_iff`:
  for a family $`f(i)`, the derived restriction of $`\widetilde{M}` to the union of the $`D(f(i))`
  is zero exactly when every element of every $`H^n(M)` is killed by a power of each $`f(i)`.
* {forward (full := TauCeti.AlgebraicGeometry.Coherent.isZero_derivedRestrict_tilde_singleFunctor_basicOpen_iff)}`isZero_derivedRestrict_tilde_singleFunctor_basicOpen_iff`:
  for an $`A`-module $`N` placed in one degree, the derived restriction of $`\widetilde{N}` to
  $`D(f)` is zero exactly when every element of $`N` is killed by a power of $`f`.

So the objects of $`D(A)` whose cohomology is power torsion for each of $`f_1, \ldots, f_r`, those
on which the shifts of the Koszul object of $`f_1, \ldots, f_r` detect vanishing
({name (scope := "TauCeti.RingTheory.KoszulComplex.SupportedGenerator")}`TauCeti.koszulDerived.isZero_of_forall_shift_hom_eq_zero`),
are the objects whose image in $`D(\mathcal{O}_{\operatorname{Spec} A})` vanishes on
$`D(f_1) \cup \cdots \cup D(f_r)`.

## References

* [Stacks: Lemma 36.13.9](https://stacks.math.columbia.edu/tag/08EJ), whose hypothesis that an
  object is supported on $`V(f)`, i.e. vanishes on $`D(f)`, this file translates, for
  $`\widetilde{M}` on $`\operatorname{Spec} A`, into power torsion of the cohomology of $`M`.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w w' w'' u

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The derived restriction of $`\widetilde{M}` to an open {lean}`W` of {lean}`Spec A` is zero
exactly when, in every degree $`n`, the sheaf $`\widetilde{H^n(M)}` restricts to zero on {lean}`W`.
-/
theorem _root_.AlgebraicGeometry.Scheme.Opens.isZero_derivedRestrict_tilde_iff (W : (Spec A).Opens)
    [HasDerivedCategory.{w''} W.toScheme.Modules] (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero (W.ι.derivedRestrict.obj ((tilde.functor A).mapDerivedCategory.obj M)) ↔
      ∀ n : ℤ, IsZero ((tilde ((homologyFunctor (ModuleCat.{u} A) n).obj M)).restrict W.ι) :=
  (Functor.isZero_mapDerivedCategory_obj_iff _ _).trans <| forall_congr' fun n ↦
    ((Scheme.Modules.restrictFunctor W.ι).mapIso
      (((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso n).app M)).isZero_iff

/-- *Vanishing on a union of basic opens.* For a family $`f(i)` of elements of {lean}`A`, the
derived restriction of $`\widetilde{M}` to the union of the basic opens $`D(f(i))` is zero exactly
when every element of every cohomology module of {lean}`M` is killed by a power of each $`f(i)`, the
power depending on the element. -/
theorem isZero_derivedRestrict_tilde_iSup_basicOpen_iff {ι : Type*} (f : ι → A)
    [HasDerivedCategory.{w''}
      (⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero ((⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).ι.derivedRestrict.obj
        ((tilde.functor A).mapDerivedCategory.obj M)) ↔
      ∀ i (n : ℤ), Module.IsTorsion' ((homologyFunctor (ModuleCat.{u} A) n).obj M)
        (Submonoid.powers (f i)) := by
  simp only [Scheme.Opens.isZero_derivedRestrict_tilde_iff,
    isZero_tilde_restrict_iSup_basicOpen_iff]
  exact forall_comm

/-- *Vanishing on a basic open.* For {lean}`f` in {lean}`A`, the derived restriction of
$`\widetilde{M}` to the basic open $`D(f)` is zero exactly when every element of every cohomology
module of {lean}`M` is killed by a power of {lean}`f`, the power depending on the element. -/
theorem isZero_derivedRestrict_tilde_basicOpen_iff (f : A)
    [HasDerivedCategory.{w''} ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero (((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).ι.derivedRestrict.obj
        ((tilde.functor A).mapDerivedCategory.obj M)) ↔
      ∀ n : ℤ, Module.IsTorsion' ((homologyFunctor (ModuleCat.{u} A) n).obj M)
        (Submonoid.powers f) := by
  simp only [Scheme.Opens.isZero_derivedRestrict_tilde_iff, isZero_tilde_restrict_basicOpen_iff]

/-- For an {lean}`A`-module {lean}`N` placed in degree {lean}`d`, the derived restriction of
$`\widetilde{N}` to the basic open $`D(f)` is zero exactly when every element of {lean}`N` is killed
by a power of {lean}`f`. -/
@[simp]
theorem isZero_derivedRestrict_tilde_singleFunctor_basicOpen_iff (f : A)
    [HasDerivedCategory.{w''} ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).toScheme.Modules]
    (N : ModuleCat.{u} A) (d : ℤ) :
    IsZero (((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).ι.derivedRestrict.obj
        ((tilde.functor A).mapDerivedCategory.obj ((singleFunctor _ d).obj N))) ↔
      Module.IsTorsion' N (Submonoid.powers f) :=
  (Functor.mapIso _ (((tilde.functor A).mapDerivedCategorySingleFunctor d).app N)).isZero_iff.trans
    ((Functor.isZero_mapDerivedCategory_singleFunctor_obj_iff _ _ d).trans
      (isZero_tilde_restrict_basicOpen_iff f N))

end TauCeti.AlgebraicGeometry.Coherent
