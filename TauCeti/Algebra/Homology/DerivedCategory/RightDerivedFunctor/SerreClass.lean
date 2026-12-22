/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
public import TauCeti.Algebra.Homology.ShortComplex.SerreClass
public import TauCeti.CategoryTheory.Abelian.SerreClass.BoundedTorsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Right derived functors modulo Serre classes

Let $`F : C \to D` be an additive functor between abelian categories, where $`C` has enough
injectives, and let $`P` and $`Q` be Serre classes in $`C` and $`D`. If every right derived functor
$`R^nF` sends the objects of $`P` into $`Q`, then every $`R^nF` sends isomorphisms modulo $`P` to
isomorphisms modulo $`Q` ({forward}`CategoryTheory.Functor.isoModSerre_rightDerived_map`).
Equivalently, $`R^nF` followed by any functor out of $`D` inverting the isomorphisms modulo $`Q`,
such as a localization of $`D` at $`Q`, inverts the isomorphisms modulo $`P`
({forward}`CategoryTheory.Functor.isoModSerre_isInvertedBy_rightDerived_comp`), so it descends to
the Serre quotients: Mathlib's {name}`CategoryTheory.Localization.lift` gives a functor
$`C/P \to D/Q` which commutes with $`R^nF` and the localization functors up to the isomorphism
{name}`CategoryTheory.Localization.fac`.

The proof factors a morphism through its image, into an epimorphism whose kernel lies in $`P` and a
monomorphism whose cokernel lies in $`P`, and reads off the kernel and cokernel of the induced maps
from the long exact sequences of right derived functors
({name}`CategoryTheory.Functor.rightDerived_exact₁` and its companions). In degree $`0` the kernel
for the monomorphism vanishes because $`R^0F` preserves monomorphisms
({name}`CategoryTheory.Functor.preservesMonomorphisms_rightDerived_zero`).

The hypothesis holds for the Serre classes of objects of bounded torsion, which every additive
functor, and hence every right derived functor, preserves
({name}`CategoryTheory.ObjectProperty.isBoundedTorsion_le_inverseImage`). Thus right derived
functors send isomorphisms up to bounded torsion to isomorphisms up to bounded torsion
({forward}`CategoryTheory.Functor.isoModSerre_isBoundedTorsion_rightDerived_map`) and descend to the
isogeny categories of Chatzistamatiou–Rülling, the Serre quotients at bounded torsion. For instance,
when the sheaves of abelian groups on a site have enough injectives, the higher direct images
$`R^i f_*` along a morphism of sites
({name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage")}`CategoryTheory.Functor.sheafHigherDirectImage`)
are right derived functors, so the image of $`R^i f_* \mathcal{F}` in the isogeny category depends
only on the image of $`\mathcal{F}` there: the functor induced on the isogeny categories by
{name}`CategoryTheory.Localization.lift` sends $`q \mathcal{F}` to an object isomorphic to
$`q(R^i f_* \mathcal{F})`, where $`q` denotes the localization functors
({name}`CategoryTheory.Localization.fac`). This induced functor is defined degree by degree; it is
not yet a derived functor on the isogeny categories.

## Main results

* {forward}`CategoryTheory.Functor.isoModSerre_rightDerived_map`: if each $`R^nF` maps $`P` into
  $`Q`, then each $`R^nF` maps isomorphisms modulo $`P` to isomorphisms modulo $`Q`.
* {forward}`CategoryTheory.Functor.isoModSerre_isInvertedBy_rightDerived_comp`: under the same
  hypothesis, $`R^nF \mathbin{⋙} L` inverts the isomorphisms modulo $`P` for any functor $`L`
  inverting the isomorphisms modulo $`Q`, such as a localization of $`D` at $`Q`.
* {forward}`CategoryTheory.Functor.isoModSerre_isBoundedTorsion_rightDerived_map`: right derived
  functors preserve isomorphisms up to bounded torsion.

## References

* A. Chatzistamatiou and K. Rülling, _Hodge–Witt cohomology and Witt-rational singularities_,
  Doc. Math. 17 (2012), §3.7, Proposition 3.7.7.
* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294.
-/

public section

open CategoryTheory Limits ObjectProperty

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] {P : ObjectProperty C} [P.IsSerreClass] {Q : ObjectProperty D}
  [Q.IsSerreClass]

section

variable (hPQ : ∀ n, P ≤ Q.inverseImage (F.rightDerived n))
include hPQ

/-- The case of an epimorphism {lean}`g` with kernel in {lean}`P`: the kernel and cokernel of
$`R^nF(g)` are a quotient of $`R^nF(\ker g)` and a subobject of $`R^{n+1}F(\ker g)`. -/
private lemma isoModSerre_rightDerived_map_of_epi {X Y : C} (g : X ⟶ Y) [Epi g]
    (hg : P.monoModSerre g) (n : ℕ) : Q.isoModSerre ((F.rightDerived n).map g) := by
  have : Epi (ShortComplex.kernelSequence g).g := ‹Epi g›
  have hS : (ShortComplex.kernelSequence g).ShortExact := ⟨ShortComplex.kernelSequence_exact g⟩
  exact ⟨Q.monoModSerre_g_of_exact (F.rightDerived_exact₂ hS n) (hPQ n _ hg),
    Q.epiModSerre_f_of_exact (F.rightDerived_exact₃ hS n (n + 1) rfl) (hPQ (n + 1) _ hg)⟩

/-- The case of a monomorphism {lean}`f` with cokernel in {lean}`P`: the cokernel of $`R^nF(f)` is a
subobject of $`R^nF(\operatorname{coker}(f))`, and its kernel is a quotient of
$`R^{n-1}F(\operatorname{coker}(f))`, or zero when $`n = 0`. -/
private lemma isoModSerre_rightDerived_map_of_mono {X Y : C} (f : X ⟶ Y) [Mono f]
    (hf : P.epiModSerre f) (n : ℕ) : Q.isoModSerre ((F.rightDerived n).map f) := by
  have : Mono (ShortComplex.cokernelSequence f).f := ‹Mono f›
  have hS : (ShortComplex.cokernelSequence f).ShortExact :=
    ⟨ShortComplex.cokernelSequence_exact f⟩
  refine ⟨?_, Q.epiModSerre_f_of_exact (F.rightDerived_exact₂ hS n) (hPQ n _ hf)⟩
  cases n with
  | zero => exact Q.monoModSerre_of_mono _
  | succ n => exact Q.monoModSerre_g_of_exact (F.rightDerived_exact₁ hS n (n + 1) rfl) (hPQ n _ hf)

/-- *Right derived functors modulo Serre classes.* Let {lean}`F` be an additive functor between
abelian categories, the source having enough injectives, and let {lean}`P`, {lean}`Q` be Serre
classes such that every right derived functor $`R^nF` sends the objects of {lean}`P` into {lean}`Q`.
Then every $`R^nF` sends isomorphisms modulo {lean}`P` to isomorphisms modulo {lean}`Q`. -/
theorem isoModSerre_rightDerived_map {X Y : C} {φ : X ⟶ Y} (hφ : P.isoModSerre φ) (n : ℕ) :
    Q.isoModSerre ((F.rightDerived n).map φ) := by
  rw [← Abelian.image.fac φ, Functor.map_comp]
  exact Q.isoModSerre.comp_mem _ _
    (F.isoModSerre_rightDerived_map_of_epi hPQ _ (hφ.1.isoModSerre_factorThruImage).1 n)
    (F.isoModSerre_rightDerived_map_of_mono hPQ _ (hφ.2.isoModSerre_image_ι).2 n)

/-- *Right derived functors descend to Serre quotients.* If every right derived functor $`R^nF`
sends the objects of {lean}`P` into {lean}`Q`, then $`R^nF` followed by any functor {lean}`L`
inverting the isomorphisms modulo {lean}`Q`, for instance a localization of {lean}`D` at them
({name}`CategoryTheory.Localization.inverts`), inverts the isomorphisms modulo {lean}`P`. Hence it
factors, through {name}`CategoryTheory.Localization.lift`, over any localization of {lean}`C` at the
isomorphisms modulo {lean}`P`. -/
theorem isoModSerre_isInvertedBy_rightDerived_comp {D' : Type*} [Category* D'] (L : D ⥤ D')
    (hL : Q.isoModSerre.IsInvertedBy L) (n : ℕ) :
    P.isoModSerre.IsInvertedBy (F.rightDerived n ⋙ L) :=
  fun _ _ _ hφ ↦ hL _ (F.isoModSerre_rightDerived_map hPQ hφ n)

end

/-- *Right derived functors up to bounded torsion.* Every right derived functor of an additive
functor sends a morphism whose kernel and cokernel are killed by nonzero integers to a morphism
with the same property. -/
theorem isoModSerre_isBoundedTorsion_rightDerived_map {X Y : C} {φ : X ⟶ Y}
    (hφ : (isBoundedTorsion C).isoModSerre φ) (n : ℕ) :
    (isBoundedTorsion D).isoModSerre ((F.rightDerived n).map φ) :=
  F.isoModSerre_rightDerived_map (fun n ↦ isBoundedTorsion_le_inverseImage (F.rightDerived n)) hφ n

end CategoryTheory.Functor
