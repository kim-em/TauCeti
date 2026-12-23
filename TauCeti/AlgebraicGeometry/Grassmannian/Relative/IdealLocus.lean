/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing

import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed subschemes of the relative Grassmannian cut out by ideals of points

Let $`E` be a quasi-coherent $`\mathcal{O}_X`-module on a scheme $`X`. Over each affine open $`U` of
$`X`, the relative Grassmannian $`G(k, E)` = {name}`AlgebraicGeometry.Scheme.Modules.grassmannian`
applied to $`E` and $`k` is the Grassmannian scheme $`G(k, \Gamma(E, U))` over
$`\operatorname{Spec} \Gamma(X, U)`, whose points over a $`\Gamma(X, U)`-algebra $`A` are the points
of $`G(k, A \otimes_{\Gamma(X, U)} \Gamma(E, U); A)`. A closed condition on these points is an ideal
$`I(U, N)` of $`A` for each such point $`N`, compatible with base change in $`A`; it cuts out a
closed subscheme {name}`Module.Grassmannian.schemeIdealLocus` of $`G(k, \Gamma(E, U))`. Examples are
being a two-sided Hopf ideal
({name (scope := "TauCeti.RingTheory.Grassmannian.HopfIdeal")}`Module.Grassmannian.hopfIdealLocus`),
when the sections of $`E` are Hopf algebras, and being stable under an endomorphism
({name (scope := "TauCeti.RingTheory.Grassmannian.StableLocus")}`Module.Grassmannian.stableLocus`).

This file glues such closed conditions over the affine opens of $`X`. Suppose that for affine opens
$`V \le U` the condition over $`V` on a point over a $`\Gamma(X, V)`-algebra is the condition over
$`U` on its image under $`\Gamma(X, V) \otimes_{\Gamma(X, U)} \Gamma(E, U) \simeq \Gamma(E, V)`.
Then the closed subschemes over the affine opens are compatible with the comparison morphisms
{forward_lean (ns := AlgebraicGeometry.Scheme.Modules)}`grassmannianChartMap`
({forward}`AlgebraicGeometry.Scheme.Modules.comap_grassmannianChartMap_schemeIdealLocus`), so they
glue along the open cover of $`G(k, E)` by the $`G(k, \Gamma(E, U))`
({name}`AlgebraicGeometry.Scheme.IdealSheafData.glueOfLocallyDirected`) to a closed subscheme of the
relative Grassmannian over the arbitrary base $`X`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus`). Its part over each affine open
$`U` is the closed subscheme of $`G(k, \Gamma(E, U))` cut out by the condition over $`U`, as a
scheme over $`\operatorname{Spec} \Gamma(X, U)`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianIdealLocus_fromSpec`).

If $`E` is finitely presented and every point ideal is finitely generated, the locus is locally of
finite presentation over $`X`
({forward}`AlgebraicGeometry.Scheme.Modules.locallyOfFinitePresentation_subschemeι_grassmannianIdealLocus_toBase`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus`, for $`E`, the ideals $`I`
  and their compatibility hypotheses: the closed subscheme of the relative Grassmannian glued from
  the closed subschemes of the $`G(k, \Gamma(E, U))` cut out by the ideals $`I(U)`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.comap_grassmannianι_grassmannianIdealLocus`: its
  inverse image on $`G(k, \Gamma(E, U))` is the closed subscheme cut out by $`I(U)`;
  {forward}`AlgebraicGeometry.Scheme.Modules.eq_grassmannianIdealLocus_iff` characterises it by
  these inverse images.
* {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianIdealLocus_fromSpec`: its part
  over an affine open $`U` is the closed subscheme of $`G(k, \Gamma(E, U))` cut out by $`I(U)`, over
  $`\operatorname{Spec} \Gamma(X, U)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus_le_ker_toSchemeHom_comp_iff`:
  *the universal property on points*; the morphism from $`\operatorname{Spec} A` classifying a point
  $`N` over an affine open $`U` factors through the closed subscheme exactly when $`I U N = \bot`.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7, for
  closed conditions on the Grassmannian.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

section

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {k : ℕ}
  (I : ∀ (U : X.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A],
    G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A) → Ideal A)
  (hI : ∀ (U : X.affineOpens) {A B : Type u} [CommRing A] [Algebra Γ(X, U.val) A] [CommRing B]
    [Algebra Γ(X, U.val) B] (f : A →ₐ[Γ(X, U.val)] B)
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)), I U (map f N) = Ideal.map f (I U N))
  (hres : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(X, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(X, V.val) A] (N : G(k, A ⊗[Γ(X, V.val)] Γ(E, V.val); A)),
      I U ((E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianEquiv A N) = I V N)

include hres in
/-- *The closed subschemes over the affine opens are compatible.* For affine opens $`V \le U`, the
inverse image along the chart map $`G(k, \Gamma(E, V)) \to G(k, \Gamma(E, U))` of the closed
subscheme cut out by $`I(U)` is the closed subscheme cut out by $`I(V)`. -/
theorem comap_grassmannianChartMap_schemeIdealLocus {U V : X.affineOpens} (h : V.val ≤ U.val) :
    (schemeIdealLocus (I U) (hI U)).comap (grassmannianChartMap E k h) =
      schemeIdealLocus (I V) (hI V) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  rw [grassmannianChartMap_eq]
  exact IsBaseChange.comap_grassmannianSchemeHom_schemeIdealLocus _ (I U) (hI U) (I V) (hI V)
    (hres h)

/-- The *closed subscheme of the relative Grassmannian cut out by ideals of points*: for closed
conditions $`I(U)` on the points of the Grassmannians $`G(k, \Gamma(E, U))` over the affine opens
$`U` of {lean}`X`, compatible with restriction to smaller affine opens, the closed subscheme of
$`G(k, E)` whose part over each affine open $`U` is the closed subscheme of $`G(k, \Gamma(E, U))`
cut out by $`I(U)`
({forward}`AlgebraicGeometry.Scheme.Modules.comap_grassmannianι_grassmannianIdealLocus`). -/
noncomputable def grassmannianIdealLocus : (grassmannian E k).IdealSheafData :=
  glueOfLocallyDirected (grassmannianOpenCover E k) (fun U ↦ schemeIdealLocus (I U) (hI U))
    fun h ↦ comap_grassmannianChartMap_schemeIdealLocus E I hI hres (leOfHom h)

/-- The inverse image of {name}`grassmannianIdealLocus` on the part $`G(k, \Gamma(E, U))` of the
relative Grassmannian over an affine open {lean}`U` is the closed subscheme cut out by $`I(U)`. -/
@[simp]
theorem comap_grassmannianι_grassmannianIdealLocus (U : X.affineOpens) :
    (grassmannianIdealLocus E I hI hres).comap (grassmannianι E k U) =
      schemeIdealLocus (I U) (hI U) :=
  comap_glueOfLocallyDirected (grassmannianOpenCover E k) _
    (fun h ↦ comap_grassmannianChartMap_schemeIdealLocus E I hI hres (leOfHom h)) U

/-- *Uniqueness of the glued closed subscheme.* An ideal sheaf on the relative Grassmannian is
{name}`grassmannianIdealLocus` exactly when its inverse image on each part $`G(k, \Gamma(E, U))`
over an affine open $`U` is the closed subscheme cut out by $`I(U)`. -/
theorem eq_grassmannianIdealLocus_iff {J : (grassmannian E k).IdealSheafData} :
    J = grassmannianIdealLocus E I hI hres ↔
      ∀ U : X.affineOpens, J.comap (grassmannianι E k U) = schemeIdealLocus (I U) (hI U) :=
  eq_glueOfLocallyDirected_iff (grassmannianOpenCover E k) _
    fun h ↦ comap_grassmannianChartMap_schemeIdealLocus E I hI hres (leOfHom h)

/-- *The closed subscheme over an affine open.* For an affine open {lean}`U` of {lean}`X`, the part
of {name}`grassmannianIdealLocus` over {lean}`U` is the closed subscheme of $`G(k, \Gamma(E, U))`
cut out by $`I(U)`: the square formed by {lean}`Spec Γ(X, U) ⟶ X` and the structure morphisms of the
two closed subschemes is a pullback square. -/
theorem isPullback_grassmannianIdealLocus_fromSpec (U : X.affineOpens) :
    IsPullback
      (subschemeMap (schemeIdealLocus (I U) (hI U)) (grassmannianIdealLocus E I hI hres)
        (grassmannianι E k U)
        (le_map_iff_comap_le.2 (comap_grassmannianι_grassmannianIdealLocus E I hI hres U).le))
      ((schemeIdealLocus (I U) (hI U)).subschemeι ≫ toSpec Γ(X, U.val) Γ(E, U.val) k)
      ((grassmannianIdealLocus E I hI hres).subschemeι ≫ grassmannianToBase E k)
      U.property.fromSpec :=
  -- the closed subscheme cut out by `I U` is the inverse image of the glued one, and inverse
  -- images of closed subschemes along a base change are base changes
  isPullback_subschemeMap_of_eq (comap_grassmannianι_grassmannianIdealLocus E I hI hres U).symm
    (isPullback_grassmannianι_fromSpec E k U).flip

/-- *The universal property of {name}`grassmannianIdealLocus` on points.* For an affine open
{lean}`U` of {lean}`X`, a $`\Gamma(X, U)`-algebra {lean}`A` and a point {lean}`N` of
{lean}`G(k, A ⊗[Γ(X, U)] Γ(E, U); A)`, the morphism $`\operatorname{Spec} A \longrightarrow G(k, E)`
classifying {lean}`N` through the part over {lean}`U` factors through the closed subscheme exactly
when {lean}`I U N` vanishes. -/
theorem grassmannianIdealLocus_le_ker_toSchemeHom_comp_iff (U : X.affineOpens) {A : Type u}
    [CommRing A] [Algebra Γ(X, U.val) A] (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) :
    grassmannianIdealLocus E I hI hres ≤ (toSchemeHom N ≫ grassmannianι E k U).ker ↔
      I U N = ⊥ := by
  rw [← map_ker, le_map_iff_comap_le, comap_grassmannianι_grassmannianIdealLocus,
    schemeIdealLocus_le_ker_toSchemeHom_iff]

end

variable {X : Scheme.{u}} (E : X.Modules) [E.IsFinitePresentation] {k : ℕ}
  (I : ∀ (U : X.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A],
    G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A) → Ideal A)
  (hI : ∀ (U : X.affineOpens) {A B : Type u} [CommRing A] [Algebra Γ(X, U.val) A] [CommRing B]
    [Algebra Γ(X, U.val) B] (f : A →ₐ[Γ(X, U.val)] B)
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)), I U (map f N) = Ideal.map f (I U N))
  (hres : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(X, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(X, V.val) A] (N : G(k, A ⊗[Γ(X, V.val)] Γ(E, V.val); A)),
      I U ((E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianEquiv A N) = I V N)

/-- Finitely generated point ideals in the relative Grassmannian of a finitely presented
sheaf cut out a scheme locally of finite presentation over the base. -/
theorem locallyOfFinitePresentation_subschemeι_grassmannianIdealLocus_toBase
    (hfg : ∀ (U : X.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A]
      (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)), (I U N).FG) :
    LocallyOfFinitePresentation
      ((grassmannianIdealLocus E I hI hres).subschemeι ≫ grassmannianToBase E k) := by
  -- Both inferInstance and inferInstanceAs fail for this property at the pinned Lean version;
  -- apply Mathlib's registered locality instance explicitly instead.
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
  refine X.directedAffineCover.of_forall_isPullback @LocallyOfFinitePresentation
    fun (U : X.affineOpens) ↦ ?_
  have := E.finitePresentation_sections_of_isAffineOpen U.val U.property
  let p := (schemeIdealLocus (I U) (hI U)).subschemeι ≫ toSpec Γ(X, U.val) Γ(E, U.val) k
  have := locallyOfFinitePresentation_schemeIdealLocus_subschemeι (I U) (hI U) (hfg U)
  have : LocallyOfFinitePresentation p := inferInstance
  have h := isPullback_grassmannianIdealLocus_fromSpec E I hI hres U
  let a := subschemeMap (schemeIdealLocus (I U) (hI U)) (grassmannianIdealLocus E I hI hres)
    (grassmannianι E k U)
    (le_map_iff_comap_le.2 (comap_grassmannianι_grassmannianIdealLocus E I hI hres U).le)
  refine ⟨_, a, p ≫ U.property.isoSpec.inv, ?_,
    locallyOfFinitePresentation_comp p U.property.isoSpec.inv⟩
  refine h.of_iso (Iso.refl _) (Iso.refl _) U.property.isoSpec.symm (Iso.refl _)
    (by simp [a]) (by simp [p]) (by simp) ?_
  exact U.property.isoSpec_inv_ι.symm

end AlgebraicGeometry.Scheme.Modules
