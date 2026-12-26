/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Colimit
public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.LocallyConstant.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Cup products and pullback on the Čech cohomology of topological spaces

Let $`f : X \longrightarrow Y` be a continuous map, $`P` a presheaf of $`R`-algebras on $`Y`, $`Q` a
presheaf of $`R`-algebras on $`X` and $`\alpha : P \longrightarrow f_* Q` a morphism of presheaves
of algebras. For a family $`U` of opens of $`Y`, the pullback map of Čech complexes
{name}`TopCat.Hom.cechComplexPullback` applied to $`f`, $`U` and α sends the Čech complex of the
presheaf of modules underlying $`P` for $`U` to that of $`Q` for the inverse-image family
$`f^{-1}(U)`. This file proves that it preserves the cup product of Čech cochains
({name}`TauCeti.CategoryTheory.cechCup`) and the unit cochain:

$`f^*(a \smile b) = f^* a \smile f^* b` and $`f^* 1 = 1`.

On each tuple the pullback applies the component of $`\alpha`, a homomorphism of algebras, and then
identifies the inverse image of an intersection with the intersection of the inverse images, so
both steps are multiplicative ({name}`TauCeti.CategoryTheory.cechComplexFunctor_map_cechCup`,
{name}`TauCeti.CategoryTheory.cechComplexCompIso_inv_cechCup`).

These identities pass to cohomology. On the Čech cohomology of a fixed cover they hold for the
classes ({forward}`TopCat.Hom.homologyMap_cechComplexPullback_cechCupHomology`). The Čech cohomology
{name}`TauCeti.Topology.cechCohomology` of a topological space is the colimit over
point-neighborhood covers, and its cup product is {name}`TauCeti.CategoryTheory.cechCohomologyCup`
for that system; the map from the cohomology of any small open cover is multiplicative and unital
({forward}`TauCeti.Topology.toCechCohomology_app_cechCupHomology`,
{forward}`TauCeti.Topology.toCechCohomology_app_cechOneHomology`). Since the pullback on Čech
cohomology {name}`TopCat.Hom.cechCohomologyPullback` is computed on each cover by the pullback of
cochains, it is a homomorphism of graded algebras:

$`f^*(x \smile y) = f^* x \smile f^* y` and $`f^* 1 = 1`

({forward}`TopCat.Hom.cechCohomologyPullback_cechCohomologyCup`,
{forward}`TopCat.Hom.cechCohomologyPullback_cechCohomologyOne`).

The main example is Čech cohomology with constant coefficients: for the sheaves of $`R`-algebras of
locally constant functions $`R_Y` and $`R_X`, composing with $`f` is a morphism
$`R_Y \longrightarrow f_* R_X` ({name}`TopCat.Hom.locallyConstantAlgCatComap`), so pullback along
any continuous map is a homomorphism of graded algebras $`H^*(Y; R) \to H^*(X; R)`. For a
commutative ring $`R` the cup product on $`H^*(X; R)` is moreover graded commutative,
$`y \smile x = (-1)^{pq} x \smile y`, for every topological space $`X`
({forward}`TauCeti.Topology.cechCohomologyCup_locallyConstantAlgCatPresheaf_comm`).

## Main results

* {forward}`TopCat.Hom.cechComplexPullback_cechCup`: pullback preserves cup products of Čech
  cochains.
* {forward}`TopCat.Hom.cechComplexPullback_cechOne`: pullback preserves the unit cochain.
* {forward}`TopCat.Hom.cechCohomologyPullback_cechCohomologyCup`,
  {forward}`TopCat.Hom.cechCohomologyPullback_cechCohomologyOne`: pullback on Čech cohomology
  preserves cup products and the unit class.
* {forward}`TauCeti.Topology.cechCohomologyCup_locallyConstantAlgCatPresheaf_comm`: graded
  commutativity of the cup product on Čech cohomology with constant coefficients.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.25 (tag 01FP), for the cup product on Čech
  complexes and its graded commutativity, and Section 20.15 (tag 09UY), for the maps of Čech
  complexes along continuous maps and the colimit over refinements.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open TauCeti.CategoryTheory
open TauCeti.Topology (PointOpenCover)

universe u u'

namespace TopCat.Hom

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {ι : Type u} (U : ι → Opens Y) {R : Type u'}
  [CommRing R] {P : Y.Presheaf (AlgCat.{u} R)} {Q : X.Presheaf (AlgCat.{u} R)}
  (α : P ⟶ (Presheaf.pushforward (AlgCat.{u} R) f).obj Q)

/-- *Pullback preserves cup products.* For a continuous map $`f : X \longrightarrow Y` and a
morphism $`\alpha : P \longrightarrow f_* Q` of presheaves of algebras, the pullback of Čech
cochains from {lean}`U` to the inverse-image family satisfies
$`f^*(a \smile b) = f^* a \smile f^* b`. -/
theorem cechComplexPullback_cechCup {p q n : ℕ} (h : p + q = n) (a : (cechAlgebraComplex U P).X p)
    (b : (cechAlgebraComplex U P).X q) :
    ((cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f n).hom
        (cechCup p q n h a b) =
      cechCup p q n h
        ((cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f p |>.hom a)
        ((cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f q |>.hom b) := by
  simp only [cechComplexPullback_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [cechComplexFunctor_map_cechCup, cechComplexCompIso_inv_cechCup]

/-- *Pullback preserves the unit.* For a continuous map $`f : X \longrightarrow Y` and a morphism
$`\alpha : P \longrightarrow f_* Q` of presheaves of algebras, the pullback of Čech cochains sends
the unit cochain to the unit cochain. -/
@[simp]
theorem cechComplexPullback_cechOne :
    ((cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f 0).hom
        (cechOne U P) =
      cechOne (fun i ↦ (Opens.map f).obj (U i)) Q := by
  simp only [cechComplexPullback_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [cechComplexFunctor_map_cechOne]
  -- `f_* Q` is `(Opens.map f).op ⋙ Q` by definition
  exact cechComplexCompIso_inv_cechOne (U := U) (Opens.map f) _

/-- With constant coefficients, the pullback of Čech cochains along composition with `f`,
`R_Y ⟶ f_* R_X`, preserves cup products. -/
example {R : Type u} [CommRing R] {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U (locallyConstantAlgCatPresheaf Y R)).X p)
    (b : (cechAlgebraComplex U (locallyConstantAlgCatPresheaf Y R)).X q) :
    ((cechComplexPullback
        (Q := locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
        (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
          (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f n).hom (cechCup p q n h a b) =
      cechCup p q n h
        ((cechComplexPullback
          (Q := locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
          (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
            (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f p |>.hom a)
        ((cechComplexPullback
          (Q := locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
          (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
            (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f q |>.hom b) :=
  cechComplexPullback_cechCup f U _ h a b

/-- *Pullback preserves cup products on the cohomology of a cover.* For a continuous map
$`f : X \longrightarrow Y` and a morphism $`\alpha : P \longrightarrow f_* Q` of presheaves of
algebras, the map on Čech cohomology induced by the pullback of Čech cochains from {lean}`U` to the
inverse-image family preserves the cup product. -/
@[simp]
theorem homologyMap_cechComplexPullback_cechCupHomology {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U P).homology p) (b : (cechAlgebraComplex U P).homology q) :
    (HomologicalComplex.homologyMap
        (cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) n).hom
        (cechCupHomology U P p q n h a b) =
      cechCupHomology (fun i ↦ (Opens.map f).obj (U i)) Q p q n h
        ((HomologicalComplex.homologyMap
          (cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
            (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) p).hom a)
        ((HomologicalComplex.homologyMap
          (cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
            (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) q).hom b) :=
  homologyMap_cechCupHomology _ (fun _ _ _ h a b ↦ cechComplexPullback_cechCup f U α h a b) h a b

/-- Pullback preserves the unit class of the cohomology of a cover. -/
@[simp]
theorem homologyMap_cechComplexPullback_cechOneHomology :
    (HomologicalComplex.homologyMap
        (cechComplexPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f U
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) 0).hom
        (cechOneHomology U P) =
      cechOneHomology (fun i ↦ (Opens.map f).obj (U i)) Q :=
  homologyMap_cechOneHomology _ (cechComplexPullback_cechOne f U α)

end TopCat.Hom

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u'} [CommRing R] {Q : X.Presheaf (AlgCat.{u} R)}
  [HasColimitsOfShape (PointOpenCover X) (ModuleCat.{u} R)]

/-- *The cup product on the cohomology of a cover.* For a small open cover {lean}`U` of {lean}`X`,
the map {name}`TauCeti.Topology.toCechCohomology` from the Čech cohomology of {lean}`U` to the Čech
cohomology of {lean}`X` carries the cup product of {lean}`U` to the cup product on {lean}`X`. -/
theorem toCechCohomology_app_cechCupHomology {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U Q).homology p) (b : (cechAlgebraComplex U Q).homology q) :
    ((toCechCohomology (ModuleCat.{u} R) n U hU).app
        (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom (cechCupHomology U Q p q n h a b) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q p q n h
        (((toCechCohomology (ModuleCat.{u} R) p U hU).app
          (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom a)
        (((toCechCohomology (ModuleCat.{u} R) q U hU).app
          (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom b) := by
  simp only [TauCeti.Topology.toCechCohomology_def]
  exact TauCeti.CategoryTheory.toCechCohomology_app_cechCupHomology _ (fun _ _ h ↦ h) Q h
    (FormalCoproduct.mk ι U) _ a b

/-- For a small open cover {lean}`U` of {lean}`X`, the map {name}`TauCeti.Topology.toCechCohomology`
from the Čech cohomology of {lean}`U` to the Čech cohomology of {lean}`X` carries the unit class of
{lean}`U` to the unit class on {lean}`X`. -/
theorem toCechCohomology_app_cechOneHomology {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) :
    ((toCechCohomology (ModuleCat.{u} R) 0 U hU).app
        (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom (cechOneHomology U Q) =
      cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q := by
  rw [TauCeti.Topology.toCechCohomology_def]
  exact TauCeti.CategoryTheory.toCechCohomology_app_cechOneHomology _ (fun _ _ h ↦ h) Q
    (FormalCoproduct.mk ι U) _

/-- *Graded commutativity with constant coefficients.* For every topological space {lean}`X` and
commutative ring {lean}`R`, the cup product on the Čech cohomology $`H^*(X; R)` of the sheaf $`R_X`
of locally constant functions satisfies $`y \smile x = (-1)^{pq} x \smile y` for classes {lean}`x`
of degree {lean}`p` and {lean}`y` of degree {lean}`q`. -/
theorem cechCohomologyCup_locallyConstantAlgCatPresheaf_comm (X : TopCat.{u}) (R : Type u)
    [CommRing R] {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (x : (cechCohomology X (ModuleCat.{u} R) p).obj
      (TopCat.locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))
    (y : (cechCohomology X (ModuleCat.{u} R) q).obj
      (TopCat.locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) :
    cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) q p n h' y x =
      (-1 : ℤ) ^ (p * q) • cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) p q n h x y :=
  cechCohomologyCup_comm _ _ _
    (fun (U : (Opens X)ᵒᵖ) a b ↦ mul_comm (G := LocallyConstant U.unop R) a b) h h' x y

end TauCeti.Topology

namespace TopCat.Hom

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type u'} [CommRing R] {P : Y.Presheaf (AlgCat.{u} R)}
  {Q : X.Presheaf (AlgCat.{u} R)} (α : P ⟶ (Presheaf.pushforward (AlgCat.{u} R) f).obj Q)
  [HasColimitsOfShape (PointOpenCover X) (ModuleCat.{u} R)]
  [HasColimitsOfShape (PointOpenCover Y) (ModuleCat.{u} R)]

/-- *Pullback on Čech cohomology preserves cup products.* For a continuous map
$`f : X \longrightarrow Y` and a morphism $`\alpha : P \longrightarrow f_* Q` of presheaves of
algebras, the pullback {name}`TopCat.Hom.cechCohomologyPullback` from the Čech cohomology of
{lean}`P` on {lean}`Y` to that of {lean}`Q` on {lean}`X` satisfies
$`f^*(x \smile y) = f^* x \smile f^* y`. -/
@[simp]
theorem cechCohomologyPullback_cechCohomologyCup {p q n : ℕ} (h : p + q = n)
    (x : (TauCeti.Topology.cechCohomology Y (ModuleCat.{u} R) p).obj
      (P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))
    (y : (TauCeti.Topology.cechCohomology Y (ModuleCat.{u} R) q).obj
      (P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) :
    (cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f n
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom
        (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) P p q n h x y) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q p q n h
        ((cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f p
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom x)
        ((cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f q
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom y) := by
  obtain ⟨i, a, rfl⟩ := exists_cechCohomologyι_app_eq _ _ x
  obtain ⟨j, b, rfl⟩ := exists_cechCohomologyι_app_eq _ _ y
  -- move the two classes to a common point-neighborhood cover `V`
  obtain ⟨V, hiV, hjV⟩ := exists_ge_ge i j
  rw [← cechCohomologyι_app_homologyMap _ _ _ hiV hiV.some a,
    ← cechCohomologyι_app_homologyMap _ _ _ hjV hjV.some b,
    cechCohomologyCup_ι, cechCohomologyPullback_cechCohomologyι_app_apply,
    cechCohomologyPullback_cechCohomologyι_app_apply,
    cechCohomologyPullback_cechCohomologyι_app_apply,
    homologyMap_cechComplexPullback_cechCupHomology]
  exact TauCeti.Topology.toCechCohomology_app_cechCupHomology _ _ h _ _

/-- *Pullback on Čech cohomology preserves the unit class.* -/
@[simp]
theorem cechCohomologyPullback_cechCohomologyOne :
    (cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f 0
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom
        (cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) P) =
      cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q := by
  rw [← cechCohomologyι_app_cechOneHomology _ _ P default,
    cechCohomologyPullback_cechCohomologyι_app_apply,
    homologyMap_cechComplexPullback_cechOneHomology]
  exact TauCeti.Topology.toCechCohomology_app_cechOneHomology _ _

end TopCat.Hom
