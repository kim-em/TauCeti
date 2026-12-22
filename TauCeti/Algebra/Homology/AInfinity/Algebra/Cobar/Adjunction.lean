/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.DG.Category
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`A_\infty` bar–cobar adjunction

The adjunction relates uncurved nonunital $`A_\infty` algebras ({name}`TauCeti.AInfinityAlgCat`) and
unital differential graded algebras ({name}`TauCeti.DGAlgCat`). Its right adjoint is
{name}`TauCeti.DGAlgCat.toAInfinity`, which regards a DG algebra as an $`A_\infty` algebra with
$`m_1 = d`, $`m_2` the product and no higher operations, forgetting the unit. Its left adjoint is
the cobar construction of the bar construction, $`A \mapsto \Omega T^c(sA)`, the functor
{forward}`TauCeti.AInfinityAlgCat.cobarBar` acting on morphisms by
{name}`TauCeti.AInfinityHom.cobarBarMap`. The bijection
{name}`TauCeti.AInfinityAlgebra.cobarBarHomEquiv` from $`A_\infty` morphisms $`A \longrightarrow D`
to DG algebra maps $`\Omega T^c(sA) \longrightarrow D` is natural in both variables, and its inverse
is the adjunction bijection ({forward}`TauCeti.AInfinityAlgCat.cobarBarAdjunction`).

The unit at $`A` is the canonical $`A_\infty` morphism {name}`TauCeti.AInfinityAlgebra.toCobarBar`
({forward (full := TauCeti.AInfinityAlgCat.cobarBarAdjunction_unit_app_hom)}`cobarBarAdjunction_unit_app_hom`).
The counit at a DG algebra $`B` is the map $`\Omega T^c(sB) \longrightarrow B` projecting
desuspended generators onto single letters and applying the negated Koszul involution
({forward (full := TauCeti.AInfinityAlgCat.cobarBarAdjunction_counit_app_hom_ι)}`cobarBarAdjunction_counit_app_hom_ι`).
The triangle identities and the naturality of the unit and counit are those of the adjunction. The
adjunction holds for any (not necessarily augmented) DG algebra and over any commutative ring.

The functor {forward (full := TauCeti.AInfinityAlgCat.cobarBar)}`cobarBar` sends
{name}`TauCeti.AInfinityAlgCat` over $`R` in universe $`u` to {name}`TauCeti.DGAlgCat` over $`R` in
universe $`\max(r, u)` for a ring $`R` in universe $`r`, since $`\Omega T^c(sA)` lives in the
universe of $`R` and $`A`; the adjunction uses both categories in the universe $`\max(r, u)`. The
unbundled bijection {name (full := TauCeti.AInfinityAlgebra.cobarBarHomEquiv)}`cobarBarHomEquiv` and
its naturality lemmas in {module}`TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain`
allow arbitrary universes.

## Main definitions

* {forward}`TauCeti.AInfinityAlgCat.cobarBar`: the functor $`A \mapsto \Omega T^c(sA)`.
* {forward}`TauCeti.AInfinityAlgCat.cobarBarAdjunction`: the adjunction
  {forward (full := TauCeti.AInfinityAlgCat.cobarBar)}`cobarBar` ⊣
  {name (full := TauCeti.DGAlgCat.toAInfinity)}`DGAlgCat.toAInfinity`.

## Main results

* {forward}`TauCeti.AInfinityAlgCat.cobarBarAdjunction_homEquiv_apply_hom` and
  {forward}`TauCeti.AInfinityAlgCat.cobarBarAdjunction_homEquiv_symm_apply_hom`: the adjunction
  bijection is the inverse ({name}`Equiv.symm`) of
  {name (full := TauCeti.AInfinityAlgebra.cobarBarHomEquiv)}`cobarBarHomEquiv`, and its inverse is
  {name (full := TauCeti.AInfinityAlgebra.cobarBarHomEquiv)}`cobarBarHomEquiv`.
* {forward}`TauCeti.AInfinityAlgCat.cobarBarAdjunction_unit_app_hom`: the unit is
  {name (full := TauCeti.AInfinityAlgebra.toCobarBar)}`toCobarBar`.
* {forward}`TauCeti.AInfinityAlgCat.cobarBarAdjunction_counit_app_hom_ι`: the counit on generators.

## References

* B. Keller, _A-infinity algebras, modules and functor categories_, Section 4.
* B. Keller, _Introduction to A-infinity algebras and modules_, Section 3.6.
* K. Lefèvre-Hasegawa, _Sur les A-infini catégories_, Chapter 2.
-/

public section

open CategoryTheory TensorAlgebra

namespace TauCeti

universe u r

variable {R : Type r} [CommRing R]

namespace AInfinityAlgCat

/-- The cobar construction of the bar construction, $`A \mapsto \Omega T^c(sA)`, acting on
$`A_\infty` morphisms by {name}`AInfinityHom.cobarBarMap`. -/
-- Exposed: without the body, `cobarBar_map_hom` and the adjunction bijection fail to typecheck
-- (`f.hom.cobarBarMap` is not seen to be a morphism between the DG algebras `cobarBar.obj X`).
@[expose]
noncomputable def cobarBar : AInfinityAlgCat.{u} R ⥤ DGAlgCat.{max r u} R where
  obj X := DGAlgCat.of R X.str.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential
  map f := DGAlgCat.ofHom f.hom.cobarBarMap
  map_id X := by
    ext1
    simp
  map_comp f g := by
    ext1
    simp

/-- The cobar construction of the bar construction of an $`A_\infty` algebra. Not {attr}`@[simp]`:
rewriting the object inside implicit arguments would take the adjunction lemmas out of simp normal
form. -/
theorem cobarBar_obj (X : AInfinityAlgCat.{u} R) :
    cobarBar.obj X =
      DGAlgCat.of R X.str.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential :=
  rfl

/-- The DG algebra morphism underlying the image of an $`A_\infty` morphism. -/
@[simp]
theorem cobarBar_map_hom {X Y : AInfinityAlgCat.{u} R} (f : X ⟶ Y) :
    (cobarBar.map f).hom = f.hom.cobarBarMap :=
  DGAlgCat.hom_ofHom _

/-- *The $`A_\infty` bar–cobar adjunction* between uncurved nonunital $`A_\infty` algebras and
unital DG algebras: $`A \mapsto \Omega T^c(sA)` is left adjoint to regarding a DG algebra as an
$`A_\infty` algebra, forgetting the unit. The adjunction bijection
$`(\Omega T^c(sA) \longrightarrow D) \simeq (A \longrightarrow D)` is the inverse
({name}`Equiv.symm`) of
{name (full := TauCeti.AInfinityAlgebra.cobarBarHomEquiv)}`cobarBarHomEquiv`, natural in the DG
algebra by
{name (full := TauCeti.AInfinityAlgebra.cobarBarHomEquiv_symm_comp)}`cobarBarHomEquiv_symm_comp` and
in the $`A_\infty` algebra by
{name (full := TauCeti.AInfinityAlgebra.cobarBarHomEquiv_comp_right)}`cobarBarHomEquiv_comp_right`.
-/
noncomputable def cobarBarAdjunction :
    cobarBar.{max r u} (R := R) ⊣ DGAlgCat.toAInfinity.{max r u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X D :=
        { toFun φ := ⟨(X.str.cobarBarHomEquiv D.isDGAlgebra).symm φ.hom⟩
          invFun f := ConcreteCategory.ofHom (X.str.cobarBarHomEquiv D.isDGAlgebra f.hom)
          left_inv _ := DGAlgCat.hom_ext (Equiv.apply_symm_apply _ _)
          right_inv _ := hom_ext (Equiv.symm_apply_apply _ _) }
      homEquiv_naturality_left_symm {_ _ D} f g :=
        DGAlgCat.hom_ext (AInfinityAlgebra.cobarBarHomEquiv_comp_right D.isDGAlgebra g.hom f.hom)
      homEquiv_naturality_right {X D D'} f g :=
        hom_ext (AInfinityAlgebra.cobarBarHomEquiv_symm_comp (hD := D.isDGAlgebra)
          (hE := D'.isDGAlgebra) X.str g.hom f.hom) }

/-- The adjunction bijection sends $`\varphi : \Omega T^c(sA) \longrightarrow D` to
{lean}`(X.str.cobarBarHomEquiv D.isDGAlgebra).symm φ.hom`. -/
@[simp]
theorem cobarBarAdjunction_homEquiv_apply_hom {X : AInfinityAlgCat.{max r u} R}
    {D : DGAlgCat.{max r u} R} (φ : cobarBar.obj X ⟶ D) :
    (cobarBarAdjunction.homEquiv X D φ).hom =
      (X.str.cobarBarHomEquiv D.isDGAlgebra).symm φ.hom := by
  rw [cobarBarAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  -- The remaining goal applies the bijection given to `mkOfHomEquiv`.
  rfl

/-- The inverse adjunction bijection sends an $`A_\infty` morphism $`f : A \longrightarrow D` to
{lean}`X.str.cobarBarHomEquiv D.isDGAlgebra f.hom`. -/
@[simp]
theorem cobarBarAdjunction_homEquiv_symm_apply_hom {X : AInfinityAlgCat.{max r u} R}
    {D : DGAlgCat.{max r u} R} (f : X ⟶ DGAlgCat.toAInfinity.obj D) :
    ((cobarBarAdjunction.homEquiv X D).symm f).hom =
      X.str.cobarBarHomEquiv D.isDGAlgebra f.hom := by
  rw [cobarBarAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  -- The remaining goal applies the inverse bijection given to `mkOfHomEquiv`.
  rfl

/-- The unit of the bar–cobar adjunction is the canonical morphism
$`A \longrightarrow \Omega T^c(sA)`. -/
@[simp]
theorem cobarBarAdjunction_unit_app_hom (X : AInfinityAlgCat.{max r u} R) :
    (cobarBarAdjunction.unit.app X).hom = X.str.toCobarBar := by
  rw [← Adjunction.homEquiv_id, cobarBarAdjunction_homEquiv_apply_hom, DGAlgCat.hom_id]
  -- `cobarBar.obj X` is `DGAlgCat.of R` of the cobar construction by definition (`cobarBar_obj`),
  -- so this is `cobarBarHomEquiv_symm_id`.  Rewriting with `cobarBar_obj` first does not work:
  -- the object occurs in the type of `DGAlgHom.id`, and `rw` hits a deterministic timeout while
  -- checking the motive.
  exact X.str.cobarBarHomEquiv_symm_id

/-- On $`s^{-1} z`, the counit $`\Omega T^c(sB) \longrightarrow B` of the bar–cobar adjunction
projects onto single letters and applies the negated Koszul involution. Not {attr}`@[simp]`: the
left-hand side's implicit carrier types are stated through {name}`Functor.comp_obj` and
{name}`Functor.id_obj`, which {tactic}`simp` rewrites. -/
theorem cobarBarAdjunction_counit_app_hom_ι (D : DGAlgCat.{max r u} R)
    (z : ReducedTensorWords R D) :
    (cobarBarAdjunction.counit.app D).hom (ι R z) =
      -(InternalGrading.ofDecomposition D.grading).koszulTwist 1
        (ReducedTensorWords.letter R D z) := by
  have h := cobarBarAdjunction_homEquiv_symm_apply_hom (𝟙 (DGAlgCat.toAInfinity.obj D))
  rw [Adjunction.homEquiv_symm_id, hom_id] at h
  have h2 := AInfinityAlgebra.cobarBarHomEquiv_apply_ι _ D.isDGAlgebra
    (AInfinityHom.id D.isDGAlgebra.toIsNonUnitalDGAlgebra.toAInfinityAlgebra) z
  rw [AInfinityHom.taylor_id] at h2
  rw [h]
  -- `(toAInfinity.obj D).str` is `D`'s `A∞` structure by definition (`toAInfinity_obj`), so `h2`
  -- closes the goal.  Rewriting the goal with `toAInfinity_obj` or `cobarBarHomEquiv_apply_ι`
  -- fails instead: the object occurs in the types of `ι R z` and of the identity morphism, and
  -- the rewritten goal is not type-correct.
  exact h2

end AInfinityAlgCat

end TauCeti
