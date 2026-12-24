/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Abelian.Projective.Ext
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Linear

import Mathlib.Algebra.Category.ModuleCat.Ulift
import scripts.DocRoles

set_option doc.verso true

/-!
# Bifunctorial Tor–Ext duality for modules over a linear category

For an essentially small $`R`-linear preadditive category $`C` (with $`R` commutative) and an
injective $`R`-module $`E`, applying $`\operatorname{Hom}_R(-, E)` to the degree-$`n` Tor bifunctor
$`\operatorname{Tor}_n` ({name}`TauCeti.ModCat.linearTor` at $`R` and $`n`) yields a bifunctor
naturally isomorphic to $`\operatorname{Ext}^n(-, (-)^E)` where $`(-)^E` is the pointwise scalar
dual ({name}`TauCeti.ModCat.dual` at $`R` and $`E`)
({forward}`TauCeti.ModCat.torExtDualityNatIso`). Its component at a pair $`(G, F)` is the
$`R`-linear equivalence
$`\operatorname{Hom}_R(\operatorname{Tor}_n(G, F), E) \simeq_R \operatorname{Ext}^n(G, F^E)`
({forward}`TauCeti.ModCat.torExtDualityLinearEquiv`).

The construction computes {name (full := TauCeti.ModCat.linearTor)}`linearTor` from a projective
resolution $`P` of the right module $`G` via {name}`TauCeti.ModCat.linearTorIsoHomologyRight`,
identifies $`\operatorname{Hom}_R(P \otimes_C F, E)` with $`\operatorname{Hom}(P, F^E)` via the
$`R`-linear tensor–dual adjunction ({name}`TauCeti.ModCat.linearTensorDualHomEquiv`), and applies
{name}`CategoryTheory.ProjectiveResolution.homologyDualEquiv`.

## References

* H. Cartan and S. Eilenberg, _Homological Algebra_, Princeton Univ. Press (1956),
  Ch. VI, §5, Proposition 5.1, p. 120.
* J. Lambek, _A module is flat if and only if its character module is injective_,
  Canad. Math. Bull. 7 (1964), 237–243, p. 241.
-/

public section

noncomputable section

open CategoryTheory Category Limits Opposite
open scoped TauCeti.ModCat

universe u v w

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

-- Package the `[Ring R]` right-resolution computation of `linearTor` before entering the
-- `[CommRing R]` duality wrapper, avoiding `CommSemiring.toSemiring`/`Ring.toSemiring` unfolding
-- on the exposed `linearTensor`.
section TorRightData

variable (R : Type*) [Ring R] [Linear R C]

private structure TorRightData (n : ℕ) where
  T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R
  M : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R
  additiveM : ∀ F, (M.obj F).Additive
  isoTor : ∀ {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C),
    (T.obj G).obj F ≅
      letI := additiveM F
      (((M.obj F).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n
  isoTor_nat_left : ∀ {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G)
    {F F' : ModCat.{w} C} (f : F ⟶ F'),
    letI := additiveM F
    letI := additiveM F'
    ((T.obj G).map f) ≫ (isoTor P F').hom = (isoTor P F).hom ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (M.map f) (.down ℕ)).app P.complex) n
  isoTor_nat_right : ∀ {G G' : ModCat.{w} Cᵒᵖ} (g : G' ⟶ G) (P' : ProjectiveResolution G')
    (P : ProjectiveResolution G) (φ : P'.complex ⟶ P.complex)
    (_ : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ g) (F : ModCat.{w} C),
    letI := additiveM F
    ((T.map g).app F) ≫ (isoTor P F).hom = (isoTor P' F).hom ≫
      HomologicalComplex.homologyMap (((M.obj F).mapHomologicalComplex (.down ℕ)).map φ) n

private def linearTorRightData (n : ℕ) : TorRightData (C := C) R n where
  T := linearTor (C := C) R n
  M := (linearTensor (C := C) R).flip
  additiveM _ := inferInstance
  isoTor {_} P F := linearTorIsoHomologyRight R P F n
  isoTor_nat_left {_} P {_ _} f := linearTorIsoHomologyRight_hom_naturality_left R P f n
  isoTor_nat_right {_ _} g P' P φ hφ F :=
    linearTorIsoHomologyRight_hom_naturality_right R g P' P φ hφ F n

end TorRightData

section Duality

variable (R : Type*) [CommRing R] [Linear R C] (E : ModuleCat.{w} R)

private def modCatDualityNatIso [Injective E] {n : ℕ} (data : TorRightData (C := C) R n)
    (D : (ModCat.{w} C)ᵒᵖ ⥤ ModCat.{w} Cᵒᵖ)
    (e : ∀ F : (ModCat.{w} C)ᵒᵖ, (data.M.obj F.unop).op ⋙
      (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj (D.obj F))
    (e_nat : ∀ {F F' : (ModCat.{w} C)ᵒᵖ} (f : F ⟶ F'),
      Functor.whiskerRight (NatTrans.op (data.M.map f.unop))
          ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
          (e F').hom = (e F).hom ≫ (linearYoneda R (ModCat.{w} Cᵒᵖ)).map (D.map f)) :
    data.T.op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙ (Functor.whiskeringLeft _ _ _).obj D :=
  letI := data.additiveM
  ProjectiveResolution.homologyDualNatIso E data.T data.M D n data.isoTor data.isoTor_nat_left
    data.isoTor_nat_right e e_nat

private theorem modCatDualityNatIso_hom_app_app_apply [Injective E] {n : ℕ}
    (data : TorRightData (C := C) R n) (D : (ModCat.{w} C)ᵒᵖ ⥤ ModCat.{w} Cᵒᵖ)
    (e : ∀ F : (ModCat.{w} C)ᵒᵖ, (data.M.obj F.unop).op ⋙
      (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj (D.obj F))
    (e_nat : ∀ {F F' : (ModCat.{w} C)ᵒᵖ} (f : F ⟶ F'),
      Functor.whiskerRight (NatTrans.op (data.M.map f.unop))
          ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
          (e F').hom = (e F).hom ≫ (linearYoneda R (ModCat.{w} Cᵒᵖ)).map (D.map f))
    (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (h : (data.T.obj G).obj F ⟶ E) :
    ((modCatDualityNatIso R E data D e e_nat).hom.app (op G)).app (op F) h =
      letI := data.additiveM F
      (projectiveResolution G).homologyDualEquiv E (data.M.obj F) ((data.T.obj G).obj F) n
        (data.isoTor (projectiveResolution G) F) (e (op F)) h :=
  letI := data.additiveM
  ProjectiveResolution.homologyDualNatIso_hom_app_app_apply E data.T data.M D n data.isoTor
    data.isoTor_nat_left data.isoTor_nat_right e e_nat G F h

/-- Bifunctorial $`\operatorname{Tor}`–$`\operatorname{Ext}` duality: for an injective
{lean}`R`-module {lean}`E`, applying $`\operatorname{Hom}_R(-, E)` to
$`\operatorname{linearTor}(R, n)` is naturally isomorphic to $`\operatorname{Ext}^n(-, (-)^E)`. -/
def torExtDualityNatIso [Injective E] (n : ℕ) :
    (linearTor (C := C) R n).op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (dual (C := C) R E) :=
  modCatDualityNatIso R E (linearTorRightData R n) (dual (C := C) R E)
    (fun F ↦ linearTensorDualNatIso R E F.unop)
    (fun {_ _} f ↦ linearTensorDualNatIso_naturality_left R E f.unop)

/-- On each pair $`(G, F)`, {name}`torExtDualityNatIso` sends a linear map
$`h : \operatorname{Tor}_n(G, F) \longrightarrow E` to the $`\operatorname{Ext}^n(G, F^E)` class
computed by
{name (full := CategoryTheory.ProjectiveResolution.homologyDualEquiv)}`homologyDualEquiv` via
{name}`linearTorIsoHomologyRight` and {name}`linearTensorDualNatIso`. -/
theorem torExtDualityNatIso_hom_app_app_apply [Injective E] (n : ℕ)
    (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (h : ((linearTor (C := C) R n).obj G).obj F ⟶ E) :
    ((torExtDualityNatIso (C := C) R E n).hom.app (op G)).app (op F) h =
      (projectiveResolution G).homologyDualEquiv E ((linearTensor (C := C) R).flip.obj F)
        (((linearTor (C := C) R n).obj G).obj F) n
        (linearTorIsoHomologyRight R (projectiveResolution G) F n)
        (linearTensorDualNatIso R E F) h :=
  modCatDualityNatIso_hom_app_app_apply R E (linearTorRightData R n) (dual (C := C) R E)
    (fun F ↦ linearTensorDualNatIso R E F.unop)
    (fun {_ _} f ↦ linearTensorDualNatIso_naturality_left R E f.unop) G F h

/-- Existence of the bifunctorial $`\operatorname{Tor}`–$`\operatorname{Ext}` duality isomorphism
for an injective {lean}`R`-module {lean}`E`. -/
theorem nonempty_torExtDualityNatIso [Injective E] (n : ℕ) :
    Nonempty ((ModCat.linearTor (C := C) R n).op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (ModCat.dual (C := C) R E)) :=
  ⟨torExtDualityNatIso R E n⟩

/-- Componentwise $`\operatorname{Tor}`–$`\operatorname{Ext}` duality: for an injective
{lean}`R`-module {lean}`E`, the {lean}`R`-module
$`\operatorname{Hom}_R(\operatorname{Tor}_n(G, F), E)` is linearly equivalent to
$`\operatorname{Ext}^n(G, F^E)`. -/
def torExtDualityLinearEquiv [Injective E] (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    (((linearTor (C := C) R n).obj G).obj F ⟶ E) ≃ₗ[R] Abelian.Ext G ((dual R E).obj (op F)) n :=
  (((torExtDualityNatIso (C := C) R E n).app (op G)).app (op F)).toLinearEquiv

/-- {name}`torExtDualityLinearEquiv` is the component of {name}`torExtDualityNatIso` at $`(G, F)`.
-/
@[simp]
theorem torExtDualityLinearEquiv_apply [Injective E] (n : ℕ) (G : ModCat.{w} Cᵒᵖ)
    (F : ModCat.{w} C) (h : ((linearTor (C := C) R n).obj G).obj F ⟶ E) :
    torExtDualityLinearEquiv R E n G F h =
      ((torExtDualityNatIso (C := C) R E n).hom.app (op G)).app (op F) h :=
  (rfl)

end Duality

end TauCeti.ModCat
