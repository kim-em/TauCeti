/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.ObjectProperty.KilledBy
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Tor}` from a projective presentation of length one

Mathlib's {name}`CategoryTheory.Tor` applied to $`C` and $`n` derives the tensor product in its
second variable: $`\operatorname{Tor}(C, n)(X)(M)` is $`L_n(X \otimes -)(M)`. Let
$`S : 0 \longrightarrow P_1 \longrightarrow P_0 \longrightarrow M \longrightarrow 0` be a short
exact sequence with $`P_1` and $`P_0` projective. Then

* $`\operatorname{Tor}_1(X, M)` is the kernel of
  $`X \triangleleft S.f \colon X \otimes P_1 \longrightarrow X \otimes P_0`
  ({forward}`CategoryTheory.ShortComplex.ShortExact.torOneIsoKernel`), naturally in $`X` and in maps
  of such presentations, sending the homology class of a cycle of $`X \otimes -` applied to the
  resolution to that cycle;
* $`\operatorname{Tor}_n(X, M)` vanishes for $`n \ge 2`
  ({forward}`CategoryTheory.ShortComplex.ShortExact.isZero_Tor_add_two`); in particular
  $`\operatorname{Tor}_n(X, Y)` vanishes for $`n \ge 2` whenever $`Y` has projective dimension at
  most one ({forward}`CategoryTheory.isZero_Tor_add_two_of_hasProjectiveDimensionLE_one`), as
  computed on the presentation
  $`0 \longrightarrow \ker \pi \longrightarrow P \longrightarrow Y \longrightarrow 0`, whose kernel
  is then projective.

Symmetrically, $`\operatorname{Tor}'_1(M, X)`, for Mathlib's {name}`CategoryTheory.Tor'` deriving
the first variable, is the kernel of
$`S.f \triangleright X \colon P_1 \otimes X \longrightarrow P_0 \otimes X`
({forward}`CategoryTheory.ShortComplex.ShortExact.tor'OneIsoKernel`).

Over a principal ideal domain the boundaries and cycles of a complex of free modules are free, so
the homology $`H_j` has the presentation
$`0 \longrightarrow B_j \longrightarrow Z_j \longrightarrow H_j \longrightarrow 0`. This identifies
the $`\operatorname{Tor}_1` terms of the Künneth short exact sequence
$`0 \longrightarrow \bigoplus H_i \otimes H_j \longrightarrow H_n(K \otimes L) \longrightarrow \bigoplus \operatorname{Tor}_1(H_i, H_j) \longrightarrow 0`
with the kernels of $`H_i(K) \otimes B_j(L) \longrightarrow H_i(K) \otimes Z_j(L)`.

These are the specializations to $`X \otimes -` of the computation of left derived functors in
{module}`TauCeti.CategoryTheory.Abelian.LeftDerived`.

If $`e \cdot 𝟙 X = 0` for a natural number $`e`, then $`e` kills every $`\operatorname{Tor}_n(X, Y)`
({forward}`CategoryTheory.nsmul_id_Tor_eq_zero`): the objects killed by $`e`
({name}`CategoryTheory.ObjectProperty.isKilledBy`) are closed under subobjects and quotients and
contain every $`X \otimes P`. In particular every $`\operatorname{Tor}_n(X, Y)` vanishes when $`X`
does ({forward}`CategoryTheory.isZero_Tor_of_isZero_left`).

Through a projective resolution $`P` of $`Y`, the map $`\operatorname{Tor}_n(f, Y)` is the map
induced on the homology of $`X \otimes P` by $`f \triangleright P`
({forward}`CategoryTheory.ProjectiveResolution.Tor_map_app_comp_isoLeftDerivedObj_hom`).

$`\operatorname{Tor}_n(X, -)` is additive, and $`R`-linear when the tensor product is $`R`-linear,
as a left derived functor of $`X \otimes -`.

When colimits of shape $`J` are exact and preserved by tensoring on the right,
$`\operatorname{Tor}_n(-, Y)` preserves colimits of shape $`J`
({forward}`CategoryTheory.preservesColimitsOfShape_Tor_flip_obj`), and in particular vanishes on a
colimit when it vanishes on the terms of the diagram
({forward}`CategoryTheory.isZero_Tor_of_isColimit`).

For Mathlib's {name}`CategoryTheory.Tor'` applied to $`C` and $`n`, which derives the first variable
instead, $`\operatorname{Tor}'(C, n)(X)(Y)` is $`L_n(- \otimes Y)(X)`. The file records two facts
about it in the underived variable $`Y`: it is an additive functor of $`Y`, and
$`\operatorname{Tor}'_{n+1}(X, 𝟙_C)` vanishes
({forward}`CategoryTheory.isZero_Tor'_succ_tensorUnit`), since $`- \otimes 𝟙_C` is isomorphic to the
identity functor and hence exact.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Sections 2.4 and 3.1, and Theorem 3.6.3 for
  the Künneth formula.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  [HasProjectiveResolutions C] {S S' : ShortComplex C}

namespace ShortComplex.ShortExact

variable (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]

/-- For a projective presentation
$`0 \longrightarrow P_1 \longrightarrow P_0 \longrightarrow M \longrightarrow 0`,
$`\operatorname{Tor}_1(X, M)` is the kernel of
{lean}`X ◁ S.f : X ⊗ S.X₁ ⟶ X ⊗ S.X₂`. -/
def torOneIsoKernel (X : C) : ((Tor C 1).obj X).obj S.X₃ ≅ kernel (X ◁ S.f) :=
  hS.leftDerivedOneIsoKernel ((tensoringLeft C).obj X)

/-- The identification of $`\operatorname{Tor}_1(X, M)` with the kernel of {lean}`X ◁ S.f` sends the
homology class of a cycle of $`X \otimes -` applied to the resolution to that cycle. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_isoLeftDerivedObj_inv_comp_torOneIsoKernel_hom_comp_ι (X : C) :
    ((((tensoringLeft C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).homologyπ 1 ≫
      (hS.projectiveResolution.isoLeftDerivedObj ((tensoringLeft C).obj X) 1).inv ≫
        (hS.torOneIsoKernel X).hom ≫ kernel.ι (X ◁ S.f) =
      ((((tensoringLeft C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).iCycles 1 :=
  hS.homologyπ_comp_isoLeftDerivedObj_inv_comp_leftDerivedOneIsoKernel_hom_comp_ι _

/-- For a projective presentation
$`0 \longrightarrow P_1 \longrightarrow P_0 \longrightarrow M \longrightarrow 0`,
$`\operatorname{Tor}'_1(M, X)`, which derives the first variable, is the kernel of
{lean}`S.f ▷ X : S.X₁ ⊗ X ⟶ S.X₂ ⊗ X`. -/
def tor'OneIsoKernel (X : C) : ((Tor' C 1).obj S.X₃).obj X ≅ kernel (S.f ▷ X) :=
  hS.leftDerivedOneIsoKernel ((tensoringRight C).obj X)

/-- The identification of $`\operatorname{Tor}'_1(M, X)` with the kernel of {lean}`S.f ▷ X` sends
the homology class of a cycle of $`- \otimes X` applied to the resolution to that cycle. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_isoLeftDerivedObj_inv_comp_tor'OneIsoKernel_hom_comp_ι (X : C) :
    ((((tensoringRight C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).homologyπ 1 ≫
      (hS.projectiveResolution.isoLeftDerivedObj ((tensoringRight C).obj X) 1).inv ≫
        (hS.tor'OneIsoKernel X).hom ≫ kernel.ι (S.f ▷ X) =
      ((((tensoringRight C).obj X).mapHomologicalComplex _).obj S.resolutionComplex).iCycles 1 :=
  hS.homologyπ_comp_isoLeftDerivedObj_inv_comp_leftDerivedOneIsoKernel_hom_comp_ι _

include hS in
/-- $`\operatorname{Tor}_n(X, M)` vanishes for $`n \ge 2` when $`M` has a projective presentation of
length one. -/
lemma isZero_Tor_add_two (X : C) (n : ℕ) : IsZero (((Tor C (n + 2)).obj X).obj S.X₃) :=
  hS.isZero_leftDerived_add_two _ n

/-- The identification of $`\operatorname{Tor}_1(X, M)` with the kernel of {lean}`X ◁ S.f` is
natural in {lean}`X`. -/
@[reassoc]
lemma Tor_map_app_comp_torOneIsoKernel_hom {X Y : C} (f : X ⟶ Y) :
    ((Tor C 1).map f).app S.X₃ ≫ (hS.torOneIsoKernel Y).hom =
      (hS.torOneIsoKernel X).hom ≫
        kernel.map (X ◁ S.f) (Y ◁ S.f) (f ▷ S.X₁) (f ▷ S.X₂) (whisker_exchange f S.f) :=
  hS.leftDerived_app_comp_leftDerivedOneIsoKernel_hom _ ((tensoringLeft C).map f)

variable {hS} (hS' : S'.ShortExact) [Projective S'.X₁] [Projective S'.X₂]

/-- The identification of $`\operatorname{Tor}_1(X, M)` with the kernel of {lean}`X ◁ S.f` is
natural in maps of projective presentations. -/
@[reassoc]
lemma Tor_obj_map_comp_torOneIsoKernel_hom (X : C) (φ : S ⟶ S') :
    ((Tor C 1).obj X).map φ.τ₃ ≫ (hS'.torOneIsoKernel X).hom =
      (hS.torOneIsoKernel X).hom ≫
        kernel.map (X ◁ S.f) (X ◁ S'.f) (X ◁ φ.τ₁) (X ◁ φ.τ₂)
          (by simp only [← whiskerLeft_comp, φ.comm₁₂]) :=
  leftDerived_map_comp_leftDerivedOneIsoKernel_hom _ hS' φ

end ShortComplex.ShortExact

/-- *{name}`Tor` against an object of projective dimension at most one* vanishes in degrees
$`\ge 2`. -/
lemma isZero_Tor_add_two_of_hasProjectiveDimensionLE_one (X Y : C) [EnoughProjectives C]
    [HasProjectiveDimensionLE Y 1] (n : ℕ) : IsZero (((Tor C (n + 2)).obj X).obj Y) :=
  (Projective.kernelShortComplex_shortExact Y).isZero_Tor_add_two X n

/-- If a natural number {lean}`e` kills {lean}`X`, in the sense that $`e \cdot 𝟙 X = 0`, then it
kills every $`\operatorname{Tor}_n(X, Y)`. -/
lemma nsmul_id_Tor_eq_zero {X : C} {e : ℕ} (hX : e • 𝟙 X = 0) (Y : C) (n : ℕ) :
    e • 𝟙 (((Tor C n).obj X).obj Y) = 0 :=
  (ObjectProperty.prop_isKilledBy_iff e _).1 <|
    (ObjectProperty.isKilledBy C e).prop_leftDerived_obj ((tensoringLeft C).obj X)
      (fun Z _ ↦ (ObjectProperty.prop_isKilledBy_iff e _).2 (nsmul_id_tensor_eq_zero_of_left hX Z))
      Y n

/-- $`\operatorname{Tor}_n(X, Y)` vanishes when {lean}`X` does. -/
lemma isZero_Tor_of_isZero_left {X : C} (hX : IsZero X) (Y : C) (n : ℕ) :
    IsZero (((Tor C n).obj X).obj Y) :=
  (IsZero.iff_id_eq_zero _).2 <| by
    simpa using nsmul_id_Tor_eq_zero (e := 1) (by simpa using hX.eq_of_src (𝟙 X) 0) Y n

/-- {name}`Tor` is additive in its second variable, the one that is derived. -/
instance (X : C) (n : ℕ) : ((Tor C n).obj X).Additive :=
  inferInstanceAs (((tensoringLeft C).obj X).leftDerived n).Additive

/-- {name}`Tor` is {lean}`R`-linear in its second variable, the one that is derived, when the tensor
product is {lean}`R`-linear (for instance in $`\operatorname{ModuleCat}(R)` over a commutative ring
{lean}`R`): $`\operatorname{Tor}_n(X, -)` is a left derived functor of the {lean}`R`-linear functor
$`X \otimes -`. -/
instance (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] (X : C) (n : ℕ) :
    ((Tor C n).obj X).Linear R :=
  inferInstanceAs ((((tensoringLeft C).obj X).leftDerived n).Linear R)

/-- {name}`Tor'` is additive in its second variable, the one that is not derived. -/
instance (X : C) (n : ℕ) : ((Tor' C n).obj X).Additive where
  map_add := by
    simp only [Tor'_obj_map, Functor.map_add, NatTrans.leftDerived_add, NatTrans.app_add]
    -- The two sums are formed in the hom-groups of `((Tor' C n).obj X).obj Y` and of
    -- `(((tensoringRight C).obj Y).leftDerived n).obj X`, which agree by definition
    -- (`CategoryTheory.Tor'_obj_obj`).
    exact fun {_ _ _ _} ↦ rfl

/-- The higher {name}`Tor'` groups with the tensor unit as second variable vanish: $`- \otimes 𝟙_C`
is isomorphic to the identity functor, so it is exact. -/
lemma isZero_Tor'_succ_tensorUnit (X : C) (n : ℕ) :
    IsZero (((Tor' C (n + 1)).obj X).obj (𝟙_ C)) := by
  have : ((tensoringRight C).obj (𝟙_ C)).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      ShortComplex.exact_of_iso (S.mapNatIso (rightUnitorNatIso C)).symm hS
  exact Functor.isZero_leftDerived_succ _ X n

/-- *{name}`Tor` computed by a projective resolution, naturally in the first variable.* For a
projective resolution {lean}`P` of {lean}`Y` and a morphism $`f : X_1 \longrightarrow X_2`, through
the identifications {name}`ProjectiveResolution.isoLeftDerivedObj` of
$`\operatorname{Tor}_n(X_i, Y)` with the homology of $`X_i \otimes P`, the map
$`\operatorname{Tor}_n(f, Y)` is the map induced on homology by $`f \triangleright P`. -/
@[reassoc]
lemma ProjectiveResolution.Tor_map_app_comp_isoLeftDerivedObj_hom {X₁ X₂ Y : C} (f : X₁ ⟶ X₂)
    (P : ProjectiveResolution Y) (n : ℕ) :
    ((Tor C n).map f).app Y ≫ (P.isoLeftDerivedObj ((tensoringLeft C).obj X₂) n).hom =
      (P.isoLeftDerivedObj ((tensoringLeft C).obj X₁) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((tensoringLeft C).map f) _).app P.complex) n :=
  -- `(Tor C n).map f` is by definition `NatTrans.leftDerived ((tensoringLeft C).map f) n`.
  P.leftDerived_app_comp_isoLeftDerivedObj_hom ((tensoringLeft C).map f) n

/-- The functor sending $`X` to the complex $`X \otimes P` for a projective resolution {lean}`P` of
{lean}`Y`. -/
private def tensorResolutionFunctor {Y : C} (P : ProjectiveResolution Y) :
    C ⥤ ChainComplex C ℕ where
  obj X := (((tensoringLeft C).obj X).mapHomologicalComplex _).obj P.complex
  map f := (NatTrans.mapHomologicalComplex ((tensoringLeft C).map f) _).app P.complex

/-- When colimits of shape {lean}`J` are exact and preserved by tensoring on the right,
$`\operatorname{Tor}_n(-, Y)` preserves colimits of shape {lean}`J`: it is the homology of
$`X \otimes P` for a projective resolution $`P` of {lean}`Y`, and both $`X \mapsto X \otimes P` and
homology preserve colimits of shape {lean}`J`. -/
instance preservesColimitsOfShape_Tor_flip_obj {J : Type*} [Category* J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] [∀ Z : C, PreservesColimitsOfShape J (tensorRight Z)] (Y : C)
    (n : ℕ) : PreservesColimitsOfShape J ((Tor C n).flip.obj Y) := by
  let P := projectiveResolution Y
  have : PreservesColimitsOfShape J (tensorResolutionFunctor P) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun k ↦
      inferInstanceAs (PreservesColimitsOfShape J (tensorRight (P.complex.X k)))
  let e : (Tor C n).flip.obj Y ≅
      tensorResolutionFunctor P ⋙ HomologicalComplex.homologyFunctor C _ n :=
    NatIso.ofComponents (fun X ↦ P.isoLeftDerivedObj ((tensoringLeft C).obj X) n) fun f ↦
      -- `((Tor C n).flip.obj Y).map f` is `((Tor C n).map f).app Y`, and the image of `f` under
      -- `tensorResolutionFunctor P ⋙ homologyFunctor` is the map induced on homology by `f ▷ P`,
      -- both by definition
      P.Tor_map_app_comp_isoLeftDerivedObj_hom f n
  exact preservesColimitsOfShape_of_natIso e.symm

/-- If colimits of shape {lean}`J` are exact and preserved by tensoring on the right, and
$`\operatorname{Tor}_n(-, Y)` vanishes on every term of a diagram {lean}`F : J ⥤ C`, then it
vanishes on the colimit of {lean}`F`. -/
lemma isZero_Tor_of_isColimit {J : Type*} [Category* J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] [∀ Z : C, PreservesColimitsOfShape J (tensorRight Z)]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) (Y : C) {n : ℕ}
    (h : ∀ j, IsZero (((Tor C n).obj (F.obj j)).obj Y)) :
    IsZero (((Tor C n).obj c.pt).obj Y) :=
  (IsZero.iff_id_eq_zero _).2 <|
    (isColimitOfPreserves ((Tor C n).flip.obj Y) hc).hom_ext fun j ↦ by
      simpa using (h j).eq_of_src _ _

end CategoryTheory
