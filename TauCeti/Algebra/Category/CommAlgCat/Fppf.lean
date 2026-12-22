/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.FiniteStability
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Canonical
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine fppf site

For a commutative ring $`R`, this file equips $`(\operatorname{CommAlgCat} R)^{\mathrm{op}}` with
the topology induced by Mathlib's fppf topology on schemes over $`\operatorname{Spec} R`. This is
the category of affine schemes over $`\operatorname{Spec} R`, presented contravariantly through
their coordinate algebras.

The induced affine topology is subcanonical by full faithfulness of the relative spectrum functor.
Since relative spectra are cover-dense, a scheme over $`\operatorname{Spec} R` is determined by its
fppf sheaf of affine points: the functor of points is fully faithful, so morphisms between sheaves
represented by schemes, such as homogeneous quotients, are morphisms of schemes. A morphism whose
map of points is fppf locally surjective is surjective, because fppf covers are jointly surjective.
Conversely, a flat, surjective morphism locally of finite presentation induces a locally surjective
map of sheaves of points: it is a single-morphism fppf cover.

## Main declarations

* {forward}`TauCeti.CommAlgCat.fppfTopology`: the fppf topology on opposite commutative
  $`R`-algebras.
* {forward}`TauCeti.CommAlgCat.fppfTopology_subcanonical`: affine representable functors are fppf
  sheaves.
* {forward}`TauCeti.CommAlgCat.isContinuous_algSpec`: fppf sheaves on schemes over
  $`\operatorname{Spec} R` restrict to affine fppf sheaves; in particular every scheme over
  $`\operatorname{Spec} R` has an fppf sheaf of points.
* {forward}`TauCeti.CommAlgCat.isCoverDense_algSpec_of_le`: relative spectra of $`R`-algebras are
  cover-dense among schemes over $`\operatorname{Spec} R` for every topology finer than the Zariski
  topology, in particular for the fppf topology
  ({forward}`TauCeti.CommAlgCat.isCoverDense_algSpec`), so a sieve is an affine fppf cover exactly
  when its image is.
* {forward}`TauCeti.CommAlgCat.isDenseSubsite_algSpec`: the affine fppf site is a dense subsite of
  schemes over $`\operatorname{Spec} R` with the fppf topology.
* {forward}`TauCeti.CommAlgCat.fppfSheafEquiv`: equivalence between $`A`-valued affine fppf sheaves
  and $`A`-valued fppf sheaves on schemes over $`\operatorname{Spec} R`.
* {forward}`TauCeti.CommAlgCat.pointsSheaf`: the fppf sheaf of points of a scheme over
  $`\operatorname{Spec} R`.
* {forward}`TauCeti.CommAlgCat.pointsSheafFunctor` and
  {forward}`TauCeti.CommAlgCat.fullyFaithfulPointsSheafFunctor`: the functor of points to affine
  fppf sheaves is fully faithful, so a morphism of sheaves of points is a morphism of schemes over
  $`\operatorname{Spec} R`.
* {forward}`TauCeti.CommAlgCat.over_hom_ext_of_spec`: morphisms of schemes over
  $`\operatorname{Spec} R` are determined by their affine points.
* {forward}`TauCeti.CommAlgCat.uliftYonedaIsoPointsSheaf`: the sheaf represented by an $`R`-algebra
  $`B` is the sheaf of points of $`\operatorname{Spec} B`.
* {forward}`TauCeti.CommAlgCat.surjective_of_isLocallySurjective_pointsSheafFunctor_map`: a morphism
  inducing a locally surjective map of fppf sheaves of points is surjective.
* {forward}`TauCeti.CommAlgCat.isLocallySurjective_pointsSheafFunctor_map_of_flat`: a flat,
  surjective morphism locally of finite presentation induces a locally surjective map of sheaves of
  points.
* {forward}`TauCeti.CommAlgCat.generate_singleton_op_mem_fppfTopology`: a faithfully flat, finitely
  presented algebra map is an affine fppf cover.
* {forward}`AlgebraicGeometry.algSpec_obj_left`,
  {forward}`AlgebraicGeometry.eqToHom_algSpec_obj_left_comp_Spec_map`: the underlying scheme of
  {forward_lean (ns := AlgebraicGeometry)}`(algSpec R).obj X` is $`\operatorname{Spec}` of the
  algebra underlying $`X`, compatibly with the structure morphism to $`\operatorname{Spec} R`.
* {forward}`TauCeti.CommAlgCat.exists_over_comp_left_eq_of_mem_fppfTopology`: scheme points lift
  along an affine fppf covering sieve to a scheme morphism factoring in
  {forward_lean (ns := AlgebraicGeometry)}`CategoryTheory.Over (Spec R)` through the sieve.
* {forward}`AlgHom.exists_faithfullyFlat_lift`: points lift along a faithfully flat, finitely
  presented algebra map after a faithfully flat, finitely presented extension of the value algebra.

## References

* P. T. Johnstone, _Sketches of an Elephant_, C2.2, the comparison lemma for dense subsites.
* J. S. Milne, _Algebraic Groups_ (2017), §5, functors of points and fppf sheaves.
* [The Stacks Project, Tag 01JF](https://stacks.math.columbia.edu/tag/01JF), schemes as functors
  on rings.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace TauCeti

universe u

namespace CommAlgCat

/-- The fppf topology on affine schemes over $`\operatorname{Spec} R`, expressed on the equivalent
category {lean}`(CommAlgCat R)ᵒᵖ`.

It is the topology induced along the relative spectrum functor from the fppf topology on schemes
over $`\operatorname{Spec} R`. -/
noncomputable def fppfTopology (R : Type u) [CommRing R] :
    GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ :=
  (AlgebraicGeometry.algSpec (CommRingCat.of R)).inducedTopology
    (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))

/-- The affine fppf topology is induced from the fppf topology on schemes over
$`\operatorname{Spec} R`. -/
theorem fppfTopology_def (R : Type u) [CommRing R] :
    fppfTopology R =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).inducedTopology
        (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) :=
  (rfl)

/-- *The affine fppf topology is subcanonical.* Every presheaf represented by an affine scheme
over $`\operatorname{Spec} R` is an fppf sheaf. -/
noncomputable instance fppfTopology_subcanonical (R : Type u) [CommRing R] :
    (fppfTopology R).Subcanonical := by
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  rw [fppfTopology_def]
  exact GrothendieckTopology.subcanonical_of_full_of_faithful
    (AlgebraicGeometry.algSpec (CommRingCat.of R)) _
      (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))

/-- The relative spectrum functor is continuous for the affine fppf topology: restricting an fppf
sheaf on schemes over $`\operatorname{Spec} R` to affine schemes gives an affine fppf sheaf. -/
instance isContinuous_algSpec (R : Type u) [CommRing R] :
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).IsContinuous (fppfTopology R)
      (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) := by
  rw [fppfTopology_def]
  infer_instance

/-- *Relative spectra are cover-dense for every topology finer than the Zariski topology.* Every
covering of a scheme over $`\operatorname{Spec} R` in such a topology {lean}`J` is refined by
morphisms from relative spectra {forward_lean}`algSpec A`. -/
theorem isCoverDense_algSpec_of_le (R : Type u) [CommRing R]
    {J : GrothendieckTopology Scheme.{u}} (hJ : Scheme.zariskiTopology ≤ J) :
    (algSpec (CommRingCat.of R)).IsCoverDense (J.over (Spec (CommRingCat.of R))) where
  is_cover U := by
    -- Every scheme over `Spec R` is covered by affine opens, and an affine open, with the
    -- `R`-algebra structure induced by its structure morphism, is the relative spectrum of an
    -- `R`-algebra.
    rw [GrothendieckTopology.mem_over_iff]
    let 𝒰 := U.left.affineOpenCover
    refine GrothendieckTopology.superset_covering _ ?_ (hJ _ 𝒰.openCover.mem_grothendieckTopology)
    rw [Sieve.generate_le_iff]; rintro _ _ ⟨i⟩; rw [Sieve.overEquiv_iff]
    let φ : CommRingCat.of R ⟶ 𝒰.X i := Spec.preimage (𝒰.f i ≫ U.hom)
    let _ : Algebra R (𝒰.X i) := φ.hom.toAlgebra
    -- The structure morphism of the relative spectrum is `Spec.map` of the algebra map, which
    -- for the algebra structure induced by `φ` is `φ` itself.
    have hφ : Spec.map (CommRingCat.ofHom (algebraMap R (𝒰.X i))) = 𝒰.f i ≫ U.hom :=
      Spec.map_preimage _
    exact ⟨⟨Opposite.op (CommAlgCat.of R (𝒰.X i)),
      Over.homMk (𝟙 _) ((Category.id_comp _).trans hφ), Over.homMk (𝒰.f i) hφ.symm,
        by ext; exact Category.id_comp _⟩⟩

/-- Relative spectra are cover-dense among schemes over $`\operatorname{Spec} R` for the fppf
topology. -/
instance isCoverDense_algSpec (R : Type u) [CommRing R] :
    (algSpec (CommRingCat.of R)).IsCoverDense
      (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) :=
  isCoverDense_algSpec_of_le R Scheme.zariskiTopology_le_fppfTopology

/-- Relative spectra of commutative {lean}`R`-algebras form a dense subsite of schemes over
$`\operatorname{Spec} R` for the fppf topology. -/
instance isDenseSubsite_algSpec (R : Type u) [CommRing R] :
    (algSpec (CommRingCat.of R)).IsDenseSubsite (fppfTopology R)
      (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) := by
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  rw [fppfTopology_def]; infer_instance

section

variable (R : Type u) [CommRing R] (A : Type*) [Category* A]
  [((algSpec (CommRingCat.of R)).sheafPushforwardContinuous A
    (fppfTopology R) (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))).IsEquivalence]

/-- *Comparison lemma for the affine fppf site.* Sheaves valued in {lean}`A` on the affine fppf site
{lean}`(CommAlgCat R)ᵒᵖ` are equivalent to {lean}`A`-valued fppf sheaves on all schemes over
$`\operatorname{Spec} R` whenever pushforward along {name}`algSpec` is an equivalence (for instance
when {lean}`A` has limits of shape
$`\operatorname{StructuredArrow}(X, \operatorname{algSpec}(R)^{\mathrm{op}})` for all $`X`). -/
noncomputable def fppfSheafEquiv :
    Sheaf (fppfTopology R) A ≌
      Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) A :=
  Functor.IsDenseSubsite.sheafEquiv (fppfTopology R)
    (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) (algSpec (CommRingCat.of R)) A

/-- The inverse of {name}`fppfSheafEquiv` restricts an fppf sheaf on schemes over
$`\operatorname{Spec} R` to affine {lean}`R`-schemes along {name}`algSpec`. -/
@[simp] theorem fppfSheafEquiv_inverse :
    (fppfSheafEquiv R A).inverse =
      (algSpec (CommRingCat.of R)).sheafPushforwardContinuous A
        (fppfTopology R) (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) := (rfl)

/-- The underlying presheaf of a sheaf restricted along {lean}`(fppfSheafEquiv R A).inverse` is
precomposition with {lean}`(algSpec (CommRingCat.of R)).op`. -/
theorem fppfSheafEquiv_inverse_obj_obj
    (F : Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) A) :
    ((fppfSheafEquiv R A).inverse.obj F).obj = (algSpec (CommRingCat.of R)).op ⋙ F.obj := by
  rw [fppfSheafEquiv_inverse]; rfl

/-- On morphisms of affine {lean}`R`-schemes, the underlying presheaf of a sheaf restricted along
{lean}`(fppfSheafEquiv R A).inverse` applies {lean}`F.obj.map` to the image under
{lean}`(algSpec _).op`. -/
theorem fppfSheafEquiv_inverse_obj_obj_map
    (F : Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) A)
    {U V : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (φ : U ⟶ V) :
    ((fppfSheafEquiv R A).inverse.obj F).obj.map φ =
      eqToHom (Functor.congr_obj (fppfSheafEquiv_inverse_obj_obj R A F) U) ≫
        F.obj.map ((algSpec (CommRingCat.of R)).map φ.unop).op ≫
        eqToHom (Functor.congr_obj (fppfSheafEquiv_inverse_obj_obj R A F) V).symm :=
  Functor.congr_hom (fppfSheafEquiv_inverse_obj_obj R A F) φ

/-- On morphisms, {lean}`(fppfSheafEquiv R A).inverse` restricts the underlying natural
transformation by whiskering with {lean}`(algSpec (CommRingCat.of R)).op`. -/
theorem fppfSheafEquiv_inverse_map_hom
    {F G : Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) A} (f : F ⟶ G) :
    ((fppfSheafEquiv R A).inverse.map f).hom =
      eqToHom (fppfSheafEquiv_inverse_obj_obj R A F) ≫
        Functor.whiskerLeft (algSpec (CommRingCat.of R)).op f.hom ≫
        eqToHom (fppfSheafEquiv_inverse_obj_obj R A G).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Evaluating a restricted sheaf morphism {lean}`((fppfSheafEquiv R A).inverse.map f).hom` at an
affine {lean}`R`-scheme {lean}`U` agrees with {lean}`f.hom.app` at
{lean}`(algSpec (CommRingCat.of R)).obj U.unop`. -/
theorem fppfSheafEquiv_inverse_map_hom_app
    {F G : Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) A} (f : F ⟶ G)
    (U : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    ((fppfSheafEquiv R A).inverse.map f).hom.app U =
      eqToHom (Functor.congr_obj (fppfSheafEquiv_inverse_obj_obj R A F) U) ≫
        f.hom.app (Opposite.op ((algSpec (CommRingCat.of R)).obj U.unop)) ≫
        eqToHom (Functor.congr_obj (fppfSheafEquiv_inverse_obj_obj R A G) U).symm := by
  simp only [fppfSheafEquiv_inverse_map_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    eqToHom_app, Functor.comp_obj, Functor.op_obj]

end

/-- *A faithfully flat, finitely presented algebra map is an fppf cover.* If
$`\varphi : A \longrightarrow B` is faithfully flat and of finite presentation, then the sieve
generated by the corresponding morphism
$`\operatorname{Spec} B \longrightarrow \operatorname{Spec} A` covers $`\operatorname{Spec} A` in
the affine fppf topology. -/
theorem generate_singleton_op_mem_fppfTopology {R : Type u} [CommRing R]
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hflat : φ.hom.toRingHom.FaithfullyFlat)
    (hfp : φ.hom.toRingHom.FinitePresentation) :
    Sieve.generate (Presieve.singleton φ.op) ∈ fppfTopology R (Opposite.op A) := by
  let ψ := ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map φ.op).left
  obtain ⟨_, _⟩ : Flat ψ ∧ Surjective ψ := (flat_and_surjective_SpecMap_iff _).2 hflat
  have : LocallyOfFinitePresentation ψ :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 hfp
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  rw [fppfTopology_def, Functor.mem_inducedTopology_iff_of_isCoverDense,
    ← Presieve.ofArrows_pUnit.{0}, ← Sieve.ofArrows, Sieve.functorPushforward_ofArrows,
    GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Presieve.ofArrows_pUnit]
  exact ψ.singleton_mem_fppfPrecoverage

/-- The underlying scheme of {lean}`(algSpec R).obj X` is $`\operatorname{Spec}` of the algebra
underlying $`X`. -/
@[simp] theorem _root_.AlgebraicGeometry.algSpec_obj_left {R : CommRingCat.{u}}
    (X : (CommAlgCat.{u} R)ᵒᵖ) :
    ((algSpec R).obj X).left = Spec (CommRingCat.of X.unop) := (rfl)

/-- Composing {lean}`eqToHom (algSpec_obj_left (op A))` with the structure map
$`\operatorname{Spec} A \longrightarrow \operatorname{Spec} R` gives
{lean}`((algSpec R).obj (op A)).hom`. -/
@[reassoc (attr := simp)] theorem _root_.AlgebraicGeometry.eqToHom_algSpec_obj_left_comp_Spec_map
    {R : CommRingCat.{u}} (A : CommAlgCat.{u} R) :
    eqToHom (algSpec_obj_left (R := R) (Opposite.op A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      ((algSpec R).obj (Opposite.op A)).hom :=
  (congrArg (· ≫ _) (eqToHom_refl (Spec (CommRingCat.of A)) _)).trans (Category.id_comp _)

/-- *Scheme points lift along affine fppf covering sieves.* Given {lean}`S ∈ fppfTopology R (op A)`
and a point $`z_0 : \operatorname{Spec} A`, there exist an {lean}`R`-scheme $`(Z, hZ)`, a point
$`z : Z`, a morphism $`g : Z \longrightarrow \operatorname{Spec} A` sending $`z` to {lean}`z₀`, an
arrow $`\psi : B \longrightarrow op A` in {lean}`S`, and an {forward_lean}`Over (Spec R)` morphism
$`h_B : \operatorname{Over.mk}(hZ) \longrightarrow (\operatorname{algSpec} R).\operatorname{obj}(B)`
factoring $`g` through {forward_lean}`(algSpec R).map ψ`. -/
theorem exists_over_comp_left_eq_of_mem_fppfTopology {R : Type u} [CommRing R]
    {A : CommAlgCat.{u} R} {S : Sieve (Opposite.op A)}
    (hS : S ∈ fppfTopology R (Opposite.op A)) (z₀ : Spec (CommRingCat.of A)) :
    ∃ (Z : Scheme.{u}) (hZ : Z ⟶ Spec (CommRingCat.of R)) (z : Z)
      (g : Z ⟶ Spec (CommRingCat.of A)) (B : (CommAlgCat.{u} R)ᵒᵖ) (ψ : B ⟶ Opposite.op A)
      (hB : Over.mk hZ ⟶ (algSpec (CommRingCat.of R)).obj B),
      g z = z₀ ∧ S ψ ∧
        (hB ≫ (algSpec (CommRingCat.of R)).map ψ).left ≫
          eqToHom (algSpec_obj_left (R := CommRingCat.of R) (Opposite.op A)) = g := by
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  rw [fppfTopology_def, Functor.mem_inducedTopology_iff_of_isCoverDense,
    GrothendieckTopology.mem_over_iff] at hS
  have hleftA := algSpec_obj_left (R := CommRingCat.of R) (Opposite.op A)
  obtain ⟨Z, g, hgS, z, hgz⟩ :=
    Scheme.exists_mem_range_of_mem_fppfTopology hS (eqToHom hleftA.symm z₀)
  obtain ⟨B, ψ, hB, hψS, hfac⟩ := (Sieve.overEquiv_iff _ _).mp hgS
  refine ⟨Z, g ≫ ((algSpec (CommRingCat.of R)).obj (Opposite.op A)).hom, z,
    g ≫ eqToHom hleftA, B, ψ, hB, ?_, hψS, ?_⟩
  · rw [Scheme.Hom.comp_apply, hgz, ← Scheme.Hom.comp_apply, eqToHom_trans, eqToHom_refl]; rfl
  · rw [← congrArg Over.Hom.left hfac]; rfl

variable (R : Type u) [CommRing R]

/-- *The functor of points on the affine fppf site.* A scheme $`X` over $`\operatorname{Spec} R` is
sent to its fppf sheaf of points {name}`TauCeti.CommAlgCat.pointsSheaf` $`X`, and a morphism over
$`\operatorname{Spec} R` acts by postcomposition. It is the Yoneda embedding into fppf sheaves on
schemes over $`\operatorname{Spec} R`, followed by restriction to affine schemes.

The body is exposed so that the points of $`X` can be computed as morphisms into $`X`. -/
@[expose] noncomputable def pointsSheafFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ Sheaf (fppfTopology R) (Type (u + 1)) :=
  GrothendieckTopology.uliftYoneda.{u + 1} (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) ⋙
    (algSpec (CommRingCat.of R)).sheafPushforwardContinuous (Type (u + 1)) (fppfTopology R)
      (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))

variable {R}

/-- *The fppf sheaf of points of a scheme over $`\operatorname{Spec} R`.* An affine scheme
$`\operatorname{Spec} A` over $`\operatorname{Spec} R` is sent to the morphisms
$`\operatorname{Spec} A \longrightarrow X` over $`\operatorname{Spec} R`. The values are lifted to
{lean}`Type (u + 1)`, the universe of fppf quotient sheaves of affine groups, so that the two can be
compared. It is the value of {name}`pointsSheafFunctor` at {lean}`X`.

It is an abbreviation, so that morphisms into the points sheaf can be written as natural maps
into the underlying functor of points. -/
noncomputable abbrev pointsSheaf (X : Over (Spec (CommRingCat.of R))) :
    Sheaf (fppfTopology R) (Type (u + 1)) :=
  (pointsSheafFunctor R).obj X

/-- The points of a scheme {lean}`X` over $`\operatorname{Spec} R` with values in $`A` are its
morphisms from $`\operatorname{Spec} A` over $`\operatorname{Spec} R`. -/
theorem pointsSheaf_obj (X : Over (Spec (CommRingCat.of R))) :
    (pointsSheaf X).obj =
      ((algSpec (CommRingCat.of R)).op ⋙ yoneda.obj X) ⋙ uliftFunctor.{u + 1, u} := (rfl)

/-- Restricting the subcanonical {name}`uliftYoneda` sheaf of an {lean}`R`-scheme along
{name}`algSpec` gives {name}`pointsSheaf`. -/
@[simp] theorem sheafPushforwardContinuous_algSpec_obj_uliftYoneda
    (X : Over (Spec (CommRingCat.of R))) :
    (Functor.sheafPushforwardContinuous (C := (CommAlgCat.{u} R)ᵒᵖ)
        (algSpec (CommRingCat.of R)) (Type (u + 1))
        (fppfTopology R) (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))).obj
      ((Scheme.fppfTopology.over (Spec (CommRingCat.of R))).uliftYoneda.{u + 1}.obj X) =
      pointsSheaf X := (rfl)

/-- Restricting the subcanonical {name}`uliftYoneda` sheaf of an {lean}`R`-scheme along
{lean}`(fppfSheafEquiv R (Type (u + 1))).inverse` gives {name}`pointsSheaf`. -/
theorem fppfSheafEquiv_inverse_obj_uliftYoneda
    (X : Over (Spec (CommRingCat.of R))) :
    (fppfSheafEquiv R (Type (u + 1))).inverse.obj
        ((Scheme.fppfTopology.over (Spec (CommRingCat.of R))).uliftYoneda.{u + 1}.obj X) =
      pointsSheaf X := by
  rw [fppfSheafEquiv_inverse, sheafPushforwardContinuous_algSpec_obj_uliftYoneda]

/-- Changing the value algebra along {lean}`φ` restricts a point along the corresponding morphism of
affine schemes. -/
@[simp]
theorem pointsSheaf_obj_map (X : Over (Spec (CommRingCat.of R)))
    {A B : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (φ : A ⟶ B) (x : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :
    (pointsSheaf X).obj.map φ (ULift.up x) =
      ULift.up ((algSpec (CommRingCat.of R)).map φ.unop ≫ x) :=
  (rfl)

/-- A morphism of schemes over $`\operatorname{Spec} R` acts on points by postcomposition. -/
@[simp]
theorem pointsSheafFunctor_map_hom_app {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (x : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :
    ((pointsSheafFunctor R).map f).hom.app A (ULift.up x) = ULift.up (x ≫ f) :=
  (rfl)

variable (R)

/-- *Schemes are determined by their fppf sheaves of affine points.* The functor of points from
schemes over $`\operatorname{Spec} R` to fppf sheaves on affine {lean}`R`-schemes is fully faithful:
every morphism of fppf sheaves of points comes from a unique morphism of schemes over
$`\operatorname{Spec} R`. -/
noncomputable def fullyFaithfulPointsSheafFunctor : (pointsSheafFunctor R).FullyFaithful :=
  (GrothendieckTopology.fullyFaithfulUliftYoneda _).comp (Functor.FullyFaithful.ofFullyFaithful _)

instance : (pointsSheafFunctor R).Full := (fullyFaithfulPointsSheafFunctor R).full

instance : (pointsSheafFunctor R).Faithful := (fullyFaithfulPointsSheafFunctor R).faithful

variable {R} in
/-- Two morphisms of schemes over $`\operatorname{Spec} R` are equal when they agree on all affine
points, that is, after precomposition with every morphism $`\operatorname{Spec} A \longrightarrow W`
over $`\operatorname{Spec} R`. -/
theorem over_hom_ext_of_spec {W Y : Over (Spec (CommRingCat.of R))} {f₁ f₂ : W ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} R)
      (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ W), p ≫ f₁ = p ≫ f₂) :
    f₁ = f₂ := by
  apply (pointsSheafFunctor R).map_injective
  ext A ⟨p⟩
  exact congrArg ULift.up (h A.unop.unop p)

variable {R} in
/-- *Locally surjective maps of points come from surjective morphisms.* If a morphism of schemes
over $`\operatorname{Spec} R` induces an fppf locally surjective map of sheaves of points, then it
is surjective. -/
theorem surjective_of_isLocallySurjective_pointsSheafFunctor_map
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    [Sheaf.IsLocallySurjective ((pointsSheafFunctor R).map f)] : Surjective f.left := by
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  refine ⟨fun y ↦ ?_⟩
  -- The point `y` is the image of the closed point of its residue field `κ(y)`, so it suffices
  -- to lift the `κ(y)`-valued point of `Y` given by `Spec κ(y) ⟶ Y` to `X` after an fppf
  -- extension of `κ(y)`. First make `κ(y)` an `R`-algebra through the structure morphism of `Y`.
  let p := Y.left.fromSpecResidueField y
  let φ : CommRingCat.of R ⟶ Y.left.residueField y := Spec.preimage (p ≫ Y.hom)
  let _ : Algebra R (Y.left.residueField y) := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap R (Y.left.residueField y))) = p ≫ Y.hom :=
    Spec.map_preimage _
  let s : (pointsSheaf Y).obj.obj (op (op (CommAlgCat.of R (Y.left.residueField y)))) :=
    ULift.up (Over.homMk p hφ.symm)
  -- The point `s` lifts to `X` on an fppf cover of the residue field; take any member of the
  -- cover through some point.
  have hs := (GrothendieckTopology.mem_over_iff _ _).mp
    ((Functor.mem_inducedTopology_iff_of_isCoverDense (algSpec (CommRingCat.of R))
      (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) _).mp
        (Presheaf.imageSieve_mem (fppfTopology R) ((pointsSheafFunctor R).map f).hom s))
  obtain ⟨Z, g, hg, z, -⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hs
    (IsLocalRing.closedPoint (Y.left.residueField y))
  rw [Sieve.overEquiv_iff] at hg
  obtain ⟨B, ψ, h, ⟨⟨t⟩, ht⟩, -⟩ := hg
  rw [pointsSheafFunctor_map_hom_app, pointsSheaf_obj_map] at ht
  have ht' : t ≫ f = (algSpec (CommRingCat.of R)).map ψ ≫ Over.homMk p hφ.symm :=
    congrArg ULift.down ht
  refine ⟨t.left (h.left z), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ht', Over.comp_left, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _

variable {R} in
/-- *fppf covers induce locally surjective maps of points.* A flat, surjective morphism of schemes
over $`\operatorname{Spec} R` that is locally of finite presentation induces an fppf locally
surjective map of sheaves of points: every $`A`-valued point of the target lifts to the source after
an fppf cover of $`\operatorname{Spec} A`. This is the converse of
{name}`surjective_of_isLocallySurjective_pointsSheafFunctor_map` for flat morphisms locally of
finite presentation. -/
instance isLocallySurjective_pointsSheafFunctor_map_of_flat
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y) [Flat f.left]
    [LocallyOfFinitePresentation f.left] [Surjective f.left] :
    Sheaf.IsLocallySurjective ((pointsSheafFunctor R).map f) := by
  -- The single arrow `f` is an fppf cover of `Y`, so the induced map of represented sheaves on
  -- all schemes over `Spec R` is locally surjective; restrict it to affine schemes.
  have := (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff _).2
    (Sheaf.isLocallySurjective_uliftYoneda_map_of_mem.{u + 1}
      (Scheme.generate_singleton_mem_fppfTopology_over f))
  exact Presheaf.isLocallySurjective_whisker (fppfTopology R)
    (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) (algSpec (CommRingCat.of R)) _

variable {R}

/-- *The sheaf represented by an algebra is the sheaf of points of its spectrum.* On the affine fppf
site, the sheaf represented by an {lean}`R`-algebra {lean}`B` sends $`A` to the algebra maps
$`B \longrightarrow A`, and the sheaf of points of $`\operatorname{Spec} B` sends $`A` to the
morphisms $`\operatorname{Spec} A \longrightarrow \operatorname{Spec} B` over
$`\operatorname{Spec} R`. The relative spectrum functor identifies the two. -/
noncomputable def uliftYonedaIsoPointsSheaf (B : CommAlgCat.{u} R) :
    (fppfTopology R).uliftYoneda.{u + 1}.obj (op B) ≅
      pointsSheaf ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R))) :=
  -- Mathlib's `Functor.FullyFaithful.homNatIso` is this comparison with values in `Type u`; the
  -- sheaves here take values in `Type (u + 1)`, so the components are assembled directly.
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun _ ↦ Equiv.toIso <| Equiv.ulift.trans <|
      (algSpec.fullyFaithful (R := CommRingCat.of R)).homEquiv.trans Equiv.ulift.symm)
    (fun _ ↦ by
      ext ⟨_⟩
      exact congrArg ULift.up ((algSpec (CommRingCat.of R)).map_comp _ _))

/-- The comparison {name}`uliftYonedaIsoPointsSheaf` sends an algebra map to the morphism of
relative spectra it induces. -/
@[simp]
theorem uliftYonedaIsoPointsSheaf_hom_hom_app_apply (B : CommAlgCat.{u} R)
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (f : A.unop ⟶ op B) :
    dsimp% (uliftYonedaIsoPointsSheaf B).hom.hom.app A (ULift.up f) =
      ULift.up ((algSpec (CommRingCat.of R)).map f) :=
  (rfl)

/-- The inverse of {name}`uliftYonedaIsoPointsSheaf` sends a morphism
$`\operatorname{Spec} A \longrightarrow \operatorname{Spec} B` over $`\operatorname{Spec} R` to the
algebra map inducing it. -/
@[simp]
theorem uliftYonedaIsoPointsSheaf_inv_hom_app_apply (B : CommAlgCat.{u} R)
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (p : (algSpec (CommRingCat.of R)).obj A.unop ⟶
      (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R))) :
    dsimp% (uliftYonedaIsoPointsSheaf B).inv.hom.app A (ULift.up p) =
      ULift.up ((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage p) :=
  (rfl)

end CommAlgCat

end TauCeti

namespace AlgHom

open TauCeti

universe u

/-- *Points lift fppf locally along a faithfully flat, finitely presented algebra map.* If
{lean}`f : B →ₐ[R] K` is faithfully flat and of finite presentation, then every {lean}`A`-valued
point {lean}`y` of $`\operatorname{Spec} B` lifts to a point of $`\operatorname{Spec} K` after the
faithfully flat, finitely presented base change $`A \longrightarrow A \otimes_{B} K`. -/
theorem exists_faithfullyFlat_lift {R B : Type*} {K : Type u} [CommRing R] [CommRing B] [CommRing K]
    [Algebra R B] [Algebra R K] (f : B →ₐ[R] K) (hflat : f.toRingHom.FaithfullyFlat)
    (hfp : f.toRingHom.FinitePresentation) {A : CommAlgCat.{u} R} (y : B →ₐ[R] A) :
    ∃ (A' : CommAlgCat.{u} R) (φ : A ⟶ A') (z : K →ₐ[R] A'),
      φ.hom.toRingHom.FaithfullyFlat ∧ φ.hom.toRingHom.FinitePresentation ∧
        z.comp f = φ.hom.comp y := by
  let _ : Algebra B A := y.toRingHom.toAlgebra
  let _ : Algebra B K := f.toRingHom.toAlgebra
  have : Module.FaithfullyFlat B K := hflat
  have : Algebra.FinitePresentation B K := hfp
  let _ : Algebra R (A ⊗[B] K) :=
    ((algebraMap A (A ⊗[B] K)).comp (algebraMap R A)).toAlgebra
  -- The pushout square `B ⟶ A ⟶ A ⊗[B] K ⟵ K ⟵ B`, evaluated at `b`.
  have hsq (b : B) : (1 : A) ⊗ₜ[B] f b = y b ⊗ₜ[B] (1 : K) :=
    (RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := B) (A := A) (B := K)) b).symm
  let φ : A →ₐ[R] A ⊗[B] K :=
    { Algebra.TensorProduct.includeLeftRingHom with commutes' := fun _ ↦ rfl }
  let z : K →ₐ[R] A ⊗[B] K :=
    { Algebra.TensorProduct.includeRight.toRingHom with
      commutes' := fun r ↦ by
        -- Unfold `includeRight` and the `R`-algebra structure on `A ⊗[B] K`, which was defined
        -- through `includeLeft`, to their values on pure tensors.
        change (1 : A) ⊗ₜ[B] algebraMap R K r = algebraMap R A r ⊗ₜ[B] (1 : K)
        rw [← f.commutes r, hsq, AlgHom.commutes] }
  refine ⟨CommAlgCat.of R (A ⊗[B] K), CommAlgCat.ofHom φ, z, ?_, ?_, ?_⟩
  · exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  · exact RingHom.finitePresentation_algebraMap.2 inferInstance
  · exact AlgHom.ext hsq

end AlgHom
