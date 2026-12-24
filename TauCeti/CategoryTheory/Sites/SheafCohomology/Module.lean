/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Abelian
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Free sheaves of modules on objects of a site and relative $`\operatorname{Ext}`

Let $`R` be a commutative ring and $`(C, J)` a site. For an object $`U` of $`C`, the free sheaf of
$`R`-modules $`R_U` is the sheafification of the presheaf $`W \mapsto R[\operatorname{Hom}(W, U)]`,
the free $`R`-module on the representable presheaf. It corepresents the sections over $`U`:
morphisms $`R_U \longrightarrow F` to a sheaf of $`R`-modules are $`R`-linearly the sections
$`F(U)`, naturally in $`U` and in $`F`.

For a morphism $`i : U \longrightarrow V` the _relative free sheaf_ $`R_{V,U}` is the cokernel of
$`R_U \longrightarrow R_V`. Morphisms $`R_{V,U} \longrightarrow F` are the sections of $`F` over
$`V` whose restriction along $`i` vanishes, and when $`i` is a monomorphism
$`0 \longrightarrow R_U \longrightarrow R_V \longrightarrow R_{V,U} \longrightarrow 0` is short
exact. Thus the $`R`-modules $`\operatorname{Ext}^n(R_{V,U}, F)` are the relative cohomology of $`F`
with coefficients in sheaves of $`R`-modules, whose degree-zero part is the module of sections over
$`V` restricting to zero along $`i`.

These are the $`R`-linear counterparts of the free abelian sheaves
{name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda")}`TauCeti.CategoryTheory.freeYonedaSheafFunctor`
and of the relative free abelian sheaves
{name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.Relative")}`TauCeti.CategoryTheory.relativeFreeYonedaSheaf`.
On the site of open subsets of a topological space, with $`i` the inclusion
$`W \setminus S \longrightarrow W` for a closed subset $`S`, they give cohomology with supports in
$`S` for sheaves of $`R`-modules; this is developed in
{module -checked}`TauCeti.Topology.Sheaves.SupportedCohomology.Module`.

## Main declarations

* {forward}`TauCeti.CategoryTheory.freeModuleYonedaSheafFunctor` applied to $`J` and $`R`: the
  functor $`U \mapsto R_U`;
* {forward}`TauCeti.CategoryTheory.freeModuleYonedaSheafSectionsEquiv`: the $`R`-linear equivalence
  $`(R_U \longrightarrow F) \simeq_{R} F(U)`, natural in $`F`
  ({forward (full := TauCeti.CategoryTheory.freeModuleYonedaSheafSectionsEquiv_naturality_right)}`freeModuleYonedaSheafSectionsEquiv_naturality_right`)
  and in $`U`
  ({forward (full := TauCeti.CategoryTheory.freeModuleYonedaSheafSectionsEquiv_naturality_left)}`freeModuleYonedaSheafSectionsEquiv_naturality_left`);
* {forward}`TauCeti.CategoryTheory.mono_freeModuleYonedaSheafFunctor_map`: a monomorphism of the
  site induces a monomorphism of free module sheaves;
* {forward}`TauCeti.CategoryTheory.relativeFreeModuleYonedaSheaf` applied to $`J`, $`R` and $`i`:
  the relative free sheaf $`R_{V,U}`, with
  {forward (full := TauCeti.CategoryTheory.relativeFreeModuleYonedaSheafHomEquiv)}`relativeFreeModuleYonedaSheafHomEquiv`,
  the $`R`-linear equivalence between morphisms $`R_{V,U} \longrightarrow F` and sections of $`F`
  over $`V` restricting to zero along $`i`;
* {forward}`TauCeti.CategoryTheory.relativeFreeModuleYonedaSequence_shortExact`: the sequence
  $`0 \longrightarrow R_U \longrightarrow R_V \longrightarrow R_{V,U} \longrightarrow 0` is short
  exact for a monomorphism $`i`;
* {forward}`TauCeti.CategoryTheory.relativeFreeModuleYonedaSheafMap`: the map
  $`R_{V',U'} \longrightarrow R_{V,U}` induced by a commutative square, and
  {forward}`TauCeti.CategoryTheory.isIso_relativeFreeModuleYonedaSheafMap_iff`, its Yoneda criterion
  for being an isomorphism in terms of sections restricting to zero;
* {forward}`TauCeti.CategoryTheory.relativeFreeModuleYonedaExtZeroEquiv`: the $`R`-linear
  identification of $`\operatorname{Ext}^0(R_{V,U}, F)` with the sections of $`F` over $`V`
  restricting to zero along $`i`.

## Implementation notes

$`R_U` is built from Mathlib's free-forgetful adjunction {name}`ModuleCat.adj` applied to $`R` and
the sheafification adjunction, exactly as the free abelian sheaf is built from
{name (scope := "Mathlib.Algebra.Category.Grp.Adjunctions")}`AddCommGrpCat.adj`. Mathlib's
{name (scope := "Mathlib.CategoryTheory.Generator.Sheaf")}`CategoryTheory.Sheaf.freeYoneda`, taken
at $`U` with $`R` as a module over itself (via {name}`ModuleCat.of`), is isomorphic to $`R_U`, but
it is neither
functorial in $`U` nor equipped with the $`R`-linear universal property, both of which the relative
construction uses.

## References

* A. Grothendieck, _Local cohomology_, Lecture Notes in Mathematics 41, §1.
* M. Kashiwara and P. Schapira, _Sheaves on Manifolds_, §2.6.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Type v) [CommRing R]
  [HasSheafify J (ModuleCat.{v} R)]

noncomputable section

/-- The free sheaf of {lean}`R`-modules $`R_U` on an object $`U` of the site: the sheafification of
the free {lean}`R`-module presheaf on $`\operatorname{yoneda}(U)`, functorial in $`U`. -/
def freeModuleYonedaSheafFunctor : C ⥤ Sheaf J (ModuleCat.{v} R) :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R) ⋙
    presheafToSheaf J (ModuleCat.{v} R)

/-- Morphisms from the free sheaf of {lean}`R`-modules on {lean}`U` to a sheaf of {lean}`R`-modules
{lean}`F` are {lean}`R`-linearly equivalent to the sections of {lean}`F` over {lean}`U`. -/
def freeModuleYonedaSheafSectionsEquiv (U : C) (F : Sheaf J (ModuleCat.{v} R)) :
    ((freeModuleYonedaSheafFunctor J R).obj U ⟶ F) ≃ₗ[R] F.obj.obj (op U) where
  toEquiv := ((sheafificationAdjunction J (ModuleCat.{v} R)).homEquiv _ _).trans <|
    ((Adjunction.whiskerRight Cᵒᵖ (ModuleCat.adj R)).homEquiv _ _).trans yonedaEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def freeModuleYonedaSheafSectionsFormula (U : C) (F : Sheaf J (ModuleCat.{v} R))
    (f : (freeModuleYonedaSheafFunctor J R).obj U ⟶ F) : F.obj.obj (op U) :=
  yonedaEquiv
    ((Adjunction.whiskerRight Cᵒᵖ (ModuleCat.adj R)).homEquiv _ _
      ((sheafificationAdjunction J (ModuleCat.{v} R)).homEquiv _ _ f))

private lemma freeModuleYonedaSheafSectionsEquiv_apply (U : C) (F : Sheaf J (ModuleCat.{v} R))
    (f : (freeModuleYonedaSheafFunctor J R).obj U ⟶ F) :
    freeModuleYonedaSheafSectionsEquiv J R U F f = freeModuleYonedaSheafSectionsFormula J R U F f :=
  (rfl)

/-- The equivalence {name}`freeModuleYonedaSheafSectionsEquiv` is natural in the coefficient sheaf.
-/
@[simp]
lemma freeModuleYonedaSheafSectionsEquiv_naturality_right {U : C}
    {F G : Sheaf J (ModuleCat.{v} R)} (f : (freeModuleYonedaSheafFunctor J R).obj U ⟶ F)
    (g : F ⟶ G) :
    freeModuleYonedaSheafSectionsEquiv J R U G (f ≫ g) =
      g.hom.app (op U) (freeModuleYonedaSheafSectionsEquiv J R U F f) := by
  rw [freeModuleYonedaSheafSectionsEquiv_apply, freeModuleYonedaSheafSectionsEquiv_apply]
  dsimp only [freeModuleYonedaSheafSectionsFormula, freeModuleYonedaSheafFunctor,
    Functor.comp_obj] at f ⊢
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    yonedaEquiv_comp]
  rfl

/-- The equivalence {name}`freeModuleYonedaSheafSectionsEquiv` is natural in the object of the site:
precomposing with the map induced by $`i : U \longrightarrow V` is restricting sections along
{lean}`i`. -/
lemma freeModuleYonedaSheafSectionsEquiv_naturality_left {U V : C} (i : U ⟶ V)
    (F : Sheaf J (ModuleCat.{v} R)) (f : (freeModuleYonedaSheafFunctor J R).obj V ⟶ F) :
    freeModuleYonedaSheafSectionsEquiv J R U F ((freeModuleYonedaSheafFunctor J R).map i ≫ f) =
      F.obj.map i.op (freeModuleYonedaSheafSectionsEquiv J R V F f) := by
  rw [freeModuleYonedaSheafSectionsEquiv_apply, freeModuleYonedaSheafSectionsEquiv_apply]
  dsimp only [freeModuleYonedaSheafSectionsFormula, freeModuleYonedaSheafFunctor,
    Functor.comp_obj, Functor.comp_map] at f ⊢
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ _).symm

/-- A monomorphism of site objects induces a monomorphism between the corresponding free sheaves of
{lean}`R`-modules. -/
instance mono_freeModuleYonedaSheafFunctor_map {U V : C} (i : U ⟶ V) [Mono i] :
    Mono ((freeModuleYonedaSheafFunctor J R).map i) := by
  dsimp only [freeModuleYonedaSheafFunctor, Functor.comp_map]
  let φ := ((Functor.whiskeringRight Cᵒᵖ (Type v) (ModuleCat.{v} R)).obj
      (ModuleCat.free R)).map (yoneda.map i)
  -- each component of `φ` is `Finsupp.mapDomain` along the injective postcomposition with `i`
  have (W : Cᵒᵖ) : Mono (φ.app W) := (ModuleCat.mono_iff_injective _).2 <|
    Finsupp.mapDomain_injective fun _ _ h ↦ (cancel_mono i).1 h
  have : Mono φ := NatTrans.mono_of_mono_app φ
  exact Functor.map_mono _ φ

/-! ### The relative free sheaf -/

/-- The free sheaf of {lean}`R`-modules on {lean}`V` relative to {lean}`U`: the cokernel of the map
$`R_U \longrightarrow R_V` induced by $`i : U \longrightarrow V`. -/
abbrev relativeFreeModuleYonedaSheaf {U V : C} (i : U ⟶ V) : Sheaf J (ModuleCat.{v} R) :=
  cokernel ((freeModuleYonedaSheafFunctor J R).map i)

/-- Morphisms from the relative free sheaf of $`i : U \longrightarrow V` to a sheaf of
{lean}`R`-modules {lean}`F` are {lean}`R`-linearly equivalent to the sections of {lean}`F` over
{lean}`V` whose restriction along {lean}`i` vanishes. -/
def relativeFreeModuleYonedaSheafHomEquiv {U V : C} (i : U ⟶ V) (F : Sheaf J (ModuleCat.{v} R)) :
    (relativeFreeModuleYonedaSheaf J R i ⟶ F) ≃ₗ[R] LinearMap.ker (F.obj.map i.op).hom where
  toFun g := ⟨freeModuleYonedaSheafSectionsEquiv J R V F (cokernel.π _ ≫ g), by
    rw [LinearMap.mem_ker, ModuleCat.Hom.hom, ← freeModuleYonedaSheafSectionsEquiv_naturality_left,
      cokernel.condition_assoc, zero_comp, map_zero]⟩
  invFun s := cokernel.desc _ ((freeModuleYonedaSheafSectionsEquiv J R V F).symm s) <| by
    apply (freeModuleYonedaSheafSectionsEquiv J R U F).injective
    rw [freeModuleYonedaSheafSectionsEquiv_naturality_left, LinearEquiv.apply_symm_apply,
      map_zero]
    exact s.property
  left_inv g := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    exact (cokernel.π_desc _ _ _).trans (LinearEquiv.symm_apply_apply _ _)
  right_inv s := by
    apply Subtype.ext
    simp
  map_add' g h := by
    apply Subtype.ext
    simp
  map_smul' r g := by
    apply Subtype.ext
    simp

@[simp]
lemma coe_relativeFreeModuleYonedaSheafHomEquiv_apply {U V : C} (i : U ⟶ V)
    (F : Sheaf J (ModuleCat.{v} R)) (g : relativeFreeModuleYonedaSheaf J R i ⟶ F) :
    (relativeFreeModuleYonedaSheafHomEquiv J R i F g : F.obj.obj (op V)) =
      freeModuleYonedaSheafSectionsEquiv J R V F (cokernel.π _ ≫ g) :=
  (rfl)

@[simp]
lemma cokernel_π_comp_relativeFreeModuleYonedaSheafHomEquiv_symm_apply {U V : C} (i : U ⟶ V)
    (F : Sheaf J (ModuleCat.{v} R)) (s : LinearMap.ker (F.obj.map i.op).hom) :
    cokernel.π _ ≫ (relativeFreeModuleYonedaSheafHomEquiv J R i F).symm s =
      (freeModuleYonedaSheafSectionsEquiv J R V F).symm s :=
  cokernel.π_desc _ _ _

/-- The equivalence {name}`relativeFreeModuleYonedaSheafHomEquiv` is natural in the coefficient
sheaf. -/
lemma relativeFreeModuleYonedaSheafHomEquiv_naturality_right {U V : C} (i : U ⟶ V)
    {F G : Sheaf J (ModuleCat.{v} R)} (g : relativeFreeModuleYonedaSheaf J R i ⟶ F) (f : F ⟶ G) :
    (relativeFreeModuleYonedaSheafHomEquiv J R i G (g ≫ f) : G.obj.obj (op V)) =
      f.hom.app (op V) (relativeFreeModuleYonedaSheafHomEquiv J R i F g) := by
  simp

/-- The sequence $`R_U \longrightarrow R_V \longrightarrow R_{V,U}` of free sheaves of
{lean}`R`-modules attached to $`i : U \longrightarrow V`. -/
abbrev relativeFreeModuleYonedaSequence {U V : C} (i : U ⟶ V) :
    ShortComplex (Sheaf J (ModuleCat.{v} R)) :=
  ShortComplex.cokernelSequence ((freeModuleYonedaSheafFunctor J R).map i)

/-- For a monomorphism $`i : U \longrightarrow V`, the sequence
$`0 \longrightarrow R_U \longrightarrow R_V \longrightarrow R_{V,U} \longrightarrow 0` is short
exact. -/
lemma relativeFreeModuleYonedaSequence_shortExact {U V : C} (i : U ⟶ V) [Mono i] :
    (relativeFreeModuleYonedaSequence J R i).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := inferInstanceAs (Mono ((freeModuleYonedaSheafFunctor J R).map i))

/-- If {lean}`i` is an isomorphism, the relative free sheaf of {lean}`i` is zero. -/
lemma isZero_relativeFreeModuleYonedaSheaf {U V : C} (i : U ⟶ V) [IsIso i] :
    IsZero (relativeFreeModuleYonedaSheaf J R i) :=
  isZero_cokernel_of_epi _

section map

variable {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V)
  (w : i' ≫ b = a ≫ i)

/-- The map of relative free sheaves $`R_{V',U'} \longrightarrow R_{V,U}` induced by a commutative
square $`i' \gg b = a \gg i` from $`i' : U' \longrightarrow V'` to $`i : U \longrightarrow V`. -/
def relativeFreeModuleYonedaSheafMap :
    relativeFreeModuleYonedaSheaf J R i' ⟶ relativeFreeModuleYonedaSheaf J R i :=
  cokernel.map _ _ ((freeModuleYonedaSheafFunctor J R).map a)
    ((freeModuleYonedaSheafFunctor J R).map b) (by rw [← Functor.map_comp, ← Functor.map_comp, w])

@[reassoc (attr := simp)]
lemma cokernel_π_relativeFreeModuleYonedaSheafMap :
    cokernel.π _ ≫ relativeFreeModuleYonedaSheafMap J R i' i a b w =
      (freeModuleYonedaSheafFunctor J R).map b ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

@[simp]
lemma relativeFreeModuleYonedaSheafMap_id :
    relativeFreeModuleYonedaSheafMap J R i i (𝟙 U) (𝟙 V) (by simp) = 𝟙 _ :=
  (cancel_epi (cokernel.π _)).1 (by simp)

lemma relativeFreeModuleYonedaSheafMap_comp {U'' V'' : C} (i'' : U'' ⟶ V'') (a' : U'' ⟶ U')
    (b' : V'' ⟶ V') (w' : i'' ≫ b' = a' ≫ i') :
    relativeFreeModuleYonedaSheafMap J R i'' i' a' b' w' ≫
        relativeFreeModuleYonedaSheafMap J R i' i a b w =
      relativeFreeModuleYonedaSheafMap J R i'' i (a' ≫ a) (b' ≫ b)
        (by rw [reassoc_of% w', w, Category.assoc]) :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- Under {name}`relativeFreeModuleYonedaSheafHomEquiv`, precomposition with
{name}`relativeFreeModuleYonedaSheafMap` is the restriction of sections along {lean}`b`. -/
lemma coe_relativeFreeModuleYonedaSheafHomEquiv_map_comp (F : Sheaf J (ModuleCat.{v} R))
    (g : relativeFreeModuleYonedaSheaf J R i ⟶ F) :
    (relativeFreeModuleYonedaSheafHomEquiv J R i' F
        (relativeFreeModuleYonedaSheafMap J R i' i a b w ≫ g) : F.obj.obj (op V')) =
      F.obj.map b.op (relativeFreeModuleYonedaSheafHomEquiv J R i F g) := by
  rw [coe_relativeFreeModuleYonedaSheafHomEquiv_apply,
    coe_relativeFreeModuleYonedaSheafHomEquiv_apply,
    cokernel_π_relativeFreeModuleYonedaSheafMap_assoc,
    freeModuleYonedaSheafSectionsEquiv_naturality_left]

/-- The map of relative free sheaves induced by a commutative square is an isomorphism if and only
if, for every sheaf of {lean}`R`-modules $`F`, restriction along {lean}`b` is a bijection from the
sections over {lean}`V` vanishing along {lean}`i` to the sections over {lean}`V'` vanishing along
{lean}`i'`. -/
theorem isIso_relativeFreeModuleYonedaSheafMap_iff :
    IsIso (relativeFreeModuleYonedaSheafMap J R i' i a b w) ↔
      ∀ (F : Sheaf J (ModuleCat.{v} R)) (s : F.obj.obj (op V')),
        s ∈ LinearMap.ker (F.obj.map i'.op).hom →
          ∃! t : F.obj.obj (op V),
            t ∈ LinearMap.ker (F.obj.map i.op).hom ∧ F.obj.map b.op t = s :=
  isIso_iff_existsUnique_of_homEquiv _ (fun F ↦ F.obj.map b.op)
    (fun F ↦ (relativeFreeModuleYonedaSheafHomEquiv J R i F).toEquiv)
    (fun F ↦ (relativeFreeModuleYonedaSheafHomEquiv J R i' F).toEquiv)
    (coe_relativeFreeModuleYonedaSheafHomEquiv_map_comp J R i' i a b w)

end map

/-! ### Relative {name}`Ext` in degree zero -/

variable [HasExt.{w} (Sheaf J (ModuleCat.{v} R))]

/-- The degree-zero relative cohomology $`\operatorname{Ext}^0(R_{V,U}, F)` is {lean}`R`-linearly
the module of sections of {lean}`F` over {lean}`V` whose restriction along {lean}`i` vanishes. -/
def relativeFreeModuleYonedaExtZeroEquiv {U V : C} (i : U ⟶ V) (F : Sheaf J (ModuleCat.{v} R)) :
    Ext.{w} (relativeFreeModuleYonedaSheaf J R i) F 0 ≃ₗ[R]
      LinearMap.ker (F.obj.map i.op).hom :=
  Ext.linearEquiv₀.trans (relativeFreeModuleYonedaSheafHomEquiv J R i F)

@[simp]
lemma coe_relativeFreeModuleYonedaExtZeroEquiv_apply {U V : C} (i : U ⟶ V)
    (F : Sheaf J (ModuleCat.{v} R)) (x : Ext.{w} (relativeFreeModuleYonedaSheaf J R i) F 0) :
    (relativeFreeModuleYonedaExtZeroEquiv J R i F x : F.obj.obj (op V)) =
      freeModuleYonedaSheafSectionsEquiv J R V F (cokernel.π _ ≫ Ext.addEquiv₀ x) :=
  (rfl)

/-- The equivalence {name}`relativeFreeModuleYonedaExtZeroEquiv` is natural in the coefficient
sheaf. -/
lemma coe_relativeFreeModuleYonedaExtZeroEquiv_comp_mk₀ {U V : C} (i : U ⟶ V)
    {F G : Sheaf J (ModuleCat.{v} R)} (x : Ext.{w} (relativeFreeModuleYonedaSheaf J R i) F 0)
    (f : F ⟶ G) :
    (relativeFreeModuleYonedaExtZeroEquiv J R i G (x.comp (Ext.mk₀ f) (add_zero 0)) :
        G.obj.obj (op V)) =
      f.hom.app (op V) (relativeFreeModuleYonedaExtZeroEquiv J R i F x) := by
  rw [coe_relativeFreeModuleYonedaExtZeroEquiv_apply,
    coe_relativeFreeModuleYonedaExtZeroEquiv_apply, TauCeti.ext_addEquiv₀_comp_mk₀,
    ← Category.assoc, freeModuleYonedaSheafSectionsEquiv_naturality_right]

/-- Under {name}`relativeFreeModuleYonedaExtZeroEquiv`, precomposition with the map of relative free
sheaves induced by a commutative square $`i' \gg b = a \gg i` is the restriction of sections
along {lean}`b`. -/
lemma coe_relativeFreeModuleYonedaExtZeroEquiv_mk₀_comp {U' V' U V : C} (i' : U' ⟶ V')
    (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) (F : Sheaf J (ModuleCat.{v} R))
    (x : Ext.{w} (relativeFreeModuleYonedaSheaf J R i) F 0) :
    (relativeFreeModuleYonedaExtZeroEquiv J R i' F
        ((Ext.mk₀ (relativeFreeModuleYonedaSheafMap J R i' i a b w)).comp x (zero_add 0)) :
        F.obj.obj (op V')) =
      F.obj.map b.op (relativeFreeModuleYonedaExtZeroEquiv J R i F x) := by
  rw [coe_relativeFreeModuleYonedaExtZeroEquiv_apply, TauCeti.ext_addEquiv₀_mk₀_comp,
    ← coe_relativeFreeModuleYonedaSheafHomEquiv_apply,
    coe_relativeFreeModuleYonedaSheafHomEquiv_map_comp]
  rfl

end

end CategoryTheory

end TauCeti
