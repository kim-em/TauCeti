/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Biproducts of homological complexes and their homology

Homological complexes over a category with finite biproducts have finite biproducts
({forward}`HomologicalComplex.instHasFiniteBiproducts`), computed degreewise since evaluation
preserves limits. Homology commutes with binary biproducts:
$`H_i(A \boxplus B) \cong H_i(A) \boxplus H_i(B)` ({forward}`HomologicalComplex.homologyBiprodIso`).
Hence a biproduct $`A \boxplus B` of homological complexes is exact in a degree, or acyclic, exactly
when both of its summands are, and the maps induced on homology by morphisms into and out of
$`A \boxplus B` can be read off from their components.

## Main results

* {forward}`HomologicalComplex.exactAt_biprod_iff`,
  {forward}`HomologicalComplex.acyclic_biprod_iff`: $`A \boxplus B` is exact in a degree, or
  acyclic, if and only if $`A` and $`B` both are.
* {forward}`HomologicalComplex.mono_biprod_lift_homologyMap_iff`,
  {forward}`HomologicalComplex.epi_biprod_desc_homologyMap_iff`: the map
  $`H_i(X) \to H_i(A) \boxplus H_i(B)` induced by $`(f_1, f_2)` is mono, and the map
  $`H_i(A) \boxplus H_i(B) \to H_i(Z)` induced by $`g_1 + g_2` is epi, exactly when the map induced
  on $`H_i(A \boxplus B)` is.
* {forward}`HomologicalComplex.quasiIso_biprod_map`,
  {forward}`HomologicalComplex.quasiIso_biprod_map_iff`: {name}`CategoryTheory.Limits.biprod.map`
  applied to g₁ and g₂ is a quasi-isomorphism if and only if $`g_1` and $`g_2` both are.
* {forward}`HomologicalComplex.quasiIso_of_isColimit_cofan`: a map of finite coproducts which
  restricts to quasi-isomorphisms on the summands is a quasi-isomorphism.
-/

public section

open CategoryTheory Limits

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

namespace HomologicalComplex

/-- Homological complexes over a category with finite biproducts have finite biproducts. -/
instance instHasFiniteBiproducts {C ι : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {c : ComplexShape ι} : HasFiniteBiproducts (HomologicalComplex C c) :=
  have : HasFiniteProducts (HomologicalComplex C c) := ⟨fun _ => inferInstance⟩
  HasFiniteBiproducts.of_hasFiniteProducts

variable {C ι : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [CategoryWithHomology C] {c : ComplexShape ι} (A B : HomologicalComplex C c)

/-- The binary biproduct {lean}`A ⊞ B` is exact in degree {lean}`i` if and only if {lean}`A` and
{lean}`B` both are. -/
@[simp]
lemma exactAt_biprod_iff (i : ι) : (A ⊞ B).ExactAt i ↔ A.ExactAt i ∧ B.ExactAt i := by
  rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology, exactAt_iff_isZero_homology,
    ← biprod_isZero_iff]
  exact ((homologyFunctor C c i).mapBiprod A B).isZero_iff

/-- The binary biproduct {lean}`A ⊞ B` is acyclic if and only if {lean}`A` and {lean}`B` both are.
-/
@[simp]
lemma acyclic_biprod_iff : (A ⊞ B).Acyclic ↔ A.Acyclic ∧ B.Acyclic := by
  simp only [Acyclic, exactAt_biprod_iff, forall_and]

/-- Homology commutes with the binary biproduct {lean}`A ⊞ B`. -/
noncomputable abbrev homologyBiprodIso (i : ι) :
    (A ⊞ B).homology i ≅ A.homology i ⊞ B.homology i :=
  (homologyFunctor C c i).mapBiprod A B

section

variable {A B} {X Z : HomologicalComplex C c} {f₁ : X ⟶ A} {f₂ : X ⟶ B} {g₁ : A ⟶ Z}
  {g₂ : B ⟶ Z}

/-- The maps induced on homology by the components of $`X \to A \boxplus B \to Z` compose to zero.
-/
@[reassoc]
lemma biprod_lift_homologyMap_comp_desc_homologyMap
    (w : biprod.lift f₁ f₂ ≫ biprod.desc g₁ g₂ = 0) (i : ι) :
    biprod.lift (homologyMap f₁ i) (homologyMap f₂ i) ≫
      biprod.desc (homologyMap g₁ i) (homologyMap g₂ i) = 0 := by
  rw [biprod.lift_desc, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add,
    ← biprod.lift_desc, w, homologyMap_zero]

/-- Under $`H_i(A \boxplus B) \cong H_i(A) \boxplus H_i(B)`, the map induced by
{lean}`biprod.lift f₁ f₂` becomes the lift of the maps induced by {lean}`f₁` and {lean}`f₂`. -/
lemma homologyMap_biprod_lift_comp_homologyBiprodIso_hom (i : ι) :
    homologyMap (biprod.lift f₁ f₂) i ≫ (homologyBiprodIso A B i).hom =
      biprod.lift (homologyMap f₁ i) (homologyMap f₂ i) :=
  biprod.map_lift_mapBiprod (homologyFunctor C c i) _ _ _ _

/-- Under $`H_i(A \boxplus B) \cong H_i(A) \boxplus H_i(B)`, the map induced by
{lean}`biprod.desc g₁ g₂` becomes the descent of the maps induced by {lean}`g₁` and {lean}`g₂`. -/
@[reassoc]
lemma homologyBiprodIso_hom_comp_biprod_desc_homologyMap (i : ι) :
    (homologyBiprodIso A B i).hom ≫
        biprod.desc (homologyMap g₁ i) (homologyMap g₂ i) =
      homologyMap (biprod.desc g₁ g₂) i :=
  biprod.mapBiprod_hom_desc (homologyFunctor C c i) _ _ _ _

/-- The map $`H_i(X) \to H_i(A) \boxplus H_i(B)` induced by $`(f_1, f_2)` is a monomorphism if and
only if the map induced by {lean}`biprod.lift f₁ f₂` is. -/
lemma mono_biprod_lift_homologyMap_iff (i : ι) :
    Mono (biprod.lift (homologyMap f₁ i) (homologyMap f₂ i)) ↔
      Mono (homologyMap (biprod.lift f₁ f₂) i) := by
  rw [← homologyMap_biprod_lift_comp_homologyBiprodIso_hom, mono_comp_iff_of_mono]

/-- The map $`H_i(A) \boxplus H_i(B) \to H_i(Z)` induced by $`g_1 + g_2` is an epimorphism if and
only if the map induced by {lean}`biprod.desc g₁ g₂` is. -/
lemma epi_biprod_desc_homologyMap_iff (i : ι) :
    Epi (biprod.desc (homologyMap g₁ i) (homologyMap g₂ i)) ↔
      Epi (homologyMap (biprod.desc g₁ g₂) i) := by
  rw [← homologyBiprodIso_hom_comp_biprod_desc_homologyMap, epi_comp_iff_of_epi]

/-- Under $`H_i(A \boxplus B) \cong H_i(A) \boxplus H_i(B)`, the map induced by
{lean}`biprod.map g₁ g₂` becomes the biproduct of the maps induced by {lean}`g₁` and {lean}`g₂`. -/
@[reassoc]
lemma homologyMap_biprod_map_comp_homologyBiprodIso_hom {A' B' : HomologicalComplex C c}
    (g₁ : A ⟶ A') (g₂ : B ⟶ B') (i : ι) :
    homologyMap (biprod.map g₁ g₂) i ≫ (homologyBiprodIso A' B' i).hom =
      (homologyBiprodIso A B i).hom ≫ biprod.map (homologyMap g₁ i) (homologyMap g₂ i) := by
  -- Write both biproduct isomorphisms and `biprod.map` through `biprod.lift`.
  have hA : (homologyBiprodIso A B i).hom =
      biprod.lift (homologyMap biprod.fst i) (homologyMap biprod.snd i) := by
    rw [← homologyMap_biprod_lift_comp_homologyBiprodIso_hom,
      show biprod.lift biprod.fst biprod.snd = 𝟙 (A ⊞ B) by apply biprod.hom_ext <;> simp,
      homologyMap_id, Category.id_comp]
  have hmap : biprod.map g₁ g₂ = biprod.lift (biprod.fst ≫ g₁) (biprod.snd ≫ g₂) := by
    apply biprod.hom_ext <;> simp
  rw [hmap, homologyMap_biprod_lift_comp_homologyBiprodIso_hom, hA]
  apply biprod.hom_ext <;> simp [homologyMap_comp]

/-- A biproduct of quasi-isomorphisms is a quasi-isomorphism. -/
instance quasiIso_biprod_map {A' B' : HomologicalComplex C c} (g₁ : A ⟶ A') (g₂ : B ⟶ B')
    [QuasiIso g₁] [QuasiIso g₂] : QuasiIso (biprod.map g₁ g₂) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_comp_right_iff _ (homologyBiprodIso A' B' i).hom,
    homologyMap_biprod_map_comp_homologyBiprodIso_hom]
  have : IsIso (biprod.map (homologyMap g₁ i) (homologyMap g₂ i)) :=
    (biprod.mapIso (asIso (homologyMap g₁ i)) (asIso (homologyMap g₂ i))).isIso_hom
  infer_instance

/-- A map of biproducts {lean}`biprod.map g₁ g₂` is a quasi-isomorphism if and only if {lean}`g₁`
and {lean}`g₂` both are: each of them is a retract of it. -/
lemma quasiIso_biprod_map_iff {A' B' : HomologicalComplex C c} (g₁ : A ⟶ A') (g₂ : B ⟶ B') :
    QuasiIso (biprod.map g₁ g₂) ↔ QuasiIso g₁ ∧ QuasiIso g₂ :=
  ⟨fun _ ↦ ⟨quasiIso_of_retractArrow (f' := biprod.map g₁ g₂)
      { i := Arrow.homMk biprod.inl biprod.inl (biprod.inl_map _ _)
        r := Arrow.homMk biprod.fst biprod.fst (biprod.map_fst _ _).symm
        retract := Arrow.hom_ext _ _ biprod.inl_fst biprod.inl_fst },
    quasiIso_of_retractArrow (f' := biprod.map g₁ g₂)
      { i := Arrow.homMk biprod.inr biprod.inr (biprod.inr_map _ _)
        r := Arrow.homMk biprod.snd biprod.snd (biprod.map_snd _ _).symm
        retract := Arrow.hom_ext _ _ biprod.inr_snd biprod.inr_snd }⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

end

section FiniteCoproduct

variable {C ι J : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]
  {c : ComplexShape ι} [Finite J] {K L : J → HomologicalComplex C c}

/-- *A map of finite coproducts of quasi-isomorphisms is a quasi-isomorphism.* If {lean}`φ` is a map
between colimit cofans of two finite families of homological complexes which restricts on the
summands to quasi-isomorphisms $`f(j)`, then {lean}`φ` is a quasi-isomorphism: homology is additive,
so it preserves finite coproducts. -/
lemma quasiIso_of_isColimit_cofan {cK : Cofan K} {cL : Cofan L} (hK : IsColimit cK)
    (hL : IsColimit cL) (f : ∀ j, K j ⟶ L j) [∀ j, QuasiIso (f j)] (φ : cK.pt ⟶ cL.pt)
    (hφ : ∀ j, cK.inj j ≫ φ = f j ≫ cL.inj j) : QuasiIso φ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let G := homologyFunctor C c n
  have (j : J) : IsIso (G.map (f j)) :=
    (quasiIsoAt_iff_isIso_homologyMap (f j) n).1 inferInstance
  let e := (isColimitOfPreserves G hK).coconePointsIsoOfNatIso (isColimitOfPreserves G hL)
    (Discrete.natIso fun j ↦ asIso (G.map (f j.as)))
  have : G.map φ = e.hom := (isColimitOfPreserves G hK).hom_ext fun j ↦ by
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    simp only [Functor.mapCocone_ι_app, Discrete.natIso_hom_app]
    rw [asIso_hom, ← G.map_comp, ← G.map_comp]
    exact congrArg G.map (hφ j.as)
  exact (this ▸ inferInstance : IsIso (G.map φ))

end FiniteCoproduct

end HomologicalComplex
