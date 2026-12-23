/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# The presheaf of modules of a module on the big site

Let $`S` be a scheme and $`F` an $`\mathcal{O}_S`-module. On the big site
{name (full := CategoryTheory.Over)}`Over` $`S`, the assignment $`(T, h) \mapsto \Gamma(T, h^* F)`
is a presheaf of modules over the big structure sheaf $`T \mapsto \Gamma(T, \mathcal{O}_T)`
({name}`AlgebraicGeometry.Scheme.bigRingCatSheaf`): a morphism $`f : T \longrightarrow T'` of
$`S`-schemes pulls a section of $`h'^* F` back to a section of $`f^* h'^* F \cong h^* F`, and this
is semilinear along $`f^\sharp : \Gamma(T', \mathcal{O}) \longrightarrow \Gamma(T, \mathcal{O})`.
For quasi-coherent $`F` this is the presheaf of modules underlying the big-site module $`F^a`
(Stacks, Section 35.8), whose sheaf property for the fpqc topology is Stacks, Lemma 35.8.1; that
sheaf property is proved in {module -checked}`TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic`,
which defines $`F^a` as
{name (scope := "TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic")}`AlgebraicGeometry.Scheme.Modules.bigSheaf`
$`F`.

The restriction maps are compatible with identities and composition because global sections of
$`h^* F` are morphisms $`h^* \mathcal{O}_S \longrightarrow h^* F`
({forward}`AlgebraicGeometry.Scheme.Modules.bigSectionsEquiv`), and under this identification
restriction is the pullback of morphisms that Mathlib's
{name}`CategoryTheory.Pseudofunctor.presheafHom` performs for the pullback pseudofunctor of modules
({forward}`AlgebraicGeometry.Scheme.Modules.bigSectionsEquiv_bigSectionsRestrict`). The underlying
presheaf of sets is therefore Mathlib's presheaf of morphisms from $`\mathcal{O}_S` to $`F`
({forward}`AlgebraicGeometry.Scheme.Modules.bigPresheafCompForgetIso`). So for a topology for which
the pseudofunctor is a prestack, this presheaf of sets is a sheaf.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.bigSectionsRestrict`: the semilinear restriction map
  $`\Gamma(T', h'^* F) \longrightarrow \Gamma(T, h^* F)` along a morphism of $`S`-schemes.
* {forward}`AlgebraicGeometry.Scheme.Modules.bigSectionsRestrictLE`: the restriction map of local
  sections $`\Gamma(h^* F, U) \longrightarrow \Gamma(h'^* F, U')` along a morphism of $`S`-schemes,
  which along the inclusion of an open $`V` identifies sections over $`V` with the global sections
  of the $`S`-scheme $`V`.
* {forward}`AlgebraicGeometry.Scheme.Modules.bigOpenAddEquiv`: for an open $`W` of an $`S`-scheme
  $`(T, h)`, the sections of $`h^* F` over $`W` are additively the global sections of the pullback
  of $`F` to the $`S`-scheme $`W`.
* {forward}`AlgebraicGeometry.Scheme.Modules.bigPresheaf`: the presheaf of modules
  $`(T, h) \mapsto \Gamma(T, h^* F)` over
  {forward_lean (ns := AlgebraicGeometry.Scheme.Modules)}`bigRingCatSheaf S`.
* {forward}`AlgebraicGeometry.Scheme.bigPresheafFunctor`: $`F \mapsto`
  {forward}`AlgebraicGeometry.Scheme.Modules.bigPresheaf` $`F` as a functor on
  $`\mathcal{O}_S`-modules.
* {forward}`AlgebraicGeometry.Scheme.Modules.bigPresheafCompForgetIso`: the underlying presheaf of
  sets is {name (full := CategoryTheory.Pseudofunctor.presheafHom)}`Pseudofunctor.presheafHom` of
  the pullback pseudofunctor, from $`\mathcal{O}_S` to $`F`.

## References

* The Stacks Project, Section 35.8, _Quasi-coherent sheaves and topologies_, in particular
  [Lemma 35.8.8 (03DR)](https://stacks.math.columbia.edu/tag/03DR).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry.Descent Pseudofunctor.LocallyDiscreteOpToCat

namespace Modules

variable {S : Scheme.{u}} (F : S.Modules)

/-- Global sections of the pullback $`h^* F` to an {lean}`S`-scheme $`(T, h)` are the morphisms
$`h^* \mathcal{O}_S \longrightarrow h^* F`, through $`h^* \mathcal{O}_S \cong \mathcal{O}_T` and
$`\operatorname{Hom}(\mathcal{O}_T, h^* F) \simeq \Gamma(T, h^* F)`. -/
noncomputable def bigSectionsEquiv (T : Over S) :
    Γ((pullback T.hom).obj F, ⊤) ≃
      ((pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj F) :=
  ((pullback T.hom).obj F).unitHomEquivTop.symm.trans
    ((pullbackObjUnitIso T.hom).homFromEquiv).symm

/-- A morphism $`h^* \mathcal{O}_S \longrightarrow h^* F` corresponds to its value on the section
$`1`. -/
lemma bigSectionsEquiv_symm_apply (T : Over S)
    (φ : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj F) :
    (bigSectionsEquiv F T).symm φ =
      φ.app ⊤ ((pullbackObjUnitIso T.hom).inv.app ⊤ (1 : Γ(T.left, ⊤))) :=
  unitHomEquivTop_apply _ ((pullbackObjUnitIso T.hom).inv ≫ φ)

/-- The restriction map $`\Gamma(T', h'^* F) \longrightarrow \Gamma(T, h^* F)` of the big site along
a morphism $`f : T \longrightarrow T'` of {lean}`S`-schemes: pull a section back along {lean}`f` and
identify $`f^* h'^* F \cong (f \gg h')^* F = h^* F`. It is semilinear along
$`f^\sharp : \Gamma(T', \mathcal{O}) \longrightarrow \Gamma(T, \mathcal{O})`. -/
noncomputable def bigSectionsRestrict {T T' : Over S} (f : T ⟶ T') :
    Γ((pullback T'.hom).obj F, ⊤) →ₛₗ[f.left.appTop.hom] Γ((pullback T.hom).obj F, ⊤) where
  toFun s := ((pullbackComp f.left T'.hom).hom.app F ≫ (pullbackCongr (Over.w f)).hom.app F).app ⊤
    (f.left.pullbackSections ((pullback T'.hom).obj F) ⊤ s)
  -- Pulled-back sections live over `f ⁻¹ᵁ ⊤`, which is `⊤` only by definition, so the two laws
  -- are assembled from those of `pullbackSections` and of the module map as terms.
  map_add' s s' := (congrArg (fun x ↦ ((pullbackComp f.left T'.hom).hom.app F ≫
      (pullbackCongr (Over.w f)).hom.app F).app ⊤ x) (map_add _ s s')).trans (map_add _ _ _)
  map_smul' r s := (congrArg (fun x ↦ ((pullbackComp f.left T'.hom).hom.app F ≫
      (pullbackCongr (Over.w f)).hom.app F).app ⊤ x) (map_smulₛₗ _ r s)).trans
        (Hom.app_smul _ _ _)

lemma bigSectionsRestrict_apply {T T' : Over S} (f : T ⟶ T')
    (s : Γ((pullback T'.hom).obj F, ⊤)) :
    bigSectionsRestrict F f s =
      ((pullbackComp f.left T'.hom).hom.app F ≫ (pullbackCongr (Over.w f)).hom.app F).app ⊤
        (f.left.pullbackSections ((pullback T'.hom).obj F) ⊤ s) :=
  (rfl)

/-- Under {name}`bigSectionsEquiv`, restriction along {lean}`f` is the pullback of morphisms along
{lean}`f.left` performed by Mathlib's {name}`Pseudofunctor.presheafHom` of the pullback
pseudofunctor of modules. -/
lemma bigSectionsEquiv_bigSectionsRestrict {T T' : Over S} (f : T ⟶ T')
    (s : Γ((pullback T'.hom).obj F, ⊤)) :
    bigSectionsEquiv F T (bigSectionsRestrict F f s) =
      pullHom (F := modulesPseudofunctor) (bigSectionsEquiv F T' s) f.left T.hom T.hom := by
  refine (Equiv.eq_symm_apply _).mp ?_
  -- Both sides are values of `g^*` of the morphism `bigSectionsEquiv F T' s` on the unit section:
  -- on the right after identifying `pullHom` (`modulesPseudofunctor_pullHom`), on the left
  -- after writing `s` as the value of that morphism (`bigSectionsEquiv_symm_apply`).
  have hs := bigSectionsEquiv_symm_apply F T' (bigSectionsEquiv F T' s)
  rw [Equiv.symm_apply_apply] at hs
  have hu := (Hom.pullbackSections_comp_of_eq T'.hom (𝟙_ S.Modules) f.left (Over.w f)
    (1 : Γ(S, ⊤))).trans
    (congrArg (f.left.pullbackSections _ ⊤) (Hom.pullbackObjUnitIso_inv_app_one T'.hom).symm)
  rw [← Hom.pullbackObjUnitIso_inv_app_one] at hu
  have hn := Hom.pullbackSections_naturality f.left _ ⊤ (bigSectionsEquiv F T' s)
    ((pullbackObjUnitIso T'.hom).inv.app ⊤ (1 : Γ(T'.left, ⊤)))
  let C := (pullbackComp f.left T'.hom).hom.app F ≫ (pullbackCongr (Over.w f)).hom.app F
  refine (congrArg (fun x ↦ C.app ⊤ (f.left.pullbackSections _ ⊤ x)) hs).trans ?_
  refine (congrArg (fun x ↦ C.app ⊤ x) hn.symm).trans ?_
  refine (congrArg (fun x ↦ C.app ⊤ (((pullback f.left).map (bigSectionsEquiv F T' s)).app ⊤ x))
    hu.symm).trans ?_
  refine (bigSectionsEquiv_symm_apply F T ((pullbackCongr (Over.w f)).inv.app _ ≫
    (pullbackComp f.left T'.hom).inv.app _ ≫ (pullback f.left).map (bigSectionsEquiv F T' s) ≫
      C)).symm.trans ?_
  exact congrArg _ (modulesPseudofunctor_pullHom _ _ _ _ _ _).symm

@[simp]
lemma bigSectionsRestrict_id (T : Over S) (s : Γ((pullback T.hom).obj F, ⊤)) :
    bigSectionsRestrict F (𝟙 T) s = s :=
  (bigSectionsEquiv F T).injective ((bigSectionsEquiv_bigSectionsRestrict F (𝟙 T) s).trans
    (pullHom_id (F := modulesPseudofunctor) _))

lemma bigSectionsRestrict_comp {T T' T'' : Over S} (f : T ⟶ T') (g : T' ⟶ T'')
    (s : Γ((pullback T''.hom).obj F, ⊤)) :
    bigSectionsRestrict F (f ≫ g) s = bigSectionsRestrict F f (bigSectionsRestrict F g s) :=
  (bigSectionsEquiv F T).injective ((bigSectionsEquiv_bigSectionsRestrict F (f ≫ g) s).trans
    ((pullHom_pullHom (F := modulesPseudofunctor) _ g.left T'.hom T'.hom f.left T.hom
      T.hom).symm.trans
        (by rw [← bigSectionsEquiv_bigSectionsRestrict, ← bigSectionsEquiv_bigSectionsRestrict])))

/-- The restriction map of local sections along a morphism $`b : X' \longrightarrow X` of
{lean}`S`-schemes, with structure morphisms {lean}`h` and $`h' = b \gg h`: a section of $`h^* F`
over $`U \subseteq X` is pulled back along {lean}`b` to a section of $`b^* h^* F` over
$`U' \subseteq b^{-1} U` and then read in $`h'^* F \cong b^* h^* F`. On global sections it is
{name}`bigSectionsRestrict` ({forward}`bigSectionsRestrict_eq_bigSectionsRestrictLE`), and along the
inclusion of an open $`V` it identifies sections over $`V` with the global sections of the
{lean}`S`-scheme $`V` ({forward}`bijective_bigSectionsRestrictLE_ι`). -/
noncomputable def bigSectionsRestrictLE {X X' : Scheme.{u}} {h : X ⟶ S} {h' : X' ⟶ S}
    (b : X' ⟶ X) (w : b ≫ h = h') (U : X.Opens) (U' : X'.Opens) (hU : U' ≤ b ⁻¹ᵁ U)
    (s : Γ((pullback h).obj F, U)) : Γ((pullback h').obj F, U') :=
  ((pullbackComp b h).hom.app F ≫ (pullbackCongr w).hom.app F).app U'
    (b.pullbackSectionsLE ((pullback h).obj F) U U' hU s)

lemma bigSectionsRestrictLE_apply {X X' : Scheme.{u}} {h : X ⟶ S} {h' : X' ⟶ S}
    (b : X' ⟶ X) (w : b ≫ h = h') (U : X.Opens) (U' : X'.Opens) (hU : U' ≤ b ⁻¹ᵁ U)
    (s : Γ((pullback h).obj F, U)) :
    bigSectionsRestrictLE F b w U U' hU s =
      ((pullbackComp b h).hom.app F ≫ (pullbackCongr w).hom.app F).app U'
        (b.pullbackSectionsLE ((pullback h).obj F) U U' hU s) :=
  (rfl)

/-- On global sections, the local restriction map is the restriction map of the big site. -/
lemma bigSectionsRestrict_eq_bigSectionsRestrictLE {T T' : Over S} (f : T ⟶ T')
    (s : Γ((pullback T'.hom).obj F, ⊤)) :
    bigSectionsRestrict F f s = bigSectionsRestrictLE F f.left (Over.w f) ⊤ ⊤ (by simp) s := by
  rw [bigSectionsRestrict_apply, bigSectionsRestrictLE_apply]
  exact congrArg _ (Hom.pullbackSectionsLE_self _ _ _ s).symm

variable {F} in
/-- Local restriction on the big site commutes with the maps induced by a morphism of modules. -/
lemma bigSectionsRestrictLE_naturality {G : S.Modules} (φ : F ⟶ G) {X X' : Scheme.{u}}
    {h : X ⟶ S} {h' : X' ⟶ S} (b : X' ⟶ X) (w : b ≫ h = h') (U : X.Opens) (U' : X'.Opens)
    (hU : U' ≤ b ⁻¹ᵁ U) (s : Γ((pullback h).obj F, U)) :
    bigSectionsRestrictLE G b w U U' hU (((pullback h).map φ).app U s) =
      ((pullback h').map φ).app U' (bigSectionsRestrictLE F b w U U' hU s) := by
  have h₁ := (pullbackComp b h).hom.naturality φ
  have h₂ := (pullbackCongr w).hom.naturality φ
  dsimp only [Functor.comp_map] at h₁ h₂
  have key : (pullback b).map ((pullback h).map φ) ≫
      (pullbackComp b h).hom.app G ≫ (pullbackCongr w).hom.app G =
      ((pullbackComp b h).hom.app F ≫ (pullbackCongr w).hom.app F) ≫ (pullback h').map φ := by
    rw [reassoc_of% h₁, h₂, Category.assoc]
  rw [bigSectionsRestrictLE_apply, bigSectionsRestrictLE_apply,
    ← Hom.pullbackSectionsLE_naturality]
  exact congr($(key).app U' (b.pullbackSectionsLE _ U U' hU s))

variable {F} in
/-- Restriction on the big site commutes with the maps induced by a morphism of modules. -/
lemma bigSectionsRestrict_naturality {G : S.Modules} (φ : F ⟶ G) {T T' : Over S} (f : T ⟶ T')
    (s : Γ((pullback T'.hom).obj F, ⊤)) :
    bigSectionsRestrict G f (((pullback T'.hom).map φ).app ⊤ s) =
      ((pullback T.hom).map φ).app ⊤ (bigSectionsRestrict F f s) := by
  rw [bigSectionsRestrict_eq_bigSectionsRestrictLE, bigSectionsRestrict_eq_bigSectionsRestrictLE]
  exact bigSectionsRestrictLE_naturality φ f.left (Over.w f) ⊤ ⊤ _ s

/-- Restricting a section to a smaller open before restricting it along {lean}`b` changes nothing.
-/
lemma bigSectionsRestrictLE_map {X X' : Scheme.{u}} {h : X ⟶ S} {h' : X' ⟶ S}
    (b : X' ⟶ X) (w : b ≫ h = h') {U₀ U : X.Opens} (i : U₀ ⟶ U) (U' : X'.Opens)
    (hU₀ : U' ≤ b ⁻¹ᵁ U₀) (s : Γ((pullback h).obj F, U)) :
    bigSectionsRestrictLE F b w U₀ U' hU₀ (((pullback h).obj F).presheaf.map i.op s) =
      bigSectionsRestrictLE F b w U U' (hU₀.trans (b.preimage_mono i.le)) s :=
  congrArg (((pullbackComp b h).hom.app F ≫ (pullbackCongr w).hom.app F).app U')
    (Hom.pullbackSectionsLE_map b _ U U' _ i hU₀ s)

/-- Local restriction along a composite is the composite of the local restrictions. -/
lemma bigSectionsRestrictLE_comp {X X' X'' : Scheme.{u}} {h : X ⟶ S} {h' : X' ⟶ S}
    {h'' : X'' ⟶ S} (b : X' ⟶ X) (w : b ≫ h = h') (a : X'' ⟶ X') (w' : a ≫ h' = h'')
    (U : X.Opens) (U' : X'.Opens) (U'' : X''.Opens) (hU : U' ≤ b ⁻¹ᵁ U) (hU' : U'' ≤ a ⁻¹ᵁ U')
    (s : Γ((pullback h).obj F, U)) :
    bigSectionsRestrictLE F a w' U' U'' hU' (bigSectionsRestrictLE F b w U U' hU s) =
      bigSectionsRestrictLE F (a ≫ b) (by rw [Category.assoc, w, w']) U U''
        (by rw [Hom.comp_preimage]; exact hU'.trans (a.preimage_mono hU)) s := by
  subst w w'
  -- The identifications `a^* b^* h^* F ≅ (a ≫ b)^* h^* F ≅ ((a ≫ b) ≫ h)^* F` and
  -- `a^* b^* h^* F ≅ a^* (b ≫ h)^* F ≅ (a ≫ (b ≫ h))^* F` agree by associativity of pullback.
  have key : (pullbackComp a b).inv.app ((pullback h).obj F) ≫
      (pullback a).map ((pullbackComp b h).hom.app F ≫ (pullbackCongr rfl).hom.app F) ≫
        (pullbackComp a (b ≫ h)).hom.app F ≫ (pullbackCongr rfl).hom.app F =
      (pullbackComp (a ≫ b) h).hom.app F ≫
        (pullbackCongr (by rw [Category.assoc])).hom.app F := by
    simp [pullbackCongr, pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc]
  have h₁ := Hom.pullbackSectionsLE_naturality a _ U' U'' hU'
    ((pullbackComp b h).hom.app F ≫ (pullbackCongr rfl).hom.app F)
    (b.pullbackSectionsLE ((pullback h).obj F) U U' hU s)
  have h₂ := Hom.pullbackSectionsLE_comp b ((pullback h).obj F) U a U' hU hU' s
  refine (congrArg (((pullbackComp a (b ≫ h)).hom.app F ≫
    (pullbackCongr rfl).hom.app F).app U'') (h₁.symm.trans (congrArg _ h₂.symm))).trans ?_
  exact congr($(key).app U'' _)

/-- Local restriction along equal morphisms agrees. -/
lemma bigSectionsRestrictLE_congr {X X' : Scheme.{u}} {h : X ⟶ S} {h' : X' ⟶ S}
    {b b' : X' ⟶ X} (hb : b = b') (w : b ≫ h = h') (U : X.Opens) (U' : X'.Opens)
    (hU : U' ≤ b ⁻¹ᵁ U) (s : Γ((pullback h).obj F, U)) :
    bigSectionsRestrictLE F b w U U' hU s =
      bigSectionsRestrictLE F b' (hb ▸ w) U U' (hb ▸ hU) s := by
  subst hb
  rfl

/-- Local restriction along the inclusion of an open {lean}`V` of {lean}`X` is a bijection from the
sections of $`h^* F` over {lean}`V` to the global sections of the pullback of {lean}`F` to the
{lean}`S`-scheme {lean}`V`, whose structure morphism {lean}`h'` is any morphism equal to
{lean}`V.ι ≫ h`. -/
lemma bijective_bigSectionsRestrictLE_ι {X : Scheme.{u}} (h : X ⟶ S) (V : X.Opens)
    {h' : V.toScheme ⟶ S} (w : V.ι ≫ h = h') :
    Function.Bijective (bigSectionsRestrictLE F V.ι w V ⊤ (by simp) :
      Γ((pullback h).obj F, V) → Γ((pullback h').obj F, ⊤)) :=
  (ConcreteCategory.bijective_of_isIso
    (((pullbackComp V.ι h).hom.app F ≫ (pullbackCongr w).hom.app F).app ⊤)).comp
      (bijective_pullbackSectionsLE_ι _ V ⊤ rfl)

/-- Restricting a global section to the {lean}`S`-scheme given by an open {lean}`V` is restricting
it to {lean}`V` and then identifying sections over {lean}`V` with global sections of {lean}`V`. -/
lemma bigSectionsRestrict_homMk_ι (T : Over S) (V : T.left.Opens)
    (y : Γ((pullback T.hom).obj F, ⊤)) :
    bigSectionsRestrict F (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T) y =
      bigSectionsRestrictLE F V.ι rfl V ⊤ (by simp)
        (((pullback T.hom).obj F).presheaf.map (homOfLE le_top).op y) := by
  rw [bigSectionsRestrict_eq_bigSectionsRestrictLE, bigSectionsRestrictLE_map]
  exact bigSectionsRestrictLE_congr F (Over.homMk_left _ _) _ _ _ _ _

/-- For opens $`W \le V` of {lean}`T`, restriction from the {lean}`S`-scheme {lean}`V` to the
{lean}`S`-scheme {lean}`W` is, under the identifications of
{name}`bijective_bigSectionsRestrictLE_ι`, restriction of sections from {lean}`V` to {lean}`W`. -/
lemma bigSectionsRestrict_homMk_homOfLE (T : Over S) {V W : T.left.Opens} (hWV : W ≤ V)
    {hV : V.toScheme ⟶ S} {hW : W.toScheme ⟶ S} (wV : V.ι ≫ T.hom = hV)
    (wW : W.ι ≫ T.hom = hW) (s : Γ((pullback T.hom).obj F, V)) :
    bigSectionsRestrict F (Over.homMk (T.left.homOfLE hWV) (by simp [← wV, ← wW]) :
        Over.mk hW ⟶ Over.mk hV)
      (bigSectionsRestrictLE F V.ι wV V ⊤ (by simp) s) =
      bigSectionsRestrictLE F W.ι wW W ⊤ (by simp)
        (((pullback T.hom).obj F).presheaf.map (homOfLE hWV).op s) := by
  subst wV wW
  rw [bigSectionsRestrict_eq_bigSectionsRestrictLE, bigSectionsRestrictLE_comp]
  refine (bigSectionsRestrictLE_congr F (b' := W.ι) (by simp) _ _ _ _ _).trans ?_
  rw [bigSectionsRestrictLE_map]

variable {F} in
/-- Local restriction along {lean}`b` commutes with a morphism
$`\varphi : h_1^* F \longrightarrow h_2^* G`, which acts on the restricted sections through its
pullback $`\operatorname{pullHom}(\varphi, b)` along {lean}`b`, read as a morphism
$`h_1'^* F \longrightarrow h_2'^* G` of sheaves of modules ({name}`modulesPullHom`). -/
lemma bigSectionsRestrictLE_app {G : S.Modules} {X X' : Scheme.{u}} {h₁ h₂ : X ⟶ S}
    {h₁' h₂' : X' ⟶ S} (b : X' ⟶ X) (w₁ : b ≫ h₁ = h₁') (w₂ : b ≫ h₂ = h₂')
    (φ : (pullback h₁).obj F ⟶ (pullback h₂).obj G) (U : X.Opens) (U' : X'.Opens)
    (hU : U' ≤ b ⁻¹ᵁ U) (s : Γ((pullback h₁).obj F, U)) :
    bigSectionsRestrictLE G b w₂ U U' hU (φ.app U s) =
      (modulesPullHom φ b h₁' h₂' w₁ w₂).app U' (bigSectionsRestrictLE F b w₁ U U' hU s) := by
  rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom, bigSectionsRestrictLE_apply,
    bigSectionsRestrictLE_apply, ← Hom.pullbackSectionsLE_naturality]
  have key : ((pullbackComp b h₁).hom.app F ≫ (pullbackCongr w₁).hom.app F) ≫
      (pullbackCongr w₁).inv.app F ≫ (pullbackComp b h₁).inv.app F ≫ (pullback b).map φ ≫
        (pullbackComp b h₂).hom.app G ≫ (pullbackCongr w₂).hom.app G =
      (pullback b).map φ ≫ (pullbackComp b h₂).hom.app G ≫ (pullbackCongr w₂).hom.app G := by
    simp
  exact congr($(key).app U' (b.pullbackSectionsLE ((pullback h₁).obj F) U U' hU s)).symm

/-- Undoing the identification $`b^* h^* F \cong (b \gg h)^* F` in a local restriction along
{lean}`b` gives back the pulled-back section. -/
lemma pullbackComp_inv_app_bigSectionsRestrictLE {X X' : Scheme.{u}} (h : X ⟶ S) (b : X' ⟶ X)
    (U : X.Opens) (U' : X'.Opens) (hU : U' ≤ b ⁻¹ᵁ U) (s : Γ((pullback h).obj F, U)) :
    ((pullbackComp b h).inv.app F).app U' (bigSectionsRestrictLE F b rfl U U' hU s) =
      b.pullbackSectionsLE ((pullback h).obj F) U U' hU s := by
  rw [bigSectionsRestrictLE_apply, pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, ← Iso.app_hom, ← Iso.app_inv, Iso.modules_hom_inv_id_app_apply]

variable {F} in
/-- Restriction on the big site along $`f : T \longrightarrow T'` commutes with a morphism
$`\varphi : h'^* F \longrightarrow h'^* G`, which acts on the restricted sections through
{name}`pullHom` applied to {lean}`φ` and {lean}`f.left`. -/
lemma bigSectionsRestrict_app {G : S.Modules} {T T' : Over S} (f : T ⟶ T')
    (φ : (pullback T'.hom).obj F ⟶ (pullback T'.hom).obj G) (s : Γ((pullback T'.hom).obj F, ⊤)) :
    bigSectionsRestrict G f (φ.app ⊤ s) =
      (pullHom (F := modulesPseudofunctor) (M₁ := F) (M₂ := G) (f₁ := T'.hom) (f₂ := T'.hom) φ
        f.left T.hom T.hom (Over.w f) (Over.w f)).app ⊤ (bigSectionsRestrict F f s) := by
  rw [bigSectionsRestrict_eq_bigSectionsRestrictLE, bigSectionsRestrict_eq_bigSectionsRestrictLE]
  rw [bigSectionsRestrictLE_app f.left (Over.w f) (Over.w f) φ ⊤ ⊤ _ s,
    modulesPullHom_eq_pullHom]
  -- Morphisms in the categories of `modulesPseudofunctor` are, by definition, morphisms of
  -- sheaves of modules.
  rfl

/-- Local restriction along {lean}`b` of the pullback along {lean}`h` of a section of {lean}`F` is
its pullback along $`h' = b \gg h`. -/
lemma bigSectionsRestrictLE_pullbackSectionsLE {X X' : Scheme.{u}} {h : X ⟶ S} {h' : X' ⟶ S}
    (b : X' ⟶ X) (w : b ≫ h = h') (U : S.Opens) (V : X.Opens) (V' : X'.Opens)
    (hV : V ≤ h ⁻¹ᵁ U) (hV' : V' ≤ b ⁻¹ᵁ V) (hV'' : V' ≤ h' ⁻¹ᵁ U) (s : Γ(F, U)) :
    bigSectionsRestrictLE F b w V V' hV' (h.pullbackSectionsLE F U V hV s) =
      h'.pullbackSectionsLE F U V' hV'' s := by
  rw [bigSectionsRestrictLE_apply, Hom.comp_app, ConcreteCategory.comp_apply,
    Hom.pullbackSectionsLE_comp_hom, Hom.pullbackSectionsLE_congr]

/-- Restriction on the big site along $`f : T \longrightarrow T'` of the pullback of a section of
{lean}`F` over an open {lean}`U` of {lean}`S` containing the image of {lean}`T'` is its pullback to
{lean}`T`. -/
lemma bigSectionsRestrict_pullbackSectionsLE {T T' : Over S} (f : T ⟶ T') (U : S.Opens)
    (hU : ⊤ ≤ T'.hom ⁻¹ᵁ U) (hU' : ⊤ ≤ T.hom ⁻¹ᵁ U) (s : Γ(F, U)) :
    bigSectionsRestrict F f (T'.hom.pullbackSectionsLE F U ⊤ hU s) =
      T.hom.pullbackSectionsLE F U ⊤ hU' s := by
  rw [bigSectionsRestrict_eq_bigSectionsRestrictLE]
  exact bigSectionsRestrictLE_pullbackSectionsLE F f.left (Over.w f) U ⊤ ⊤ hU _ hU' s

/-- For an {lean}`S`-scheme $`(T, h)` and an open {lean}`W` of {lean}`T`, the sections of $`h^* F`
over {lean}`W` are additively identified with the global sections of the pullback of {lean}`F` to
the {lean}`S`-scheme {lean}`W`. -/
noncomputable def bigOpenAddEquiv (T : Over S) (W : T.left.Opens) :
    Γ((pullback T.hom).obj F, W) ≃+ Γ((pullback (W.ι ≫ T.hom)).obj F, ⊤) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (bigSectionsRestrictLE F W.ι rfl W ⊤ (by simp))
      fun s s' ↦ by simp only [bigSectionsRestrictLE_apply, map_add])
    (bijective_bigSectionsRestrictLE_ι F T.hom W rfl)

lemma bigOpenAddEquiv_apply (T : Over S) (W : T.left.Opens)
    (s : Γ((pullback T.hom).obj F, W)) :
    bigOpenAddEquiv F T W s = bigSectionsRestrictLE F W.ι rfl W ⊤ (by simp) s :=
  (rfl)

lemma bigOpenAddEquiv_smul (T : Over S) (W : T.left.Opens) (r : Γ(T.left, W))
    (s : Γ((pullback T.hom).obj F, W)) :
    bigOpenAddEquiv F T W (r • s) =
      (W.ι.appLE W ⊤ (by simp)).hom r • bigOpenAddEquiv F T W s := by
  simp only [bigOpenAddEquiv_apply, bigSectionsRestrictLE_apply, map_smulₛₗ, Hom.app_smul]

/-- Restricting the section $`(h'^* \mathcal{O}_S \cong \mathcal{O}_{T'})^{-1}(1)` of the big site
along $`f : T \longrightarrow T'` gives the section
$`(h^* \mathcal{O}_S \cong \mathcal{O}_T)^{-1}(1)`. -/
lemma bigSectionsRestrict_pullbackObjUnitIso_inv_one {T T' : Over S} (f : T ⟶ T') :
    bigSectionsRestrict (𝟙_ S.Modules) f
        ((pullbackObjUnitIso T'.hom).inv.app ⊤ (1 : Γ(T'.left, ⊤))) =
      (pullbackObjUnitIso T.hom).inv.app ⊤ (1 : Γ(T.left, ⊤)) := by
  -- Both sections are pullbacks of `1 : Γ(S, ⊤)`: this is `bigSectionsRestrict_pullbackSectionsLE`.
  have e (X : Scheme.{u}) (g : X ⟶ S) :
      g.pullbackSectionsLE (𝟙_ S.Modules) ⊤ ⊤ le_top (1 : Γ(S, ⊤)) =
        (pullbackObjUnitIso g).inv.app ⊤ (1 : Γ(X, ⊤)) :=
    (g.pullbackSectionsLE_self _ ⊤ _).trans (Hom.pullbackObjUnitIso_inv_app_one g).symm
  rw [← e, ← e]
  exact bigSectionsRestrict_pullbackSectionsLE _ f ⊤ le_top le_top _

/-- The presheaf of modules $`(T, h) \mapsto \Gamma(T, h^* F)` over the big structure sheaf of
{lean}`S`, with restriction maps {name}`bigSectionsRestrict`. For quasi-coherent {lean}`F` it is the
module $`F^a` on the big site of {lean}`S`. -/
-- Exposed so that the sections of `bigPresheaf F` over `(T, h)` are by definition `Γ(T, h^* F)`,
-- the module in which consumers state facts about them.
@[expose]
noncomputable def bigPresheaf : _root_.PresheafOfModules.{u} (bigRingCatSheaf S).obj where
  obj T := ((pullback T.unop.hom).obj F).val.obj (op ⊤)
  map f := ModuleCat.semilinearMapAddEquiv _ _ _ (bigSectionsRestrict F f.unop)
  map_id T := by
    ext s
    exact bigSectionsRestrict_id F T.unop s
  map_comp f g := by
    ext s
    exact bigSectionsRestrict_comp F g.unop f.unop s

lemma bigPresheaf_obj (T : Over S) :
    F.bigPresheaf.obj (op T) = ((pullback T.hom).obj F).val.obj (op ⊤) :=
  (rfl)

@[simp]
lemma bigPresheaf_map_apply {T T' : Over S} (f : T ⟶ T') (s : Γ((pullback T'.hom).obj F, ⊤)) :
    F.bigPresheaf.map f.op s = bigSectionsRestrict F f s :=
  (rfl)

/-- The restriction maps of the underlying presheaf of sets of {lean}`bigPresheaf F` are
{name}`bigSectionsRestrict`. -/
lemma bigPresheaf_presheaf_comp_forget_map_apply {T T' : Over S} (f : T ⟶ T')
    (s : (F.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op T')) :
    (F.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f.op s =
      bigSectionsRestrict F f s :=
  (rfl)

/-- The underlying presheaf of sets of {lean}`bigPresheaf F` is Mathlib's presheaf of morphisms from
$`\mathcal{O}_S` to {lean}`F` for the pullback pseudofunctor of modules,
$`T \mapsto \operatorname{Hom}(h^* \mathcal{O}_S, h^* F)`. A topology for which the pseudofunctor is
a prestack therefore makes it a sheaf. -/
noncomputable def bigPresheafCompForgetIso :
    F.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      modulesPseudofunctor.presheafHom (𝟙_ S.Modules) F :=
  NatIso.ofComponents (fun T ↦ (bigSectionsEquiv F T.unop).toIso) fun f ↦ by
    ext s
    exact bigSectionsEquiv_bigSectionsRestrict F f.unop s

lemma bigPresheafCompForgetIso_hom_app (T : Over S) (s : Γ((pullback T.hom).obj F, ⊤)) :
    (bigPresheafCompForgetIso F).hom.app (op T) s = bigSectionsEquiv F T s :=
  (rfl)

end Modules

/-- The functor $`F \mapsto` {forward}`AlgebraicGeometry.Scheme.Modules.bigPresheaf` $`F` from
$`\mathcal{O}_S`-modules to presheaves of modules over the big structure sheaf of {lean}`S`. A
morphism $`\varphi : F \longrightarrow G` acts on $`\Gamma(T, h^* F)` through $`h^* \varphi`. -/
-- Exposed, like `Modules.bigPresheaf`, so that its values are by definition `bigPresheaf F`.
@[expose]
noncomputable def bigPresheafFunctor (S : Scheme.{u}) :
    S.Modules ⥤ _root_.PresheafOfModules.{u} (bigRingCatSheaf S).obj where
  obj F := F.bigPresheaf
  map {F G} φ :=
    { app T := ((Modules.pullback T.unop.hom).map φ).val.app (op ⊤)
      naturality f := by
        ext s
        exact (Modules.bigSectionsRestrict_naturality φ f.unop s).symm }
  map_id F := by
    ext T s
    exact congr($((Modules.pullback T.unop.hom).map_id F).app ⊤ s)
  map_comp φ ψ := by
    ext T s
    exact congr($((Modules.pullback T.unop.hom).map_comp φ ψ).app ⊤ s)

@[simp]
lemma bigPresheafFunctor_obj (S : Scheme.{u}) (F : S.Modules) :
    (bigPresheafFunctor S).obj F = F.bigPresheaf :=
  (rfl)

@[simp]
lemma bigPresheafFunctor_map_app_apply {S : Scheme.{u}} {F G : S.Modules} (φ : F ⟶ G)
    (T : Over S) (s : Γ((Modules.pullback T.hom).obj F, ⊤)) :
    ((bigPresheafFunctor S).map φ).app (op T) s = ((Modules.pullback T.hom).map φ).app ⊤ s :=
  (rfl)

end AlgebraicGeometry.Scheme
