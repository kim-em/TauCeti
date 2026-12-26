/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TauCeti.RepresentationTheory.Homological.Resolution
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# Shapiro's isomorphism is restriction followed by evaluation

For a subgroup $`S \le G` and an $`S`-representation $`A`, Mathlib's Shapiro isomorphism
{name}`groupCohomology.coindIso` $`A` $`n`, an isomorphism
$`H^n(G, \operatorname{Coind}_S^G A) \cong H^n(S, A)`, is constructed through
{name (full := CategoryTheory.Abelian.Ext)}`Ext`: it compares the bar resolution of $`S` with
the restriction to $`S` of the bar resolution of $`G`.
This file identifies it with an explicit map. It is the change-of-group map

$`H^n(G, \operatorname{Coind}_S^G A) \longrightarrow H^n(S, \operatorname{Res}_S \operatorname{Coind}_S^G A) \longrightarrow H^n(S, A)`,

restriction to $`S` followed by the counit
$`\operatorname{Res}_S \operatorname{Coind}_S^G A \longrightarrow A` of restriction–coinduction,
which evaluates a function $`G \to A` at $`1`. On inhomogeneous cochains it sends
$`c : G^n \to \operatorname{Coind}_S^G A` to $`(s_1, \ldots, s_n) \mapsto c (s_1, \ldots, s_n) 1`.

The explicit form is what makes Shapiro's isomorphism usable against the rest of Mathlib's
functoriality: it is a {name}`groupCohomology.map`, so it composes with restriction and coefficient
maps by {name}`groupCohomology.map_comp`. In particular it is what identifies restriction with the
unit of the adjunction under Shapiro's lemma, the step that turns the counit of the finite-index
adjunction into a corestriction satisfying $`\operatorname{cor} \circ \operatorname{res} = [G : S]`.

## Main results

* {forward}`TauCeti.groupCohomology.coindIso_hom`: the {name}`CategoryTheory.Iso.hom` component of
  {name}`groupCohomology.coindIso` $`A` $`n` is {name}`groupCohomology.map` of
  {name}`Subgroup.subtype` $`S`, of the component at $`A` ({name}`CategoryTheory.NatTrans.app`) of
  the counit ({name}`CategoryTheory.Adjunction.counit`) of {name}`Rep.resCoindAdjunction` $`k` $`S`,
  in degree $`n`.
* {forward}`TauCeti.groupCohomology.coindIso_hom_naturality`: consequently, Shapiro's isomorphism is
  natural in the coefficients.
* {forward}`TauCeti.groupCohomology.map_resCoindToHom_comp_coindIso_hom`: on the adjunct
  $`B \longrightarrow \operatorname{Coind}_S^G A` of
  $`f : \operatorname{Res}_S B \longrightarrow A`, Shapiro's isomorphism is the change-of-group map
  induced by $`f`.
* {forward}`groupCohomology.map_id_eq_zero_iff_of_comp_eq_resCoindToHom`: a morphism into a
  representation coinduced from $`S \le G` kills a class of $`H^n(G, -)` exactly when its adjunct
  does on $`S`, read through a bijection $`f : S \to \Gamma` and a homomorphism $`\Gamma \to G`
  restricting along $`f` to the inclusion of $`S`.
* {forward}`TauCeti.groupCohomology.map_unit_comp_coindIso_hom`: read through Shapiro's isomorphism,
  restriction to $`S` is the map induced by the unit
  $`B \longrightarrow \operatorname{Coind}_S^G \operatorname{Res}_S B`.

* {forward}`TauCeti.groupCohomology.δ_comp_coindIso_hom`: Shapiro's isomorphism intertwines the
  connecting maps of a short exact sequence and its coinduction.
* {forward}`TauCeti.groupCohomology.coindIso_hom_comp_map`: Shapiro's isomorphism is natural along a
  compatible pair $`(f, \varphi)` with a group homomorphism $`f : G' \to G` and a homomorphism
  $`f' : S' \to S` lying over $`f`, through the map
  {forward}`TauCeti.groupCohomology.coindPullback`,
  $`\operatorname{Res}_f \operatorname{Coind}_S^G \operatorname{Res}_S A \longrightarrow \operatorname{Coind}_{S'}^{G'} \operatorname{Res}_{S'} A'`,
  $`F \mapsto (x \mapsto \varphi(F(f(x))))`.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §6 (Shapiro's lemma) and Chapter III, §8.
-/

public section

open CategoryTheory Finsupp Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{u} k S)

/-- The inhomogeneous-cochain map underlying Shapiro's isomorphism, evaluated on a cochain and a
tuple: going from $`G^n \to \operatorname{Coind}_S^G A` to
$`\operatorname{Hom}_G(G^n \otimes k[G], \operatorname{Coind}_S^G A)`, to
$`\operatorname{Hom}_S(\operatorname{Res}_S (G^n \otimes k[G]), A)`, to
$`\operatorname{Hom}_S(S^n \otimes k[S], A)` along the bar resolution of {lean}`S`, and back to
$`S^n \to A` gives $`c \mapsto ((s_1, \ldots, s_n) \mapsto c (s_1, \ldots, s_n) 1)`. -/
private theorem shapiroCochains_apply (i : ℕ) (c : (Fin i → G) → coind S.subtype A)
    (s : Fin i → S) :
    ((inhomogeneousCochainsIso A).inv.f i).hom
      ((((HomologicalComplex.unopFunctor _ _).map
        ((((linearYoneda k (Rep k S)).obj A).rightOp.mapHomologicalComplex _).map
          (TauCeti.Rep.barComplex.resChainMap (k := k) S.subtype)).op).f i).hom
      (((linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).inv.f i).hom
      (((inhomogeneousCochainsIso (coind S.subtype A)).hom.f i).hom c))) s =
      (c (S.subtype ∘ s)).val 1 := by
  -- Unfolding the two cochain isomorphisms, the value is the Shapiro adjunct of `freeLift c`
  -- evaluated on the image of the basis element `s` under the bar resolution along `S ≤ G`.
  refine Eq.trans (b := ((resCoindHomEquiv.{u} S.subtype (free k G (Fin i → G)) A).symm
    (freeLift k G (coind S.subtype A) c)).hom
      (((TauCeti.Rep.barComplex.resChainMap (k := k) S.subtype).f i).hom
        (single s (MonoidAlgebra.single 1 1)))) rfl ?_
  rw [TauCeti.Rep.barComplex.resChainMap_f, TauCeti.Rep.barComplex.resHom_single]
  simp

/-- The chain-level form of {forward}`coindIso_hom`. -/
private theorem shapiroCochains :
    (inhomogeneousCochainsIso (coind S.subtype A)).hom ≫
      (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).inv ≫
      (HomologicalComplex.unopFunctor _ _).map
        ((((linearYoneda k (Rep k S)).obj A).rightOp.mapHomologicalComplex _).map
          (TauCeti.Rep.barComplex.resChainMap (k := k) S.subtype)).op ≫
      (inhomogeneousCochainsIso A).inv =
    cochainsMap S.subtype ((resCoindAdjunction k S.subtype).counit.app A) :=
  HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun c =>
    funext fun s => shapiroCochains_apply S A i c s)

/-- *Shapiro's isomorphism is restriction followed by evaluation at $`1`.* The isomorphism
$`H^n(G, \operatorname{Coind}_S^G A) \cong H^n(S, A)` of {name}`groupCohomology.coindIso` is the
change-of-group map along $`S \le G` induced by the counit
$`\operatorname{Res}_S \operatorname{Coind}_S^G A \longrightarrow A` of restriction–coinduction. -/
theorem coindIso_hom (n : ℕ) :
    (coindIso A n).hom = map S.subtype ((resCoindAdjunction k S.subtype).counit.app A) n := by
  -- `resFunctor` is pinned: with `k` and its universe left open, instance search for the
  -- restricted resolution first fails slowly.
  -- `coindIso` is by definition the homology of the Shapiro cochain isomorphism followed by the
  -- comparison, through `Ext`, of the restricted bar resolution of `G` with the bar resolution
  -- of `S`. The unfolding is taken from `Iso.trans_hom`, not restated and proved by `rfl`:
  -- restated, its `Ext` objects carry fresh instance terms and the kernel unfolds `Ext` to match.
  have e : (coindIso A n).hom = _ := Iso.trans_hom _ _
  rw [e, Iso.symm_hom, TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap A
    ((resFunctor.{u} (k := k) S.subtype).mapProjectiveResolution (barResolution k G))
    (TauCeti.Rep.barComplex.resChainMap S.subtype)
    (TauCeti.Rep.barComplex.resChainMap_f_zero_comp_π S.subtype) n]
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n)
      ((Category.assoc _ _ _).trans (shapiroCochains S A)))

/-- *Shapiro's isomorphism is natural in the coefficients*: for a morphism
$`\varphi : A \longrightarrow B` of {lean}`S`-representations, it intertwines the maps induced by
$`\operatorname{Coind}_S^G \varphi` and by {lean}`φ`. -/
@[reassoc]
theorem coindIso_hom_naturality {B : Rep.{u} k S} (φ : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) ((coindFunctor k S.subtype).map φ) n ≫ (coindIso B n).hom =
      (coindIso A n).hom ≫ map (MonoidHom.id S) φ n := by
  rw [coindIso_hom, coindIso_hom, ← map_comp, ← map_comp]
  exact map_congr rfl (congrArg (fun f => f.hom.toLinearMap)
    ((resCoindAdjunction k S.subtype).counit.naturality φ)).symm n

/-- *Shapiro's isomorphism on an adjunct.* For a {lean}`G`-representation {lean}`B` and a morphism
$`f : \operatorname{Res}_S B \longrightarrow A`, the map induced by the adjunct
$`B \longrightarrow \operatorname{Coind}_S^G A` of {lean}`f`, followed by Shapiro's isomorphism, is
the change-of-group map $`H^n(G, B) \longrightarrow H^n(S, A)` induced by {lean}`f` along
$`S \le G`. -/
theorem map_resCoindToHom_comp_coindIso_hom {B : Rep.{u} k G} (f : res S.subtype B ⟶ A)
    (n : ℕ) :
    map (MonoidHom.id G) (resCoindToHom S.subtype B A f) n ≫ (coindIso A n).hom =
      map S.subtype f n := by
  rw [coindIso_hom, ← map_comp]
  -- The adjunct followed by the counit is `f` again.
  congr 1
  exact ((resCoindAdjunction k S.subtype).homEquiv_counit _ _ _).symm.trans
    ((resCoindHomEquiv.{u} S.subtype B A).toEquiv.symm_apply_apply f)

/-- *Restriction through Shapiro's lemma.* For a {lean}`G`-representation {lean}`B`, the map induced
by the unit $`B \longrightarrow \operatorname{Coind}_S^G \operatorname{Res}_S B` of
restriction–coinduction, followed by Shapiro's isomorphism, is restriction
$`H^n(G, B) \longrightarrow H^n(S, \operatorname{Res}_S B)`. -/
theorem map_unit_comp_coindIso_hom (B : Rep.{u} k G) (n : ℕ) :
    map (MonoidHom.id G) ((resCoindAdjunction k S.subtype).unit.app B) n ≫
      (coindIso (res S.subtype B) n).hom = map S.subtype (𝟙 (res S.subtype B)) n := by
  rw [coindIso_hom, ← map_comp, (resCoindAdjunction k S.subtype).left_triangle_components B]
  -- `(MonoidHom.id G).comp S.subtype` is `S.subtype` by definition.
  rfl

/-- Shapiro's isomorphism intertwines the connecting maps of a short exact sequence and
its coinduction to the ambient group. -/
@[reassoc]
theorem δ_comp_coindIso_hom {X : ShortComplex (Rep k S)} (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    δ (hX.map_of_exact (coindFunctor k S.subtype)) i j hij ≫ (coindIso X.X₁ j).hom =
      (coindIso X.X₃ i).hom ≫ δ hX i j hij := by
  rw [coindIso_hom, coindIso_hom]
  exact TauCeti.groupCohomology.δ_naturality S.subtype
    (hX.map_of_exact (coindFunctor k S.subtype)) hX
    { τ₁ := (resCoindAdjunction k S.subtype).counit.app X.X₁
      τ₂ := (resCoindAdjunction k S.subtype).counit.app X.X₂
      τ₃ := (resCoindAdjunction k S.subtype).counit.app X.X₃
      comm₁₂ := ((resCoindAdjunction k S.subtype).counit.naturality X.f).symm
      comm₂₃ := ((resCoindAdjunction k S.subtype).counit.naturality X.g).symm } i j hij

end TauCeti.groupCohomology

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

section Pullback

variable {k G G' : Type u} [CommRing k] [Group G] [Group G'] {S : Subgroup G} {S' : Subgroup G'}
  {f : G' →* G} {f' : S' →* S} {A : Rep.{u} k G} {A' : Rep.{u} k G'}

/-- For a compatible pair $`(f, \varphi)` and a homomorphism {lean}`f' : S' →* S` lying over
{lean}`f`, the map
$`\operatorname{Res}_f \operatorname{Coind}_S^G \operatorname{Res}_S A \longrightarrow \operatorname{Coind}_{S'}^{G'} \operatorname{Res}_{S'} A'`,
$`F \mapsto (x \mapsto \varphi(F(f(x))))`. Shapiro's isomorphisms carry the map it induces on
cohomology to the map of the pair $`(f', \varphi)`
({forward}`TauCeti.groupCohomology.coindIso_hom_comp_map`). -/
noncomputable def coindPullback (hf' : ∀ x, (f' x : G) = f x) (φ : res f A ⟶ A') :
    res f (coind S.subtype (res S.subtype A)) ⟶ coind S'.subtype (res S'.subtype A') :=
  Rep.ofHom
    { toFun F := ⟨fun x ↦ φ.hom (F.val (f x)), fun s x ↦ by
        have hF := F.property (f' s) (f x)
        simp only [Subgroup.coe_subtype, res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply,
          hf'] at hF ⊢
        rw [map_mul, hF]
        exact Rep.hom_comm_apply φ s _⟩
      map_add' F F' := by
        ext x
        simp
      map_smul' c F := by
        ext x
        simp
      isIntertwining' y := by
        ext F x
        simp }

/-- {name}`coindPullback` sends {lean}`F` to $`x \mapsto \varphi(F(f(x)))`. -/
@[simp]
theorem coindPullback_hom_apply (hf' : ∀ x, (f' x : G) = f x) (φ : res f A ⟶ A')
    (F : coind S.subtype (res S.subtype A)) (x : G') :
    ((coindPullback hf' φ).hom F).val x = φ.hom (F.val (f x)) :=
  (rfl)

/-- *Shapiro's isomorphism is natural along compatible pairs.* For a compatible pair $`(f, \varphi)`
and a homomorphism {lean}`f' : S' →* S` lying over {lean}`f`, with {lean}`φ'` the linear map of
{lean}`φ` seen as a compatible coefficient map for {lean}`f'`, Shapiro's isomorphisms intertwine the
map of the pair $`(f', \varphi')` with the map induced by {name}`coindPullback`. -/
@[reassoc]
theorem coindIso_hom_comp_map (hf' : ∀ x, (f' x : G) = f x) (φ : res f A ⟶ A')
    (φ' : res f' (res S.subtype A) ⟶ res S'.subtype A')
    (hφ : φ'.hom.toLinearMap = φ.hom.toLinearMap) (n : ℕ) :
    (coindIso (res S.subtype A) n).hom ≫ map f' φ' n =
      map f (coindPullback hf' φ) n ≫ (coindIso (res S'.subtype A') n).hom := by
  rw [coindIso_hom, coindIso_hom, ← map_comp, ← map_comp]
  refine map_congr (MonoidHom.ext fun x ↦ hf' x) ?_ n
  ext F
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- Both sides evaluate at `1`.
  have h₁ := resCoindAdjunction_counit_app_hom_apply S.subtype (res S.subtype A) F
  have h₂ := resCoindAdjunction_counit_app_hom_apply S'.subtype (res S'.subtype A')
    ((coindPullback hf' φ).hom F)
  rw [h₁, h₂, coindPullback_hom_apply, map_one]
  exact LinearMap.congr_fun hφ _

end Pullback

end TauCeti.groupCohomology

namespace groupCohomology

open TauCeti.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)

/-- *Shapiro's lemma through an identification of the subgroup.* Let $`S \le G`, let
{lean}`f : S →* Γ` be bijective and {lean}`r : Γ →* G` restrict back to the inclusion of {lean}`S`
({lean}`∀ s, r (f s) = s`), and let $`\varphi : \operatorname{Res}_r X \longrightarrow B`. Suppose
that $`u : X \longrightarrow M`, followed by an isomorphism
$`M \cong \operatorname{Coind}_S^G (\operatorname{Res}_f B)`, is the adjunct of {lean}`φ` read on
{lean}`S`. Then {lean}`u` kills a class of $`H^n(G, X)` exactly when {lean}`φ` kills it along
{lean}`r`. For the semi-local units at a place of a number field, {lean}`Γ` is the local Galois
group and {lean}`f` identifies the decomposition group with it. -/
theorem map_id_eq_zero_iff_of_comp_eq_resCoindToHom {Γ : Type u} [Group Γ] {X M : Rep.{u} k G}
    {B : Rep.{u} k Γ} {f : S →* Γ} (hf : Function.Bijective f) {r : Γ →* G}
    (hr : ∀ s, r (f s) = s) (φ : res r X ⟶ B) (ψ : res S.subtype X ⟶ res f B)
    (hψ : ψ.hom.toLinearMap = φ.hom.toLinearMap) (u : X ⟶ M)
    (e : M ≅ coind S.subtype (res f B)) (hu : u ≫ e.hom = resCoindToHom S.subtype X (res f B) ψ)
    (n : ℕ) (x : groupCohomology X n) :
    map (MonoidHom.id G) u n x = 0 ↔ map r φ n x = 0 := by
  -- Shapiro's lemma: `ψ` on `Hⁿ(S, -)` is `u` followed by two isomorphisms
  have hS : map S.subtype ψ n x = (coindIso (res f B) n).hom
      (map (MonoidHom.id G) e.hom n (map (MonoidHom.id G) u n x)) := by
    rw [← map_resCoindToHom_comp_coindIso_hom, ← hu, map_id_comp, ModuleCat.comp_apply,
      ModuleCat.comp_apply]
  -- `ψ` is `φ` along `r`, followed by the isomorphism along the bijection `f`
  have hD : map S.subtype ψ n = map r φ n ≫ map f (𝟙 (res f B)) n :=
    (map_congr (MonoidHom.ext fun s ↦ (hr s).symm) hψ n).trans (map_comp r f φ (𝟙 _) n)
  have hc : Function.Injective (coindIso (res f B) n).hom :=
    (coindIso (res f B) n).toLinearEquiv.injective
  have he : Function.Injective (map (MonoidHom.id G) e.hom n) :=
    ((functor k G n).mapIso e).toLinearEquiv.injective
  -- the map along the bijection `f` is the `hom` of Mathlib's `mapIso` for the inverse of `f`
  have hd : Function.Injective (map f (𝟙 (res f B)) n) :=
    (mapIso (MulEquiv.ofBijective f hf).symm (LinearEquiv.refl k B.V)
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp) n (A := res f B)).toLinearEquiv.injective
  refine (map_eq_zero_iff _ he).symm.trans <| (map_eq_zero_iff _ hc).symm.trans ?_
  rw [← hS, hD]
  exact map_eq_zero_iff _ hd

end groupCohomology
