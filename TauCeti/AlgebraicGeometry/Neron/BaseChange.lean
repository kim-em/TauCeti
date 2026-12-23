/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Neron.Model
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth base change of Néron models

Let $`j : \eta \longrightarrow S` be a morphism of schemes, $`g : S' \longrightarrow S` a smooth
morphism, and let $`j' : \eta' \longrightarrow S'`, $`g' : \eta' \longrightarrow \eta` exhibit
$`\eta'` as the pullback $`\eta \times_S S'`. If an $`S`-scheme $`X` has the Néron mapping property
relative to $`j`, then its base change $`X \times_S S'` has the Néron mapping property relative to
$`j'`. Consequently the base change of a Néron model of $`A` is a Néron model of
$`A \times_\eta \eta'`.

The arithmetic instances are étale base change of Dedekind schemes, an unramified extension of
discrete valuation rings, and the restriction of a Néron model to an open subscheme of the base:
étale morphisms and open immersions are smooth. The proof uses only that a smooth $`S'`-scheme is
smooth over $`S` when $`g` is smooth. Arbitrary base change does not preserve Néron models: after
a ramified extension of discrete valuation rings the component group of a Tate curve grows, so
the smoothness of $`g` cannot be dropped.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.Neron.MappingProperty.pullback`: the mapping property is
  stable under base change along $`g` when $`P`-schemes over the new base are $`P`-schemes over the
  old one.
* {forward}`TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.pullback`: the Néron mapping
  property is stable under smooth base change.
* {forward}`TauCeti.AlgebraicGeometry.Neron.NeronModel.baseChange`: the base change of a Néron model
  of $`A` along a smooth morphism, as a Néron model of the base change of $`A`.
* {forward}`TauCeti.AlgebraicGeometry.Neron.NeronModel.pullback_map_extendHom`: base change commutes
  with the extension of morphisms to Néron models.
* {forward}`TauCeti.AlgebraicGeometry.Neron.NeronModel.restrict`: the restriction of a Néron model
  of $`A` along a smooth monomorphism to the base through which $`j` factors, such as an open
  subscheme, as a Néron model of $`A` itself.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 2(c).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Neron

universe u

variable {η S η' S' : Scheme.{u}} {j : η ⟶ S} {g : S' ⟶ S} {j' : η' ⟶ S'} {g' : η' ⟶ η}

/-- The mapping property for a class {lean}`P` of test morphisms is stable under base change along
$`g : S' \longrightarrow S` when every {lean}`P`-scheme over {lean}`S'` is a {lean}`P`-scheme over
{lean}`S` through {lean}`g`: if {lean}`X` has the property relative to $`j : \eta \longrightarrow S`
and $`j' : \eta' \longrightarrow S'`, $`g' : \eta' \longrightarrow \eta` exhibit {lean}`η'` as the
pullback of {lean}`j` along {lean}`g`, then $`X \times_S S'` has the property relative to
{lean}`j'`. -/
theorem MappingProperty.pullback {P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop}
    (hP : ∀ Y : Over S', P Y.hom → P ((Over.map g).obj Y).hom) (sq : IsPullback j' g' g j)
    {X : Over S} (h : MappingProperty P j X) : MappingProperty P j' ((Over.pullback g).obj X) where
  bijective Y hY := (sq.bijective_over_pullback_map_iff X Y).2 (h.bijective _ (hP Y hY))

/-- The Néron mapping property is stable under smooth base change: if {lean}`X` has the property
relative to $`j : \eta \longrightarrow S`, $`g : S' \longrightarrow S` is smooth and
$`j' : \eta' \longrightarrow S'`, $`g' : \eta' \longrightarrow \eta` exhibit {lean}`η'` as the
pullback of {lean}`j` along {lean}`g`, then $`X \times_S S'` has the property relative to {lean}`j'`
(Bosch–Lütkebohmert–Raynaud, _Néron Models_, §1.2, Proposition 2(c), for étale {lean}`g`). -/
theorem NeronMappingProperty.pullback [Smooth g] (sq : IsPullback j' g' g j) {X : Over S}
    (h : NeronMappingProperty j X) : NeronMappingProperty j' ((Over.pullback g).obj X) :=
  MappingProperty.pullback (fun Y (_ : Smooth Y.hom) ↦ by dsimp; infer_instance) sq h

namespace NeronModel

variable {A B : Over η}

/-- The base change of a Néron model of {lean}`A` along a smooth morphism
$`g : S' \longrightarrow S`: its total space is $`M.\mathrm{model} \times_S S'`,
and its marking identifies the
base change of {lean}`M.model` along {lean}`j'` with the base change $`A \times_\eta \eta'` of
{lean}`A` along {lean}`g'`, through the marking of {lean}`M`. The body is exposed so that
{lean}`(M.baseChange sq).model` is definitionally {lean}`(Over.pullback g).obj M.model`, and base
changes of morphisms into {lean}`M.model` are morphisms into the base-changed model. -/
@[expose]
def baseChange [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A) :
    NeronModel j' ((Over.pullback g').obj A) where
  model := (Over.pullback g).obj M.model
  genericIso := (Over.pullbackPullbackIsoOfComm sq.w).app M.model ≪≫
    (Over.pullback g').mapIso M.genericIso
  smooth := by dsimp; infer_instance
  isSeparated := by dsimp; infer_instance
  quasiCompact := by dsimp; infer_instance
  mappingProperty := NeronMappingProperty.pullback sq M.mappingProperty

@[simp]
theorem baseChange_model [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A) :
    (M.baseChange sq).model = (Over.pullback g).obj M.model :=
  (rfl)

@[simp]
theorem baseChange_genericIso_hom [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A) :
    (M.baseChange sq).genericIso.hom =
      (Over.pullbackPullbackIsoOfComm sq.w).hom.app M.model ≫
        (Over.pullback g').map M.genericIso.hom :=
  (rfl)

/-- The marked fibre map after smooth base change commutes with the projections to the
original fibre and total space. -/
@[simp]
theorem baseChange_genericι_comp_fst [Smooth g] (sq : IsPullback j' g' g j)
    (M : NeronModel j A) :
    (M.baseChange sq).genericι ≫ pullback.fst M.model.hom g =
      pullback.fst A.hom g' ≫ M.genericι := by
  rw [← cancel_epi ((Over.forget _).mapIso (M.baseChange sq).genericIso).hom]
  rw [Functor.mapIso_hom, Over.forget_map]
  refine ((M.baseChange sq).genericIso_hom_left_genericι_assoc
    (pullback.fst M.model.hom g)).trans ?_
  refine (Over.pullbackPullbackIsoOfComm_hom_app_left_fst sq.w M.model).symm.trans ?_
  rw [baseChange_genericIso_hom, Over.comp_left]
  symm
  refine (Category.assoc _ _ _).trans (congrArg (fun k ↦
    ((Over.pullbackPullbackIsoOfComm sq.w).hom.app M.model).left ≫ k) ?_)
  simp [Over.pullback_map_left]

-- The generated reassociation would leave the left side nested at the base-changed total space.
/-- The marked fibre projection formula followed by a morphism out of the original total space. -/
@[simp]
theorem baseChange_genericι_comp_fst_assoc [Smooth g] (sq : IsPullback j' g' g j)
    (M : NeronModel j A) {Z : Scheme.{u}} (k : M.model.left ⟶ Z) :
    (M.baseChange sq).genericι ≫ pullback.fst M.model.hom g ≫ k =
      pullback.fst A.hom g' ≫ M.genericι ≫ k :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ k) (baseChange_genericι_comp_fst sq M)).trans (Category.assoc _ _ _)

/-- Base change commutes with extension of morphisms to Néron models: the base change of the
extension of $`\varphi : A \longrightarrow B` is the extension of the base change of {lean}`φ`. -/
theorem pullback_map_extendHom [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A)
    (N : NeronModel j B) (φ : A ⟶ B) :
    (Over.pullback g).map (M.extendHom N φ) =
      (M.baseChange sq).extendHom (N.baseChange sq) ((Over.pullback g').map φ) := by
  refine ((M.baseChange sq).eq_extendHom_iff (N := N.baseChange sq)).2 ?_
  simp only [baseChange_genericIso_hom]
  -- The objects of the left side are `(M.baseChange sq).model` and `(N.baseChange sq).model`,
  -- which `rw` does not unfold to base changes, so naturality is applied by unification.
  refine (NatTrans.naturality_assoc (F := Over.pullback g ⋙ Over.pullback j') _
    (M.extendHom N φ) _).trans ((Category.assoc _ _ _).trans ?_).symm
  simp [← Functor.map_comp]

/-- The restriction of a Néron model of {lean}`A` along a smooth monomorphism
$`\iota : U \longrightarrow S`, such as the inclusion of an open subscheme, through which {lean}`j`
factors as {lean}`jU ≫ ι = j`. It is the base change {name}`NeronModel.baseChange` of $`M` along the
cartesian square {lean}`jU ≫ ι = 𝟙 η ≫ j`, with its marking transported along the projection
$`A \times_\eta \eta \cong A`, so its total space is $`M.\mathrm{model} \times_S U`.
Over a connected Dedekind
scheme, with {lean}`j` the inclusion of the generic point, this restricts the Néron model to any
nonempty open subscheme. The body is exposed so that {lean}`(M.restrict ι jU h).model` is
definitionally {lean}`(Over.pullback ι).obj M.model`. -/
@[expose]
def restrict (M : NeronModel j A) {U : Scheme.{u}} (ι : U ⟶ S) [Smooth ι] [Mono ι]
    (jU : η ⟶ U) (h : jU ≫ ι = j) : NeronModel jU A :=
  (M.baseChange (h ▸ IsPullback.of_id_snd_comp_mono jU ι)).ofIso
    (Over.isoMk (asIso (pullback.fst A.hom (𝟙 η))) (by simp [pullback.condition]))

@[simp]
theorem restrict_model (M : NeronModel j A) {U : Scheme.{u}} (ι : U ⟶ S) [Smooth ι] [Mono ι]
    (jU : η ⟶ U) (h : jU ≫ ι = j) : (M.restrict ι jU h).model = (Over.pullback ι).obj M.model :=
  (rfl)

/-- The marked fibre map of the restriction, followed by the inclusion of the restricted total
space, is the marked fibre map of {lean}`M`. -/
@[simp]
theorem restrict_genericι_comp_fst (M : NeronModel j A) {U : Scheme.{u}} (ι : U ⟶ S) [Smooth ι]
    [Mono ι] (jU : η ⟶ U) (h : jU ≫ ι = j) :
    (M.restrict ι jU h).genericι ≫ pullback.fst M.model.hom ι = M.genericι := by
  simp only [restrict, Model.ofIso_genericι, Over.isoMk_inv_left, asIso_inv]
  -- The total space of the base change is the pullback only up to unfolding `baseChange`, so the
  -- composite is reassociated explicitly before `baseChange_genericι_comp_fst` applies.
  exact (Category.assoc _ _ _).trans (by simp)

end NeronModel

end TauCeti.AlgebraicGeometry.Neron
