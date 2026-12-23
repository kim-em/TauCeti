/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Descent.Affine
public import TauCeti.AlgebraicGeometry.Descent.Gluing
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Effective descent for quasi-affine schemes

Let $`p : S' \longrightarrow S` be a morphism of schemes with $`S'` affine, and $`D` a descent datum
relative to $`p`, in the sense of {name}`TauCeti.DescentDatum` with parameters $`p` and $`X`, on a
scheme $`X \longrightarrow S'`. Since $`S'` is affine, the affinization
$`X \longrightarrow \operatorname{Spec} \Gamma(X, \top)` lies over $`S'`. This file shows that when
$`p` is flat and $`X` is quasi-compact and quasi-separated, $`D` induces a descent datum
{forward}`TauCeti.DescentDatum.affinization` of $`D` on $`\operatorname{Spec} \Gamma(X, \top)` for
which the affinization is a morphism of descent data
({forward}`TauCeti.DescentDatum.toAffinization`), and that it is the only such descent datum
({forward}`TauCeti.DescentDatum.eq_affinization`).

The construction rests on flat base change for global functions. The map
$`S' \times_S X \longrightarrow S' \times_S \operatorname{Spec} \Gamma(X, \top)` between the action
spaces is the base change of $`X \longrightarrow \operatorname{Spec} \Gamma(X, \top)` along the flat
projection
$`S' \times_S \operatorname{Spec} \Gamma(X, \top) \longrightarrow \operatorname{Spec} \Gamma(X, \top)`,
so it induces an isomorphism on global functions
({name}`TauCeti.AlgebraicGeometry.isIso_appTop_of_isPullback_of_flat`). Hence the composite of the
action of $`D` with the affinization extends uniquely to a morphism
$`S' \times_S \operatorname{Spec} \Gamma(X, \top) \longrightarrow \operatorname{Spec} \Gamma(X, \top)`
({name}`AlgebraicGeometry.Scheme.Hom.precompEquivOfIsIsoAppTop`), which is the action of
{forward}`TauCeti.DescentDatum.affinization` of $`D`. Its axioms, equalities of morphisms into
affine schemes, are checked after restriction to the action spaces of $`D`, where they are the
axioms of $`D`.

For quasi-affine $`X` the affinization is an open immersion. If moreover $`S` is affine and $`p` is
surjective, {forward}`TauCeti.DescentDatum.affinization` of $`D` is effective by descent for affine
schemes ({name}`TauCeti.DescentDatum.exists_isAffine_baseChange_hom_isIso`), so $`X` is an open of
the base change of an affine scheme $`Y_0` over $`S`, stable under its canonical descent datum.
Stable opens of a base change descend
({name}`TauCeti.DescentDatum.Hom.exists_baseChange_hom_isIso_of_isOpenImmersion`), and therefore so
does $`X`, to a quasi-compact open of $`Y_0`
({forward}`TauCeti.DescentDatum.exists_isQuasiAffine_baseChange_hom_isIso`).

Gluing these descents along a cover of $`X` by stable opens
({name}`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top`), a descent datum on a
scheme covered by stable quasi-affine opens is effective
({forward}`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine`). This
is the local step of descent for schemes with a relatively ample line bundle: if $`D` is compatible
with an ample line bundle $`L` on $`X`, the nonvanishing loci $`X_s` of the sections $`s` of the
powers of $`L` which are invariant under $`D` are stable quasi-affine opens of $`X`, to which the
result applies once they cover $`X`.

## Main definitions

* {forward}`TauCeti.DescentDatum.affinization` $`D`: the descent datum on
  $`\operatorname{Spec} \Gamma(X, \top)` induced by $`D`, with action characterized by
  {forward}`TauCeti.DescentDatum.affinizationActionMap_comp_affinization_act`.
* {forward}`TauCeti.DescentDatum.toAffinization` $`D`: the affinization
  $`X \longrightarrow \operatorname{Spec} \Gamma(X, \top)`, as a morphism of descent data from $`D`
  to {forward}`TauCeti.DescentDatum.affinization` of $`D`.

## Main results

* {forward}`TauCeti.DescentDatum.eq_affinization`: {forward}`TauCeti.DescentDatum.affinization` of
  $`D` is the unique descent datum on $`\operatorname{Spec} \Gamma(X, \top)` for which the
  affinization is a morphism of descent data.
* {forward}`TauCeti.DescentDatum.exists_isQuasiAffine_baseChange_hom_isIso`: *effective descent for
  quasi-affine schemes* along a flat surjective morphism of affine schemes.
* {forward}`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine`:
  effective descent for schemes covered by stable quasi-affine opens, along such a morphism.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII.
* The Stacks Project, Chapter _Descent_, Section _Descent data for schemes over schemes_.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.DescentDatum

open TauCeti.AlgebraicGeometry

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

section Affinization

variable [IsAffine S']

variable (p X) in
/-- The base change $`S' \times_S X \longrightarrow S' \times_S \operatorname{Spec} \Gamma(X, \top)`
of the affinization of {lean}`X` to the action spaces. It is an abbreviation, so that it is
reducibly the morphism {name}`pullback.map` through which morphisms of descent data intertwine
actions ({name}`Hom.map_act`). -/
noncomputable abbrev affinizationActionMap :
    pullback p (X.hom ≫ p) ⟶ pullback p ((Spec.map X.hom.appTop ≫ S'.isoSpec.inv) ≫ p) :=
  pullback.map _ _ _ _ (𝟙 S') X.left.toSpecΓ (𝟙 S) (by simp) (by simp)

/-- The map between action spaces is the base change of the affinization of {lean}`X` along
$`S' \times_S \operatorname{Spec} \Gamma(X, \top) \longrightarrow \operatorname{Spec} \Gamma(X, \top)`.
-/
theorem isPullback_affinizationActionMap :
    IsPullback (pullback.snd p (X.hom ≫ p)) (affinizationActionMap p X) X.left.toSpecΓ
      (pullback.snd p ((Spec.map X.hom.appTop ≫ S'.isoSpec.inv) ≫ p)) := by
  refine IsPullback.of_bot ?_ (by simp) (IsPullback.of_hasPullback _ _).flip
  simpa using (IsPullback.of_hasPullback p (X.hom ≫ p)).flip

variable (p X) in
/-- The base change of the affinization of {lean}`X` to the iterated action spaces. -/
private noncomputable abbrev affinizationActionMap₂ :
    pullback p (pullback.fst p (X.hom ≫ p) ≫ p) ⟶
      pullback p (pullback.fst p ((Spec.map X.hom.appTop ≫ S'.isoSpec.inv) ≫ p) ≫ p) :=
  pullback.map _ _ _ _ (𝟙 S') (affinizationActionMap p X) (𝟙 S) (by simp) (by simp)

private theorem isPullback_affinizationActionMap₂ :
    IsPullback (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ pullback.snd p (X.hom ≫ p))
      (affinizationActionMap₂ p X) X.left.toSpecΓ
      (pullback.snd p (pullback.fst p ((Spec.map X.hom.appTop ≫ S'.isoSpec.inv) ≫ p) ≫ p) ≫
        pullback.snd p ((Spec.map X.hom.appTop ≫ S'.isoSpec.inv) ≫ p)) := by
  refine IsPullback.paste_horiz ?_ isPullback_affinizationActionMap
  refine IsPullback.of_bot ?_ (by simp) (IsPullback.of_hasPullback _ _).flip
  simpa using (IsPullback.of_hasPullback p (pullback.fst p (X.hom ≫ p) ≫ p)).flip

/-- The affinization of {lean}`X`, as a scheme over {lean}`S'`, is affine. -/
instance isAffine_affinization_left :
    IsAffine (Over.mk (Spec.map X.hom.appTop ≫ S'.isoSpec.inv)).left :=
  inferInstanceAs (IsAffine (Spec Γ(X.left, ⊤)))

variable [Flat p] [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- For {lean}`p` flat and {lean}`X` quasi-compact and quasi-separated, the base change of the
affinization of {lean}`X` to the action spaces induces an isomorphism on global sections. Its target
need not be affine, so this map need not be the absolute affinization of the action space. -/
instance isIso_appTop_affinizationActionMap : IsIso (affinizationActionMap p X).appTop :=
  isIso_appTop_of_isPullback_of_flat isPullback_affinizationActionMap

private instance isIso_appTop_affinizationActionMap₂ : IsIso (affinizationActionMap₂ p X).appTop :=
  isIso_appTop_of_isPullback_of_flat isPullback_affinizationActionMap₂

omit [IsAffine S'] [Flat p] [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
/-- Let $`t : X \longrightarrow Y` be a morphism over {lean}`S'` to an affine scheme whose base
change to $`S' \times_S (S' \times_S X)` induces an isomorphism on global sections. A morphism
$`S' \times_S Y \longrightarrow Y` over the first projection which extends the composite of the
action of {lean}`D` with {lean}`t` satisfies the cocycle condition. -/
private theorem act_assoc_of_comp_eq (D : DescentDatum p X) {Y : Over S'} [IsAffine Y.left]
    (t : X ⟶ Y) (ht : IsIso (pullback.map p (pullback.fst p (X.hom ≫ p) ≫ p) p
      (pullback.fst p (Y.hom ≫ p) ≫ p) (𝟙 S')
      (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') t.left (𝟙 S) (by simp) (by simp))
      (𝟙 S) (by simp) (by simp)).appTop)
    (A : pullback p (Y.hom ≫ p) ⟶ Y.left) (hA : A ≫ Y.hom = pullback.fst p (Y.hom ≫ p))
    (hjA : pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') t.left (𝟙 S) (by simp) (by simp) ≫ A =
      D.act ≫ t.left) :
    pullback.lift (pullback.fst p (pullback.fst p (Y.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (Y.hom ≫ p) ≫ p) ≫ A)
        (by rw [Category.assoc, reassoc_of% hA]; exact pullback.condition) ≫ A =
      pullback.lift (pullback.fst p (pullback.fst p (Y.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (Y.hom ≫ p) ≫ p) ≫ pullback.snd p (Y.hom ≫ p))
        (by
          rw [Category.assoc, ← pullback.condition (f := p) (g := Y.hom ≫ p)]
          exact pullback.condition) ≫ A := by
  refine Scheme.Hom.eq_of_comp_eq_of_mono_appTop (pullback.map p (pullback.fst p (X.hom ≫ p) ≫ p) p
      (pullback.fst p (Y.hom ≫ p) ≫ p) (𝟙 S')
      (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') t.left (𝟙 S) _ _) (𝟙 S) _ _) ?_
  -- Both sides restrict to the two sides of the cocycle condition of `D`, followed by `t`.
  have h₁ : pullback.map p (pullback.fst p (X.hom ≫ p) ≫ p) p (pullback.fst p (Y.hom ≫ p) ≫ p)
      (𝟙 S') (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') t.left (𝟙 S) (by simp) (by simp))
      (𝟙 S) (by simp) (by simp) ≫ pullback.lift (pullback.fst p (pullback.fst p (Y.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (Y.hom ≫ p) ≫ p) ≫ A)
        (by rw [Category.assoc, reassoc_of% hA]; exact pullback.condition) =
      pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ D.act)
        (by rw [Category.assoc, D.act_hom_assoc]; exact pullback.condition) ≫
        pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') t.left (𝟙 S) (by simp) (by simp) :=
    pullback.hom_ext (by simp) (by simp [hjA])
  have h₂ : pullback.map p (pullback.fst p (X.hom ≫ p) ≫ p) p (pullback.fst p (Y.hom ≫ p) ≫ p)
      (𝟙 S') (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') t.left (𝟙 S) (by simp) (by simp))
      (𝟙 S) (by simp) (by simp) ≫ pullback.lift (pullback.fst p (pullback.fst p (Y.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (Y.hom ≫ p) ≫ p) ≫ pullback.snd p (Y.hom ≫ p))
        (by
          rw [Category.assoc, ← pullback.condition (f := p) (g := Y.hom ≫ p)]
          exact pullback.condition) =
      pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ pullback.snd p (X.hom ≫ p))
        (by
          rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]
          exact pullback.condition) ≫
        pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') t.left (𝟙 S) (by simp) (by simp) :=
    pullback.hom_ext (by simp) (by simp)
  rw [reassoc_of% h₁, reassoc_of% h₂, hjA, reassoc_of% D.act_assoc]

/-- The descent datum on the affinization $`\operatorname{Spec} \Gamma(X, \top)` induced by a
descent datum {lean}`D` on {lean}`X`: its action is the unique morphism
$`S' \times_S \operatorname{Spec} \Gamma(X, \top) \longrightarrow \operatorname{Spec} \Gamma(X, \top)`
extending the composite of the action of {lean}`D` with the affinization of {lean}`X`. -/
noncomputable def affinization (D : DescentDatum p X) :
    DescentDatum p (Over.mk (Spec.map X.hom.appTop ≫ S'.isoSpec.inv)) where
  act := ((affinizationActionMap p X).precompEquivOfIsIsoAppTop _).symm (D.act ≫ X.left.toSpecΓ)
  act_hom := (affinizationActionMap p X).eq_of_comp_eq_of_mono_appTop (by simp)
  lift_act := X.left.toSpecΓ.eq_of_comp_eq_of_mono_appTop (by
    have : X.left.toSpecΓ ≫ pullback.lift (Spec.map X.hom.appTop ≫ S'.isoSpec.inv)
        (𝟙 (Spec Γ(X.left, ⊤))) (by simp) =
        pullback.lift X.hom (𝟙 X.left) (by simp) ≫ affinizationActionMap p X :=
      pullback.hom_ext (by simp) (by simp)
    simp [reassoc_of% this])
  act_assoc := act_assoc_of_comp_eq D (Y := Over.mk (Spec.map X.hom.appTop ≫ S'.isoSpec.inv))
      (Over.homMk X.left.toSpecΓ (by simp)) (isIso_appTop_affinizationActionMap₂ (p := p)) _
      ((affinizationActionMap p X).eq_of_comp_eq_of_mono_appTop (by simp)) (by simp)

/-- The action of the descent datum on the affinization extends the action of {lean}`D`. -/
@[reassoc (attr := simp)]
theorem affinizationActionMap_comp_affinization_act (D : DescentDatum p X) :
    affinizationActionMap p X ≫ D.affinization.act = D.act ≫ X.left.toSpecΓ :=
  Scheme.Hom.comp_precompEquivOfIsIsoAppTop_symm_apply _ _ _

/-- The affinization $`X \longrightarrow \operatorname{Spec} \Gamma(X, \top)` is a morphism of
descent data from {lean}`D` to {lean}`D.affinization`. -/
noncomputable def toAffinization (D : DescentDatum p X) : Hom D D.affinization where
  hom := Over.homMk X.left.toSpecΓ (by simp)
  map_act := affinizationActionMap_comp_affinization_act D

@[simp]
theorem toAffinization_hom_left (D : DescentDatum p X) :
    D.toAffinization.hom.left = X.left.toSpecΓ :=
  (rfl)

/-- {lean}`D.affinization` is the only descent datum on $`\operatorname{Spec} \Gamma(X, \top)` for
which the affinization $`X \longrightarrow \operatorname{Spec} \Gamma(X, \top)` is a morphism of
descent data. -/
theorem eq_affinization (D : DescentDatum p X)
    (E : DescentDatum p (Over.mk (Spec.map X.hom.appTop ≫ S'.isoSpec.inv))) (f : Hom D E)
    (hf : f.hom.left = X.left.toSpecΓ) : E = D.affinization := by
  refine DescentDatum.ext ((affinizationActionMap p X).eq_of_comp_eq_of_mono_appTop ?_)
  rw [affinizationActionMap_comp_affinization_act, ← hf, ← f.map_act]
  congr 1
  exact pullback.hom_ext (by simp) (by simp [hf])

end Affinization

/-- *Effective descent for quasi-affine schemes.* Let $`p : S' \longrightarrow S` be a flat
surjective morphism of affine schemes and {lean}`D` a descent datum relative to {lean}`p` on a
quasi-affine scheme {lean}`X` over {lean}`S'`. Then {lean}`D` is effective: it is isomorphic to the
canonical descent datum on the base change of a quasi-affine scheme over {lean}`S`. -/
theorem exists_isQuasiAffine_baseChange_hom_isIso [IsAffine S] [IsAffine S'] [Flat p]
    [Surjective p] [X.left.IsQuasiAffine] (D : DescentDatum p X) :
    ∃ X₀ : Over S, X₀.left.IsQuasiAffine ∧ ∃ f : Hom (baseChange p X₀) D, IsIso f.hom := by
  -- The descent datum on the affinization is effective, by descent for affine schemes.
  obtain ⟨Y₀, hY₀, g, hg⟩ := D.affinization.exists_isAffine_baseChange_hom_isIso
  -- So `X` is an open of the base change of `Y₀`, stable under the canonical descent datum.
  let f := g.inv.comp D.toAffinization
  have : IsOpenImmersion f.hom.left := by
    rw [Hom.comp_hom, Over.comp_left, toAffinization_hom_left, Hom.inv_hom]
    infer_instance
  obtain ⟨U₀, h, hh, -⟩ := f.exists_baseChange_hom_isIso_of_isOpenImmersion
  refine ⟨_, ?_, h, hh⟩
  -- The open `U₀` is quasi-compact, being the image of `X` under a surjection.
  have : CompactSpace (pullback (U₀.ι ≫ Y₀.hom) p : Scheme.{u}) :=
    (Scheme.homeoOfIso (asIso h.hom.left)).symm.compactSpace
  have : CompactSpace U₀ :=
    (Scheme.Hom.surjective (pullback.fst (U₀.ι ≫ Y₀.hom) p)).compactSpace
      (pullback.fst (U₀.ι ≫ Y₀.hom) p).continuous
  exact Scheme.IsQuasiAffine.of_isImmersion (X := U₀.toScheme) U₀.ι

/-- *Effective descent for schemes covered by stable quasi-affine opens.* Let
$`p : S' \longrightarrow S` be a flat surjective morphism of affine schemes and {lean}`D` a descent
datum relative to {lean}`p` on a scheme {lean}`X` over {lean}`S'`. If {lean}`X` is covered by opens
$`U(i)` which are stable under {lean}`D` and quasi-affine, then {lean}`D` is effective: it is
isomorphic to the canonical descent datum on the base change of a scheme over {lean}`S`. -/
theorem exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine [IsAffine S] [IsAffine S']
    [Flat p] [Surjective p] (D : DescentDatum p X) {ι : Sort*} (U : ι → X.left.Opens)
    (hU : ⨆ i, U i = ⊤) (hs : ∀ i, D.IsStable (U i)) [∀ i, (U i).toScheme.IsQuasiAffine] :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  refine exists_baseChange_hom_isIso_of_iSup_eq_top U hU hs fun i ↦ ?_
  -- The restriction of `D` to `U i` lives on `U i`, regarded as a scheme over `S'`.
  have : (Over.mk ((U i).ι ≫ X.hom)).left.IsQuasiAffine :=
    inferInstanceAs (U i).toScheme.IsQuasiAffine
  obtain ⟨Y, -, g, hg⟩ := (D.restrict (U i) (hs i)).exists_isQuasiAffine_baseChange_hom_isIso
  exact ⟨Y, g, hg⟩

end TauCeti.DescentDatum
