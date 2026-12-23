/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of rational maps

Consider cartesian squares $`X' = X \times_S S'` and $`Y' = Y \times_S S'` along a morphism
$`p : S' \longrightarrow S`, with projections $`\pi_X : X' \longrightarrow X` and
$`\pi_Y : Y' \longrightarrow Y`, and an $`S`-rational map $`f : X \dashrightarrow Y`. Its base
change is the $`S'`-rational map $`f' : X' \dashrightarrow Y'` defined on $`\pi_X^{-1}(U)` for a
representative $`f_U` of $`f`, as the map $`(\pi_X, f_U \circ \pi_X)` into the fibre product. This
file characterizes it, without fixing a choice, as the unique $`S'`-rational map with
$`\pi_Y \circ f' = f \circ \pi_X`, in Mathlib's terms
$`\operatorname{compHom}(f', \pi_Y) = \operatorname{comp}(\operatorname{toRationalMap}(\pi_X), f)`.
For a field extension $`K'/K` and a geometrically integral $`X`, this is the base change $`f_{K'}`
of $`f` along $`\operatorname{Spec} K' \longrightarrow \operatorname{Spec} K`.

Uniqueness only uses that $`Y'` is the fibre product: two $`S'`-rational maps into $`Y'` whose
composites with $`\pi_Y` agree, agree on a dense open by the universal property. It needs no
hypothesis on $`X'`.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.PartialMap.baseChange`: the base change of an $`S`-partial map,
  defined on the preimage of its domain.

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.eq_of_compHom_eq_of_isPullback`: $`S'`-rational
  maps into $`Y'` are determined by their composites with $`\pi_Y`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.existsUnique_compHom_eq_comp`: for $`X'`
  preirreducible and $`\pi_X` dominant, there is a unique $`S'`-rational map $`f'` with
  $`\operatorname{compHom}(f', \pi_Y) = \operatorname{comp}(\operatorname{toRationalMap}(\pi_X), f)`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.comp_compHom_eq_comp`: if $`f'` is dominant, then
  $`g' \circ f'` satisfies the identity characterizing the base change of $`g \circ f`, so
  $`(g \circ f)' = g' \circ f'`.

The base change $`\pi_X` of a universally open morphism such as
$`\operatorname{Spec} K' \longrightarrow \operatorname{Spec} K` pulls dense opens back to dense
opens
({name (scope := "TauCeti.AlgebraicGeometry.Morphisms.UniversallyOpen")}`AlgebraicGeometry.Scheme.dense_preimage_of_isPullback_of_universallyOpen`),
which supplies the density hypothesis of {forward}`AlgebraicGeometry.Scheme.PartialMap.baseChange`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y X' Y' S S' : Scheme.{u}}

/-- Two {lean}`S'`-partial maps into a fibre product $`Y' = Y \times_S S'` are equivalent when their
composites with the projection $`Y' \longrightarrow Y` are. -/
theorem PartialMap.equiv_of_compHom_equiv_of_isPullback {πY : Y' ⟶ Y} {sY' : Y' ⟶ S'}
    {sY : Y ⟶ S} {p : S' ⟶ S} (hY : IsPullback πY sY' sY p) {sX' : X' ⟶ S'}
    {f₁ f₂ : X'.PartialMap Y'} [f₁.IsOver sX' sY'] [f₂.IsOver sX' sY']
    (h : (f₁.compHom πY).equiv (f₂.compHom πY)) : f₁.equiv f₂ := by
  -- `PartialMap.equiv` compares the restrictions on `W` through their (definitionally equal)
  -- domains, so the components of `h` are restated for `f₁` and `f₂` by unfolding `compHom`
  obtain ⟨W, hW, hW₁ : W ≤ f₁.domain, hW₂ : W ≤ f₂.domain, e⟩ := h
  have e' : X'.homOfLE hW₁ ≫ f₁.hom ≫ πY = X'.homOfLE hW₂ ≫ f₂.hom ≫ πY := e
  have key : X'.homOfLE hW₁ ≫ f₁.hom = X'.homOfLE hW₂ ≫ f₂.hom := by
    refine hY.hom_ext (by simpa using e') ?_
    simp [f₁.over sX' sY', f₂.over sX' sY']
  exact ⟨W, hW, hW₁, hW₂, key⟩

/-- Two {lean}`S'`-rational maps into a fibre product $`Y' = Y \times_S S'` are equal when their
composites with the projection $`Y' \longrightarrow Y` are. -/
theorem RationalMap.eq_of_compHom_eq_of_isPullback {πY : Y' ⟶ Y} {sY' : Y' ⟶ S'}
    {sY : Y ⟶ S} {p : S' ⟶ S} (hY : IsPullback πY sY' sY p) {sX' : X' ⟶ S'}
    {f₁ f₂ : X' ⤏ Y'} [f₁.IsOver sX' sY'] [f₂.IsOver sX' sY']
    (h : f₁.compHom πY = f₂.compHom πY) : f₁ = f₂ := by
  obtain ⟨g₁, _, rfl⟩ := f₁.exists_partialMap_over sX' sY'
  obtain ⟨g₂, _, rfl⟩ := f₂.exists_partialMap_over sX' sY'
  rw [← RationalMap.compHom_toRationalMap, ← RationalMap.compHom_toRationalMap,
    PartialMap.toRationalMap_eq_iff] at h
  exact PartialMap.toRationalMap_eq_iff.mpr
    (PartialMap.equiv_of_compHom_equiv_of_isPullback (sX' := sX') hY h)

/-- The base change of an {lean}`S`-partial map {lean}`f : X ⤏ Y` to an {lean}`S'`-partial map
{lean}`X' ⤏ Y'`, where $`Y' = Y \times_S S'` and {lean}`πX : X' ⟶ X` lies over
$`S' \longrightarrow S`: it is defined on $`\pi_X^{-1}(\operatorname{dom} f)`, where it is the
morphism into {lean}`Y'` with components $`f \circ \pi_X` and the structure morphism of {lean}`X'`.
-/
@[expose, simps domain]
noncomputable def PartialMap.baseChange {πY : Y' ⟶ Y} {sY' : Y' ⟶ S'} {sY : Y ⟶ S}
    {p : S' ⟶ S} (hY : IsPullback πY sY' sY p) {sX : X ⟶ S} (f : X.PartialMap Y)
    [f.IsOver sX sY] (πX : X' ⟶ X) (sX' : X' ⟶ S') (w : πX ≫ sX = sX' ≫ p)
    (hd : Dense (πX ⁻¹ᵁ f.domain : Set X')) : X'.PartialMap Y' where
  domain := πX ⁻¹ᵁ f.domain
  dense_domain := hd
  hom := hY.lift (πX ∣_ f.domain ≫ f.hom) ((πX ⁻¹ᵁ f.domain).ι ≫ sX') <| by
    rw [Category.assoc, f.over sX sY, morphismRestrict_ι_assoc, w, Category.assoc]

section baseChange

variable {πY : Y' ⟶ Y} {sY' : Y' ⟶ S'} {sY : Y ⟶ S} {p : S' ⟶ S}
  (hY : IsPullback πY sY' sY p) {sX : X ⟶ S} (f : X.PartialMap Y)
  [f.IsOver sX sY] (πX : X' ⟶ X) (sX' : X' ⟶ S') (w : πX ≫ sX = sX' ≫ p)
  (hd : Dense (πX ⁻¹ᵁ f.domain : Set X'))

/-- The base change of {lean}`f` followed by the projection to {lean}`Y` is $`f \circ \pi_X`. -/
@[reassoc (attr := simp)]
theorem PartialMap.baseChange_hom_fst :
    (f.baseChange hY πX sX' w hd).hom ≫ πY = πX ∣_ f.domain ≫ f.hom :=
  hY.lift_fst _ _ _

/-- The base change of {lean}`f` followed by the structure morphism of {lean}`Y'` is the structure
morphism of {lean}`X'`. -/
@[reassoc (attr := simp)]
theorem PartialMap.baseChange_hom_snd :
    (f.baseChange hY πX sX' w hd).hom ≫ sY' = (πX ⁻¹ᵁ f.domain).ι ≫ sX' :=
  hY.lift_snd _ _ _

/-- The base change of an {lean}`S`-partial map is an {lean}`S'`-partial map. -/
instance PartialMap.isOver_baseChange : (f.baseChange hY πX sX' w hd).IsOver sX' sY' :=
  ⟨f.baseChange_hom_snd hY πX sX' w hd⟩

/-- The base change $`f'` of {lean}`f` satisfies $`\pi_Y \circ f' = f \circ \pi_X` as rational maps.
-/
theorem PartialMap.baseChange_toRationalMap_compHom [PreirreducibleSpace X'] [Nonempty X]
    [IsDominant πX] :
    (f.baseChange hY πX sX' w hd).toRationalMap.compHom πY =
      πX.toRationalMap.comp f.toRationalMap := by
  rw [RationalMap.toRationalMap_comp, ← RationalMap.compHom_toRationalMap,
    PartialMap.toRationalMap_eq_iff]
  have hle : πX ⁻¹ᵁ f.domain ≤
      πX.toPartialMap.domain.ι ''ᵁ πX.toPartialMap.hom ⁻¹ᵁ f.domain :=
    fun x hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩
  refine ⟨πX ⁻¹ᵁ f.domain, hd, le_rfl, hle, ?_⟩
  -- the restriction to `πX⁻¹(dom f)` of the base change is, by unfolding `compHom` and
  -- `restrict`, the base change itself followed by `πY`
  change X'.homOfLE le_rfl ≫ (f.baseChange hY πX sX' w hd).hom ≫ πY = _
  have key : X'.homOfLE (le_refl (πX ⁻¹ᵁ f.domain)) ≫ πX ∣_ f.domain =
      X'.homOfLE hle ≫ (πX.toPartialMap.domain.ι.isoImage _).inv ≫
        πX.toPartialMap.hom ∣_ f.domain := by
    rw [← cancel_mono f.domain.ι]
    calc _ = X'.homOfLE (le_top : πX ⁻¹ᵁ f.domain ≤ ⊤) ≫ X'.topIso.hom ≫ πX := by simp
      _ = _ := by
        simp only [Category.assoc, morphismRestrict_ι, Opens.isoImage_ι_inv_ι_assoc,
          homOfLE_homOfLE_assoc]
        -- `πX.toPartialMap.hom` is `X'.topIso.hom ≫ πX` by definition
        rfl
  exact (congrArg (X'.homOfLE le_rfl ≫ ·) (f.baseChange_hom_fst hY πX sX' w hd)).trans
    ((reassoc_of% key) f.hom)

end baseChange

/-- *Characterization of the base change of a rational map.* Let $`Y' = Y \times_S S'`, let
{lean}`X'` be a preirreducible {lean}`S'`-scheme with a dominant morphism {lean}`πX : X' ⟶ X` over
$`S' \longrightarrow S`, and let {lean}`f : X ⤏ Y` be an {lean}`S`-rational map. There is a unique
{lean}`S'`-rational map $`f' : X' \dashrightarrow Y'` with $`\pi_Y \circ f' = f \circ \pi_X`. -/
theorem RationalMap.existsUnique_compHom_eq_comp {πY : Y' ⟶ Y} {sY' : Y' ⟶ S'} {sY : Y ⟶ S}
    {p : S' ⟶ S} (hY : IsPullback πY sY' sY p) {sX : X ⟶ S} (f : X ⤏ Y) [f.IsOver sX sY]
    (πX : X' ⟶ X) (sX' : X' ⟶ S') (w : πX ≫ sX = sX' ≫ p) [PreirreducibleSpace X']
    [Nonempty X] [IsDominant πX] :
    ∃! f' : X' ⤏ Y', f'.IsOver sX' sY' ∧ f'.compHom πY = πX.toRationalMap.comp f := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  have hd := πX.dense_preimage_of_isDominant g.dense_domain.nonempty
  refine ⟨(g.baseChange hY πX sX' w hd).toRationalMap, ⟨inferInstance,
    g.baseChange_toRationalMap_compHom hY πX sX' w hd⟩, fun f' ⟨_, hf'⟩ ↦ ?_⟩
  exact eq_of_compHom_eq_of_isPullback hY (sX' := sX')
    (hf'.trans (g.baseChange_toRationalMap_compHom hY πX sX' w hd).symm)

/-- *Base change commutes with composition.* If {lean}`f'` and {lean}`g'` satisfy the characterizing
identities $`\pi_Y \circ f' = f \circ \pi_X` and $`\pi_Z \circ g' = g \circ \pi_Y`, then
$`g' \circ f'` satisfies the one of $`g \circ f`. Together with
{name}`RationalMap.eq_of_compHom_eq_of_isPullback` this gives $`(g \circ f)' = g' \circ f'`. -/
theorem RationalMap.comp_compHom_eq_comp {Z Z' : Scheme.{u}} {πX : X' ⟶ X} {πY : Y' ⟶ Y}
    {πZ : Z' ⟶ Z} [PreirreducibleSpace X'] [IrreducibleSpace X] [IrreducibleSpace Y']
    [Nonempty Y] [IsDominant πX] [IsDominant πY]
    {f : X ⤏ Y} [f.IsDominant] {g : Y ⤏ Z} {f' : X' ⤏ Y'} [f'.IsDominant] {g' : Y' ⤏ Z'}
    (hf : f'.compHom πY = πX.toRationalMap.comp f) (hg : g'.compHom πZ = πY.toRationalMap.comp g) :
    (f'.comp g').compHom πZ = πX.toRationalMap.comp (f.comp g) := by
  have key : (f'.comp πY.toRationalMap).comp g = (πX.toRationalMap.comp f).comp g := by
    simp_rw [comp_toRationalMap, hf]
  rw [comp_compHom, hg, ← comp_assoc, key, comp_assoc]

end AlgebraicGeometry.Scheme
