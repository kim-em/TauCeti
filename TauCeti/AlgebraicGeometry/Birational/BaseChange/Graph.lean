/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import scripts.DocRoles

set_option doc.verso true

/-!
# Dominance and graph of the base change of a rational map

Consider cartesian squares $`X' = X \times_S S'` and $`Y' = Y \times_S S'` along
$`p : S' \longrightarrow S`, with projections $`\pi_X : X' \longrightarrow X` and
$`\pi_Y : Y' \longrightarrow Y`, and an $`S`-partial map $`f : X \dashrightarrow Y` defined on $`V`.
Its base change {forward_lean}`f' = AlgebraicGeometry.Scheme.PartialMap.baseChange`, defined on
$`V' = \pi_X^{-1}(V)`, is the base change of the morphism $`f_V : V \longrightarrow Y` along
$`\pi_Y`: the square with $`\pi_X|_V`, $`f'_{V'}`, $`f_V` and $`\pi_Y` is cartesian. This file draws
two consequences, which for a field extension $`K'/K` say that $`f_{K'}` is dominant when $`f` is
and $`X` is geometrically irreducible, and that, when $`X` is Noetherian, the closure of the
relative graph of $`f_{K'}` in $`X_{K'} \times_{K'} Y_{K'}` is the base change of the closure of the
relative graph of $`f` in $`X \times_K Y`.

* _Dominance._ When $`p` is universally open (for instance
  $`\operatorname{Spec} K' \longrightarrow \operatorname{Spec} K`), $`\pi_Y` is an open map and the
  base change of the dominant $`f_V` is dominant
  ({name}`AlgebraicGeometry.IsDominant.of_isPullback_of_isOpenMap`). When moreover $`X'` is
  preirreducible, $`X` is nonempty and $`\pi_X` is dominant, so that the composite $`f \circ \pi_X`
  is defined, the characterization of the base change
  ({name}`AlgebraicGeometry.Scheme.RationalMap.existsUnique_compHom_eq_comp`) shows that every
  $`S'`-rational map $`f'` with $`\pi_Y \circ f' = f \circ \pi_X` is dominant.
* _Graph._ The relative graph $`\gamma_f = (\iota_V, f_V) : V \longrightarrow X \times_S Y`
  ({name}`TauCeti.AlgebraicGeometry.opensGraph`) base changes to
  $`\gamma_{f'} : V' \longrightarrow X' \times_{S'} Y'` along the natural map
  $`X' \times_{S'} Y' \longrightarrow X \times_S Y`, which is itself a base change of $`\pi_X`
  ({name}`CategoryTheory.IsPullback.pullback_map_fst`), hence of $`p`. When $`p` is flat and
  $`\gamma_f` is quasi-compact, flat base change of scheme-theoretic images
  ({name}`AlgebraicGeometry.Scheme.Hom.ker_eq_comap_of_isPullback_of_flat`) shows that the ideal
  sheaf of the graph closure of $`f'` is the pullback of that of $`f`:
  $`\Gamma_{f'} = (\Gamma_f)_{S'}` as closed subschemes of
  $`X' \times_{S'} Y' = (X \times_S Y) \times_S S'`. Here $`\Gamma_f` is the scheme-theoretic
  closure of the relative graph $`\gamma_f` in $`X \times_S Y`, not
  {lean}`AlgebraicGeometry.Scheme.RationalMap.graph`, which is the graph closure in the absolute
  product $`X \times Y`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.PartialMap.isPullback_baseChange`: the base change of a partial
  map is a base change of its representative.
* {forward}`AlgebraicGeometry.Scheme.PartialMap.isDominant_baseChange_hom` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.isDominant_of_compHom_eq_comp`: dominance of the
  base change along a universally open morphism.
* {forward}`AlgebraicGeometry.Scheme.PartialMap.isPullback_opensGraph_baseChange` and
  {forward}`AlgebraicGeometry.Scheme.PartialMap.ker_opensGraph_baseChange`: the graph of the base
  change is the base change of the graph, and so is its graph closure, along a flat $`p`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace Scheme

variable {X Y X' Y' S S' : Scheme.{u}} {πX : X' ⟶ X} {sX' : X' ⟶ S'} {sX : X ⟶ S}
  {πY : Y' ⟶ Y} {sY' : Y' ⟶ S'} {sY : Y ⟶ S} {p : S' ⟶ S}
  (hX : IsPullback πX sX' sX p) (hY : IsPullback πY sY' sY p)

section PartialMap

variable (f : X.PartialMap Y) [f.IsOver sX sY] (hd : Dense (πX ⁻¹ᵁ f.domain : Set X'))

/-- *The base change of a partial map is a base change of its representative.* For
$`X' = X \times_S S'` and $`Y' = Y \times_S S'`, the square formed by $`\pi_X|_V`, the base change
$`f'_{V'} : V' \longrightarrow Y'` on $`V' = \pi_X^{-1}(V)`, the representative
$`f_V : V \longrightarrow Y` and {lean}`πY` is cartesian. -/
theorem PartialMap.isPullback_baseChange :
    IsPullback (πX ∣_ f.domain) (f.baseChange hY πX sX' hX.w hd).hom f.hom πY := by
  refine IsPullback.of_bot ?_ (f.baseChange_hom_fst hY πX sX' hX.w hd).symm hY
  convert (isPullback_morphismRestrict πX f.domain).paste_vert hX using 1
  · exact f.baseChange_hom_snd hY πX sX' hX.w hd
  · exact f.over sX sY

/-- *Dominance of the base change.* Along a universally open $`p : S' \longrightarrow S` (for
instance $`\operatorname{Spec} K' \longrightarrow \operatorname{Spec} K` for a field extension), the
base change of a partial map with dominant representative has dominant representative. -/
theorem PartialMap.isDominant_baseChange_hom [IsDominant f.hom] [UniversallyOpen p] :
    IsDominant (f.baseChange hY πX sX' hX.w hd).hom := by
  have : UniversallyOpen πY := MorphismProperty.of_isPullback hY.flip inferInstance
  exact IsDominant.of_isPullback_of_isOpenMap (f.isPullback_baseChange hX hY hd) πY.isOpenMap

end PartialMap

include hX hY in
/-- *The base change of a dominant rational map is dominant.* Let $`X' = X \times_S S'` and
$`Y' = Y \times_S S'` along a universally open $`p : S' \longrightarrow S`, with {lean}`X'`
preirreducible and {lean}`πX` dominant (as for a field extension and geometrically irreducible
{lean}`X`). If {lean}`f : X ⤏ Y` is a dominant {lean}`S`-rational map, then the {lean}`S'`-rational
map {lean}`f'` with $`\pi_Y \circ f' = f \circ \pi_X` is dominant. -/
theorem RationalMap.isDominant_of_compHom_eq_comp [PreirreducibleSpace X'] [Nonempty X]
    [IsDominant πX] [UniversallyOpen p] (f : X ⤏ Y) [f.IsOver sX sY] [f.IsDominant]
    (f' : X' ⤏ Y') [f'.IsOver sX' sY'] (hf' : f'.compHom πY = πX.toRationalMap.comp f) :
    f'.IsDominant := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  have hd := πX.dense_preimage_of_isDominant g.dense_domain.nonempty
  have : IsDominant g.hom := g.isDominant_toRationalMap_iff.mp inferInstance
  have : IsDominant (g.baseChange hY πX sX' hX.w hd).hom := g.isDominant_baseChange_hom hX hY hd
  rw [eq_of_compHom_eq_of_isPullback hY (sX' := sX')
    (hf'.trans (g.baseChange_toRationalMap_compHom hY πX sX' hX.w hd).symm)]
  infer_instance

section Graph

variable (f : X.PartialMap Y) [f.IsOver sX sY] (hd : Dense (πX ⁻¹ᵁ f.domain : Set X'))

/-- *The graph of the base change is the base change of the graph.* The graph
$`\gamma_{f'} : V' \longrightarrow X' \times_{S'} Y'` of the base change $`f'` of {lean}`f` is the
base change of the graph $`\gamma_f : V \longrightarrow X \times_S Y` along the natural map
$`X' \times_{S'} Y' \longrightarrow X \times_S Y`. -/
theorem PartialMap.isPullback_opensGraph_baseChange :
    IsPullback (πX ∣_ f.domain)
      (opensGraph sX' sY' (πX ⁻¹ᵁ f.domain) (f.baseChange hY πX sX' hX.w hd).hom
        (f.baseChange_hom_snd hY πX sX' hX.w hd))
      (opensGraph sX sY f.domain f.hom (f.over sX sY))
      (pullback.map sX' sY' sX sY πX πY p hX.w.symm hY.w.symm) := by
  refine IsPullback.of_bot ?_ ?_ (hY.flip.pullback_map_fst hX.w.symm)
  · rw [opensGraph_fst]
    convert isPullback_morphismRestrict πX f.domain using 1
    exact opensGraph_fst ..
  · apply pullback.hom_ext
    · simpa using (opensGraph_fst_assoc ..).symm
    · simp only [Category.assoc, opensGraph_snd, pullback.lift_snd]
      exact ((opensGraph_snd_assoc ..).trans (f.baseChange_hom_fst hY πX sX' hX.w hd)).symm

/-- *The graph closure of the base change is the base change of the graph closure.* Along a flat
$`p : S' \longrightarrow S` (for instance a field extension), when the graph $`\gamma_f` is
quasi-compact (for instance when {lean}`X` is Noetherian), the ideal sheaf of the graph closure
$`\Gamma_{f'}` of the base change in $`X' \times_{S'} Y'` is the pullback of the ideal sheaf of
$`\Gamma_f` along $`X' \times_{S'} Y' \longrightarrow X \times_S Y`. -/
theorem PartialMap.ker_opensGraph_baseChange [Flat p]
    [QuasiCompact (opensGraph sX sY f.domain f.hom (f.over sX sY))] :
    (opensGraph sX' sY' (πX ⁻¹ᵁ f.domain) (f.baseChange hY πX sX' hX.w hd).hom
        (f.baseChange_hom_snd hY πX sX' hX.w hd)).ker =
      (opensGraph sX sY f.domain f.hom (f.over sX sY)).ker.comap
        (pullback.map sX' sY' sX sY πX πY p hX.w.symm hY.w.symm) := by
  have : Flat πX := MorphismProperty.of_isPullback hX.flip inferInstance
  have : Flat (pullback.map sX' sY' sX sY πX πY p hX.w.symm hY.w.symm) :=
    MorphismProperty.of_isPullback (hY.flip.pullback_map_fst hX.w.symm).flip inferInstance
  exact Hom.ker_eq_comap_of_isPullback_of_flat _ (f.isPullback_opensGraph_baseChange hX hY hd)

end Graph

end AlgebraicGeometry.Scheme
