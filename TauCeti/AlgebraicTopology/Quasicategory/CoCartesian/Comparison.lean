/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing coCartesian edges along composites and base changes

Two comparisons of coCartesian edges for a composite of maps of simplicial sets.

* {forward}`SSet.Edge.IsCoCartesian.map_of_comp`: for $`p : X \longrightarrow Y` and an inner
  fibration $`q : Y \longrightarrow Z` over a quasicategory, a $`(p \gg q)`-coCartesian edge $`e` of
  $`X` has a $`q`-coCartesian image as soon as some $`p`-coCartesian edge with the same source and
  the same image in $`Z` does. The two edges differ by an equivalence of the fibre of $`p \gg q`.
* {forward}`SSet.Edge.isCoCartesian_comp_iff_of_isPullback`: in a pullback square along a
  coCartesian fibration $`p : X \longrightarrow S` over a quasicategory, an edge of the base change
  whose image in $`S'` is coCartesian is coCartesian over $`S` exactly when its image in $`X` is
  $`p`-coCartesian.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X X' Y Z : SSet.{u}}

/-- *Comparison of coCartesian edges along a composite.* Let $`q : Y \longrightarrow Z` be an inner
fibration over a quasicategory and let {lean}`e` be a $`(p \gg q)`-coCartesian edge of {lean}`X`. If
some {lean}`p`-coCartesian edge {lean}`f` with the same source as {lean}`e` and the same image in
{lean}`Z` has a {lean}`q`-coCartesian image in {lean}`Y`, then so does {lean}`e`: the two edges
differ by an equivalence of the fibre of $`p \gg q`. -/
lemma Edge.IsCoCartesian.map_of_comp {p : X ⟶ Y} {q : Y ⟶ Z} [InnerFibration q] [Quasicategory Z]
    {x y z : X _⦋0⦌} {e : Edge x y} (he : e.IsCoCartesian (p ≫ q)) {f : Edge x z}
    (hf : f.IsCoCartesian p) (hfq : (f.map p).IsCoCartesian q)
    (hfe : (f.map (p ≫ q)).edge = (e.map (p ≫ q)).edge) : (e.map p).IsCoCartesian q := by
  let t := (p ≫ q).app _ y
  have hzt : (p ≫ q).app _ z = t := by
    rw [← (f.map (p ≫ q)).tgt_eq, hfe, (e.map (p ≫ q)).tgt_eq]
  let z' : (fiber (p ≫ q) t : SSet) _⦋0⦌ :=
    ⟨z, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simpa using hzt)⟩
  let y' : (fiber (p ≫ q) t : SSet) _⦋0⦌ :=
    ⟨y, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp [t])⟩
  -- The comparison edge is an equivalence in the fibre over `t`, so its image in `Y` is an
  -- equivalence and hence `q`-coCartesian.
  obtain ⟨a, ha, c, _⟩ := (hf.comp hfq).exists_isEquivalence (y := z') (y' := y') he hfe.symm
  exact hfq.of_compStruct (((ha.map _).map p).isCoCartesian q) (c.map p)

/-- *CoCartesian edges of a base change.* In a pullback square with sides
$`t : X' \longrightarrow X`, $`p' : X' \longrightarrow S'`, $`p : X \longrightarrow S` and
$`b : S' \longrightarrow S`, where {lean}`p` is a coCartesian fibration over a quasicategory, let
{lean}`f` be an edge of {lean}`X'` whose image in {lean}`S'` is {lean}`b`-coCartesian. Then
{lean}`f` is $`(p' \gg b)`-coCartesian exactly when its image in {lean}`X` is {lean}`p`-coCartesian.
-/
lemma Edge.isCoCartesian_comp_iff_of_isPullback {S S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {b : S' ⟶ S} (sq : IsPullback t p' p b) [CoCartesianFibration p]
    [Quasicategory S] {x' y' : X' _⦋0⦌} (f : Edge x' y') (hf : (f.map p').IsCoCartesian b) :
    f.IsCoCartesian (p' ≫ b) ↔ (f.map t).IsCoCartesian p := by
  refine ⟨fun h ↦ ?_, fun h ↦ (IsCoCartesian.of_isPullback sq h).comp hf⟩
  rw [← sq.w] at h
  -- Compare `f` with the lift to `X'` of a `p`-coCartesian lift of the image of `f` in `S`.
  obtain ⟨z, g, hg, hge⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p)
    ((f.map t).map p)
  have hgb : p.app _ g.edge = b.app _ (f.map p').edge := by
    rw [← Edge.map_edge, hge, Edge.map_edge, Edge.map_edge, Edge.map_edge,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.w, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
  obtain ⟨w, f', hf't, hf'p'⟩ := Edge.exists_map_edge_eq_of_isPullback sq g (f.map p') hgb
  refine h.map_of_comp (IsCoCartesian.of_isPullback sq.flip (hf.of_edge_eq hf'p'.symm))
    (hg.of_edge_eq hf't.symm) ?_
  rw [← f'.map_map_edge_of_comp_eq rfl, Edge.map_edge (f'.map t), hf't, ← Edge.map_edge, hge,
    f.map_map_edge_of_comp_eq rfl]

end SSet
