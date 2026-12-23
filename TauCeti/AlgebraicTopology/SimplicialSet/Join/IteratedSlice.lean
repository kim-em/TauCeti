/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated slices and coslices

Let $`p : K \longrightarrow C` be a diagram. A diagram $`q : L \longrightarrow C_{p/}` in its
coslice corresponds to a map $`r : K \star L \longrightarrow C` extending $`p`, and the coslice of
$`C_{p/}` under $`q` is the coslice of $`C` under $`r`: maps from $`X` to either are maps from the
triple join of $`K`, $`L` and $`X` to $`C` that extend $`r`, with the two bracketings identified by
{name}`SSet.join.associator`. Dually, a diagram $`q : L \longrightarrow C_{/p}` corresponds to a map
$`r : L \star K \longrightarrow C`, and the slice of $`C_{/p}` over $`q` is the slice of $`C` over
$`r`.

Under these identifications the projection $`(C_{p/})_{q/} \longrightarrow C_{p/}` is the
restriction of cocones along $`K \longrightarrow K \star L`, and the maps induced by maps of $`K`,
$`L` and $`C` agree. This allows one to replace lifting problems for iterated slices by lifting
problems for slices over a join.

A family $`F : A \longrightarrow C_{/p}` of cones over $`p` is itself a diagram
$`A \star K \longrightarrow C`, with cocones {forward_lean}`SSet.slice.under F`, and dually a family
$`G : B \longrightarrow C_{p/}` of cocones has cones {forward_lean}`SSet.coslice.over G`. Cocones
under $`F` lying over $`G` and cones over $`G` lying over $`F` are both maps
$`A \star K \star B \longrightarrow C` ({forward}`SSet.slice.under.exchange`).

## Main definitions

* {forward_lean}`SSet.coslice.iteratedIso q`: the isomorphism $`(C_{p/})_{q/} \cong C_{r/}`.
* {forward_lean}`SSet.slice.iteratedIso q`: the isomorphism $`(C_{/p})_{/q} \cong C_{/r}`.
* {forward_lean}`SSet.slice.under F`, {forward_lean}`SSet.coslice.over G`: cocones under a family of
  cones and cones over a family of cocones, with restriction maps
  {forward (full := SSet.slice.under.map)}`under.map` and
  {forward (full := SSet.coslice.over.map)}`over.map` and projections
  {forward (full := SSet.slice.under.π)}`under.π` to $`C_{p/}` and
  {forward (full := SSet.coslice.over.π)}`over.π` to $`C_{/p}`.
* {forward}`SSet.slice.under.exchange`: the exchange bijection, and
  {forward}`SSet.slice.under.toOver` its effect on vertices.

## Main results

* {forward}`SSet.coslice.homEquiv_comp_iteratedIso_hom_coe`,
  {forward}`SSet.slice.homEquiv_comp_iteratedIso_hom_coe`: the isomorphisms under the universal
  properties of slices and joins.
* {forward}`SSet.coslice.iteratedIso_hom_map_inl`, {forward}`SSet.slice.iteratedIso_hom_map_inr`:
  the projection of the iterated (co)slice to the (co)slice is restriction along the inclusion of
  $`K` into the join.
* {forward}`SSet.coslice.iteratedIso_hom_map_inr`: pushing a cocone of the iterated coslice forward
  to $`C` is restriction along the inclusion of $`L` into the join.
* {forward}`SSet.coslice.iteratedIso_hom_π`, {forward}`SSet.slice.iteratedIso_hom_π`: the
  isomorphisms are compatible with the projections to $`C`.
* {forward}`SSet.coslice.map_map_comp_iteratedIso_hom`,
  {forward}`SSet.slice.map_map_comp_iteratedIso_hom`: they are natural in $`K`, $`L` and $`C`.

## References

* J. Lurie, _Higher Topos Theory_, §1.2.9, §2.1.2 and the proof of Proposition 4.2.3.4.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable {X Y K L C K' L' C' : SSet.{u}} {p : K ⟶ C} {p' : K' ⟶ C'}

namespace coslice

/-- Maps $`X \longrightarrow (C_{p/})_{q/}` correspond to maps
$`K \star (L \star X) \longrightarrow C` extending the map $`r : K \star L \longrightarrow C` given
by {lean}`q`, and hence, through the associator, to maps $`(K \star L) \star X \longrightarrow C`
extending $`r`. -/
private noncomputable def iteratedHomEquiv (q : L ⟶ coslice p) :
    (X ⟶ coslice q) ≃
      {τ : join (join K L) X ⟶ C // join.inl (join K L) X ≫ τ = (homEquiv q).val} where
  toFun F := ⟨(join.associator K L X).hom ≫ (homEquiv (homEquiv F).val).val, by
    rw [join.inl_associator_hom_assoc, ← homEquiv_comp_coe, (homEquiv F).property]⟩
  invFun τ := homEquiv.symm ⟨homEquiv.symm ⟨(join.associator K L X).inv ≫ τ.val, by
    rw [join.inl_associator_inv_assoc, τ.property, (homEquiv q).property]⟩, hom_ext (by
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← join.inl_associator_hom_assoc,
        Iso.hom_inv_id_assoc, τ.property])⟩
  left_inv F := hom_ext (hom_ext (by simp))
  right_inv τ := Subtype.ext (by simp)

/-- The map $`(K \star L) \star X \longrightarrow C` corresponding to
$`F : X \longrightarrow (C_{p/})_{q/}` is the rebracketed map given by two applications of
{name}`homEquiv`. -/
private lemma iteratedHomEquiv_apply_coe (q : L ⟶ coslice p) (F : X ⟶ coslice q) :
    (iteratedHomEquiv q F).val = (join.associator K L X).hom ≫ (homEquiv (homEquiv F).val).val :=
  (rfl)

/-- The map $`(K \star L) \star X \longrightarrow C` corresponding to a map
$`X \longrightarrow (C_{p/})_{q/}` is natural in {lean}`X`. -/
private lemma iteratedHomEquiv_comp_coe {q : L ⟶ coslice p} (f : Y ⟶ X) (F : X ⟶ coslice q) :
    (iteratedHomEquiv q (f ≫ F)).val =
      join.map (𝟙 (join K L)) f ≫ (iteratedHomEquiv q F).val := by
  simp [iteratedHomEquiv, ← join.map_id]

/-- *Iterated coslices*: for a diagram $`q : L \longrightarrow C_{p/}` corresponding to
$`r : K \star L \longrightarrow C`, the coslice of $`C_{p/}` under {lean}`q` is the coslice
$`C_{r/}`. -/
noncomputable def iteratedIso (q : L ⟶ coslice p) : coslice q ≅ coslice (homEquiv q).val where
  hom := homEquiv.symm (iteratedHomEquiv q (𝟙 _))
  inv := (iteratedHomEquiv q).symm (homEquiv (𝟙 _))
  hom_inv_id := (iteratedHomEquiv q).injective (Subtype.ext (by
    rw [iteratedHomEquiv_comp_coe, Equiv.apply_symm_apply, ← homEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply]))
  inv_hom_id := hom_ext (by
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply])

/-- The map $`(K \star L) \star X \longrightarrow C` corresponding to the image of
$`F : X \longrightarrow (C_{p/})_{q/}` in $`C_{r/}` is the map
$`K \star (L \star X) \longrightarrow C` corresponding to {lean}`F`, rebracketed. -/
@[simp high]
lemma homEquiv_comp_iteratedIso_hom_coe (q : L ⟶ coslice p) (F : X ⟶ coslice q) :
    (homEquiv (F ≫ (iteratedIso q).hom)).val =
      (join.associator K L X).hom ≫ (homEquiv (homEquiv F).val).val := by
  rw [homEquiv_comp_coe, iteratedIso, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe,
    Category.comp_id, iteratedHomEquiv_apply_coe]

-- Not `@[simp]`: the naturality of the universal property rewrites the left-hand side.
/-- The map $`K \star (L \star X) \longrightarrow C` corresponding to the image of
$`F : X \longrightarrow C_{r/}` in $`(C_{p/})_{q/}` is the map
$`(K \star L) \star X \longrightarrow C` corresponding to {lean}`F`, rebracketed. -/
lemma homEquiv_homEquiv_comp_iteratedIso_inv_coe (q : L ⟶ coslice p)
    (F : X ⟶ coslice (homEquiv q).val) :
    (homEquiv (homEquiv (F ≫ (iteratedIso q).inv)).val).val =
      (join.associator K L X).inv ≫ (homEquiv F).val := by
  rw [Iso.eq_inv_comp, ← homEquiv_comp_iteratedIso_hom_coe, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The projection of the iterated coslice $`(C_{p/})_{q/}` to $`C_{p/}` is the restriction of
cocones along the inclusion of {lean}`K` into $`K \star L`. -/
@[reassoc]
lemma iteratedIso_hom_map_inl (q : L ⟶ coslice p) :
    (iteratedIso q).hom ≫ map (join.inl K L) (𝟙 C) (by simp [(homEquiv q).property]) = π q := by
  rw [← Category.id_comp ((iteratedIso q).hom ≫ _), ← Category.assoc]
  refine hom_ext ?_
  rw [homEquiv_comp_map_coe, homEquiv_comp_iteratedIso_hom_coe, ← Category.id_comp (π q), comp_π]
  simp [join.map_inl_id_associator_hom_assoc]

/-- Under the identification of iterated coslices, pushing a cocone under
$`q : L \longrightarrow C_{p/}` forward to {lean}`C` is restricting the corresponding cocone along
the inclusion of {lean}`L` into $`K \star L`. -/
@[reassoc]
lemma iteratedIso_hom_map_inr (q : L ⟶ coslice p) :
    (iteratedIso q).hom ≫ map (q := q ≫ π p) (join.inr K L) (𝟙 C) (by simp) =
      map (𝟙 L) (π p) (by simp) := by
  refine hom_ext ?_
  rw [← Category.id_comp ((iteratedIso q).hom ≫ _), ← Category.assoc, homEquiv_comp_map_coe,
    homEquiv_comp_iteratedIso_hom_coe, ← Category.id_comp (map (𝟙 L) (π p) _),
    homEquiv_comp_map_coe, join.map_id, Category.id_comp, Category.comp_id, comp_π,
    ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc]

/-- The iterated coslice $`(C_{p/})_{q/}` and the coslice $`C_{r/}` have the same projection to
{lean}`C`. -/
@[reassoc]
lemma iteratedIso_hom_π (q : L ⟶ coslice p) : (iteratedIso q).hom ≫ π (homEquiv q).val =
    π q ≫ π p := by
  rw [← iteratedIso_hom_map_inl, Category.assoc, map_π, Category.comp_id]

/-- Let $`i : K' \longrightarrow K`, $`j : L' \longrightarrow L` and $`g : C \longrightarrow C'`,
and let {lean}`p'` and {lean}`q'` be the diagrams obtained from {lean}`p` and {lean}`q`. The diagram
$`K' \star L' \longrightarrow C'` corresponding to {lean}`q'` is obtained from the diagram
$`K \star L \longrightarrow C` corresponding to {lean}`q` by restriction along $`i \star j` and
composition with {lean}`g`. -/
lemma map_comp_homEquiv_coe_comp {q : L ⟶ coslice p} {q' : L' ⟶ coslice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    join.map i j ≫ (homEquiv q).val ≫ g = (homEquiv q').val := by
  rw [← h', homEquiv_comp_coe, homEquiv_comp_map_coe, ← join.map_comp_assoc, Category.comp_id,
    Category.id_comp]

/-- The identification of iterated coslices is natural: the map
$`(C_{p/})_{q/} \longrightarrow (C'_{p'/})_{q'/}` induced by maps $`i : K' \longrightarrow K`,
$`j : L' \longrightarrow L` and $`g : C \longrightarrow C'` is the map
$`C_{r/} \longrightarrow C'_{r'/}` induced by $`i \star j` and {lean}`g`. For $`g = \mathrm{id}_C`
these are the restriction maps. -/
@[reassoc]
lemma map_map_comp_iteratedIso_hom {q : L ⟶ coslice p} {q' : L' ⟶ coslice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    map j (map i g h) h' ≫ (iteratedIso q').hom =
      (iteratedIso q).hom ≫ map (join.map i j) g (map_comp_homEquiv_coe_comp i j g h h') := by
  rw [← Category.id_comp (map j _ _ ≫ _), ← Category.id_comp ((iteratedIso q).hom ≫ _),
    ← Category.assoc, ← Category.assoc]
  refine hom_ext ?_
  simp only [homEquiv_comp_iteratedIso_hom_coe, homEquiv_comp_map_coe]
  simp [← join.map_comp_assoc]

end coslice

namespace slice

/-- Maps $`X \longrightarrow (C_{/p})_{/q}` correspond to maps
$`(X \star L) \star K \longrightarrow C` extending the map $`r : L \star K \longrightarrow C` given
by {lean}`q`, and hence, through the associator, to maps $`X \star (L \star K) \longrightarrow C`
extending $`r`. -/
private noncomputable def iteratedHomEquiv (q : L ⟶ slice p) :
    (X ⟶ slice q) ≃
      {τ : join X (join L K) ⟶ C // join.inr X (join L K) ≫ τ = (homEquiv q).val} where
  toFun F := ⟨(join.associator X L K).inv ≫ (homEquiv (homEquiv F).val).val, by
    rw [join.inr_associator_inv_assoc, ← homEquiv_comp_coe, (homEquiv F).property]⟩
  invFun τ := homEquiv.symm ⟨homEquiv.symm ⟨(join.associator X L K).hom ≫ τ.val, by
    rw [join.inr_associator_hom_assoc, τ.property, (homEquiv q).property]⟩, hom_ext (by
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← join.inr_associator_inv_assoc,
        Iso.inv_hom_id_assoc, τ.property])⟩
  left_inv F := hom_ext (hom_ext (by simp))
  right_inv τ := Subtype.ext (by simp)

/-- The map $`X \star (L \star K) \longrightarrow C` corresponding to
$`F : X \longrightarrow (C_{/p})_{/q}` is the rebracketed map given by two applications of
{name}`homEquiv`. -/
private lemma iteratedHomEquiv_apply_coe (q : L ⟶ slice p) (F : X ⟶ slice q) :
    (iteratedHomEquiv q F).val = (join.associator X L K).inv ≫ (homEquiv (homEquiv F).val).val :=
  (rfl)

/-- The map $`X \star (L \star K) \longrightarrow C` corresponding to a map
$`X \longrightarrow (C_{/p})_{/q}` is natural in {lean}`X`. -/
private lemma iteratedHomEquiv_comp_coe {q : L ⟶ slice p} (f : Y ⟶ X) (F : X ⟶ slice q) :
    (iteratedHomEquiv q (f ≫ F)).val =
      join.map f (𝟙 (join L K)) ≫ (iteratedHomEquiv q F).val := by
  simp [iteratedHomEquiv, ← join.map_id]

/-- *Iterated slices*: for a diagram $`q : L \longrightarrow C_{/p}` corresponding to
$`r : L \star K \longrightarrow C`, the slice of $`C_{/p}` over {lean}`q` is the slice $`C_{/r}`. -/
noncomputable def iteratedIso (q : L ⟶ slice p) : slice q ≅ slice (homEquiv q).val where
  hom := homEquiv.symm (iteratedHomEquiv q (𝟙 _))
  inv := (iteratedHomEquiv q).symm (homEquiv (𝟙 _))
  hom_inv_id := (iteratedHomEquiv q).injective (Subtype.ext (by
    rw [iteratedHomEquiv_comp_coe, Equiv.apply_symm_apply, ← homEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply]))
  inv_hom_id := hom_ext (by
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply])

/-- The map $`X \star (L \star K) \longrightarrow C` corresponding to the image of
$`F : X \longrightarrow (C_{/p})_{/q}` in $`C_{/r}` is the map
$`(X \star L) \star K \longrightarrow C` corresponding to {lean}`F`, rebracketed. -/
@[simp high]
lemma homEquiv_comp_iteratedIso_hom_coe (q : L ⟶ slice p) (F : X ⟶ slice q) :
    (homEquiv (F ≫ (iteratedIso q).hom)).val =
      (join.associator X L K).inv ≫ (homEquiv (homEquiv F).val).val := by
  rw [homEquiv_comp_coe, iteratedIso, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe,
    Category.comp_id, iteratedHomEquiv_apply_coe]

-- Not `@[simp]`: the naturality of the universal property rewrites the left-hand side.
/-- The map $`(X \star L) \star K \longrightarrow C` corresponding to the image of
$`F : X \longrightarrow C_{/r}` in $`(C_{/p})_{/q}` is the map
$`X \star (L \star K) \longrightarrow C` corresponding to {lean}`F`, rebracketed. -/
lemma homEquiv_homEquiv_comp_iteratedIso_inv_coe (q : L ⟶ slice p)
    (F : X ⟶ slice (homEquiv q).val) :
    (homEquiv (homEquiv (F ≫ (iteratedIso q).inv)).val).val =
      (join.associator X L K).hom ≫ (homEquiv F).val := by
  rw [← Iso.inv_comp_eq, ← homEquiv_comp_iteratedIso_hom_coe, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The projection of the iterated slice $`(C_{/p})_{/q}` to $`C_{/p}` is the restriction of cones
along the inclusion of {lean}`K` into $`L \star K`. -/
@[reassoc]
lemma iteratedIso_hom_map_inr (q : L ⟶ slice p) :
    (iteratedIso q).hom ≫ map (join.inr L K) (𝟙 C) (by simp [(homEquiv q).property]) = π q := by
  rw [← Category.id_comp ((iteratedIso q).hom ≫ _), ← Category.assoc]
  refine hom_ext ?_
  rw [homEquiv_comp_map_coe, homEquiv_comp_iteratedIso_hom_coe, ← Category.id_comp (π q), comp_π]
  simp [← join.map_inl_id_associator_hom_assoc]

/-- The iterated slice $`(C_{/p})_{/q}` and the slice $`C_{/r}` have the same projection to
{lean}`C`. -/
@[reassoc]
lemma iteratedIso_hom_π (q : L ⟶ slice p) : (iteratedIso q).hom ≫ π (homEquiv q).val =
    π q ≫ π p := by
  rw [← iteratedIso_hom_map_inr, Category.assoc, map_π, Category.comp_id]

/-- Let $`i : K' \longrightarrow K`, $`j : L' \longrightarrow L` and $`g : C \longrightarrow C'`,
and let {lean}`p'` and {lean}`q'` be the diagrams obtained from {lean}`p` and {lean}`q`. The diagram
$`L' \star K' \longrightarrow C'` corresponding to {lean}`q'` is obtained from the diagram
$`L \star K \longrightarrow C` corresponding to {lean}`q` by restriction along $`j \star i` and
composition with {lean}`g`. -/
lemma map_comp_homEquiv_coe_comp {q : L ⟶ slice p} {q' : L' ⟶ slice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    join.map j i ≫ (homEquiv q).val ≫ g = (homEquiv q').val := by
  rw [← h', homEquiv_comp_coe, homEquiv_comp_map_coe, ← join.map_comp_assoc, Category.comp_id,
    Category.id_comp]

/-- The identification of iterated slices is natural: the map
$`(C_{/p})_{/q} \longrightarrow (C'_{/p'})_{/q'}` induced by maps $`i : K' \longrightarrow K`,
$`j : L' \longrightarrow L` and $`g : C \longrightarrow C'` is the map
$`C_{/r} \longrightarrow C'_{/r'}` induced by $`j \star i` and {lean}`g`. For $`g = \mathrm{id}_C`
these are the restriction maps. -/
@[reassoc]
lemma map_map_comp_iteratedIso_hom {q : L ⟶ slice p} {q' : L' ⟶ slice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    map j (map i g h) h' ≫ (iteratedIso q').hom =
      (iteratedIso q).hom ≫ map (join.map j i) g (map_comp_homEquiv_coe_comp i j g h h') := by
  rw [← Category.id_comp (map j _ _ ≫ _), ← Category.id_comp ((iteratedIso q).hom ≫ _),
    ← Category.assoc, ← Category.assoc]
  refine hom_ext ?_
  simp only [homEquiv_comp_iteratedIso_hom_coe, homEquiv_comp_map_coe]
  simp [← join.map_comp_assoc]

end slice

/-! ### Cocones under families of cones and cones over families of cocones -/

variable {A A' A'' B B' B'' : SSet.{u}}

namespace slice

/-- For a family $`f : A \longrightarrow C_{/p}` of cones over $`p : K \longrightarrow C`,
corresponding to a map $`A \star K \longrightarrow C`, the simplicial set of cocones under that map.
Its vertices are maps $`(A \star K) \star \Delta[0] \longrightarrow C`. -/
noncomputable abbrev under (f : A ⟶ slice p) : SSet.{u} :=
  coslice (slice.homEquiv f).val

/-- Restriction of cocones under a family of cones along a map $`\theta : A' \longrightarrow A` of
the parameters. -/
noncomputable def under.map (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under f ⟶ under f' :=
  coslice.map (join.map θ (𝟙 K)) (𝟙 C) (by rw [← h, slice.homEquiv_comp_coe, Category.comp_id])

/-- Restriction of cocones is the map of coslices induced by $`\theta \star K`. -/
lemma under.map_def (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under.map θ h = coslice.map (join.map θ (𝟙 K)) (𝟙 C)
      (by rw [← h, slice.homEquiv_comp_coe, Category.comp_id]) :=
  (rfl)

/-- The cocone under {lean}`p` underlying a cocone under a family of cones over {lean}`p`. -/
noncomputable def under.π (f : A ⟶ slice p) : under f ⟶ coslice p :=
  coslice.map (join.inr A K) (𝟙 C) (by rw [Category.comp_id, (slice.homEquiv f).property])

/-- Restriction along {lean}`θ` depends only on {lean}`θ`, not on the proof identifying the
restricted family.
-/
lemma under.map_congr {θ θ' : A' ⟶ A} (w : θ = θ') {f : A ⟶ slice p} {f' : A' ⟶ slice p}
    (h : θ ≫ f = f') : under.map θ h = under.map θ' (w ▸ h) := by
  subst w
  rfl

/-- Restriction along the identity is the identity. -/
@[simp]
lemma under.map_id (f : A ⟶ slice p) (h : 𝟙 A ≫ f = f) : under.map (𝟙 A) h = 𝟙 (under f) := by
  simp [under.map]

/-- Restrictions of cocones compose. -/
@[reassoc]
lemma under.map_comp (θ : A' ⟶ A) (θ' : A'' ⟶ A') {f : A ⟶ slice p} {f' : A' ⟶ slice p}
    {f'' : A'' ⟶ slice p} (h : θ ≫ f = f') (h' : θ' ≫ f' = f'') :
    under.map θ h ≫ under.map θ' h' = under.map (θ' ≫ θ) (by rw [Category.assoc, h, h']) := by
  simp only [under.map, coslice.map_comp, ← join.map_comp, Category.comp_id]

/-- Restriction of the family of cones does not change the underlying cocone under {lean}`p`. -/
@[reassoc (attr := simp)]
lemma under.map_π (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under.map θ h ≫ under.π f' = under.π f := by
  simp only [under.map, under.π, coslice.map_comp, join.inr_map, Category.comp_id, Category.id_comp]

/-- Elementwise form of {name}`SSet.slice.under.map_π`. -/
lemma under.π_app_map_app (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') {n}
    (s : (under f).obj n) : (under.π f').app _ ((under.map θ h).app _ s) = (under.π f).app _ s := by
  rw [← NatTrans.comp_app_apply, under.map_π]

/-- Restriction of cocones under an $`(n + 1)`-simplex of cones to its {lean}`i`-th face. -/
noncomputable abbrev under.δ {n : ℕ} (i : Fin (n + 2)) (f : (slice p) _⦋n + 1⦌)
    {f' : (slice p) _⦋n⦌}
    (h : (slice p).δ i f = f') : under (yonedaEquiv.symm f) ⟶ under (yonedaEquiv.symm f') :=
  under.map (stdSimplex.δ i) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h])

/-- Two iterated faces of a cocone agree when the corresponding faces of the simplex do. -/
lemma under.δ_app_δ_app {n : ℕ} {i i' : Fin (n + 3)} {j j' : Fin (n + 2)}
    {F : (slice p) _⦋n + 2⦌} {f f' : (slice p) _⦋n + 1⦌} {x : (slice p) _⦋n⦌}
    (h : (slice p).δ i F = f) (h' : (slice p).δ i' F = f') (hx : (slice p).δ j f = x)
    (hx' : (slice p).δ j' f' = x)
    (w : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ j' ≫ SimplexCategory.δ i')
    {m} (M : (under (yonedaEquiv.symm F)).obj m) :
    (under.δ j f hx).app _ ((under.δ i F h).app _ M) =
      (under.δ j' f' hx').app _ ((under.δ i' F h').app _ M) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, under.map_comp, under.map_comp]
  have : (stdSimplex.δ j ≫ stdSimplex.δ i : Δ[n] ⟶ Δ[n + 2]) =
      stdSimplex.δ j' ≫ stdSimplex.δ i' :=
    (stdSimplex.map_comp _ _).symm.trans ((congrArg _ w).trans (stdSimplex.map_comp _ _))
  rw [under.map_congr this]

end slice

namespace coslice

/-- For a family $`g : B \longrightarrow C_{p/}` of cocones under $`p : K \longrightarrow C`,
corresponding to a map $`K \star B \longrightarrow C`, the simplicial set of cones over that map.
Its vertices are maps $`\Delta[0] \star (K \star B) \longrightarrow C`. -/
noncomputable abbrev over (g : B ⟶ coslice p) : SSet.{u} :=
  slice (coslice.homEquiv g).val

/-- Restriction of cones over a family of cocones along a map $`\kappa : B' \longrightarrow B` of
the parameters. -/
noncomputable def over.map (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over g ⟶ over g' :=
  slice.map (join.map (𝟙 K) κ) (𝟙 C) (by rw [← h, coslice.homEquiv_comp_coe, Category.comp_id])

/-- Restriction of cones is the map of slices induced by $`K \star \kappa`. -/
lemma over.map_def (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over.map κ h = slice.map (join.map (𝟙 K) κ) (𝟙 C)
      (by rw [← h, coslice.homEquiv_comp_coe, Category.comp_id]) :=
  (rfl)

/-- The cone over {lean}`p` underlying a cone over a family of cocones under {lean}`p`. -/
noncomputable def over.π (g : B ⟶ coslice p) : over g ⟶ slice p :=
  slice.map (join.inl K B) (𝟙 C) (by rw [Category.comp_id, (coslice.homEquiv g).property])

/-- Restriction along {lean}`κ` depends only on {lean}`κ`, not on the proof identifying the
restricted family.
-/
lemma over.map_congr {κ κ' : B' ⟶ B} (w : κ = κ') {g : B ⟶ coslice p} {g' : B' ⟶ coslice p}
    (h : κ ≫ g = g') : over.map κ h = over.map κ' (w ▸ h) := by
  subst w
  rfl

/-- Restriction along the identity is the identity. -/
@[simp]
lemma over.map_id (g : B ⟶ coslice p) (h : 𝟙 B ≫ g = g) : over.map (𝟙 B) h = 𝟙 (over g) := by
  simp [over.map]

/-- Restrictions of cones compose. -/
@[reassoc]
lemma over.map_comp (κ : B' ⟶ B) (κ' : B'' ⟶ B') {g : B ⟶ coslice p} {g' : B' ⟶ coslice p}
    {g'' : B'' ⟶ coslice p} (h : κ ≫ g = g') (h' : κ' ≫ g' = g'') :
    over.map κ h ≫ over.map κ' h' = over.map (κ' ≫ κ) (by rw [Category.assoc, h, h']) := by
  simp only [over.map, slice.map_comp, ← join.map_comp, Category.comp_id]

/-- Restriction of the family of cocones does not change the underlying cone over {lean}`p`. -/
@[reassoc (attr := simp)]
lemma over.map_π (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over.map κ h ≫ over.π g' = over.π g := by
  simp only [over.map, over.π, slice.map_comp, join.inl_map, Category.comp_id, Category.id_comp]

/-- Elementwise form of {name}`SSet.coslice.over.map_π`. -/
lemma over.π_app_map_app (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') {n}
    (s : (over g).obj n) : (over.π g').app _ ((over.map κ h).app _ s) = (over.π g).app _ s := by
  rw [← NatTrans.comp_app_apply, over.map_π]

/-- Restriction of cones over an $`(n + 1)`-simplex of cocones to its {lean}`i`-th face. -/
noncomputable abbrev over.δ {n : ℕ} (i : Fin (n + 2)) (g : (coslice p) _⦋n + 1⦌)
    {g' : (coslice p) _⦋n⦌} (h : (coslice p).δ i g = g') :
    over (yonedaEquiv.symm g) ⟶ over (yonedaEquiv.symm g') :=
  over.map (stdSimplex.δ i) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h])

/-- Two iterated faces of a cone agree when the corresponding faces of the simplex do. -/
lemma over.δ_app_δ_app {n : ℕ} {i i' : Fin (n + 3)} {j j' : Fin (n + 2)}
    {F : (coslice p) _⦋n + 2⦌} {g g' : (coslice p) _⦋n + 1⦌} {x : (coslice p) _⦋n⦌}
    (h : (coslice p).δ i F = g) (h' : (coslice p).δ i' F = g') (hx : (coslice p).δ j g = x)
    (hx' : (coslice p).δ j' g' = x)
    (w : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ j' ≫ SimplexCategory.δ i')
    {m} (M : (over (yonedaEquiv.symm F)).obj m) :
    (over.δ j g hx).app _ ((over.δ i F h).app _ M) =
      (over.δ j' g' hx').app _ ((over.δ i' F h').app _ M) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, over.map_comp, over.map_comp]
  have : (stdSimplex.δ j ≫ stdSimplex.δ i : Δ[n] ⟶ Δ[n + 2]) =
      stdSimplex.δ j' ≫ stdSimplex.δ i' :=
    (stdSimplex.map_comp _ _).symm.trans ((congrArg _ w).trans (stdSimplex.map_comp _ _))
  rw [over.map_congr this]

/-- The family of cones over {lean}`p` underlying {lean}`v : A ⟶ over G` is the restriction of the
map $`A \star (K \star B) \longrightarrow C` to $`A \star K`. -/
lemma over.homEquiv_comp_π_coe {G : B ⟶ coslice p} (v : A ⟶ over G) :
    (slice.homEquiv (v ≫ over.π G)).val =
      join.map (𝟙 A) (join.inl K B) ≫ (slice.homEquiv v).val := by
  rw [over.π, slice.homEquiv_comp_map_coe, Category.comp_id]

end coslice

namespace slice

open coslice

/-- The family of cocones under {lean}`p` underlying {lean}`u : B ⟶ under F` is the restriction of
the map $`(A \star K) \star B \longrightarrow C` to $`K \star B`. -/
lemma under.homEquiv_comp_π_coe {F : A ⟶ slice p} (u : B ⟶ under F) :
    (coslice.homEquiv (u ≫ under.π F)).val =
      join.map (join.inr A K) (𝟙 B) ≫ (coslice.homEquiv u).val := by
  rw [under.π, coslice.homEquiv_comp_map_coe, Category.comp_id]

/-- *Cocones under cones are cones over cocones.* For $`F : A \longrightarrow C_{/p}` and
$`G : B \longrightarrow C_{p/}`, maps {lean}`B ⟶ under F` over {lean}`G` and maps {lean}`A ⟶ over G`
over {lean}`F` are both maps $`A \star K \star B \longrightarrow C` restricting to {lean}`F` and
{lean}`G`, through the associator of the join. -/
noncomputable def under.exchange {F : A ⟶ slice p} {G : B ⟶ coslice p} :
    {u : B ⟶ under F // u ≫ under.π F = G} ≃ {v : A ⟶ over G // v ≫ over.π G = F} where
  toFun u := ⟨slice.homEquiv.symm ⟨(join.associator A K B).inv ≫ (coslice.homEquiv u.val).val, by
      rw [join.inr_associator_inv_assoc, ← under.homEquiv_comp_π_coe, u.property]⟩,
    slice.hom_ext (by
      refine Eq.trans ?_ (coslice.homEquiv u.val).property
      rw [over.homEquiv_comp_π_coe, Equiv.apply_symm_apply,
        ← join.inl_associator_hom_assoc, Iso.hom_inv_id_assoc])⟩
  invFun v := ⟨coslice.homEquiv.symm ⟨(join.associator A K B).hom ≫ (slice.homEquiv v.val).val, by
      rw [join.inl_associator_hom_assoc, ← over.homEquiv_comp_π_coe, v.property]⟩,
    coslice.hom_ext (by
      refine Eq.trans ?_ (slice.homEquiv v.val).property
      rw [under.homEquiv_comp_π_coe, Equiv.apply_symm_apply,
        ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc])⟩
  left_inv u := Subtype.ext (coslice.hom_ext (by simp))
  right_inv v := Subtype.ext (slice.hom_ext (by simp))

/-- Under the universal properties, {name}`SSet.slice.under.exchange` is the associator of the join.
-/
lemma under.homEquiv_exchange_coe {F : A ⟶ slice p} {G : B ⟶ coslice p}
    (u : {u : B ⟶ under F // u ≫ under.π F = G}) :
    (slice.homEquiv (under.exchange u).val).val =
      (join.associator A K B).inv ≫ (coslice.homEquiv u.val).val :=
  congrArg Subtype.val (slice.homEquiv.apply_symm_apply _)

/-- The exchange of cocones and cones is natural in both families of parameters. -/
lemma under.exchange_comp {F : A ⟶ slice p} {G : B ⟶ coslice p}
    {F' : A' ⟶ slice p}
    {G' : B' ⟶ coslice p} (θ : A' ⟶ A) (κ : B' ⟶ B) (hF : θ ≫ F = F') (hG : κ ≫ G = G')
    (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B' ⟶ under F' // u ≫ under.π F' = G'}) (h : u'.val = κ ≫ u.val ≫ under.map θ hF) :
    (under.exchange u').val = θ ≫ (under.exchange u).val ≫ over.map κ hG := by
  refine slice.hom_ext ?_
  rw [under.homEquiv_exchange_coe, h, ← Category.assoc θ, over.map, slice.homEquiv_comp_map_coe,
    slice.homEquiv_comp_coe, under.homEquiv_exchange_coe, under.map, ← Category.assoc κ,
    coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe]
  simp only [Category.comp_id, ← join.map_associator_inv_assoc, ← join.map_comp_assoc,
    Category.id_comp]

/-- Naturality of the exchange in the family of cocones. -/
lemma under.exchange_eq_comp_map_iff {F : A ⟶ slice p} {G : B ⟶ coslice p} {G' : B' ⟶ coslice p}
    (κ : B' ⟶ B) (hG : κ ≫ G = G') (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B' ⟶ under F // u ≫ under.π F = G'}) :
    (under.exchange u').val = (under.exchange u).val ≫ over.map κ hG ↔ u'.val = κ ≫ u.val := by
  have h := under.exchange_comp (𝟙 A) κ (Category.id_comp F) hG u ⟨κ ≫ u.val, by
    rw [Category.assoc, u.property, hG]⟩ (by rw [under.map_id, Category.comp_id])
  rw [Category.id_comp] at h
  rw [← h, ← Subtype.ext_iff, under.exchange.apply_eq_iff_eq, Subtype.ext_iff]

/-- Naturality of the exchange in the family of cones. -/
lemma under.exchange_eq_comp_iff {F : A ⟶ slice p} {F' : A' ⟶ slice p} {G : B ⟶ coslice p}
    (θ : A' ⟶ A) (hF : θ ≫ F = F') (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B ⟶ under F' // u ≫ under.π F' = G}) :
    (under.exchange u').val = θ ≫ (under.exchange u).val ↔ u'.val = u.val ≫ under.map θ hF := by
  have h := under.exchange_comp θ (𝟙 B) hF (Category.id_comp G) u ⟨u.val ≫ under.map θ hF, by
    rw [Category.assoc, under.map_π, u.property]⟩ (by rw [Category.id_comp])
  rw [over.map_id, Category.comp_id] at h
  rw [← h, ← Subtype.ext_iff, under.exchange.apply_eq_iff_eq, Subtype.ext_iff]

/-- A cocone {lean}`e` under a cone {lean}`x`, read as a cone over the cocone under {lean}`p`
underlying {lean}`e`. -/
noncomputable def under.toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    (over (yonedaEquiv.symm ((under.π _).app _ e))) _⦋0⦌ :=
  yonedaEquiv (under.exchange ⟨yonedaEquiv.symm e, (yonedaEquiv_symm_comp _ _)⟩).val

/-- The map {lean}`Δ[0] ⟶ over _` given by {name}`SSet.slice.under.toOver` is the exchange of the
one given by {lean}`e`. -/
lemma under.yonedaEquiv_symm_toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    yonedaEquiv.symm (under.toOver e) =
      (under.exchange ⟨yonedaEquiv.symm e, yonedaEquiv_symm_comp _ _⟩).val :=
  yonedaEquiv.symm_apply_apply _

/-- The cone over {lean}`p` underlying {lean}`SSet.slice.under.toOver e` is the cone {lean}`x` that
{lean}`e` lies under.
-/
@[simp]
lemma under.π_app_toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    (over.π _).app _ (under.toOver e) = x := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, under.yonedaEquiv_symm_toOver, (under.exchange _).property]

end slice

end SSet
