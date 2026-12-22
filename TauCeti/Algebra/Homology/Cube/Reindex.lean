/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Cube.Basic
public import TauCeti.Data.Finset.Inversions
import scripts.DocRoles

set_option doc.verso true

/-!
# Reordering the indices of a cube complex

The signed totalization {name}`CategoryTheory.Functor.cubeComplex` of a commutative cube a functor
$`F` from {name}`Finset` $`\iota` to $`C` depends on the chosen linear order of $`\iota` through its
edge signs $`(-1)^{\#\{b \in S \mid b < a\}}`. This file shows that the totalizations for two orders
are isomorphic cochain complexes, the isomorphism acting on each vertex $`S` by the sign of the
permutation of $`S` comparing the two orders.

More generally, let $`e : \iota \simeq \kappa` be an equivalence of finite linearly ordered types,
not necessarily monotone, and let a functor $`G` from {name}`Finset` $`\kappa` to $`C` be a cube
with vertex isomorphisms $`\alpha S : F(S) \cong G(e(S))` commuting with the edge maps. Then the
cochain isomorphism
{forward (full := CategoryTheory.Functor.cubeComplexReindexIso)}`Functor.cubeComplexReindexIso`
from the cube complex of $`F` to that of $`G`, built from $`F`, $`e`, $`\alpha` and a proof
$`h_\alpha` of this compatibility, acts on the vertex $`F(S)` by
$`(-1)^{\#\operatorname{inversions}(S, e)} \cdot \alpha S`, where
{name}`Finset.inversions` of $`S` along $`e` is the finite set of pairs $`a < b` in $`S` with
$`e(b) < e(a)`. Taking for $`\kappa` a type synonym of $`\iota` with a second linear order and for
$`e` the identity map, or for $`G` the cube $`F` read through a permutation of its indices, gives
the reordering isomorphism. In a cube of resolutions of a link diagram, $`\iota` is the ordered set
of crossings and this is the change of crossing order.

The isomorphism is the identity for the identity reindexing
({forward (full := CategoryTheory.Functor.cubeComplexReindexIso_refl)}`Functor.cubeComplexReindexIso_refl`)
and is compatible with composition
({forward (full := CategoryTheory.Functor.cubeComplexReindexIso_trans)}`Functor.cubeComplexReindexIso_trans`),
because inversion signs are multiplicative.

## Main definitions

* {forward (full := CategoryTheory.Functor.IsCubeReindexCompatible)}`Functor.IsCubeReindexCompatible`
  (for $`F`, $`G`, $`e` and $`\alpha`): the vertex isomorphisms $`\alpha`
  commute with the edge maps. It holds for the identity reindexing
  ({forward (full := CategoryTheory.Functor.IsCubeReindexCompatible.refl)}`IsCubeReindexCompatible.refl`)
  and is preserved by composition
  ({forward (full := CategoryTheory.Functor.IsCubeReindexCompatible.trans)}`IsCubeReindexCompatible.trans`).
* {forward (full := CategoryTheory.Functor.cubeComplexReindexIso)}`Functor.cubeComplexReindexIso`
  (for $`F`, $`e`, $`\alpha` and $`h_\alpha`): the cochain isomorphism between the cube
  complexes of two cubes related by a reindexing $`e : \iota \simeq \kappa`, characterised on
  vertices by
  {forward (full := CategoryTheory.Functor.ι_cubeComplexReindexIso_hom_f)}`Functor.ι_cubeComplexReindexIso_hom_f`
  and
  {forward (full := CategoryTheory.Functor.ι_cubeComplexReindexIso_inv_f)}`Functor.ι_cubeComplexReindexIso_inv_f`.

## Main results

* {forward (full := CategoryTheory.Functor.cubeComplexReindexIso_refl)}`Functor.cubeComplexReindexIso_refl`:
  the reindexing isomorphism along the identity is the identity.
* {forward (full := CategoryTheory.Functor.cubeComplexReindexIso_trans)}`Functor.cubeComplexReindexIso_trans`:
  the reindexing isomorphism along a composite is the composite of the reindexing isomorphisms.

## References

* D. Bar-Natan, _On Khovanov's categorification of the Jones polynomial_, Algebr. Geom. Topol. 2
  (2002), §2.
-/

public section

noncomputable section

open CategoryTheory Limits Finset

universe w w' w'' v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {ι : Type w} [LinearOrder ι] {κ : Type w'} [LinearOrder κ]
  {μ : Type w''} [LinearOrder μ]

/-- The vertex isomorphisms $`\alpha S : F(S) \cong G(e(S))` of a reindexing
$`e : \iota \simeq \kappa` commute with the edge maps $`F(S) \to F(S \cup \{a\})` and
$`G(e(S)) \to G(e(S) \cup \{e(a)\})`. -/
def IsCubeReindexCompatible (F : Finset ι ⥤ C) (G : Finset κ ⥤ C) (e : ι ≃ κ)
    (α : ∀ S : Finset ι, F.obj S ≅ G.obj (S.map e.toEmbedding)) : Prop :=
  ∀ (S : Finset ι) (a : ι), a ∉ S →
    F.map (homOfLE (S.subset_insert a)) ≫ (α (insert a S)).hom =
      (α S).hom ≫ G.map (homOfLE (map_subset_map.2 (S.subset_insert a)))

omit [LinearOrder κ] in
/-- Unfolding {name}`Functor.IsCubeReindexCompatible`: the vertex isomorphisms commute with every
edge map $`F(S) \to F(S \cup \{a\})` with $`a \notin S`. -/
theorem isCubeReindexCompatible_iff {F : Finset ι ⥤ C} {G : Finset κ ⥤ C} {e : ι ≃ κ}
    {α : ∀ S : Finset ι, F.obj S ≅ G.obj (S.map e.toEmbedding)} :
    IsCubeReindexCompatible F G e α ↔ ∀ (S : Finset ι) (a : ι), a ∉ S →
      F.map (homOfLE (S.subset_insert a)) ≫ (α (insert a S)).hom =
        (α S).hom ≫ G.map (homOfLE (map_subset_map.2 (S.subset_insert a))) :=
  Iff.rfl

namespace IsCubeReindexCompatible

omit [LinearOrder κ] in
/-- The edge compatibility, for an edge $`S \longrightarrow T` whose target is only propositionally
{lean}`insert a S`. -/
private lemma map_comp_hom {F : Finset ι ⥤ C} {G : Finset κ ⥤ C} {e : ι ≃ κ}
    {α : ∀ S : Finset ι, F.obj S ≅ G.obj (S.map e.toEmbedding)}
    (hα : IsCubeReindexCompatible F G e α) {S T : Finset ι} {a : ι} (ha : a ∉ S)
    (hT : insert a S = T) (h : S ⊆ T) (h' : S.map e.toEmbedding ⊆ T.map e.toEmbedding) :
    F.map (homOfLE h) ≫ (α T).hom = (α S).hom ≫ G.map (homOfLE h') := by
  subst hT
  exact hα S a ha

/-- The identifications $`F(S) = F(\operatorname{map}_{\mathrm{id}}(S))` are compatible with the
edge maps. -/
theorem refl (F : Finset ι ⥤ C) :
    IsCubeReindexCompatible F F (Equiv.refl ι) fun S ↦ eqToIso (congrArg F.obj (by simp)) := by
  intro S a _
  rw [eqToIso.hom, eqToIso.hom, ← eqToHom_map F (by simp : S = S.map _),
    ← eqToHom_map F (by simp : insert a S = (insert a S).map _), ← F.map_comp, ← F.map_comp]
  exact congrArg F.map (Subsingleton.elim _ _)

omit [LinearOrder μ] in
/-- The composites $`\alpha_2 (e_1(S)) \circ \alpha_1 S`, followed by the identification
$`e_2(e_1(S)) = (e_2 \circ e_1)(S)`, are compatible with the edge maps when {lean}`α₁` and
{lean}`α₂` are. -/
theorem trans {F : Finset ι ⥤ C} {G : Finset κ ⥤ C} {H : Finset μ ⥤ C} {e₁ : ι ≃ κ}
    {e₂ : κ ≃ μ} {α₁ : ∀ S : Finset ι, F.obj S ≅ G.obj (S.map e₁.toEmbedding)}
    {α₂ : ∀ S : Finset κ, G.obj S ≅ H.obj (S.map e₂.toEmbedding)}
    (h₁ : IsCubeReindexCompatible F G e₁ α₁) (h₂ : IsCubeReindexCompatible G H e₂ α₂) :
    IsCubeReindexCompatible F H (e₁.trans e₂) fun S ↦
      α₁ S ≪≫ α₂ (S.map e₁.toEmbedding) ≪≫ eqToIso (congrArg H.obj (by simp [map_map])) := by
  classical
  intro S a ha
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, h₁ S a ha, Category.assoc, ← Category.assoc (G.map _),
    h₂.map_comp_hom (a := e₁ a) (by simpa using ha) (by simp [map_insert]) _
      (map_subset_map.2 (map_subset_map.2 (S.subset_insert a))),
    Category.assoc]
  simp only [Category.assoc, Iso.cancel_iso_hom_left]
  rw [← eqToHom_map H (by simp [map_map]), ← eqToHom_map H (by simp [map_map]), ← H.map_comp,
    ← H.map_comp]
  exact congrArg H.map (Subsingleton.elim _ _)

end IsCubeReindexCompatible

variable [Preadditive C] [HasFiniteBiproducts C] [Fintype ι] [Fintype κ] [Fintype μ]

/-- An edge map into a vertex followed by the inclusion of that vertex depends only on the
vertex, not on the way it is written. -/
private lemma map_comp_cubeComplexι_congr (G : Finset κ ⥤ C) {r : ℤ} {S T T' : Finset κ}
    (h : S ⊆ T) (h' : S ⊆ T') (hTT' : T = T') (hT : (#T : ℤ) = r) (hT' : (#T' : ℤ) = r) :
    G.map (homOfLE h) ≫ G.cubeComplexι ⟨T, hT⟩ =
      G.map (homOfLE h') ≫ G.cubeComplexι ⟨T', hT'⟩ := by
  subst hTT'
  rfl

variable (F : Finset ι ⥤ C) {G : Finset κ ⥤ C} (e : ι ≃ κ)
  (α : ∀ S : Finset ι, F.obj S ≅ G.obj (S.map e.toEmbedding))

/-- The vertex $`e(S)` of the same height as the vertex {lean}`S`. -/
private abbrev mapVertex {r : ℤ} (S : {S : Finset ι // (#S : ℤ) = r}) :
    {T : Finset κ // (#T : ℤ) = r} :=
  ⟨S.val.map e.toEmbedding, by rw [card_map]; exact S.property⟩

/-- The degree {lean}`r` part of {forward}`Functor.cubeComplexReindexIso`: the vertex $`F(S)` is
sent to the vertex $`G(e(S))` by $`\alpha S`, with the inversion sign of {lean}`e` on $`S`. -/
private def cubeComplexReindexXHom (r : ℤ) : F.cubeComplex.X r ⟶ G.cubeComplex.X r :=
  F.cubeComplexDesc fun S ↦
    (-1 : ℤ) ^ #(S.val.inversions e) • (α S.val).hom ≫ G.cubeComplexι (mapVertex e S)

/-- The inverse of {name}`cubeComplexReindexXHom`. -/
private def cubeComplexReindexXInv (r : ℤ) : G.cubeComplex.X r ⟶ F.cubeComplex.X r :=
  F.cubeComplexLift fun S ↦
    (-1 : ℤ) ^ #(S.val.inversions e) • (G.cubeComplexπ (mapVertex e S) ≫ (α S.val).inv)

@[reassoc]
private lemma ι_cubeComplexReindexXHom {r : ℤ} (S : {S : Finset ι // (#S : ℤ) = r}) :
    F.cubeComplexι S ≫ F.cubeComplexReindexXHom e α r =
      (-1 : ℤ) ^ #(S.val.inversions e) • (α S.val).hom ≫ G.cubeComplexι (mapVertex e S) :=
  F.ι_cubeComplexDesc _ S

@[reassoc]
private lemma ι_cubeComplexReindexXInv {r : ℤ} (S : {S : Finset ι // (#S : ℤ) = r}) :
    G.cubeComplexι (mapVertex e S) ≫ F.cubeComplexReindexXInv e α r =
      (-1 : ℤ) ^ #(S.val.inversions e) • (α S.val).inv ≫ F.cubeComplexι S := by
  refine F.cubeComplex_hom_ext' fun T ↦ ?_
  simp only [cubeComplexReindexXInv, Category.assoc, cubeComplexLift_π, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  by_cases h : S = T
  · subst h
    simp
  · have h' : mapVertex e S ≠ mapVertex e T := fun h' ↦
      h (Subtype.ext (by simpa using congrArg Subtype.val h'))
    simp [h, h']

/-- The degreewise isomorphism underlying {forward}`Functor.cubeComplexReindexIso`. -/
private def cubeComplexReindexXIso (r : ℤ) : F.cubeComplex.X r ≅ G.cubeComplex.X r where
  hom := F.cubeComplexReindexXHom e α r
  inv := F.cubeComplexReindexXInv e α r
  hom_inv_id := by
    refine F.cubeComplex_hom_ext fun S ↦ ?_
    simp [ι_cubeComplexReindexXHom_assoc, ι_cubeComplexReindexXInv, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_smul, ← mul_pow]
  inv_hom_id := by
    refine G.cubeComplex_hom_ext fun ⟨T, hT⟩ ↦ ?_
    obtain ⟨S, rfl⟩ : ∃ S : Finset ι, S.map e.toEmbedding = T :=
      ⟨T.map e.symm.toEmbedding, by simp [map_map]⟩
    simp [F.ι_cubeComplexReindexXInv_assoc e α ⟨S, by simpa using hT⟩, ι_cubeComplexReindexXHom,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← mul_pow]

variable {F e α} in
/-- The degreewise isomorphisms {name}`cubeComplexReindexXIso` commute with the differentials. -/
private lemma cubeComplexReindexXIso_hom_comp_d (hα : IsCubeReindexCompatible F G e α) (r : ℤ) :
    F.cubeComplexReindexXHom e α r ≫ G.cubeComplex.d r (r + 1) =
      F.cubeComplex.d r (r + 1) ≫ F.cubeComplexReindexXHom e α (r + 1) := by
  refine F.cubeComplex_hom_ext fun S ↦ ?_
  simp only [ι_cubeComplexReindexXHom_assoc, ι_cubeComplex_d, ι_cubeComplex_d_assoc,
    Preadditive.zsmul_comp, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
    Finset.smul_sum]
  -- Match the edge `S ⟶ S ∪ {a}` of `F` with the edge `e(S) ⟶ e(S) ∪ {e a}` of `G`.
  refine (Fintype.sum_equiv (e.subtypeEquiv fun a ↦ by simp) _ _ fun a ↦ ?_).symm
  have ha : a.val ∉ S.val := mem_compl.1 a.property
  simp only [Equiv.subtypeEquiv_apply, F.ι_cubeComplexReindexXHom, Preadditive.comp_zsmul,
    smul_smul]
  rw [← Category.assoc (F.map _), hα S.val a.val ha, Category.assoc]
  congr 1
  · rw [filter_map, card_map]
    simpa [mul_comm] using neg_one_pow_card_inversions_insert (R := ℤ) e.injective ha
  · exact congrArg _ (map_comp_cubeComplexι_congr G _ _ (by simp) _ _)

/-- *Reordering the indices of a cube complex.* For an equivalence $`e : \iota \simeq \kappa` of
finite linearly ordered types and vertex isomorphisms $`\alpha S : F(S) \cong G(e(S))` commuting
with the edge maps, the cube complexes of {lean}`F` and {lean}`G` are isomorphic. On the vertex
$`F(S)` the isomorphism is $`\alpha S` multiplied by the inversion sign
$`(-1)^{\#\operatorname{inversions}(S, e)}` of {lean}`e` on $`S`
({forward}`Functor.ι_cubeComplexReindexIso_hom_f`); these signs absorb the change in the edge signs.
-/
def cubeComplexReindexIso (hα : IsCubeReindexCompatible F G e α) :
    F.cubeComplex ≅ G.cubeComplex :=
  HomologicalComplex.Hom.isoOfComponents (F.cubeComplexReindexXIso e α) <| by
    rintro r _ rfl
    exact cubeComplexReindexXIso_hom_comp_d hα r

variable (hα : IsCubeReindexCompatible F G e α)

/-- The reindexing isomorphism sends the vertex $`F(S)` to the vertex $`G(e(S))` by {lean}`α S`,
with the inversion sign of {lean}`e` on {lean}`S`. -/
@[reassoc (attr := simp)]
lemma ι_cubeComplexReindexIso_hom_f {r : ℤ} (S : {S : Finset ι // (#S : ℤ) = r}) :
    F.cubeComplexι S ≫ (F.cubeComplexReindexIso e α hα).hom.f r =
      (-1 : ℤ) ^ #(S.val.inversions e) • (α S.val).hom ≫
        G.cubeComplexι ⟨S.val.map e.toEmbedding, by rw [card_map]; exact S.property⟩ :=
  F.ι_cubeComplexReindexXHom e α S

/-- The inverse of the reindexing isomorphism sends the vertex $`G(e(S))` to the vertex $`F(S)` by
the inverse of {lean}`α S`, with the inversion sign of {lean}`e` on {lean}`S`. -/
@[reassoc (attr := simp)]
lemma ι_cubeComplexReindexIso_inv_f {r : ℤ} (S : {S : Finset ι // (#S : ℤ) = r}) :
    G.cubeComplexι ⟨S.val.map e.toEmbedding, by rw [card_map]; exact S.property⟩ ≫
        (F.cubeComplexReindexIso e α hα).inv.f r =
      (-1 : ℤ) ^ #(S.val.inversions e) • (α S.val).inv ≫ F.cubeComplexι S :=
  F.ι_cubeComplexReindexXInv e α S

/-- Reindexing along the identity, with the identifications
$`F(S) = F(\operatorname{map}_{\mathrm{id}}(S))`, is the identity of the cube complex. -/
@[simp]
lemma cubeComplexReindexIso_refl :
    F.cubeComplexReindexIso (Equiv.refl ι) (fun S ↦ eqToIso (congrArg F.obj (by simp)))
        (IsCubeReindexCompatible.refl F) = Iso.refl F.cubeComplex := by
  ext r : 2
  refine F.cubeComplex_hom_ext fun S ↦ ?_
  rw [ι_cubeComplexReindexIso_hom_f, eqToIso.hom, eqToHom_comp_cubeComplexι] <;> simp

/-- Reindexing along a composite $`e_2 \circ e_1` is the composite of the reindexings along
{lean}`e₁` and {lean}`e₂`. The vertex isomorphisms along $`e_2 \circ e_1` are the composites
$`\alpha_2 (e_1(S)) \circ \alpha_1 S`, followed by the identification
$`e_2(e_1(S)) = (e_2 \circ e_1)(S)`; their compatibility with the edge maps is
{name}`Functor.IsCubeReindexCompatible.trans`. -/
lemma cubeComplexReindexIso_trans {H : Finset μ ⥤ C} (e₁ : ι ≃ κ) (e₂ : κ ≃ μ)
    (α₁ : ∀ S : Finset ι, F.obj S ≅ G.obj (S.map e₁.toEmbedding))
    (α₂ : ∀ S : Finset κ, G.obj S ≅ H.obj (S.map e₂.toEmbedding))
    (h₁ : IsCubeReindexCompatible F G e₁ α₁) (h₂ : IsCubeReindexCompatible G H e₂ α₂) :
    F.cubeComplexReindexIso (e₁.trans e₂)
        (fun S ↦ α₁ S ≪≫ α₂ (S.map e₁.toEmbedding) ≪≫
          eqToIso (congrArg H.obj (by simp [map_map]))) (h₁.trans h₂) =
      F.cubeComplexReindexIso e₁ α₁ h₁ ≪≫ G.cubeComplexReindexIso e₂ α₂ h₂ := by
  ext r : 2
  refine F.cubeComplex_hom_ext fun S ↦ ?_
  have hsign := neg_one_pow_card_inversions_comp (R := ℤ) e₁.toEmbedding e₂.injective S.val
  simp only [Equiv.coe_toEmbedding] at hsign
  simp only [Iso.trans_hom, HomologicalComplex.comp_f, ι_cubeComplexReindexIso_hom_f_assoc,
    ι_cubeComplexReindexIso_hom_f, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
    smul_smul, eqToIso.hom, Equiv.coe_trans]
  rw [eqToHom_comp_cubeComplexι H (by simp [map_map]), hsign]

/-- {name}`Functor.cubeComplexReindexIso_refl` for a reindexing {lean}`e'` which is only
propositionally the identity. -/
lemma cubeComplexReindexIso_refl_of_eq {e' : ι ≃ ι} (he : e' = Equiv.refl ι)
    (h : IsCubeReindexCompatible F F e' fun S ↦ eqToIso (congrArg F.obj (by simp [he]))) :
    F.cubeComplexReindexIso e' _ h = Iso.refl F.cubeComplex := by
  subst he
  exact F.cubeComplexReindexIso_refl

/-- {name}`Functor.cubeComplexReindexIso_trans` for a reindexing {lean}`e'` which is only
propositionally the composite $`e_2 \circ e_1`. -/
lemma cubeComplexReindexIso_trans_of_eq {H : Finset μ ⥤ C} (e₁ : ι ≃ κ) (e₂ : κ ≃ μ)
    {e' : ι ≃ μ} (he : e' = e₁.trans e₂)
    (α₁ : ∀ S : Finset ι, F.obj S ≅ G.obj (S.map e₁.toEmbedding))
    (α₂ : ∀ S : Finset κ, G.obj S ≅ H.obj (S.map e₂.toEmbedding))
    (h₁ : IsCubeReindexCompatible F G e₁ α₁) (h₂ : IsCubeReindexCompatible G H e₂ α₂)
    (h : IsCubeReindexCompatible F H e' fun S ↦ α₁ S ≪≫ α₂ (S.map e₁.toEmbedding) ≪≫
      eqToIso (congrArg H.obj (by simp [he, map_map]))) :
    F.cubeComplexReindexIso e' _ h =
      F.cubeComplexReindexIso e₁ α₁ h₁ ≪≫ G.cubeComplexReindexIso e₂ α₂ h₂ := by
  subst he
  exact F.cubeComplexReindexIso_trans e₁ e₂ α₁ α₂ h₁ h₂

end CategoryTheory.Functor
