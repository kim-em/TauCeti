/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback squares, pushout squares and stable quasicategories

A _square_ in a simplicial set $`X` is a map
$`\sigma : \Delta[1] \otimes \Delta[1] \longrightarrow X`. Through the identification of
$`\Delta[1] \otimes \Delta[1]` with the cone $`\Delta[0] \star \Lambda[2, 2]`
({name}`SSet.square.coneIso`), the square is a cone ({forward_lean}`SSet.square.cone σ`) over its
cospan $`\sigma(1, 0) \longrightarrow \sigma(1, 1) \longleftarrow \sigma(0, 1)`
({forward_lean}`SSet.square.cospan σ`), with cone point $`\sigma(0, 0)`, and it is a _pullback
square_ ({forward}`SSet.IsPullbackSquare`) if this is a limit cone. Dually, through
$`\Delta[1] \otimes \Delta[1] \cong \Lambda[2, 0] \star \Delta[0]` ({name}`SSet.square.coconeIso`),
the square is a cocone ({forward_lean}`SSet.square.cocone σ`) under its span
$`\sigma(1, 0) \longleftarrow \sigma(0, 0) \longrightarrow \sigma(0, 1)`
({forward_lean}`SSet.square.span σ`), with cone point $`\sigma(1, 1)`, and it is a _pushout square_
({forward}`SSet.IsPushoutSquare`) if this is a colimit cocone. The edges of the cospan and the span
are edges of the square ({forward}`SSet.square.ι_zero_comp_cospan`,
{forward}`SSet.square.ι_one_comp_cospan`, {forward}`SSet.square.ι_two_comp_span`,
{forward}`SSet.square.ι_one_comp_span`). Every limit cone over a cospan
$`\Lambda[2, 2] \longrightarrow X` is a pullback square with that cospan
({forward}`SSet.exists_isPullbackSquare_of_isLimit`), and every colimit cocone under a span
$`\Lambda[2, 0] \longrightarrow X` a pushout square with that span
({forward}`SSet.exists_isPushoutSquare_of_isColimit`). A square with corners
$`p : \partial\Delta[1] \longrightarrow X` is a cocone under its span read as a cone over $`p`
({forward}`SSet.square.toUnder`).

A quasicategory is _stable_ ({forward}`SSet.IsStable`) if it is pointed
({name}`SSet.HasZeroVertex`), has limits and colimits of all diagrams indexed by finite simplicial
sets, and a square in it is a pullback square exactly when it is a pushout square. This is the
characterization of Lurie's stable ∞-categories in _Higher Algebra_, Proposition 1.1.3.4; the
conditions of Definition 1.1.1.9 (fibres, cofibres, and the agreement of fibre and cofibre
sequences) are its special cases with a zero corner. In a stable quasicategory every cospan is the
cospan of a square that is both a pullback and a pushout square
({forward}`SSet.IsStable.exists_isPullbackSquare`), and dually every span
({forward}`SSet.IsStable.exists_isPushoutSquare`). A stable quasicategory has a chosen zero vertex
({forward}`SSet.IsStable.zeroVertex`). Conversely, finite limits and colimits are built from a zero
vertex, pullbacks and pushouts, so a pointed quasicategory with pullbacks and pushouts in which
pullback squares and pushout squares agree is stable
({forward}`SSet.IsStable.of_exists_isLimit_of_exists_isColimit`). The motivating example, not
treated here, is the dg nerve of cochain complexes, whose suspension and cofibres are the shift and
the mapping cone (Lurie, _Higher Algebra_, §1.3.2). Its homotopy category is the homotopy category
of complexes; the derived ∞-category is obtained from it by restricting to fibrant (for instance
K-injective) complexes.

The point $`\Delta[0]` is stable ({forward}`SSet.stdSimplex.isStable_zero`), since every cone and
cocone in it is a limit; the interval $`\Delta[1]` is not
({forward}`SSet.stdSimplex.not_isStable_one`), since it has no zero vertex, and neither is an empty
simplicial set ({forward}`SSet.not_isStable_of_not_nonempty`). In $`\Delta[1]`, the square sending
$`(0, 0)` to $`0` and the other vertices to $`1` is not a pullback square
({forward}`SSet.stdSimplex.not_isPullbackSquare_coneIso_inv_comp_π`): the limit of its cospan,
constant at $`1`, is $`1`. Dually, the square sending $`(1, 1)` to $`1` and the other vertices to
$`0` is not a pushout square ({forward}`SSet.stdSimplex.not_isPushoutSquare_coconeIso_inv_comp_π`).

## References

* J. Lurie, _Higher Algebra_, Definition 1.1.1.9, Proposition 1.1.3.4 and §1.3.2.
* J. Lurie, _Higher Topos Theory_, §1.2.13, §4.4.2 and Corollary 4.4.2.4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

variable {X : SSet.{u}}

namespace square

/-- The cospan $`\sigma(1, 0) \longrightarrow \sigma(1, 1) \longleftarrow \sigma(0, 1)` of a square
{lean}`σ` in a simplicial set: its restriction to the base of the cone
$`\Delta[0] \star \Lambda[2, 2] \cong \Delta[1] \otimes \Delta[1]`. -/
noncomputable def cospan (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (Λ[2, 2] : SSet.{u}) ⟶ X :=
  join.inr _ _ ≫ coneIso.hom ≫ σ

/-- The cospan of a square is its restriction to the base of the cone
$`\Delta[0] \star \Lambda[2, 2]`. -/
lemma cospan_def (σ : Δ[1] ⊗ Δ[1] ⟶ X) : cospan σ = join.inr _ _ ≫ coneIso.hom ≫ σ := by
  rw [cospan]

/-- The edge of the cospan of {lean}`σ` from $`1` to $`2` is the edge of {lean}`σ` from $`(0, 1)` to
$`(1, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_zero_comp_cospan (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 2 0 (by decide) ≫ cospan σ =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 1 _)) ≫ σ := by
  rw [cospan_def, ι_zero_comp_inr_comp_coneIso_hom_assoc]

/-- The edge of the cospan of {lean}`σ` from $`0` to $`2` is the edge of {lean}`σ` from $`(1, 0)` to
$`(1, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_cospan (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 2 1 (by decide) ≫ cospan σ =
      CartesianMonoidalCategory.lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ≫ σ := by
  rw [cospan_def, ι_one_comp_inr_comp_coneIso_hom_assoc]

/-- A square {lean}`σ`, as a cone over its cospan with cone point $`\sigma(0, 0)`: a vertex of the
slice over {lean}`SSet.square.cospan σ`. -/
noncomputable def cone (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (slice (cospan σ)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨coneIso.hom ≫ σ, rfl⟩

/-- The cone of a square is the square, read on
$`\Delta[0] \star \Lambda[2, 2] \cong \Delta[1] \otimes \Delta[1]`. -/
@[simp]
lemma objEquiv_cone (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (slice.objEquiv (cone σ)).val = coneIso.hom ≫ σ := by
  rw [cone, Equiv.apply_symm_apply]

/-- The span $`\sigma(1, 0) \longleftarrow \sigma(0, 0) \longrightarrow \sigma(0, 1)` of a square
{lean}`σ` in a simplicial set: its restriction to the base of the cocone
$`\Lambda[2, 0] \star \Delta[0] \cong \Delta[1] \otimes \Delta[1]`. -/
noncomputable def span (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (Λ[2, 0] : SSet.{u}) ⟶ X :=
  join.inl _ _ ≫ coconeIso.hom ≫ σ

/-- The span of a square is its restriction to the base of the cocone
$`\Lambda[2, 0] \star \Delta[0]`. -/
lemma span_def (σ : Δ[1] ⊗ Δ[1] ⟶ X) : span σ = join.inl _ _ ≫ coconeIso.hom ≫ σ := by
  rw [span]

/-- The edge of the span of {lean}`σ` from $`0` to $`1` is the edge of {lean}`σ` from $`(0, 0)` to
$`(1, 0)`. -/
@[reassoc (attr := simp)]
lemma ι_two_comp_span (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 0 2 (by decide) ≫ span σ =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ := by
  rw [span_def, ι_two_comp_inl_comp_coconeIso_hom_assoc]

/-- The edge of the span of {lean}`σ` from $`0` to $`2` is the edge of {lean}`σ` from $`(0, 0)` to
$`(0, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_span (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 0 1 (by decide) ≫ span σ =
      CartesianMonoidalCategory.lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ := by
  rw [span_def, ι_one_comp_inl_comp_coconeIso_hom_assoc]

/-- A square {lean}`σ`, as a cocone under its span with cone point $`\sigma(1, 1)`: a vertex of the
coslice under {lean}`SSet.square.span σ`. -/
noncomputable def cocone (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (coslice (span σ)) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨coconeIso.hom ≫ σ, rfl⟩

/-- The cocone of a square is the square, read on
$`\Lambda[2, 0] \star \Delta[0] \cong \Delta[1] \otimes \Delta[1]`. -/
@[simp]
lemma objEquiv_cocone (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    (coslice.objEquiv (cocone σ)).val = coconeIso.hom ≫ σ := by
  rw [cocone, Equiv.apply_symm_apply]

end square

/-- A square $`\sigma : \Delta[1] \otimes \Delta[1] \longrightarrow X` is a _pullback square_ if,
read as a cone over its cospan
$`\sigma(1, 0) \longrightarrow \sigma(1, 1) \longleftarrow \sigma(0, 1)`, it is a limit cone. -/
def IsPullbackSquare (σ : Δ[1] ⊗ Δ[1] ⟶ X) : Prop :=
  slice.IsLimit (square.cospan σ) (square.cone σ)

lemma isPullbackSquare_iff (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare σ ↔ slice.IsLimit (square.cospan σ) (square.cone σ) :=
  Iff.rfl

/-- A square $`\sigma : \Delta[1] \otimes \Delta[1] \longrightarrow X` is a _pushout square_ if,
read as a cocone under its span
$`\sigma(1, 0) \longleftarrow \sigma(0, 0) \longrightarrow \sigma(0, 1)`, it is a colimit cocone. -/
def IsPushoutSquare (σ : Δ[1] ⊗ Δ[1] ⟶ X) : Prop :=
  coslice.IsColimit (square.span σ) (square.cocone σ)

lemma isPushoutSquare_iff (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPushoutSquare σ ↔ coslice.IsColimit (square.span σ) (square.cocone σ) :=
  Iff.rfl

/-- A square {lean}`σ` is a pullback square exactly when the cone
$`\Delta[0] \star \Lambda[2, 2] \longrightarrow X` it defines is a limit cone over {lean}`q`, for
any diagram {lean}`q` equal to the cospan of {lean}`σ`. -/
lemma isPullbackSquare_iff_isLimit {σ : Δ[1] ⊗ Δ[1] ⟶ X} {q : (Λ[2, 2] : SSet.{u}) ⟶ X}
    (h : square.cospan σ = q) :
    IsPullbackSquare σ ↔ slice.IsLimit q
      (slice.objEquiv.symm ⟨square.coneIso.hom ≫ σ, (square.cospan_def σ).symm.trans h⟩) := by
  subst h
  rfl

/-- A square {lean}`σ` is a pushout square exactly when the cocone
$`\Lambda[2, 0] \star \Delta[0] \longrightarrow X` it defines is a colimit cocone under {lean}`q`,
for any diagram {lean}`q` equal to the span of {lean}`σ`. -/
lemma isPushoutSquare_iff_isColimit {σ : Δ[1] ⊗ Δ[1] ⟶ X} {q : (Λ[2, 0] : SSet.{u}) ⟶ X}
    (h : square.span σ = q) :
    IsPushoutSquare σ ↔ coslice.IsColimit q
      (coslice.objEquiv.symm ⟨square.coconeIso.hom ≫ σ, (square.span_def σ).symm.trans h⟩) := by
  subst h
  rfl

/-- Every limit cone over a cospan $`q : \Lambda[2, 2] \longrightarrow X` is a pullback square with
cospan {lean}`q`. -/
lemma exists_isPullbackSquare_of_isLimit {q : (Λ[2, 2] : SSet.{u}) ⟶ X} {c : (slice q) _⦋0⦌}
    (hc : slice.IsLimit q c) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.cospan σ = q ∧ IsPullbackSquare σ := by
  have h : square.cospan (square.coneIso.inv ≫ (slice.objEquiv c).val) = q := by
    rw [square.cospan_def, Iso.hom_inv_id_assoc, (slice.objEquiv c).property]
  -- The cone defined by this square is `c` itself.
  have hc' : slice.objEquiv.symm ⟨_, (square.cospan_def _).symm.trans h⟩ = c :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext (Iso.hom_inv_id_assoc _ _))
  exact ⟨_, h, (isPullbackSquare_iff_isLimit h).2 (by rw [hc']; exact hc)⟩

/-- Every colimit cocone under a span $`q : \Lambda[2, 0] \longrightarrow X` is a pushout square
with span {lean}`q`. -/
lemma exists_isPushoutSquare_of_isColimit {q : (Λ[2, 0] : SSet.{u}) ⟶ X} {c : (coslice q) _⦋0⦌}
    (hc : coslice.IsColimit q c) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.span σ = q ∧ IsPushoutSquare σ := by
  have h : square.span (square.coconeIso.inv ≫ (coslice.objEquiv c).val) = q := by
    rw [square.span_def, Iso.hom_inv_id_assoc, (coslice.objEquiv c).property]
  -- The cocone defined by this square is `c` itself.
  have hc' : coslice.objEquiv.symm ⟨_, (square.span_def _).symm.trans h⟩ = c :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext (Iso.hom_inv_id_assoc _ _))
  exact ⟨_, h, (isPushoutSquare_iff_isColimit h).2 (by rw [hc']; exact hc)⟩

/-- In a terminal simplicial set, such as $`\Delta[0]`, every square is a pullback square. -/
lemma isPullbackSquare_of_isTerminal (hX : IsTerminal X) (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare σ :=
  slice.isLimit_of_isTerminal _ hX _

/-- In a terminal simplicial set, such as $`\Delta[0]`, every square is a pushout square. -/
lemma isPushoutSquare_of_isTerminal (hX : IsTerminal X) (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPushoutSquare σ :=
  coslice.isColimit_of_isTerminal _ hX _

namespace square

/-! ### Squares as cocones under cones over two points

A square $`\tau` with corners $`p : \partial\Delta[1] \longrightarrow X` is a cocone
({forward}`SSet.square.toUnder`) under its span, a cone over $`p` ({forward}`SSet.square.toSlice`),
and a colimit cocone exactly when it is a pushout square. -/

section

open slice

variable {C : SSet.{u}}

/-- The base of the span of a square, as a cone $`\Delta[0] \star \partial\Delta[1]`, consists of
the corners. -/
lemma inr_comp_spanIso_hom_comp_span (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    join.inr _ _ ≫ spanIso.hom ≫ span τ = corners τ := by
  rw [span_def, inr_comp_spanIso_hom_comp_inl_comp_coconeIso_hom_assoc, corners_def]
  refine boundary.hom_ext fun j ↦ ?_
  rw [boundary.ι_descOne_assoc, boundary.ι_descOne]
  fin_cases j <;> simp [const_comp, vertex_def, yonedaEquiv_comp]

/-- The base of the cospan of a square, as a cocone $`\partial\Delta[1] \star \Delta[0]`, consists
of the corners. -/
lemma inl_comp_cospanIso_hom_comp_cospan (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    join.inl _ _ ≫ cospanIso.hom ≫ cospan τ = corners τ := by
  rw [← inr_comp_spanIso_hom_comp_span, span_def, cospan_def]
  have h := join.inr _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inl_map_assoc, join.inr_inl_associator_hom_assoc, join.inr_map_assoc] at h
  simp only [← reassoc_of% h]

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C} {τ : Δ[1] ⊗ Δ[1] ⟶ C} (h : corners τ = p)

/-- The span of a square {lean}`τ` with corners {lean}`p`, as a cone over {lean}`p` with cone point
$`\tau(0, 0)`. -/
noncomputable def toSlice : (slice p) _⦋0⦌ :=
  slice.objEquiv.symm ⟨spanIso.hom ≫ span τ, (inr_comp_spanIso_hom_comp_span τ).trans h⟩

/-- The cone {name}`SSet.square.toSlice` is the span, read on
$`\Delta[0] \star \partial\Delta[1] \cong \Lambda[2, 0]`. -/
lemma objEquiv_toSlice : (slice.objEquiv (toSlice h)).val = spanIso.hom ≫ span τ :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The diagram $`\Delta[0] \star \partial\Delta[1] \longrightarrow C` given by the cone
{name}`SSet.square.toSlice` is the span. -/
lemma homEquiv_yonedaEquiv_symm_toSlice :
    (slice.homEquiv (yonedaEquiv.symm (toSlice h))).val = spanIso.hom ≫ span τ :=
  (congrArg Subtype.val (slice.objEquiv_apply _)).symm.trans (objEquiv_toSlice h)

/-- A square {lean}`τ` with corners {lean}`p`, as a cocone under the cone over {lean}`p` given by
its span. -/
noncomputable def toUnder : (under (yonedaEquiv.symm (toSlice h))) _⦋0⦌ :=
  (coslice.map spanIso.hom (𝟙 C) (by
    rw [Category.comp_id, homEquiv_yonedaEquiv_symm_toSlice])).app _ (cocone τ)

/-- The cocone {name}`SSet.square.toUnder` is the square, read on
$`(\Delta[0] \star \partial\Delta[1]) \star \Delta[0]`. -/
lemma objEquiv_toUnder : (coslice.objEquiv (toUnder h)).val =
    join.map spanIso.hom (𝟙 _) ≫ coconeIso.hom ≫ τ := by
  rw [toUnder, coslice.objEquiv_map_app_coe, objEquiv_cocone, Category.comp_id]

/-- The cocone under {lean}`p` underlying a square is its cospan, read on
$`\partial\Delta[1] \star \Delta[0] \cong \Lambda[2, 2]`.
-/
lemma objEquiv_π_toUnder : (coslice.objEquiv ((under.π _).app _ (toUnder h))).val =
    cospanIso.hom ≫ cospan τ := by
  rw [coslice.objEquiv_apply, ← yonedaEquiv_symm_comp, under.homEquiv_comp_π_coe,
    ← coslice.objEquiv_apply, objEquiv_toUnder, map_spanIso_hom_comp_coconeIso_hom_assoc,
    ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc, join.inr_map_assoc, cospan_def]

/-- The cocone {name}`SSet.square.toUnder`, read as a cone over a cocone, is the square read on
$`\Delta[0] \star (\partial\Delta[1] \star \Delta[0])`. -/
lemma objEquiv_toOver_toUnder : (slice.objEquiv (under.toOver (toUnder h))).val =
    join.map (𝟙 _) cospanIso.hom ≫ coneIso.hom ≫ τ := by
  rw [slice.objEquiv_apply, under.yonedaEquiv_symm_toOver, under.homEquiv_exchange_coe,
    ← coslice.objEquiv_apply, objEquiv_toUnder, map_spanIso_hom_comp_coconeIso_hom_assoc,
    Iso.inv_hom_id_assoc]

/-- A square is a pushout square exactly when it is a colimit cocone under its span, seen as a
cone over the corners. -/
theorem isInitialVertex_toUnder_iff : IsInitialVertex (toUnder h) ↔ IsPushoutSquare τ :=
  (coslice.isColimit_iff _).symm.trans
    ((coslice.isColimit_map_iff_of_isIso _ _ _ _).trans (isPushoutSquare_iff τ).symm)

/-- A square is a pullback square exactly when it is a limit cone over its cospan, seen as a
cocone under the corners. -/
theorem isTerminalVertex_toOver_toUnder_iff :
    IsTerminalVertex (under.toOver (toUnder h)) ↔ IsPullbackSquare τ := by
  have w : cospanIso.hom ≫ cospan τ ≫ 𝟙 C =
      (coslice.homEquiv (yonedaEquiv.symm ((under.π _).app _ (toUnder h)))).val := by
    rw [Category.comp_id, ← coslice.objEquiv_apply, objEquiv_π_toUnder]
  have key : under.toOver (toUnder h) = (slice.map cospanIso.hom (𝟙 C) w).app _ (cone τ) := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [objEquiv_toOver_toUnder, slice.objEquiv_map_app_coe, objEquiv_cone, Category.comp_id]
  rw [key]
  exact (slice.isLimit_iff _).symm.trans
    ((slice.isLimit_map_iff_of_isIso _ _ _ _).trans (isPullbackSquare_iff τ).symm)

/-- The cone point of the span of {lean}`τ` is $`\tau(0, 0)`. -/
lemma π_toSlice : (slice.π p).app _ (toSlice h) =
    vertex τ 0 0 := by
  have h₀ : vertex τ 0 0 = yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.δ 1) (stdSimplex.δ 1) ≫ τ) := vertex_def τ 0 0
  rw [h₀, slice.π_app, objEquiv_toSlice, span_def, ← inl_comp_coneIso_hom, Category.assoc]
  have h' := join.inl _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inl_map_assoc, join.inl_inl_associator_hom_assoc, Category.id_comp] at h'
  rw [← reassoc_of% h']

/-- The cone point of the cospan of {lean}`τ` is $`\tau(1, 1)`. -/
lemma π_toUnder : (coslice.π p).app _ ((under.π _).app _ (toUnder h)) =
    vertex τ 1 1 := by
  have h₁ : vertex τ 1 1 = yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.δ 0) (stdSimplex.δ 0) ≫ τ) := vertex_def τ 1 1
  rw [h₁, coslice.π_app, objEquiv_π_toUnder, cospan_def, ← inr_comp_coconeIso_hom, Category.assoc]
  have h' := join.inr _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inr_map_assoc, join.inr_associator_hom_assoc, Category.id_comp] at h'
  rw [reassoc_of% h']

/-- The leg of the span of {lean}`τ` at the corner $`(1, 0)` is the edge from $`(0, 0)` to
$`(1, 0)`. -/
lemma leg_toSlice_ι_one :
    (leg (toSlice h) (yonedaEquiv (boundary.ι 1))).edge = (edgeFst τ 0).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, objEquiv_toSlice, edgeFst_edge, ← ι_two_comp_span]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom_assoc 1 _)

/-- The leg of the span of {lean}`τ` at the corner $`(0, 1)` is the edge from $`(0, 0)` to
$`(0, 1)`. -/
lemma leg_toSlice_ι_zero :
    (leg (toSlice h) (yonedaEquiv (boundary.ι 0))).edge = (edgeSnd τ 0).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, objEquiv_toSlice, edgeSnd_edge, ← ι_one_comp_span]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom_assoc 0 _)

/-- The leg of the cospan of {lean}`τ` at the corner $`(1, 0)` is the edge from $`(1, 0)` to
$`(1, 1)`. -/
lemma leg_toUnder_ι_one : (coslice.leg ((under.π _).app _ (toUnder h))
    (yonedaEquiv (boundary.ι 1))).edge = (edgeSnd τ 1).edge := by
  rw [coslice.leg_edge, Equiv.symm_apply_apply, objEquiv_π_toUnder, edgeSnd_edge,
    ← ι_one_comp_cospan]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_cospanIso_hom_assoc 1 _)

/-- The leg of the cospan of {lean}`τ` at the corner $`(0, 1)` is the edge from $`(0, 1)` to
$`(1, 1)`. -/
lemma leg_toUnder_ι_zero : (coslice.leg ((under.π _).app _ (toUnder h))
    (yonedaEquiv (boundary.ι 0))).edge = (edgeFst τ 1).edge := by
  rw [coslice.leg_edge, Equiv.symm_apply_apply, objEquiv_π_toUnder, edgeFst_edge,
    ← ι_zero_comp_cospan]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_cospanIso_hom_assoc 0 _)

/-- A square whose span is a given cone {lean}`x` over {lean}`p` has corners {lean}`p` and gives
back {lean}`x`. -/
lemma exists_toSlice_eq (x : (slice p) _⦋0⦌) (hτ : span τ = spanIso.inv ≫ (slice.objEquiv x).val) :
    ∃ h : corners τ = p, toSlice h = x := by
  have h₁ : spanIso.hom ≫ span τ = (slice.objEquiv x).val := by rw [hτ, Iso.hom_inv_id_assoc]
  have h : corners τ = p := by
    rw [← inr_comp_spanIso_hom_comp_span, h₁, (slice.objEquiv x).property]
  exact ⟨h, slice.objEquiv.injective (Subtype.ext ((objEquiv_toSlice h).trans h₁))⟩

/-- A square whose cospan is a given cocone {lean}`z` under {lean}`p` has corners {lean}`p` and
gives back {lean}`z`. -/
lemma exists_π_toUnder_eq (z : (coslice p) _⦋0⦌)
    (hτ : cospan τ = cospanIso.inv ≫ (coslice.objEquiv z).val) :
    ∃ h : corners τ = p, (under.π _).app _ (toUnder h) = z := by
  have h₁ : cospanIso.hom ≫ cospan τ = (coslice.objEquiv z).val := by rw [hτ, Iso.hom_inv_id_assoc]
  have h : corners τ = p := by
    rw [← inl_comp_cospanIso_hom_comp_cospan, h₁, (coslice.objEquiv z).property]
  exact ⟨h, coslice.objEquiv.injective (Subtype.ext ((objEquiv_π_toUnder h).trans h₁))⟩

end

end square

variable (X) in
/-- A quasicategory {lean}`X` is _stable_ if it is pointed (has a zero vertex), every diagram in
{lean}`X` indexed by a finite simplicial set has a limit and a colimit, and a square in {lean}`X` is
a pullback square exactly when it is a pushout square (Lurie, _Higher Algebra_, Proposition
1.1.3.4). -/
class IsStable [X.Quasicategory] : Prop where
  /-- A stable quasicategory has a zero object. -/
  hasZeroVertex : X.HasZeroVertex
  /-- Every diagram indexed by a finite simplicial set has a limit. -/
  exists_isLimit {K : SSet.{u}} [K.Finite] (p : K ⟶ X) : ∃ c, slice.IsLimit p c
  /-- Every diagram indexed by a finite simplicial set has a colimit. -/
  exists_isColimit {K : SSet.{u}} [K.Finite] (p : K ⟶ X) : ∃ c, coslice.IsColimit p c
  /-- A square is a pullback square exactly when it is a pushout square. -/
  isPullbackSquare_iff_isPushoutSquare (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare σ ↔ IsPushoutSquare σ

namespace IsStable

variable [X.Quasicategory] [X.IsStable]

/-- In a stable quasicategory, every cospan $`q : \Lambda[2, 2] \longrightarrow X` is the cospan of
a pullback square, which is also a pushout square. -/
theorem exists_isPullbackSquare (q : (Λ[2, 2] : SSet.{u}) ⟶ X) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.cospan σ = q ∧ IsPullbackSquare σ ∧ IsPushoutSquare σ := by
  obtain ⟨c, hc⟩ := exists_isLimit q
  obtain ⟨σ, hσ, h⟩ := exists_isPullbackSquare_of_isLimit hc
  exact ⟨σ, hσ, h, (isPullbackSquare_iff_isPushoutSquare σ).1 h⟩

/-- In a stable quasicategory, every span $`q : \Lambda[2, 0] \longrightarrow X` is the span of a
pushout square, which is also a pullback square. -/
theorem exists_isPushoutSquare (q : (Λ[2, 0] : SSet.{u}) ⟶ X) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.span σ = q ∧ IsPullbackSquare σ ∧ IsPushoutSquare σ := by
  obtain ⟨c, hc⟩ := exists_isColimit q
  obtain ⟨σ, hσ, h⟩ := exists_isPushoutSquare_of_isColimit hc
  exact ⟨σ, hσ, (isPullbackSquare_iff_isPushoutSquare σ).2 h, h⟩

variable (X) in
/-- A chosen zero vertex of a stable quasicategory. -/
noncomputable def zeroVertex : X _⦋0⦌ :=
  ((hasZeroVertex_iff (X := X)).1 hasZeroVertex).choose

variable (X) in
/-- The chosen zero vertex of a stable quasicategory is a zero vertex. -/
lemma isZeroVertex_zeroVertex : X.IsZeroVertex (zeroVertex X) :=
  ((hasZeroVertex_iff (X := X)).1 hasZeroVertex).choose_spec

/-- A stable quasicategory is nonempty: it has a zero vertex. -/
lemma nonempty : X.Nonempty :=
  let ⟨x, _⟩ := (hasZeroVertex_iff (X := X)).1 hasZeroVertex
  ⟨x⟩

end IsStable

/-- A pointed quasicategory in which every cospan has a limit, every span has a colimit, and
pullback squares and pushout squares agree is stable. Limits of finite diagrams are built from
pullbacks and a terminal vertex, and colimits of finite diagrams from pushouts and an initial vertex
(Lurie, _Higher Topos Theory_, Corollary 4.4.2.4); a zero vertex is both. -/
theorem IsStable.of_exists_isLimit_of_exists_isColimit [X.Quasicategory] (h₀ : X.HasZeroVertex)
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, slice.IsLimit q c)
    (hpush : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ X, ∃ c, coslice.IsColimit q c)
    (h : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, IsPullbackSquare σ ↔ IsPushoutSquare σ) : X.IsStable where
  hasZeroVertex := h₀
  exists_isLimit p :=
    let ⟨x, hx⟩ := hasZeroVertex_iff.1 h₀
    slice.exists_isLimit_of_finite hpull ⟨x, hx.isTerminalVertex⟩ p
  exists_isColimit p :=
    let ⟨x, hx⟩ := hasZeroVertex_iff.1 h₀
    coslice.exists_isColimit_of_finite hpush ⟨x, hx.isInitialVertex⟩ p
  isPullbackSquare_iff_isPushoutSquare := h

/-- An empty simplicial set is not stable, since it has no zero vertex. -/
theorem not_isStable_of_not_nonempty [X.Quasicategory] (hX : ¬ X.Nonempty) : ¬ X.IsStable :=
  fun _ ↦ hX IsStable.nonempty

/-- The point $`\Delta[0]` is a stable quasicategory: its unique vertex is a zero vertex, and every
cone and every cocone in it is a limit. -/
instance stdSimplex.isStable_zero : (Δ[0] : SSet.{u}).IsStable where
  hasZeroVertex := stdSimplex.hasZeroVertex_zero
  exists_isLimit _ := ⟨slice.objEquiv.symm ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
    slice.isLimit_of_isTerminal _ stdSimplex.isTerminalObj₀ _⟩
  exists_isColimit _ := ⟨coslice.objEquiv.symm ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
    coslice.isColimit_of_isTerminal _ stdSimplex.isTerminalObj₀ _⟩
  isPullbackSquare_iff_isPushoutSquare σ :=
    iff_of_true (isPullbackSquare_of_isTerminal stdSimplex.isTerminalObj₀ σ)
      (isPushoutSquare_of_isTerminal stdSimplex.isTerminalObj₀ σ)

/-- The interval $`\Delta[1]` is not a stable quasicategory, since it has no zero vertex. -/
lemma stdSimplex.not_isStable_one : ¬ (Δ[1] : SSet.{u}).IsStable :=
  fun h ↦ stdSimplex.not_hasZeroVertex_one h.hasZeroVertex

/-- The square in $`\Delta[1]` sending $`(0, 0)` to $`0` and the other three vertices to $`1` is not
a pullback square: its cospan is constant at $`1`, and the cone over it with cone point $`1` has no
morphism to the square, whose cone point is $`0`. -/
lemma stdSimplex.not_isPullbackSquare_coneIso_inv_comp_π :
    ¬ IsPullbackSquare (square.coneIso.{u}.inv ≫ join.π _ _) := by
  intro h
  have hd : join.inr _ _ ≫
      (SSet.const (stdSimplex.const 1 1 _) : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ _) =
      square.cospan (square.coneIso.{u}.inv ≫ join.π _ _) := by
    rw [square.cospan_def, Iso.hom_inv_id_assoc, join.inr_π, comp_const]
  obtain ⟨e⟩ := ((isPullbackSquare_iff _).1 h).nonempty_edge (slice.objEquiv.symm ⟨_, hd⟩)
  have key := Nonempty.intro (e.map (slice.π _))
  have h₁ : (slice.π _).app _ (slice.objEquiv.symm ⟨_, hd⟩) =
      stdSimplex.obj₀Equiv.{u}.symm 1 := by
    rw [slice.π_app, Equiv.apply_symm_apply, comp_const, yonedaEquiv_const,
      stdSimplex.obj₀Equiv_symm_apply]
  have h₀ : (slice.π _).app _ (square.cone (square.coneIso.{u}.inv ≫ join.π _ _)) =
      stdSimplex.obj₀Equiv.{u}.symm 0 := by
    rw [slice.π_app, square.objEquiv_cone, Iso.hom_inv_id_assoc, join.inl_π, yonedaEquiv_const,
      stdSimplex.obj₀Equiv_symm_apply]
  rw [h₁, h₀, stdSimplex.nonempty_edge_iff] at key
  exact absurd key (by decide)

/-- The square in $`\Delta[1]` sending $`(1, 1)` to $`1` and the other three vertices to $`0` is not
a pushout square: its span is constant at $`0`, and the cocone under it with cone point $`0` has no
morphism from the square, whose cone point is $`1`. -/
lemma stdSimplex.not_isPushoutSquare_coconeIso_inv_comp_π :
    ¬ IsPushoutSquare (square.coconeIso.{u}.inv ≫ join.π _ _) := by
  intro h
  have hd : join.inl _ _ ≫
      (SSet.const (stdSimplex.const 1 0 _) : join (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ _) =
      square.span (square.coconeIso.{u}.inv ≫ join.π _ _) := by
    rw [square.span_def, Iso.hom_inv_id_assoc, join.inl_π, comp_const]
  obtain ⟨e⟩ := ((isPushoutSquare_iff _).1 h).nonempty_edge (coslice.objEquiv.symm ⟨_, hd⟩)
  have key := Nonempty.intro (e.map (coslice.π _))
  have h₁ : (coslice.π _).app _ (square.cocone (square.coconeIso.{u}.inv ≫ join.π _ _)) =
      stdSimplex.obj₀Equiv.{u}.symm 1 := by
    rw [coslice.π_app, square.objEquiv_cocone, Iso.hom_inv_id_assoc, join.inr_π,
      yonedaEquiv_const, stdSimplex.obj₀Equiv_symm_apply]
  have h₀ : (coslice.π _).app _ (coslice.objEquiv.symm ⟨_, hd⟩) =
      stdSimplex.obj₀Equiv.{u}.symm 0 := by
    rw [coslice.π_app, Equiv.apply_symm_apply, comp_const, yonedaEquiv_const,
      stdSimplex.obj₀Equiv_symm_apply]
  rw [h₁, h₀, stdSimplex.nonempty_edge_iff] at key
  exact absurd key (by decide)

end SSet
