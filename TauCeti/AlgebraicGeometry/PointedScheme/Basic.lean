/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.CategoryTheory.Comma.Groupoid
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointed schemes and their modifications

A _pointed scheme_ is a field $`K`, a scheme $`X` and a $`K`-valued point
$`\varepsilon : \operatorname{Spec} K \longrightarrow X`. A morphism from
$`\varepsilon' : \operatorname{Spec} K' \longrightarrow X'` to
$`\varepsilon : \operatorname{Spec} K \longrightarrow X` is a commutative square: morphisms
$`j : \operatorname{Spec} K' \longrightarrow \operatorname{Spec} K` and $`f : X' \longrightarrow X`
with $`j \gg \varepsilon = \varepsilon' \gg f`. The point need not be dominant, so the
characteristic of $`K` and the generic characteristics of $`X` can differ.

A morphism $`(j, f)` is a _modification_ when $`j` is an isomorphism and $`f` is proper; $`f` need
not be surjective. A pointed scheme is _tight_ when its point is scheme-theoretically dominant. The
modifications of a fixed pointed scheme form a cofiltered category, and every modification is
dominated by a tight one, its _tight hull_: the scheme-theoretic image of the point. There is at
most one morphism from a tight modification of $`E` to any other modification of $`E`. These are the
index categories of the Riemann–Zariski space of a pointed scheme, the limit of all its
modifications.

We encode fields as the full subcategory of {name}`CommRingCat` on rings satisfying {name}`IsField`,
so a pointed scheme is an object of the comma category of the spectrum functor on fields and the
identity functor of {name}`AlgebraicGeometry.Scheme`. Its field, scheme and point are
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`(E : PointedScheme).left` (in the opposite
category), {forward_lean (ns := TauCeti.AlgebraicGeometry)}`(E : PointedScheme).right` and
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`(E : PointedScheme).hom`; a morphism $`\varphi` has
components the left component of $`\varphi` and the right component of $`\varphi`, with
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`fieldSpec.map (φ : (E : PointedScheme) ⟶ F).left`
the morphism $`j` of spectra. Riemann–Zariski spaces are taken over quasi-compact quasi-separated
schemes, but nothing in this file needs that hypothesis, so it is not part of the definition.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.PointedScheme`: the category of pointed schemes.
* {forward}`TauCeti.AlgebraicGeometry.PointedScheme.modification`: the morphism property of being a
  modification.
* {forward_lean}`TauCeti.AlgebraicGeometry.PointedScheme.Modification E`: the category of
  modifications of $`E`, the full subcategory of
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`CategoryTheory.Over (E : PointedScheme)` on
  modifications.
* {forward}`TauCeti.AlgebraicGeometry.PointedScheme.tightHull`: the scheme-theoretic image of the
  point, pointed by the factorization of the point through it.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.PointedScheme.isCofiltered_modification`: the modifications of
  a pointed scheme form a cofiltered category.
* {forward}`TauCeti.AlgebraicGeometry.PointedScheme.Modification.subsingleton_hom`: there is at most
  one morphism from a tight modification to any other.
* {forward}`TauCeti.AlgebraicGeometry.PointedScheme.Modification.tightHullι`: every modification is
  dominated by a tight one.
* {forward}`TauCeti.AlgebraicGeometry.PointedScheme.isIso_tightHullι_iff`: a pointed scheme is tight
  exactly when the inclusion of its tight hull is an isomorphism.
* {forward}`TauCeti.AlgebraicGeometry.PointedScheme.Modification.modification_left`: every morphism
  between modifications of $`E` is itself a modification.

## References

* M. Temkin, _Tame distillation and desingularization by p-alterations_, Ann. of Math. 186 (2017),
  §3.1.1 and §3.1.5.
* M. Temkin, _Stable modification of relative curves_, J. Algebraic Geom. 19 (2010), §3.2.
-/

public section

noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- The spectrum functor on fields. Fields are the full subcategory of {name}`CommRingCat` on rings
satisfying {name}`IsField`; a morphism of fields $`K \longrightarrow K'` goes to
$`\operatorname{Spec} K' \longrightarrow \operatorname{Spec} K`. -/
abbrev fieldSpec :
    (ObjectProperty.FullSubcategory fun R : CommRingCat.{u} ↦ IsField R)ᵒᵖ ⥤ Scheme.{u} :=
  (ObjectProperty.ι _).op ⋙ Scheme.Spec

/-- A _pointed scheme_ is a field $`K`, a scheme $`X` and a point
$`\varepsilon : \operatorname{Spec} K \longrightarrow X`. A morphism from
$`\varepsilon' : \operatorname{Spec} K' \longrightarrow X'` to
$`\varepsilon : \operatorname{Spec} K \longrightarrow X` is a pair of morphisms
$`j : \operatorname{Spec} K' \longrightarrow \operatorname{Spec} K` and $`f : X' \longrightarrow X`
with $`j \gg \varepsilon = \varepsilon' \gg f`.

For $`E` of type {forward}`TauCeti.AlgebraicGeometry.PointedScheme`, the field is
{name}`CategoryTheory.Comma.left` of $`E` (an object of the opposite category of fields), the scheme
is {name}`CategoryTheory.Comma.right` of $`E` and the point is {name}`CategoryTheory.Comma.hom` of
$`E`. -/
abbrev PointedScheme : Type (u + 1) :=
  Comma fieldSpec.{u} (𝟭 Scheme.{u})

namespace PointedScheme

/-- The pointed scheme given by a field {lean}`K` and a point
$`\varepsilon : \operatorname{Spec} K \longrightarrow X`. -/
abbrev of (K : Type u) [Field K] {X : Scheme.{u}} (ε : Spec (.of K) ⟶ X) : PointedScheme.{u} where
  left := Opposite.op ⟨.of K, Field.toIsField K⟩
  right := X
  hom := ε

/-- A morphism $`(j, f)` of pointed schemes is a _modification_ if $`j` is an isomorphism of fields
and $`f` is proper. The morphism $`f` need not be surjective. -/
def modification : MorphismProperty PointedScheme.{u} :=
  fun _ _ φ ↦ IsIso φ.left ∧ IsProper φ.right

@[simp]
theorem modification_iff {E' E : PointedScheme.{u}} (φ : E' ⟶ E) :
    modification φ ↔ IsIso φ.left ∧ IsProper φ.right :=
  Iff.rfl

/-- Identities are modifications, and modifications compose. -/
instance : modification.{u}.IsMultiplicative where
  id_mem E := ⟨by rw [Comma.id_left]; infer_instance, by rw [Comma.id_right]; infer_instance⟩
  comp_mem φ ψ hφ hψ := by
    obtain ⟨_, _⟩ := hφ
    obtain ⟨_, _⟩ := hψ
    exact ⟨by rw [Comma.comp_left]; infer_instance, by rw [Comma.comp_right]; infer_instance⟩

/-- The category of _modifications_ of a pointed scheme {lean}`E`: pointed schemes over {lean}`E`
whose structure morphism is a modification, with all morphisms over {lean}`E` between them. -/
abbrev Modification (E : PointedScheme.{u}) : Type (u + 1) :=
  modification.{u}.Over ⊤ E

section TightHull

variable (E : PointedScheme.{u})

/-- The _tight hull_ of a pointed scheme $`\varepsilon : \operatorname{Spec} K \longrightarrow X`:
the scheme-theoretic image of $`\varepsilon`, pointed by the factorization of $`\varepsilon` through
it. Its point is scheme-theoretically dominant. -/
@[expose] def tightHull : PointedScheme.{u} where
  left := E.left
  right := E.hom.image
  hom := E.hom.toImage

@[simp]
theorem tightHull_left : E.tightHull.left = E.left :=
  rfl

@[simp]
theorem tightHull_right : E.tightHull.right = E.hom.image :=
  rfl

@[simp]
theorem tightHull_hom : E.tightHull.hom = E.hom.toImage :=
  rfl

/-- The point of the tight hull is scheme-theoretically dominant: the tight hull is tight. -/
instance isSchemeTheoreticallyDominant_tightHull_hom :
    IsSchemeTheoreticallyDominant E.tightHull.hom := by
  rw [tightHull_hom]
  exact Scheme.Hom.isSchemeTheoreticallyDominant_toImage E.hom

/-- The inclusion of the tight hull of {lean}`E` into {lean}`E`: the identity of the field and the
closed immersion of the scheme-theoretic image of the point. -/
def tightHullι : E.tightHull ⟶ E where
  left := 𝟙 _
  right := E.hom.imageι
  w := by simp

@[simp]
theorem tightHullι_left : E.tightHullι.left = 𝟙 E.left :=
  (rfl)

@[simp]
theorem tightHullι_right : E.tightHullι.right = E.hom.imageι :=
  (rfl)

/-- A pointed scheme is tight, that is its point is scheme-theoretically dominant, exactly when
the inclusion of its tight hull is an isomorphism. -/
theorem isIso_tightHullι_iff : IsIso E.tightHullι ↔ IsSchemeTheoreticallyDominant E.hom := by
  constructor
  · intro _
    have : IsIso E.hom.imageι := by
      have := (inferInstance : IsIso E.tightHullι.right)
      rwa [tightHullι_right] at this
    rw [← E.hom.toImage_imageι]
    infer_instance
  · intro _
    have : IsIso E.tightHullι.left := by
      rw [tightHullι_left]
      exact IsIso.id E.left
    have : IsIso E.tightHullι.right := by
      rw [tightHullι_right]
      exact IsSchemeTheoreticallyDominant.isIso_imageι E.hom
    exact Comma.isIso_of_isIso_left_of_isIso_right _

/-- The inclusion of the tight hull is a modification. -/
theorem modification_tightHullι : modification E.tightHullι := by
  -- After the rewrites the instances are stated over `E.tightHull.left` and `E.tightHull.right`,
  -- which are `E.left` and `E.hom.image` by `tightHull_left` and `tightHull_right`.
  refine ⟨?_, ?_⟩
  · rw [tightHullι_left]
    exact IsIso.id E.left
  · rw [tightHullι_right]
    exact (inferInstance : IsProper E.hom.imageι)

end TightHull

namespace Modification

variable {E : PointedScheme.{u}}

/-- The field component of the structure morphism of a modification is an isomorphism. -/
instance isIso_hom_left (M : Modification E) : IsIso M.hom.left :=
  M.prop.1

/-- The scheme component of the structure morphism of a modification is proper. -/
instance isProper_hom_right (M : Modification E) : IsProper M.hom.right :=
  M.prop.2

/-- The field component of a morphism of modifications of {lean}`E` commutes with the field
components of the structure morphisms. -/
@[reassoc (attr := simp)]
theorem left_left_comp_hom_left {M N : Modification E} (a : M ⟶ N) :
    a.left.left ≫ N.hom.left = M.hom.left :=
  congrArg CommaMorphism.left (MorphismProperty.Over.w a)

/-- The scheme component of a morphism of modifications of {lean}`E` commutes with the scheme
components of the structure morphisms. -/
@[reassoc (attr := simp)]
theorem left_right_comp_hom_right {M N : Modification E} (a : M ⟶ N) :
    a.left.right ≫ N.hom.right = M.hom.right :=
  congrArg CommaMorphism.right (MorphismProperty.Over.w a)

/-- A morphism of modifications of {lean}`E` has an invertible field component. -/
instance isIso_left_left {M N : Modification E} (a : M ⟶ N) : IsIso a.left.left := by
  have : IsIso (a.left.left ≫ N.hom.left) := (left_left_comp_hom_left a).symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right a.left.left N.hom.left

/-- A morphism of modifications of {lean}`E` has a proper scheme component. -/
instance isProper_left_right {M N : Modification E} (a : M ⟶ N) : IsProper a.left.right := by
  have : IsProper (a.left.right ≫ N.hom.right) :=
    (left_right_comp_hom_right a).symm ▸ inferInstance
  exact IsProper.of_comp a.left.right N.hom.right

/-- Every morphism of modifications of {lean}`E` is itself a modification. -/
theorem modification_left {M N : Modification E} (a : M ⟶ N) : modification a.left :=
  ⟨inferInstance, inferInstance⟩

/-- There is at most one morphism from a _tight_ modification {lean}`M` of {lean}`E`, one whose
point is scheme-theoretically dominant, to any modification {lean}`N` of {lean}`E`. -/
instance subsingleton_hom (M N : Modification E) [IsSchemeTheoreticallyDominant M.left.hom] :
    Subsingleton (M ⟶ N) := by
  refine ⟨fun a b ↦ MorphismProperty.Over.Hom.ext ?_⟩
  have hl : a.left.left = b.left.left := by
    rw [← cancel_mono N.hom.left, left_left_comp_hom_left, left_left_comp_hom_left]
  refine Comma.hom_ext _ _ hl ?_
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant M.left.hom N.hom.right ?_ ?_
  · rw [left_right_comp_hom_right, left_right_comp_hom_right]
  · have ha := a.left.w
    have hb := b.left.w
    simp only [Functor.id_map] at ha hb
    rw [← ha, ← hb, hl]

/-- The _tight hull_ of a modification {lean}`M` of {lean}`E`: the tight hull of the pointed scheme
{lean}`M`, a modification of {lean}`E` through {lean}`M`. -/
@[expose] def tightHull (M : Modification E) : Modification E :=
  MorphismProperty.Over.mk ⊤ (M.left.tightHullι ≫ M.hom)
    (modification.comp_mem _ _ (modification_tightHullι _) M.prop)

@[simp]
theorem tightHull_left (M : Modification E) : M.tightHull.left = M.left.tightHull :=
  rfl

@[simp]
theorem tightHull_hom (M : Modification E) : M.tightHull.hom = M.left.tightHullι ≫ M.hom :=
  rfl

/-- The tight hull of a modification is tight: its point is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_tightHull_left_hom (M : Modification E) :
    IsSchemeTheoreticallyDominant M.tightHull.left.hom := by
  rw [tightHull_left]
  infer_instance

/-- Every modification is dominated by a tight one: the inclusion of its tight hull. -/
def tightHullι (M : Modification E) : M.tightHull ⟶ M :=
  MorphismProperty.Over.homMk M.left.tightHullι

@[simp]
theorem tightHullι_left (M : Modification E) : M.tightHullι.left = M.left.tightHullι :=
  (rfl)

/-- The identity modification of {lean}`E`. -/
abbrev self (E : PointedScheme.{u}) : Modification E :=
  MorphismProperty.Over.mk ⊤ (𝟙 E) (modification.id_mem E)

section FiberProduct

variable (M₁ M₂ : Modification E)

/-- The structure morphism of a modification {lean}`M` of {lean}`E` makes a commutative square. -/
private theorem w (M : Modification E) :
    fieldSpec.map M.hom.left ≫ E.hom = M.left.hom ≫ M.hom.right :=
  M.hom.w

/-- The point of the fibre product of two modifications: the pair of the point of {lean}`M₁` and the
point of {lean}`M₂` precomposed with the identification of the field of {lean}`M₁` with that of
{lean}`M₂` over {lean}`E`. -/
private def fiberProductPoint :
    fieldSpec.obj M₁.left.left ⟶ pullback M₁.hom.right M₂.hom.right :=
  pullback.lift M₁.left.hom (fieldSpec.map (M₁.hom.left ≫ inv M₂.hom.left) ≫ M₂.left.hom) (by
    simp [← w])

/-- The fibre product of two modifications of {lean}`E` as a pointed scheme, pointed by the pair of
their points. -/
private abbrev fiberProductObj : PointedScheme.{u} where
  left := M₁.left.left
  right := pullback M₁.hom.right M₂.hom.right
  hom := fiberProductPoint M₁ M₂

/-- The first projection from the fibre product of two modifications, as pointed schemes. -/
private def fiberProductFstHom : fiberProductObj M₁ M₂ ⟶ M₁.left where
  left := 𝟙 _
  right := pullback.fst _ _
  w := by simp [fiberProductObj, fiberProductPoint]

private theorem fiberProductFstHom_left : (fiberProductFstHom M₁ M₂).left = 𝟙 _ :=
  rfl

private theorem fiberProductFstHom_right :
    (fiberProductFstHom M₁ M₂).right = pullback.fst M₁.hom.right M₂.hom.right :=
  rfl

/-- The second projection from the fibre product of two modifications, as pointed schemes. -/
private def fiberProductSndHom : fiberProductObj M₁ M₂ ⟶ M₂.left where
  left := M₁.hom.left ≫ inv M₂.hom.left
  right := pullback.snd _ _
  w := by simp [fiberProductObj, fiberProductPoint]

private theorem fiberProductSndHom_comp :
    fiberProductSndHom M₁ M₂ ≫ M₂.hom = fiberProductFstHom M₁ M₂ ≫ M₁.hom := by
  refine Comma.hom_ext _ _ ?_ ?_
  · simp [fiberProductFstHom, fiberProductSndHom]
  · simp [fiberProductFstHom, fiberProductSndHom, pullback.condition]

/-- The fibre product of two modifications of {lean}`E`. -/
private def fiberProduct : Modification E :=
  MorphismProperty.Over.mk ⊤ (fiberProductFstHom M₁ M₂ ≫ M₁.hom)
    (modification.comp_mem _ _
      ⟨by rw [fiberProductFstHom_left]; infer_instance,
        by rw [fiberProductFstHom_right]; infer_instance⟩ M₁.prop)

/-- The first projection from the fibre product of two modifications. -/
private def fiberProductFst : fiberProduct M₁ M₂ ⟶ M₁ :=
  MorphismProperty.Over.homMk (fiberProductFstHom M₁ M₂) rfl

/-- The second projection from the fibre product of two modifications. -/
private def fiberProductSnd : fiberProduct M₁ M₂ ⟶ M₂ :=
  MorphismProperty.Over.homMk (fiberProductSndHom M₁ M₂)
    (fiberProductSndHom_comp M₁ M₂)

end FiberProduct

end Modification

/-- The modifications of a pointed scheme form a cofiltered category. -/
instance isCofiltered_modification (E : PointedScheme.{u}) : IsCofiltered (Modification E) where
  -- The identity is a modification, two modifications are dominated by their fibre product, and
  -- two parallel morphisms of modifications are equalized on the tight hull of their source.
  nonempty := ⟨Modification.self E⟩
  cone_objs M₁ M₂ :=
    ⟨Modification.fiberProduct M₁ M₂, Modification.fiberProductFst M₁ M₂,
      Modification.fiberProductSnd M₁ M₂, trivial⟩
  cone_maps M _ _ _ := ⟨M.tightHull, M.tightHullι, Subsingleton.elim _ _⟩

end PointedScheme

end TauCeti.AlgebraicGeometry
