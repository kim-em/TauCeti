/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Postcomposition absoluteness and one-variable specialization for derived functors

When a localizer morphism $`\Phi : \operatorname{LocalizerMorphism}(W_1, W_2)` is a left
derivability structure and $`h : \operatorname{Derives}(\Phi, F)` holds (meaning
$`\Phi_{\mathrm{functor}} \ggg F` inverts $`W_1`), any left derived functor $`(LF, \alpha)` of $`F`
is computed pointwise on $`\Phi_{\mathrm{functor}}(X_1)`, so it remains a left derived functor of
$`F \ggg G` after postcomposition with any functor $`G : H \to E`
({forward}`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_comp`); dually, right
derived functors obtained from a right derivability structure are absolute
({forward}`CategoryTheory.LocalizerMorphism.Derives.isRightDerivedFunctor_comp`). Specializing to
product localizers yields two-variable postcomposition absoluteness for
{name}`CategoryTheory.Functor.IsLeftDerivedFunctor₂`
({forward}`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor₂_comp`), as well as
one-variable restriction of {forward}`CategoryTheory.LocalizerMorphism.Derives`
({forward}`CategoryTheory.LocalizerMorphism.Derives.obj`,
{forward}`CategoryTheory.LocalizerMorphism.Derives.flip_obj`) and one-variable left derived functor
characterizations via {name}`CategoryTheory.Functor.bifunctorCounit₁` and
{name}`CategoryTheory.Functor.bifunctorCounit₂`
({forward}`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_bifunctorCounit₁`,
{forward}`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_bifunctorCounit₂`).

## References

* B. Kahn and G. Maltsiniotis, _Structures de dérivabilité_, Adv. Math. 218 (2008), 1286–1318.
* J. Riou, _Formalization of derived categories in Lean/mathlib_, Ann. Formaliz. Math. 1 (2025),
  1–42, §5.3.
-/

public section

namespace CategoryTheory.LocalizerMorphism.Derives

section OneVariable

variable {C₁ C₂ D₂ H E : Type*} [Category* C₁] [Category* C₂] [Category* D₂]
  [Category* H] [Category* E]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂} {F : C₂ ⥤ H}

/-- If {lean}`Φ` derives {lean}`F : C₂ ⥤ H`, then {lean}`Φ` also derives {lean}`F ⋙ G` for every
functor {lean}`G : H ⥤ E`. -/
lemma comp (h : Φ.Derives F) (G : H ⥤ E) : Φ.Derives (F ⋙ G) :=
  MorphismProperty.IsInvertedBy.of_comp W₁ (Φ.functor ⋙ F) h G

/-- *Absoluteness under postcomposition.* If {lean}`Φ` is a left derivability structure deriving
{lean}`F : C₂ ⥤ H`, then postcomposing any left derived functor {lean}`(LF, α)` of {lean}`F` with an
arbitrary functor {lean}`G : H ⥤ E` yields a left derived functor of {lean}`F ⋙ G`. -/
lemma isLeftDerivedFunctor_comp (h : Φ.Derives F) [Φ.IsLeftDerivabilityStructure]
    {L₂ : C₂ ⥤ D₂} [L₂.IsLocalization W₂] {LF : D₂ ⥤ H}
    (α : L₂ ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α W₂] (G : H ⥤ E) :
    (LF ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator L₂ LF G).inv ≫ Functor.whiskerRight α G) W₂ := by
  rw [(h.comp G).isLeftDerivedFunctor_iff_isIso]
  intro X₁
  have := h.isIso' α X₁
  dsimp
  infer_instance

/-- *Absoluteness under postcomposition*, right-derived version. If {lean}`Φ` is a right
derivability structure deriving {lean}`F : C₂ ⥤ H`, then postcomposing any right derived functor
{lean}`(RF, α)` of {lean}`F` with an arbitrary functor {lean}`G : H ⥤ E` yields a right derived
functor of {lean}`F ⋙ G`. -/
lemma isRightDerivedFunctor_comp (h : Φ.Derives F) [Φ.IsRightDerivabilityStructure]
    {L₂ : C₂ ⥤ D₂} [L₂.IsLocalization W₂] {RF : D₂ ⥤ H}
    (α : F ⟶ L₂ ⋙ RF) [RF.IsRightDerivedFunctor α W₂] (G : H ⥤ E) :
    (RF ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight α G ≫ (Functor.associator L₂ RF G).hom) W₂ := by
  refine (h.comp G).isRightDerivedFunctor_of_isIso _ fun X₁ ↦ ?_
  have : IsIso (α.app (Φ.functor.obj X₁)) := h.isIso_of_isRightDerivedFunctor α X₁
  dsimp
  rw [Category.comp_id]
  infer_instance

end OneVariable

section TwoVariables

open CategoryTheory.Functor

variable {C₀ C₁ C₂ D₁ D₂ H E : Type*}
  [Category* C₀] [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* H] [Category* E]
  {W₀ : MorphismProperty C₀} {F₀ : C₁ ⥤ C₂ ⥤ H}

/-- If {lean}`Φ` derives the uncurried bifunctor {lean}`uncurry.obj F₀`, then {lean}`Φ` also derives
the uncurried postcomposition {lean}`uncurry.obj (F₀ ⋙ (whiskeringRight C₂ H E).obj G)` for every
{lean}`G : H ⥤ E`. -/
lemma uncurry_postcompose {W' : MorphismProperty (C₁ × C₂)} {Φ : LocalizerMorphism W₀ W'}
    (h : Φ.Derives (uncurry.obj F₀)) (G : H ⥤ E) :
    Φ.Derives (uncurry.obj (F₀ ⋙ (whiskeringRight C₂ H E).obj G)) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso W₀
    (Functor.isoWhiskerLeft Φ.functor
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp) :
        uncurry.obj (F₀ ⋙ (whiskeringRight C₂ H E).obj G) ≅ uncurry.obj F₀ ⋙ G))).2
    (h.comp G)

/-- *Two-variable absoluteness under postcomposition.* If {lean}`Φ` is a left derivability structure
on {lean}`W₁.prod W₂` deriving {lean}`uncurry.obj F₀`, then postcomposing any left derived bifunctor
{lean}`(LF, α)` of {lean}`F₀` with an arbitrary functor {lean}`G : H ⥤ E` yields a left derived
bifunctor of {lean}`F₀ ⋙ (whiskeringRight C₂ H E).obj G`. -/
lemma isLeftDerivedFunctor₂_comp
    {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
    [W₁.ContainsIdentities] [W₂.ContainsIdentities]
    {Φ : LocalizerMorphism W₀ (W₁.prod W₂)} [Φ.IsLeftDerivabilityStructure]
    (h : Φ.Derives (uncurry.obj F₀))
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
    {LF : D₁ ⥤ D₂ ⥤ H} (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F₀)
    [LF.IsLeftDerivedFunctor₂ α W₁ W₂] (G : H ⥤ E) :
    (LF ⋙ (whiskeringRight D₂ H E).obj G).IsLeftDerivedFunctor₂
      (Functor.whiskerRight α ((whiskeringRight C₂ H E).obj G)) W₁ W₂ := by
  rw [Functor.IsLeftDerivedFunctor₂, (h.uncurry_postcompose G).isLeftDerivedFunctor_iff_isIso]
  intro X₀
  have := h.isIso' (whiskeringLeft₂HomEquiv α) X₀
  dsimp [whiskeringLeft₂HomEquiv] at this ⊢
  infer_instance

section Prod

variable {C₀₁ C₀₂ : Type*} [Category* C₀₁] [Category* C₀₂]
  {W₀₁ : MorphismProperty C₀₁} {W₀₂ : MorphismProperty C₀₂}
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ₁ : LocalizerMorphism W₀₁ W₁} {Φ₂ : LocalizerMorphism W₀₂ W₂}

/-- If {lean}`Φ₁.prod Φ₂` derives {lean}`uncurry.obj F₀`, then fixing an object $`X_1 : C_{01}` in
the first variable yields {lean}`Φ₂.Derives (F₀.obj (Φ₁.functor.obj X₁))`. -/
lemma obj [W₀₁.ContainsIdentities]
    (h : (Φ₁.prod Φ₂).Derives (uncurry.obj F₀)) (X₁ : C₀₁) :
    Φ₂.Derives (F₀.obj (Φ₁.functor.obj X₁)) := by
  intro X₂ Y₂ f₂ hf₂
  simpa [LocalizerMorphism.prod, uncurry] using
    h ((𝟙 X₁, f₂) : (X₁, X₂) ⟶ (X₁, Y₂)) ⟨W₀₁.id_mem X₁, hf₂⟩

/-- If {lean}`Φ₁.prod Φ₂` derives {lean}`uncurry.obj F₀`, then fixing an object $`X_2 : C_{02}` in
the second variable yields {lean}`Φ₁.Derives (F₀.flip.obj (Φ₂.functor.obj X₂))`. -/
lemma flip_obj [W₀₂.ContainsIdentities]
    (h : (Φ₁.prod Φ₂).Derives (uncurry.obj F₀)) (X₂ : C₀₂) :
    Φ₁.Derives (F₀.flip.obj (Φ₂.functor.obj X₂)) := by
  intro X₁ Y₁ f₁ hf₁
  simpa [LocalizerMorphism.prod, uncurry] using
    h ((f₁, 𝟙 X₂) : (X₁, X₂) ⟶ (Y₁, X₂)) ⟨hf₁, W₀₂.id_mem X₂⟩

section BifunctorCounit

variable [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [(Φ₁.prod Φ₂).IsLeftDerivabilityStructure]
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {LF : D₁ ⥤ D₂ ⥤ H} (h : (Φ₁.prod Φ₂).Derives (uncurry.obj F₀))
  (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F₀) [LF.IsLeftDerivedFunctor₂ α W₁ W₂]

include h in
/-- If {lean}`Φ₁.prod Φ₂` is a left derivability structure deriving {lean}`uncurry.obj F₀` and
{lean}`Φ₂` is a left derivability structure, then evaluating any left derived bifunctor
{lean}`(LF, α)` of {lean}`F₀` at {lean}`L₁.obj (Φ₁.functor.obj X₁)` yields a left derived functor of
{lean}`F₀.obj (Φ₁.functor.obj X₁)` via {name}`Functor.bifunctorCounit₁`. -/
lemma isLeftDerivedFunctor_bifunctorCounit₁ [W₀₁.ContainsIdentities]
    [Φ₂.IsLeftDerivabilityStructure] (X₁ : C₀₁) :
    (LF.obj (L₁.obj (Φ₁.functor.obj X₁))).IsLeftDerivedFunctor
      (bifunctorCounit₁ α (Φ₁.functor.obj X₁)) W₂ := by
  rw [(h.obj X₁).isLeftDerivedFunctor_iff_isIso]
  intro X₂
  simpa [bifunctorCounit₁, whiskeringLeft₂HomEquiv, LocalizerMorphism.prod] using
    h.isIso' (whiskeringLeft₂HomEquiv α) (X₁, X₂)

include h in
/-- If {lean}`Φ₁.prod Φ₂` is a left derivability structure deriving {lean}`uncurry.obj F₀` and
{lean}`Φ₁` is a left derivability structure, then evaluating the flipped left derived bifunctor
{lean}`(LF.flip, α)` at {lean}`L₂.obj (Φ₂.functor.obj X₂)` yields a left derived functor of
{lean}`F₀.flip.obj (Φ₂.functor.obj X₂)` via {name}`Functor.bifunctorCounit₂`. -/
lemma isLeftDerivedFunctor_bifunctorCounit₂ [W₀₂.ContainsIdentities]
    [Φ₁.IsLeftDerivabilityStructure] (X₂ : C₀₂) :
    (LF.flip.obj (L₂.obj (Φ₂.functor.obj X₂))).IsLeftDerivedFunctor
      (bifunctorCounit₂ α (Φ₂.functor.obj X₂)) W₁ := by
  rw [(h.flip_obj X₂).isLeftDerivedFunctor_iff_isIso]
  intro X₁
  simpa [bifunctorCounit₂, whiskeringLeft₂HomEquiv, LocalizerMorphism.prod] using
    h.isIso' (whiskeringLeft₂HomEquiv α) (X₁, X₂)

end BifunctorCounit

end Prod

end TwoVariables

end CategoryTheory.LocalizerMorphism.Derives
