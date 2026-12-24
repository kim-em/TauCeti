/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
import TauCeti.CategoryTheory.Localization.LocalizerMorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Functorial left resolutions give left derivability structures

Let $`\Phi`, a {name}`CategoryTheory.LocalizerMorphism` from $`W_1` to $`W_2`, be a morphism of
localizers equipped with a left resolution functor $`\rho : C_2 \to C_1` and a natural
transformation $`\pi` from the composite of $`\rho` with
{name}`CategoryTheory.LocalizerMorphism.functor` of $`\Phi` to the identity functor of $`C_2` whose
components belong to $`W_2`. Then:
* every morphism in $`C_2` admits a left resolution in the arrow category;
* when the functor of $`\Phi` is full and $`W_2` is multiplicative, the category
  $`\operatorname{LeftResolution}_{\Phi}(X_2)` of left resolutions of each $`X_2 : C_2` is
  connected;
* when the functor of $`\Phi` is fully faithful, $`W_1` equal to
  {name}`CategoryTheory.MorphismProperty.inverseImage` of $`W_2` under
  {name}`CategoryTheory.LocalizerMorphism.functor` of $`\Phi`, and $`W_2` satisfies the
  two-out-of-three property, $`\Phi` induces an equivalence on localized categories;
* under both sets of hypotheses (the functor of $`\Phi` fully faithful, $`W_1` equal to
  {name}`CategoryTheory.MorphismProperty.inverseImage` of $`W_2` under
  {name}`CategoryTheory.LocalizerMorphism.functor` of $`\Phi`, and $`W_2` multiplicative with the
  two-out-of-three property), $`\Phi` is a left derivability structure.

This provides the left-resolution counterpart to Joël Riou's right-resolution constructor in
{module}`Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions`.

## Main results

* {forward}`CategoryTheory.LocalizerMorphism.hasLeftResolutions_arrow_of_functorial_resolutions`:
  functorial left resolutions supply left resolutions of arrows.
* {forward}`CategoryTheory.LocalizerMorphism.isConnected_leftResolution_of_functorial_resolutions`:
  when the functor of $`\Phi` is full and $`W_2` is multiplicative, each left-resolution category is
  connected.
* {forward}`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_functorial_left_resolutions`:
  when $`W_2` satisfies the two-out-of-three property, a fully faithful localizer morphism with
  $`W_1` equal to {name}`CategoryTheory.MorphismProperty.inverseImage` of $`W_2` under
  {name}`CategoryTheory.LocalizerMorphism.functor` of $`\Phi` admitting functorial left resolutions
  is a localized equivalence.
* {forward}`CategoryTheory.LocalizerMorphism.isLeftDerivabilityStructure_of_functorial_resolutions`:
  when $`W_2` is multiplicative and satisfies the two-out-of-three property, a fully faithful
  localizer morphism with $`W_1` equal to {name}`CategoryTheory.MorphismProperty.inverseImage` of
  $`W_2` under {name}`CategoryTheory.LocalizerMorphism.functor` of $`\Phi` admitting functorial left
  resolutions is a left derivability structure.

## References

* Bruno Kahn and Georges Maltsiniotis, _Structures de dérivabilité_, Adv. Math. 218 (2008),
  1286–1318.
* Joël Riou, _Formalization of derived categories in Lean/mathlib_, Ann. Formaliz. Math. 1 (2025),
  1–42.
-/

public section

namespace CategoryTheory.LocalizerMorphism

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  (Φ : LocalizerMorphism W₁ W₂)
  {ρ : C₂ ⥤ C₁} (π : ρ ⋙ Φ.functor ⟶ 𝟭 C₂) (hπ : ∀ X₂, W₂ (π.app X₂))

include hπ

/-- Functorial left resolutions supply left resolutions in the category of arrows. -/
lemma hasLeftResolutions_arrow_of_functorial_resolutions :
    Φ.arrow.HasLeftResolutions :=
  fun f ↦
    ⟨{ X₁ := Arrow.mk (ρ.map f.hom)
       w := Arrow.homMk (π.app _) (π.app _) (by
         have h := (π.naturality f.hom).symm
         dsimp at h ⊢
         exact h)
       hw := ⟨hπ _, hπ _⟩ }⟩

/-- Under functorial left resolutions with {lean}`Φ.functor` full and {lean}`W₂` multiplicative, the
category {lean}`Φ.LeftResolution X₂` of left resolutions of every object {lean}`X₂` is connected. -/
lemma isConnected_leftResolution_of_functorial_resolutions
    [Φ.functor.Full] [W₂.IsMultiplicative] (X₂ : C₂) :
    IsConnected (Φ.LeftResolution X₂) := by
  have : Nonempty (Φ.LeftResolution X₂) := ⟨LeftResolution.mk (π.app X₂) (hπ X₂)⟩
  have hzig : ∀ R : Φ.LeftResolution X₂, Zigzag R (LeftResolution.mk (π.app X₂) (hπ X₂)) := by
    intro R
    let R' : Φ.LeftResolution X₂ :=
      LeftResolution.mk (π.app (Φ.functor.obj R.X₁) ≫ R.w) (W₂.comp_mem _ _ (hπ _) R.hw)
    -- `R'.X₁` is `ρ.obj (Φ.functor.obj R.X₁)`, and `@[simps]` on `Functor.comp`/`Functor.id`
    -- identifies `(ρ ⋙ Φ.functor).obj` and `(𝟭 C₂).obj` on the domain and codomain of `π.app`.
    let f₁ : R' ⟶ R := LeftResolution.Hom.mk
      (Φ.functor.preimage (X := R'.X₁) (Y := R.X₁) (π.app (Φ.functor.obj R.X₁)))
      (by simp [R'])
    let f₂ : R' ⟶ LeftResolution.mk (π.app X₂) (hπ X₂) := LeftResolution.Hom.mk
      (ρ.map R.w) (by
        have h := π.naturality R.w
        dsimp [R'] at h ⊢
        exact h)
    exact (Zigzag.of_inv f₁).trans (Zigzag.of_hom f₂)
  have : IsPreconnected (Φ.LeftResolution X₂) :=
    zigzag_isPreconnected fun R₁ R₂ ↦ (hzig R₁).trans (hzig R₂).symm
  constructor

variable (hW₁ : W₁ = W₂.inverseImage Φ.functor)
  [Φ.functor.Full] [Φ.functor.Faithful] [W₂.HasTwoOutOfThreeProperty]

include hW₁

/-- If {lean}`W₂` satisfies the two-out-of-three property and {lean}`Φ` is a fully faithful
localizer morphism with {lean}`W₁ = W₂.inverseImage Φ.functor` admitting functorial left
resolutions, then {lean}`Φ` induces an equivalence on localized categories. -/
lemma isLocalizedEquivalence_of_functorial_left_resolutions :
    Φ.IsLocalizedEquivalence := by
  have hW₁' : W₁.op = W₂.op.inverseImage Φ.op.functor := by
    ext
    simp [hW₁]
  rw [Φ.isLocalizedEquivalence_iff_op]
  exact Φ.op.isLocalizedEquivalence_of_functorial_right_resolutions (ρ := ρ.op) (NatTrans.op π)
    (fun X₂ ↦ hπ X₂.unop) hW₁'

/-- If {lean}`W₂` is multiplicative and satisfies the two-out-of-three property, a fully faithful
localizer morphism with {lean}`W₁ = W₂.inverseImage Φ.functor` admitting functorial left resolutions
is a left derivability structure. -/
lemma isLeftDerivabilityStructure_of_functorial_resolutions [W₂.IsMultiplicative] :
    Φ.IsLeftDerivabilityStructure := by
  have hW₁' : W₁.op = W₂.op.inverseImage Φ.op.functor := by
    ext
    simp [hW₁]
  rw [Φ.isLeftDerivabilityStructure_iff_op]
  exact Φ.op.isRightDerivabilityStructure_of_functorial_resolutions (ρ := ρ.op) (NatTrans.op π)
    (fun Y₂ ↦ hπ Y₂.unop) hW₁'

end CategoryTheory.LocalizerMorphism
