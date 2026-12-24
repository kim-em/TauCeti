/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality and isomorphism preservation for mates in bicategories

For adjunctions $`\operatorname{adj}_1 : l_1 \dashv r_1` and
$`\operatorname{adj}_2 : l_2 \dashv r_2` in a bicategory,
{name (full := CategoryTheory.Bicategory.mateEquiv)}`mateEquiv` applied to adj₁ and adj₂ relates
$`2`-cells $`g \gg l_2 \longrightarrow l_1 \gg h` and $`r_1 \gg g \longrightarrow h \gg r_2`. This
file records its naturality in the vertical $`1`-morphisms $`g` and $`h`, its compatibility
equations with the unit of $`\operatorname{adj}_1` and the counit of $`\operatorname{adj}_2` (the
bicategorical counterparts of
{name (scope := "Mathlib.CategoryTheory.Adjunction.Mates")}`CategoryTheory.unit_mateEquiv` and
{name (scope := "Mathlib.CategoryTheory.Adjunction.Mates")}`CategoryTheory.mateEquiv_counit`), and
the induced equivalence on $`2`-isomorphisms when $`l_1 \dashv r_1` and $`l_2 \dashv r_2` come from
adjoint equivalences $`e_1` and $`e_2`.

For identity adjunctions, mates preserve the underlying horizontal globular $`2`-cell.
{forward (full := CategoryTheory.Bicategory.mateEquiv_adjunction_id)}`mateEquiv_adjunction_id` and
{forward (full := CategoryTheory.Bicategory.mateEquiv_symm_adjunction_id)}`mateEquiv_symm_adjunction_id`
give both directions with the unitors identifying the square boundaries. These are the bicategorical
counterparts of
{name (scope := "TauCeti.CategoryTheory.Adjunction.Mates")}`CategoryTheory.mateEquiv_adjunction_id`
in {module -checked}`TauCeti.CategoryTheory.Adjunction.Mates`.

For general adjunctions a mate of an isomorphism need not be invertible, because
{name (full := CategoryTheory.Bicategory.mateEquiv)}`mateEquiv` whiskers by the unit of
$`\operatorname{adj}_2` and the counit of $`\operatorname{adj}_1`. When $`e_1 : a \simeq b` and
$`e_2 : c \simeq d` are adjoint equivalences, the inverse equivalences $`e_1^{-1}` and $`e_2^{-1}`
supply the inverse adjunctions
$`\operatorname{adj}(e_1^{-1}) : \operatorname{inv}(e_1) \dashv \operatorname{hom}(e_1)` and
$`\operatorname{adj}(e_2^{-1}) : \operatorname{inv}(e_2) \dashv \operatorname{hom}(e_2)` acting by
the inverse unit and inverse counit, giving
{forward (full := CategoryTheory.Bicategory.Equivalence.mateIsoEquiv)}`Equivalence.mateIsoEquiv`.

## Main definitions and results

* {forward}`CategoryTheory.Bicategory.mateEquiv_adjunction_id` and
  {forward}`CategoryTheory.Bicategory.mateEquiv_symm_adjunction_id`: mates on horizontal globular
  cells;
* {forward}`CategoryTheory.Bicategory.Adjunction.mateEquiv_whiskerRight_comp`,
  {forward}`CategoryTheory.Bicategory.Adjunction.mateEquiv_comp_whiskerLeft`,
  {forward}`CategoryTheory.Bicategory.Adjunction.mateEquiv_symm_whiskerLeft_comp`,
  {forward}`CategoryTheory.Bicategory.Adjunction.mateEquiv_symm_comp_whiskerRight`,
  {forward}`CategoryTheory.Bicategory.Adjunction.whiskerLeft_comp_mateEquiv_eq_iff`: naturality of
  {name (full := CategoryTheory.Bicategory.mateEquiv)}`mateEquiv` and its inverse with respect to
  $`2`-morphisms between the vertical $`1`-morphisms;
* {forward}`CategoryTheory.Bicategory.Adjunction.conjugateEquiv_eq_iff_counit`: a $`2`-cell is the
  conjugate of another exactly when the two intertwine the specified counits;
* {forward}`CategoryTheory.Bicategory.Adjunction.unit_mateEquiv`,
  {forward}`CategoryTheory.Bicategory.Adjunction.unit_mateEquiv_symm`,
  {forward}`CategoryTheory.Bicategory.Adjunction.mateEquiv_counit`,
  {forward}`CategoryTheory.Bicategory.Adjunction.mateEquiv_counit_symm`: the unit and counit pasting
  identities characterizing {name (full := CategoryTheory.Bicategory.mateEquiv)}`mateEquiv` and its
  inverse;
* {forward}`CategoryTheory.Bicategory.Equivalence.mateIsoEquiv`: for adjoint equivalences
  $`e_1 : a \simeq b` and $`e_2 : c \simeq d`, the bijection
  $`(g \gg \operatorname{hom}(e_2) \cong \operatorname{hom}(e_1) \gg h) \simeq (\operatorname{inv}(e_1) \gg g \cong h \gg \operatorname{inv}(e_2))`,
  together with its evaluation on identity equivalences
  ({forward (full := CategoryTheory.Bicategory.Equivalence.mateIsoEquiv_id_rightUnitor_trans_iso_trans_leftUnitor_symm)}`Equivalence.mateIsoEquiv_id_rightUnitor_trans_iso_trans_leftUnitor_symm`);
* {forward}`CategoryTheory.Bicategory.leftAdjointSquare.vcomp_whiskerRight_left`,
  {forward}`CategoryTheory.Bicategory.leftAdjointSquare.vcomp_whiskerRight_right`,
  {forward}`CategoryTheory.Bicategory.rightAdjointSquare.vcomp_whiskerLeft_left`,
  {forward}`CategoryTheory.Bicategory.rightAdjointSquare.vcomp_whiskerLeft_right`,
  {forward}`CategoryTheory.Bicategory.leftAdjointSquare.hcomp_whiskerLeft_left`,
  {forward}`CategoryTheory.Bicategory.leftAdjointSquare.hcomp_whiskerLeft_right`,
  {forward}`CategoryTheory.Bicategory.rightAdjointSquare.hcomp_whiskerRight_left`,
  {forward}`CategoryTheory.Bicategory.rightAdjointSquare.hcomp_whiskerRight_right`:
  boundary-whiskering compatibility for vertical and horizontal square pastings;
* {forward}`CategoryTheory.Bicategory.leftAdjointSquare.vcomp_assoc`,
  {forward}`CategoryTheory.Bicategory.rightAdjointSquare.vcomp_assoc`,
  {forward}`CategoryTheory.Bicategory.leftAdjointSquare.hcomp_assoc`,
  {forward}`CategoryTheory.Bicategory.rightAdjointSquare.hcomp_assoc`: associativity of vertical and
  horizontal square pastings up to the ambient associators.

## References

* Niles Johnson and Donald Yau, _2-Dimensional Categories_, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): mates and adjoint equivalences in
  bicategories.
* A. D. Fairbanks and M. Shulman, _Doubly weak double categories_, Applied Categorical
  Structures *34* (2026), article 26; Example 3.10: mates as a map of double categories.
-/

public section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Taking mates under identity adjunctions preserves the underlying horizontal globular
2-cell, changing only the unitors identifying its square boundaries. -/
@[simp]
theorem mateEquiv_adjunction_id {a b : B} {S T : a ⟶ b} (σ : S ⟶ T) :
    mateEquiv (Adjunction.id a) (Adjunction.id b)
        ((ρ_ S).hom ≫ σ ≫ (λ_ T).inv) =
      (λ_ S).hom ≫ σ ≫ (ρ_ T).inv := by
  simp only [mateEquiv_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply,
    Adjunction.id]
  bicategory

/-- The inverse mate correspondence under identity adjunctions recovers the same
horizontal globular 2-cell with the opposite boundary-unit identifications. -/
@[simp]
theorem mateEquiv_symm_adjunction_id {a b : B} {S T : a ⟶ b} (σ : S ⟶ T) :
    (mateEquiv (Adjunction.id a) (Adjunction.id b)).symm
        ((λ_ S).hom ≫ σ ≫ (ρ_ T).inv) =
      (ρ_ S).hom ≫ σ ≫ (λ_ T).inv := by
  apply (mateEquiv (Adjunction.id a) (Adjunction.id b)).injective
  simp only [Equiv.apply_symm_apply, mateEquiv_adjunction_id]

namespace Adjunction

/-- Two 2-cells are conjugate exactly when they intertwine the specified units. -/
theorem conjugateEquiv_eq_iff {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) (β : r₁ ⟶ r₂) :
    conjugateEquiv adj₁ adj₂ α = β ↔
      adj₂.unit ≫ α ▷ r₂ = adj₁.unit ≫ l₁ ◁ β := by
  simp only [conjugateEquiv_apply, ← cancel_epi (ρ_ r₁).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (λ_ r₂).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    mateEquiv_eq_iff, homEquiv₁_symm_apply, homEquiv₂_apply]
  simp
  simp only [← Category.assoc, cancel_mono, eq_comm]

/-- Two 2-cells are conjugate exactly when they intertwine the specified counits. Thus the conjugate
of $`\alpha : l_2 \longrightarrow l_1` is the unique $`\beta : r_1 \longrightarrow r_2` with
{lean}`β ▷ l₂ ≫ adj₂.counit` equal to {lean}`r₁ ◁ α ≫ adj₁.counit`. -/
theorem conjugateEquiv_eq_iff_counit {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) (β : r₁ ⟶ r₂) :
    conjugateEquiv adj₁ adj₂ α = β ↔
      β ▷ l₂ ≫ adj₂.counit = r₁ ◁ α ≫ adj₁.counit := by
  have hA : conjugateEquiv adj₁ adj₂ α =
      adj₂.homEquiv₂ (r₁ ◁ α ≫ adj₁.counit) ≫ (λ_ r₂).hom := by
    rw [conjugateEquiv_apply', homEquiv₂_apply]
    simp only [comp_whiskerRight, Category.assoc]
    bicategory
  have hB : β = adj₂.homEquiv₂ (β ▷ l₂ ≫ adj₂.counit) ≫ (λ_ r₂).hom := by
    have h1 : adj₂.homEquiv₂.symm (β ≫ (λ_ r₂).inv) = β ▷ l₂ ≫ adj₂.counit := by
      rw [homEquiv₂_symm_apply]
      simp only [comp_whiskerRight, Category.assoc]
      bicategory
    have h2 := adj₂.homEquiv₂.apply_symm_apply (β ≫ (λ_ r₂).inv)
    rw [h1] at h2
    rw [h2]
    simp
  have hinj : ∀ θ θ' : r₁ ≫ l₂ ⟶ 𝟙 b,
      adj₂.homEquiv₂ θ ≫ (λ_ r₂).hom = adj₂.homEquiv₂ θ' ≫ (λ_ r₂).hom → θ = θ' :=
    fun θ θ' h => adj₂.homEquiv₂.injective ((cancel_mono _).1 h)
  rw [hA]
  constructor
  · intro h
    exact (hinj _ _ (h.trans hB)).symm
  · intro h
    rw [← h]
    exact hB.symm

section Naturality

variable {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- {name}`mateEquiv` commutes with pre-whiskering along a $`2`-morphism
$`\gamma : g_1 \longrightarrow g_2` between the left vertical $`1`-morphisms. -/
lemma mateEquiv_whiskerRight_comp {g₁ g₂ : a ⟶ c} {h : b ⟶ d}
    (γ : g₁ ⟶ g₂) (β : g₂ ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ (γ ▷ l₂ ≫ β) = r₁ ◁ γ ≫ mateEquiv adj₁ adj₂ β := by
  simp only [mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ (g₁ ◁ adj₂.unit ≫ γ ▷ (l₂ ≫ r₂)) ⊗≫
          r₁ ◁ β ▷ r₂ ⊗≫ adj₁.counit ▷ h ▷ r₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ (γ ▷ 𝟙 c ≫ g₂ ◁ adj₂.unit) ⊗≫
          r₁ ◁ β ▷ r₂ ⊗≫ adj₁.counit ▷ h ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

/-- {name}`mateEquiv` commutes with post-whiskering along a $`2`-morphism
$`\delta : h_1 \longrightarrow h_2` between the right vertical $`1`-morphisms. -/
lemma mateEquiv_comp_whiskerLeft {g : a ⟶ c} {h₁ h₂ : b ⟶ d}
    (α : g ≫ l₂ ⟶ l₁ ≫ h₁) (δ : h₁ ⟶ h₂) :
    mateEquiv adj₁ adj₂ (α ≫ l₁ ◁ δ) = mateEquiv adj₁ adj₂ α ≫ δ ▷ r₂ := by
  simp only [mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ δ ≫ adj₁.counit ▷ h₂) ▷ r₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
          (adj₁.counit ▷ h₁ ≫ 𝟙 b ◁ δ) ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by
      bicategory

/-- {lean}`(mateEquiv adj₁ adj₂).symm` commutes with pre-whiskering along a $`2`-morphism
$`\gamma : g_1 \longrightarrow g_2` between the left vertical $`1`-morphisms. -/
lemma mateEquiv_symm_whiskerLeft_comp {g₁ g₂ : a ⟶ c} {h : b ⟶ d}
    (γ : g₁ ⟶ g₂) (β : r₁ ≫ g₂ ⟶ h ≫ r₂) :
    (mateEquiv adj₁ adj₂).symm (r₁ ◁ γ ≫ β) = γ ▷ l₂ ≫ (mateEquiv adj₁ adj₂).symm β := by
  rw [Equiv.symm_apply_eq, adj₁.mateEquiv_whiskerRight_comp adj₂, Equiv.apply_symm_apply]

/-- {lean}`(mateEquiv adj₁ adj₂).symm` commutes with post-whiskering along a $`2`-morphism
$`\delta : h_1 \longrightarrow h_2` between the right vertical $`1`-morphisms. -/
lemma mateEquiv_symm_comp_whiskerRight {g : a ⟶ c} {h₁ h₂ : b ⟶ d}
    (α : r₁ ≫ g ⟶ h₁ ≫ r₂) (δ : h₁ ⟶ h₂) :
    (mateEquiv adj₁ adj₂).symm (α ≫ δ ▷ r₂) = (mateEquiv adj₁ adj₂).symm α ≫ l₁ ◁ δ := by
  rw [Equiv.symm_apply_eq, adj₁.mateEquiv_comp_whiskerLeft adj₂, Equiv.apply_symm_apply]

/-- Naturality of {name}`mateEquiv` in both vertical $`1`-morphisms: $`2`-morphisms
$`\gamma : g_1 \longrightarrow g_2` and $`\delta : h_1 \longrightarrow h_2` intertwine two squares
between the left adjoints if and only if they intertwine their mates between the right adjoints. -/
lemma whiskerLeft_comp_mateEquiv_eq_iff {g₁ g₂ : a ⟶ c} {h₁ h₂ : b ⟶ d}
    {α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁} {β : g₂ ≫ l₂ ⟶ l₁ ≫ h₂} {γ : g₁ ⟶ g₂} {δ : h₁ ⟶ h₂} :
    r₁ ◁ γ ≫ mateEquiv adj₁ adj₂ β = mateEquiv adj₁ adj₂ α ≫ δ ▷ r₂ ↔
      γ ▷ l₂ ≫ β = α ≫ l₁ ◁ δ := by
  rw [← adj₁.mateEquiv_whiskerRight_comp adj₂, ← adj₁.mateEquiv_comp_whiskerLeft adj₂,
    (mateEquiv adj₁ adj₂).apply_eq_iff_eq]

/-- Whiskering the mate of $`\alpha : g \gg l_2 \longrightarrow l_1 \gg h` on the left by {lean}`l₁`
and pasting with {lean}`adj₁.unit` recovers {lean}`α` whiskered on the right by {lean}`r₂` and
pasted with {lean}`adj₂.unit`. -/
lemma unit_mateEquiv {g : a ⟶ c} {h : b ⟶ d} (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    adj₁.unit ▷ g ≫ (α_ l₁ r₁ g).hom ≫ l₁ ◁ mateEquiv adj₁ adj₂ α =
      (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ adj₂.unit ≫ (α_ g l₂ r₂).inv ≫
        α ▷ r₂ ≫ (α_ l₁ h r₂).hom := by
  have h := (mateEquiv_eq_iff adj₁ adj₂ α (mateEquiv adj₁ adj₂ α)).mp rfl
  simp only [homEquiv₁_symm_apply, homEquiv₂_apply] at h
  rw [← cancel_epi (λ_ g).inv]
  simpa only [Iso.inv_hom_id_assoc, Category.assoc] using h

/-- Pasting $`\beta : r_1 \gg g \longrightarrow h \gg r_2` whiskered on the left by {lean}`l₁` with
{lean}`adj₁.unit` recovers the inverse mate {lean}`(mateEquiv adj₁ adj₂).symm β` whiskered on the
right by {lean}`r₂` and pasted with {lean}`adj₂.unit`. -/
lemma unit_mateEquiv_symm {g : a ⟶ c} {h : b ⟶ d} (β : r₁ ≫ g ⟶ h ≫ r₂) :
    adj₁.unit ▷ g ≫ (α_ l₁ r₁ g).hom ≫ l₁ ◁ β =
      (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ adj₂.unit ≫ (α_ g l₂ r₂).inv ≫
        (mateEquiv adj₁ adj₂).symm β ▷ r₂ ≫ (α_ l₁ h r₂).hom := by
  simpa only [Equiv.apply_symm_apply] using adj₁.unit_mateEquiv adj₂ ((mateEquiv adj₁ adj₂).symm β)

/-- Whiskering the mate of $`\alpha : g \gg l_2 \longrightarrow l_1 \gg h` on the right by
{lean}`l₂` and pasting with {lean}`adj₂.counit` recovers {lean}`α` whiskered on the left by
{lean}`r₁` and pasted with {lean}`adj₁.counit`. -/
lemma mateEquiv_counit {g : a ⟶ c} {h : b ⟶ d} (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ α ▷ l₂ ≫ (α_ h r₂ l₂).hom ≫ h ◁ adj₂.counit =
      (α_ r₁ g l₂).hom ≫ r₁ ◁ α ≫ (α_ r₁ l₁ h).inv ≫ adj₁.counit ▷ h ≫
        (λ_ h).hom ≫ (ρ_ h).inv := by
  simp only [mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ▷ l₂ ⊗≫ r₁ ◁ α ▷ (r₂ ≫ l₂) ⊗≫
          (adj₁.counit ▷ (h ≫ r₂ ≫ l₂) ≫ 𝟙 b ◁ h ◁ adj₂.counit) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ▷ l₂ ⊗≫
          r₁ ◁ (α ▷ (r₂ ≫ l₂) ≫ (l₁ ≫ h) ◁ adj₂.counit) ⊗≫
            adj₁.counit ▷ (h ≫ 𝟙 d) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ leftZigzag adj₂.unit adj₂.counit ⊗≫
          r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₂.left_triangle]
      bicategory

/-- Pasting $`\beta : r_1 \gg g \longrightarrow h \gg r_2` whiskered on the right by {lean}`l₂` with
{lean}`adj₂.counit` recovers the inverse mate {lean}`(mateEquiv adj₁ adj₂).symm β` whiskered on the
left by {lean}`r₁` and pasted with {lean}`adj₁.counit`. -/
lemma mateEquiv_counit_symm {g : a ⟶ c} {h : b ⟶ d} (β : r₁ ≫ g ⟶ h ≫ r₂) :
    β ▷ l₂ ≫ (α_ h r₂ l₂).hom ≫ h ◁ adj₂.counit =
      (α_ r₁ g l₂).hom ≫ r₁ ◁ (mateEquiv adj₁ adj₂).symm β ≫ (α_ r₁ l₁ h).inv ≫
        adj₁.counit ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
  simpa only [Equiv.apply_symm_apply] using
    adj₁.mateEquiv_counit adj₂ ((mateEquiv adj₁ adj₂).symm β)

end Naturality

end Adjunction

namespace Equivalence

variable {a b c d : B} (e₁ : a ≌ b) (e₂ : c ≌ d) {g : a ⟶ c} {h : b ⟶ d}

private lemma mateEquiv_hom_comp_symm_adj_symm_inv (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    mateEquiv e₁.adj e₂.adj α.hom ≫
        (mateEquiv e₁.symm.adj e₂.symm.adj).symm α.inv = 𝟙 (e₁.inv ≫ g) := by
  rw [mateEquiv_apply', mateEquiv_symm_apply']
  simp only [adj_unit, adj_counit, symm_unit, symm_counit, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ e₁.inv ◁ g ◁ e₂.unit.hom ⊗≫ e₁.inv ◁ α.hom ▷ e₂.inv ⊗≫
          (e₁.counit.hom ≫ e₁.counit.inv) ▷ h ▷ e₂.inv ⊗≫
            e₁.inv ◁ α.inv ▷ e₂.inv ⊗≫ e₁.inv ◁ g ◁ e₂.unit.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ◁ g ◁ e₂.unit.hom ⊗≫
          e₁.inv ◁ (α.hom ≫ α.inv) ▷ e₂.inv ⊗≫ e₁.inv ◁ g ◁ e₂.unit.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ◁ g ◁ (e₂.unit.hom ≫ e₂.unit.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 (e₁.inv ≫ g) := by
      rw [Iso.hom_inv_id]
      bicategory

private lemma mateEquiv_symm_adj_symm_inv_comp_hom (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    (mateEquiv e₁.symm.adj e₂.symm.adj).symm α.inv ≫
        mateEquiv e₁.adj e₂.adj α.hom = 𝟙 (h ≫ e₂.inv) := by
  rw [mateEquiv_apply', mateEquiv_symm_apply']
  simp only [adj_unit, adj_counit, symm_unit, symm_counit, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ e₁.counit.inv ▷ h ▷ e₂.inv ⊗≫ e₁.inv ◁ α.inv ▷ e₂.inv ⊗≫
          e₁.inv ◁ g ◁ (e₂.unit.inv ≫ e₂.unit.hom) ⊗≫
            e₁.inv ◁ α.hom ▷ e₂.inv ⊗≫ e₁.counit.hom ▷ h ▷ e₂.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.counit.inv ▷ h ▷ e₂.inv ⊗≫
          e₁.inv ◁ (α.inv ≫ α.hom) ▷ e₂.inv ⊗≫ e₁.counit.hom ▷ h ▷ e₂.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ (e₁.counit.inv ≫ e₁.counit.hom) ▷ h ▷ e₂.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 (h ≫ e₂.inv) := by
      rw [Iso.inv_hom_id]
      bicategory

private lemma mateEquiv_symm_hom_comp_symm_adj_inv (β : e₁.inv ≫ g ≅ h ≫ e₂.inv) :
    (mateEquiv e₁.adj e₂.adj).symm β.hom ≫
        mateEquiv e₁.symm.adj e₂.symm.adj β.inv = 𝟙 (g ≫ e₂.hom) :=
  mateEquiv_symm_adj_symm_inv_comp_hom e₁.symm e₂.symm β.symm

private lemma mateEquiv_symm_adj_inv_comp_symm_hom (β : e₁.inv ≫ g ≅ h ≫ e₂.inv) :
    mateEquiv e₁.symm.adj e₂.symm.adj β.inv ≫
        (mateEquiv e₁.adj e₂.adj).symm β.hom = 𝟙 (e₁.hom ≫ h) :=
  mateEquiv_hom_comp_symm_adj_symm_inv e₁.symm e₂.symm β.symm

/-- When the horizontal $`1`-morphisms of a square are adjoint equivalences {lean}`e₁ : a ≌ b` and
{lean}`e₂ : c ≌ d`, taking mates under {lean}`e₁.adj` and {lean}`e₂.adj` preserves and reflects
$`2`-isomorphisms, inducing a bijection
{lean}`(g ≫ e₂.hom ≅ e₁.hom ≫ h) ≃ (e₁.inv ≫ g ≅ h ≫ e₂.inv)`. -/
def mateIsoEquiv : (g ≫ e₂.hom ≅ e₁.hom ≫ h) ≃ (e₁.inv ≫ g ≅ h ≫ e₂.inv) where
  toFun α :=
    { hom := mateEquiv e₁.adj e₂.adj α.hom
      inv := (mateEquiv e₁.symm.adj e₂.symm.adj).symm α.inv
      hom_inv_id := mateEquiv_hom_comp_symm_adj_symm_inv e₁ e₂ α
      inv_hom_id := mateEquiv_symm_adj_symm_inv_comp_hom e₁ e₂ α }
  invFun β :=
    { hom := (mateEquiv e₁.adj e₂.adj).symm β.hom
      inv := mateEquiv e₁.symm.adj e₂.symm.adj β.inv
      hom_inv_id := mateEquiv_symm_hom_comp_symm_adj_inv e₁ e₂ β
      inv_hom_id := mateEquiv_symm_adj_inv_comp_symm_hom e₁ e₂ β }
  left_inv _ := Iso.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Iso.ext (Equiv.apply_symm_apply _ _)

@[simp]
lemma mateIsoEquiv_apply_hom (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    (e₁.mateIsoEquiv e₂ α).hom = mateEquiv e₁.adj e₂.adj α.hom :=
  (rfl)

@[simp]
lemma mateIsoEquiv_apply_inv (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    (e₁.mateIsoEquiv e₂ α).inv = (mateEquiv e₁.symm.adj e₂.symm.adj).symm α.inv :=
  (rfl)

@[simp]
lemma mateIsoEquiv_symm_apply_hom (β : e₁.inv ≫ g ≅ h ≫ e₂.inv) :
    ((e₁.mateIsoEquiv e₂).symm β).hom = (mateEquiv e₁.adj e₂.adj).symm β.hom :=
  (rfl)

@[simp]
lemma mateIsoEquiv_symm_apply_inv (β : e₁.inv ≫ g ≅ h ≫ e₂.inv) :
    ((e₁.mateIsoEquiv e₂).symm β).inv = mateEquiv e₁.symm.adj e₂.symm.adj β.inv :=
  (rfl)

@[simp]
lemma mateIsoEquiv_leftUnitor_trans_rightUnitor_symm (e : a ≌ b) :
    e.mateIsoEquiv e (λ_ e.hom ≪≫ (ρ_ e.hom).symm) = ρ_ e.inv ≪≫ (λ_ e.inv).symm := by
  ext
  simp

/-- Taking mates of {lean}`ρ_ S ≪≫ σ ≪≫ (λ_ T).symm` along identity equivalences reverses the
flanking unitors, giving {lean}`λ_ S ≪≫ σ ≪≫ (ρ_ T).symm`. -/
@[simp]
theorem mateIsoEquiv_id_rightUnitor_trans_iso_trans_leftUnitor_symm
    {a b : B} {S T : a ⟶ b} (σ : S ≅ T) :
    (Equivalence.id a).mateIsoEquiv (Equivalence.id b) (ρ_ S ≪≫ σ ≪≫ (λ_ T).symm) =
      λ_ S ≪≫ σ ≪≫ (ρ_ T).symm := by
  apply Iso.ext
  simp only [mateIsoEquiv_apply_hom, Iso.trans_hom, Iso.symm_hom, Equivalence.id_adj]
  -- `Equivalence.id` reduces to `𝟙` at default transparency.
  exact mateEquiv_adjunction_id σ.hom

/-- Pasting {lean}`(e₁.mateIsoEquiv e₂ α).inv` with {lean}`α.hom` and {lean}`e₂.unit.hom` recovers
{lean}`e₁.unit.hom`. -/
lemma unit_mateIsoEquiv_inv (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    g ◁ e₂.unit.hom ≫
        ((α_ g e₂.hom e₂.inv).inv ≫ α.hom ▷ e₂.inv ≫ (α_ e₁.hom h e₂.inv).hom ≫
          e₁.hom ◁ (e₁.mateIsoEquiv e₂ α).inv ≫ (α_ e₁.hom e₁.inv g).inv) =
      ((ρ_ g).hom ≫ (λ_ g).inv) ≫ e₁.unit.hom ▷ g := by
  have hu : e₁.unit.hom ▷ g ≫ (α_ e₁.hom e₁.inv g).hom ≫ e₁.hom ◁ (e₁.mateIsoEquiv e₂ α).hom =
      (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ e₂.unit.hom ≫ (α_ g e₂.hom e₂.inv).inv ≫
        α.hom ▷ e₂.inv ≫ (α_ e₁.hom h e₂.inv).hom := by
    simpa only [mateIsoEquiv_apply_hom, adj_unit] using e₁.adj.unit_mateEquiv e₂.adj α.hom
  generalize e₁.mateIsoEquiv e₂ α = β at hu ⊢
  calc
    _ = 𝟙 _ ⊗≫ ((λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ e₂.unit.hom ≫ (α_ g e₂.hom e₂.inv).inv ≫
          α.hom ▷ e₂.inv ≫ (α_ e₁.hom h e₂.inv).hom) ⊗≫ e₁.hom ◁ β.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (e₁.unit.hom ▷ g ≫ (α_ e₁.hom e₁.inv g).hom ≫ e₁.hom ◁ β.hom) ⊗≫
          e₁.hom ◁ β.inv ⊗≫ 𝟙 _ := by
      rw [← hu]
    _ = 𝟙 _ ⊗≫ e₁.unit.hom ▷ g ⊗≫ e₁.hom ◁ (β.hom ≫ β.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      bicategory

/-- Pasting {lean}`(e₁.mateIsoEquiv e₂ α).inv` with {lean}`α.hom` and {lean}`e₁.counit.hom` recovers
{lean}`e₂.counit.hom`. -/
lemma mateIsoEquiv_inv_counit (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    ((α_ h e₂.inv e₂.hom).inv ≫ (e₁.mateIsoEquiv e₂ α).inv ▷ e₂.hom ≫
        (α_ e₁.inv g e₂.hom).hom ≫ e₁.inv ◁ α.hom ≫ (α_ e₁.inv e₁.hom h).inv) ≫
        e₁.counit.hom ▷ h =
      h ◁ e₂.counit.hom ≫ ((ρ_ h).hom ≫ (λ_ h).inv) := by
  have hc : (e₁.mateIsoEquiv e₂ α).hom ▷ e₂.hom ≫ (α_ h e₂.inv e₂.hom).hom ≫
        h ◁ e₂.counit.hom =
      (α_ e₁.inv g e₂.hom).hom ≫ e₁.inv ◁ α.hom ≫ (α_ e₁.inv e₁.hom h).inv ≫
        e₁.counit.hom ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
    simpa only [mateIsoEquiv_apply_hom, adj_counit] using e₁.adj.mateEquiv_counit e₂.adj α.hom
  generalize e₁.mateIsoEquiv e₂ α = β at hc ⊢
  calc
    _ = 𝟙 _ ⊗≫ β.inv ▷ e₂.hom ⊗≫
          ((α_ e₁.inv g e₂.hom).hom ≫ e₁.inv ◁ α.hom ≫ (α_ e₁.inv e₁.hom h).inv ≫
            e₁.counit.hom ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ β.inv ▷ e₂.hom ⊗≫
          (β.hom ▷ e₂.hom ≫ (α_ h e₂.inv e₂.hom).hom ≫ h ◁ e₂.counit.hom) ⊗≫ 𝟙 _ := by
      rw [← hc]
    _ = 𝟙 _ ⊗≫ (β.inv ≫ β.hom) ▷ e₂.hom ⊗≫ h ◁ e₂.counit.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

end Equivalence

section SquarePasting

section VerticalPasting

variable {a b c d e f x y : B}
  {g₁ : a ⟶ c} {g₂ : c ⟶ e} {g₃ : e ⟶ x}
  {h₁ : b ⟶ d} {h₂ : d ⟶ f} {h₃ : f ⟶ y}
  {l₁ : a ⟶ b} {l₂ : c ⟶ d} {l₃ : e ⟶ f} {l₄ : x ⟶ y}
  {r₁ : b ⟶ a} {r₂ : d ⟶ c} {r₃ : f ⟶ e} {r₄ : y ⟶ x}

/-- Changing the vertical (left and right) boundaries of the top cell in
{name}`leftAdjointSquare.vcomp` pulls out as whiskered boundary changes. -/
theorem leftAdjointSquare.vcomp_whiskerRight_left {g₁' : a ⟶ c} {h₁' : b ⟶ d}
    (σ : g₁' ⟶ g₁) (τ : h₁ ⟶ h₁') (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    leftAdjointSquare.vcomp (σ ▷ l₂ ≫ α ≫ l₁ ◁ τ) β =
      (σ ▷ g₂) ▷ l₃ ≫ leftAdjointSquare.vcomp α β ≫ l₁ ◁ (τ ▷ h₂) := by
  dsimp only [leftAdjointSquare.vcomp]
  calc
    _ = 𝟙 _ ⊗≫ (g₁' ◁ β ≫ σ ▷ (l₂ ≫ h₂)) ⊗≫ α ▷ h₂ ⊗≫
          l₁ ◁ (τ ▷ h₂) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Changing the vertical (left and right) boundaries of the bottom cell in
{name}`leftAdjointSquare.vcomp` pulls out as whiskered boundary changes. -/
theorem leftAdjointSquare.vcomp_whiskerRight_right {g₂' : c ⟶ e} {h₂' : d ⟶ f}
    (σ : g₂' ⟶ g₂) (τ : h₂ ⟶ h₂') (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    leftAdjointSquare.vcomp α (σ ▷ l₃ ≫ β ≫ l₂ ◁ τ) =
      (g₁ ◁ σ) ▷ l₃ ≫ leftAdjointSquare.vcomp α β ≫ l₁ ◁ (h₁ ◁ τ) := by
  dsimp only [leftAdjointSquare.vcomp]
  calc
    _ = 𝟙 _ ⊗≫ (g₁ ◁ σ) ▷ l₃ ⊗≫ g₁ ◁ β ⊗≫
          ((g₁ ≫ l₂) ◁ τ ≫ α ▷ h₂') ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Changing the vertical (left and right) boundaries of the top cell in
{name}`rightAdjointSquare.vcomp` pulls out as whiskered boundary changes. -/
theorem rightAdjointSquare.vcomp_whiskerLeft_left {g₁' : a ⟶ c} {h₁' : b ⟶ d}
    (σ : g₁' ⟶ g₁) (τ : h₁ ⟶ h₁') (α : r₁ ≫ g₁ ⟶ h₁ ≫ r₂) (β : r₂ ≫ g₂ ⟶ h₂ ≫ r₃) :
    rightAdjointSquare.vcomp (r₁ ◁ σ ≫ α ≫ τ ▷ r₂) β =
      r₁ ◁ (σ ▷ g₂) ≫ rightAdjointSquare.vcomp α β ≫ (τ ▷ h₂) ▷ r₃ := by
  dsimp only [rightAdjointSquare.vcomp]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ (σ ▷ g₂) ⊗≫ α ▷ g₂ ⊗≫
          (τ ▷ (r₂ ≫ g₂) ≫ h₁' ◁ β) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Changing the vertical (left and right) boundaries of the bottom cell in
{name}`rightAdjointSquare.vcomp` pulls out as whiskered boundary changes. -/
theorem rightAdjointSquare.vcomp_whiskerLeft_right {g₂' : c ⟶ e} {h₂' : d ⟶ f}
    (σ : g₂' ⟶ g₂) (τ : h₂ ⟶ h₂') (α : r₁ ≫ g₁ ⟶ h₁ ≫ r₂) (β : r₂ ≫ g₂ ⟶ h₂ ≫ r₃) :
    rightAdjointSquare.vcomp α (r₂ ◁ σ ≫ β ≫ τ ▷ r₃) =
      r₁ ◁ (g₁ ◁ σ) ≫ rightAdjointSquare.vcomp α β ≫ (h₁ ◁ τ) ▷ r₃ := by
  dsimp only [rightAdjointSquare.vcomp]
  calc
    _ = 𝟙 _ ⊗≫ (α ▷ g₂' ≫ (h₁ ≫ r₂) ◁ σ) ⊗≫ h₁ ◁ β ⊗≫
          (h₁ ◁ τ) ▷ r₃ ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Vertical pasting of left-adjoint squares is associative up to the ambient associators on the
left and right composite 1-cells. -/
theorem leftAdjointSquare.vcomp_assoc
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) (γ : g₃ ≫ l₄ ⟶ l₃ ≫ h₃) :
    leftAdjointSquare.vcomp (leftAdjointSquare.vcomp α β) γ =
      (α_ g₁ g₂ g₃).hom ▷ l₄ ≫ leftAdjointSquare.vcomp α (leftAdjointSquare.vcomp β γ) ≫
        l₁ ◁ (α_ h₁ h₂ h₃).inv := by
  dsimp only [leftAdjointSquare.vcomp]
  bicategory

/-- Vertical pasting of right-adjoint squares is associative up to the ambient associators on the
left and right composite 1-cells. -/
theorem rightAdjointSquare.vcomp_assoc
    (α : r₁ ≫ g₁ ⟶ h₁ ≫ r₂) (β : r₂ ≫ g₂ ⟶ h₂ ≫ r₃) (γ : r₃ ≫ g₃ ⟶ h₃ ≫ r₄) :
    rightAdjointSquare.vcomp (rightAdjointSquare.vcomp α β) γ =
      r₁ ◁ (α_ g₁ g₂ g₃).hom ≫ rightAdjointSquare.vcomp α (rightAdjointSquare.vcomp β γ) ≫
        (α_ h₁ h₂ h₃).inv ▷ r₄ := by
  dsimp only [rightAdjointSquare.vcomp]
  bicategory

end VerticalPasting

section HorizontalPasting

variable {a b c d e f x y : B}
  {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f} {m : x ⟶ y}
  {l₁ : a ⟶ b} {l₂ : d ⟶ e} {l₃ : b ⟶ c} {l₄ : e ⟶ f} {l₅ : c ⟶ x} {l₆ : f ⟶ y}
  {r₁ : b ⟶ a} {r₂ : e ⟶ d} {r₃ : c ⟶ b} {r₄ : f ⟶ e} {r₅ : x ⟶ c} {r₆ : y ⟶ f}

/-- Changing the horizontal (top and bottom) boundaries of the left cell in
{name}`leftAdjointSquare.hcomp` pulls out as whiskered boundary changes. -/
theorem leftAdjointSquare.hcomp_whiskerLeft_left {l₁' : a ⟶ b} {l₂' : d ⟶ e}
    (σ : l₂' ⟶ l₂) (τ : l₁ ⟶ l₁') (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    leftAdjointSquare.hcomp (g ◁ σ ≫ α ≫ τ ▷ h) β =
      g ◁ (σ ▷ l₄) ≫ leftAdjointSquare.hcomp α β ≫ (τ ▷ l₃) ▷ k :=
  rightAdjointSquare.vcomp_whiskerLeft_left σ τ α β

/-- Changing the horizontal (top and bottom) boundaries of the right cell in
{name}`leftAdjointSquare.hcomp` pulls out as whiskered boundary changes. -/
theorem leftAdjointSquare.hcomp_whiskerLeft_right {l₃' : b ⟶ c} {l₄' : e ⟶ f}
    (σ : l₄' ⟶ l₄) (τ : l₃ ⟶ l₃') (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    leftAdjointSquare.hcomp α (h ◁ σ ≫ β ≫ τ ▷ k) =
      g ◁ (l₂ ◁ σ) ≫ leftAdjointSquare.hcomp α β ≫ (l₁ ◁ τ) ▷ k :=
  rightAdjointSquare.vcomp_whiskerLeft_right σ τ α β

/-- Changing the horizontal (top and bottom) boundaries of the left cell in
{name}`rightAdjointSquare.hcomp` pulls out as whiskered boundary changes. -/
theorem rightAdjointSquare.hcomp_whiskerRight_left {r₁' : b ⟶ a} {r₂' : e ⟶ d}
    (σ : r₁' ⟶ r₁) (τ : r₂ ⟶ r₂') (α : r₁ ≫ g ⟶ h ≫ r₂) (β : r₃ ≫ h ⟶ k ≫ r₄) :
    rightAdjointSquare.hcomp (σ ▷ g ≫ α ≫ h ◁ τ) β =
      (r₃ ◁ σ) ▷ g ≫ rightAdjointSquare.hcomp α β ≫ k ◁ (r₄ ◁ τ) :=
  leftAdjointSquare.vcomp_whiskerRight_right σ τ β α

/-- Changing the horizontal (top and bottom) boundaries of the right cell in
{name}`rightAdjointSquare.hcomp` pulls out as whiskered boundary changes. -/
theorem rightAdjointSquare.hcomp_whiskerRight_right {r₃' : c ⟶ b} {r₄' : f ⟶ e}
    (σ : r₃' ⟶ r₃) (τ : r₄ ⟶ r₄') (α : r₁ ≫ g ⟶ h ≫ r₂) (β : r₃ ≫ h ⟶ k ≫ r₄) :
    rightAdjointSquare.hcomp α (σ ▷ h ≫ β ≫ k ◁ τ) =
      (σ ▷ r₁) ▷ g ≫ rightAdjointSquare.hcomp α β ≫ k ◁ (τ ▷ r₂) :=
  leftAdjointSquare.vcomp_whiskerRight_left σ τ β α

/-- Horizontal pasting of left-adjoint squares is associative up to the ambient associators on
the top and bottom composite 1-cells. -/
theorem leftAdjointSquare.hcomp_assoc
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) (γ : k ≫ l₆ ⟶ l₅ ≫ m) :
    leftAdjointSquare.hcomp (leftAdjointSquare.hcomp α β) γ =
      g ◁ (α_ l₂ l₄ l₆).hom ≫ leftAdjointSquare.hcomp α (leftAdjointSquare.hcomp β γ) ≫
        (α_ l₁ l₃ l₅).inv ▷ m :=
  rightAdjointSquare.vcomp_assoc α β γ

/-- Horizontal pasting of right-adjoint squares is associative up to the ambient associators on
the reversed top and bottom composite 1-cells. -/
theorem rightAdjointSquare.hcomp_assoc
    (α : r₁ ≫ g ⟶ h ≫ r₂) (β : r₃ ≫ h ⟶ k ≫ r₄) (γ : r₅ ≫ k ⟶ m ≫ r₆) :
    rightAdjointSquare.hcomp (rightAdjointSquare.hcomp α β) γ =
      (α_ r₅ r₃ r₁).inv ▷ g ≫ rightAdjointSquare.hcomp α (rightAdjointSquare.hcomp β γ) ≫
        m ◁ (α_ r₆ r₄ r₂).hom := by
  dsimp only [rightAdjointSquare.hcomp]
  bicategory

end HorizontalPasting

end SquarePasting

end CategoryTheory.Bicategory
