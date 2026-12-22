/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Anticommutativity of $`\operatorname{Ext}^1` connecting classes in a 3 × 3 diagram

In an abelian category $`\mathcal{B}` with an instance {name}`CategoryTheory.HasExt` on
$`\mathcal{B}`, a 3 × 3 diagram $`D`, a {name}`CategoryTheory.ShortComplex` of
{name}`CategoryTheory.ShortComplex`s in $`\mathcal{B}` with short exact rows and short exact outer
columns has two ways to compose $`\operatorname{Ext}^1` connecting classes from the object $`X_3` of
the row $`X_3` of $`D` to the object $`X_1` of the row $`X_1` of $`D` in $`\operatorname{Ext}^2`.
This file proves that those two composites differ by a sign, and derives the functorial form for an
objectwise short exact sequence $`S` of functors from $`\mathcal{A}` to $`\mathcal{B}` (a
{name}`CategoryTheory.ShortComplex` in the functor category) applied to a short exact sequence
$`T`, a {name}`CategoryTheory.ShortComplex` in $`\mathcal{A}`.

## Main results

* {forward}`CategoryTheory.ShortComplex.ShortExact.exists_cokernel_map_extClass`: given a short
  exact sequence $`S` and a commutative square from the map {name}`CategoryTheory.ShortComplex.f` of
  $`S` to a monomorphism $`\alpha`, there is a morphism $`c` from the third object $`X_3` of $`S` to
  $`\operatorname{cokernel}(\alpha)` comparing
  {name}`CategoryTheory.ShortComplex.ShortExact.extClass` of $`S` with the extension class of
  $`0 \to A \to B \to \operatorname{cokernel}(\alpha) \to 0`.
* {forward}`CategoryTheory.ShortComplex.extClass_anticomm`: for a 3 × 3 diagram $`D`, a
  {name}`CategoryTheory.ShortComplex` of {name}`CategoryTheory.ShortComplex`s in $`\mathcal{B}` with
  short exact rows $`\mathit{hrow}_1`, $`\mathit{hrow}_2`, $`\mathit{hrow}_3` and short exact outer
  columns $`\mathit{hcol}_1`, $`\mathit{hcol}_3`, the two diagrammatic composites in
  $`\operatorname{Ext}^2` satisfy the extension class of $`\mathit{hcol}_3` composed (via
  {name}`CategoryTheory.Abelian.Ext.comp`) with that of $`\mathit{hrow}_1` is the negative of the
  extension class of $`\mathit{hrow}_3` composed with that of $`\mathit{hcol}_1`.
* {forward}`CategoryTheory.ShortComplex.ShortExact.extClass_anticomm`: specialization to the 3 × 3
  diagram obtained by applying an objectwise short exact sequence of functors $`S` from
  $`\mathcal{A}` to $`\mathcal{B}` (with the functor {name}`CategoryTheory.ShortComplex.X₁` of
  $`S`, the functor {name}`CategoryTheory.ShortComplex.X₃` of $`S` exact) to a short exact sequence
  $`T`, a
  {name}`CategoryTheory.ShortComplex` in $`\mathcal{A}`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), file src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean
({forward (full := CategoryTheory.ShortComplex.ShortExact.exists_cokernel_map_extClass)}`exists_cokernel_map_extClass`,
{forward (full := CategoryTheory.ShortComplex.extClass_anticomm)}`extClass_anticomm`).
-/

public section

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits Abelian.Ext pushout
open scoped ZeroObject

universe w v₁ u₁ v₂ u₂

section Diagram

variable {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w} ℬ]

/-- Given a short exact sequence {lean}`S`, a monomorphism $`\alpha : A \longrightarrow B`, and
morphisms {lean}`a : S.X₁ ⟶ A` and {lean}`b : S.X₂ ⟶ B` with {lean}`a ≫ α = S.f ≫ b`, there is a
morphism $`c` from the third object $`X_3` of $`S` to $`\operatorname{cokernel}(\alpha)` commuting
with the quotient maps such that {name}`CategoryTheory.ShortComplex.ShortExact.extClass` of $`S`
composed with {lean}`mk₀ a` equals $`mk_0 c` composed with the extension class of
$`0 \to A \to B \to \operatorname{cokernel}(\alpha) \to 0`. -/
theorem ShortExact.exists_cokernel_map_extClass {S : ShortComplex ℬ} (hS : S.ShortExact)
    {A B : ℬ} (α : A ⟶ B) [Mono α] (a : S.X₁ ⟶ A) (b : S.X₂ ⟶ B)
    (h_square : a ≫ α = S.f ≫ b) :
    ∃ c : S.X₃ ⟶ cokernel α,
      S.g ≫ c = b ≫ cokernel.π α ∧
      hS.extClass.comp (mk₀ a) (add_zero 1) =
        (mk₀ c).comp (ShortExact.mk (exact_cokernel α)).extClass (zero_add 1) := by
  have hS_epi : Epi S.g := hS.epi_g
  obtain ⟨c, hc⟩ := hS.exact.desc' (b ≫ cokernel.π α)
    (by rw [← reassoc_of% h_square, cokernel.condition, Limits.comp_zero])
  exact ⟨c, hc, hS.extClass_naturality ⟨exact_cokernel α⟩ ⟨a, b, c, h_square, hc.symm⟩⟩

/-- In a 3 × 3 diagram {lean}`D : ShortComplex (ShortComplex ℬ)` whose three rows and two outer
columns are short exact, the two composites of $`\operatorname{Ext}^1` connecting classes from
{lean}`D.X₃.X₃` to {lean}`D.X₁.X₁` in $`\operatorname{Ext}^2` differ by a sign. -/
theorem extClass_anticomm (D : ShortComplex (ShortComplex ℬ))
    (hrow₁ : D.X₁.ShortExact) (hrow₂ : D.X₂.ShortExact) (hrow₃ : D.X₃.ShortExact)
    (hcol₁ : (D.map π₁).ShortExact) (hcol₃ : (D.map π₃).ShortExact) :
    hcol₃.extClass.comp hrow₁.extClass (rfl : 1 + 1 = 2) =
      -(hrow₃.extClass.comp hcol₁.extClass rfl) := by
  have : Mono D.X₁.f := hrow₁.mono_f
  have : Mono D.X₂.f := hrow₂.mono_f
  have : Mono D.X₃.f := hrow₃.mono_f
  have : Epi D.X₁.g := hrow₁.epi_g
  have : Epi D.X₂.g := hrow₂.epi_g
  have : Mono D.f.τ₁ := hcol₁.mono_f
  -- Factor both `Ext¹` classes ending in `D.X₁.X₁` through the diagonal monomorphism `α`.
  let α : D.X₁.X₁ ⟶ D.X₂.X₂ := D.f.τ₁ ≫ D.X₂.f
  have : Mono α := mono_comp _ _
  obtain ⟨u, hu, hu_class⟩ :=
    hrow₁.exists_cokernel_map_extClass α (𝟙 _) D.f.τ₂ (by simp [α, D.f.comm₁₂])
  obtain ⟨v, hv, hv_class⟩ :=
    hcol₁.exists_cokernel_map_extClass α (𝟙 _) D.X₂.f (Category.id_comp α)
  -- Push the bottom row out along `v` to compare its `Ext¹` class with `inl`.
  obtain ⟨c, hc, hc_class⟩ :=
    hrow₃.exists_cokernel_map_extClass (inl v D.X₃.f) v (inr v D.X₃.f) condition
  -- Descend `π α ≫ inl - D.g.τ₂ ≫ inr` across `D.X₂.g`; this minus sign gives `-c` on the right.
  have h_desc : D.X₂.f ≫ (cokernel.π α ≫ pushout.inl v D.X₃.f -
      D.g.τ₂ ≫ pushout.inr v D.X₃.f) = 0 := by
    rw [Preadditive.comp_sub, ← reassoc_of% hv, condition, ← D.g.comm₁₂_assoc,
      ShortComplex.map_g, ShortComplex.π₁_map, sub_self]
  obtain ⟨b, hb⟩ := hrow₂.exact.desc' _ h_desc
  have hfg₂ : D.f.τ₂ ≫ D.g.τ₂ = 0 := congrArg Hom.τ₂ D.zero
  have h_left : u ≫ pushout.inl v D.X₃.f = D.f.τ₃ ≫ b := by
    rw [← cancel_epi D.X₁.g, ← D.f.comm₂₃_assoc]
    simp [reassoc_of% hu, hb, Preadditive.comp_sub, reassoc_of% hfg₂]
  have h_right : b ≫ cokernel.π (pushout.inl v D.X₃.f) = D.g.τ₃ ≫ (-c) := by
    rw [← cancel_epi D.X₂.g, Preadditive.comp_neg, Preadditive.comp_neg, ← D.g.comm₂₃_assoc]
    simp [reassoc_of% hb, Preadditive.sub_comp, hc]
  have h_column : hcol₃.extClass.comp (mk₀ u) (add_zero 1) =
      (mk₀ (-c)).comp (ShortExact.mk (exact_cokernel (pushout.inl v D.X₃.f))).extClass
        (zero_add 1) :=
    hcol₃.extClass_naturality ⟨exact_cokernel _⟩ ⟨u, b, -c, h_left, h_right⟩
  rw [comp_mk₀_id] at hu_class hv_class
  rw [hu_class, hv_class]
  simp only [← comp_assoc_of_second_deg_zero, h_column, hc_class, mk₀_neg, Abelian.Ext.neg_comp]

end Diagram

section Functor

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w} ℬ]

/-- Specialization of {name}`ShortComplex.extClass_anticomm` to the 3 × 3 diagram obtained by
applying an objectwise short exact sequence of functors {lean}`S : ShortComplex (𝒜 ⥤ ℬ)` (with
{lean}`S.X₁`, {lean}`S.X₃` exact) to a short exact sequence {lean}`T : ShortComplex 𝒜`. -/
theorem ShortExact.extClass_anticomm {T : ShortComplex 𝒜} (hT : T.ShortExact)
    (S : ShortComplex (𝒜 ⥤ ℬ))
    [PreservesFiniteLimits S.X₁] [PreservesFiniteColimits S.X₁]
    [PreservesFiniteLimits S.X₃] [PreservesFiniteColimits S.X₃]
    (hS : ∀ K : 𝒜, (S.map ((evaluation 𝒜 ℬ).obj K)).ShortExact) :
    (hT.map_of_exact S.X₃).extClass.comp (hS T.X₁).extClass (rfl : 1 + 1 = 2) =
      -(hS T.X₃).extClass.comp (hT.map_of_exact S.X₁).extClass rfl := by
  have hzero : IsZero (S.X₂.obj 0) :=
    (hS 0).exact.isZero_X₂
      ((Functor.map_isZero S.X₁ (isZero_zero 𝒜)).eq_of_src _ _)
      ((Functor.map_isZero S.X₃ (isZero_zero 𝒜)).eq_of_tgt _ _)
  have : S.X₂.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_map_zero_object hzero.isoZero
  let D : ShortComplex (ShortComplex ℬ) :=
    { X₁ := S.map ((evaluation 𝒜 ℬ).obj T.X₁)
      X₂ := S.map ((evaluation 𝒜 ℬ).obj T.X₂)
      X₃ := S.map ((evaluation 𝒜 ℬ).obj T.X₃)
      f := S.mapNatTrans ((evaluation 𝒜 ℬ).map T.f)
      g := S.mapNatTrans ((evaluation 𝒜 ℬ).map T.g)
      zero := by
        ext <;> simp [← Functor.map_comp] }
  exact D.extClass_anticomm (hS T.X₁) (hS T.X₂) (hS T.X₃)
    (hT.map_of_exact S.X₁) (hT.map_of_exact S.X₃)

end Functor

end CategoryTheory.ShortComplex

end
