/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Tactic.Abel
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import scripts.DocRoles

set_option doc.verso true

/-!
# 1-cocycles of functors and their twisted extensions

A 1-cocycle $`D`, a {forward}`TauCeti.FunctorCocycle` from $`F` to $`G` between functors
$`F, G : C \to \mathcal{A}` into a preadditive category attaches to each morphism
$`f : c \longrightarrow d` a morphism $`D(f) : F(c) \longrightarrow G(d)` (the
{forward}`TauCeti.FunctorCocycle.component` of $`D` at $`f`) satisfying
$`D(f \gg g) = D(f) \gg G(g) + F(f) \gg D(g)`.

When $`\mathcal{A}` has binary biproducts, $`D` twists the pointwise direct sum
$`c \mapsto G(c) \boxplus F(c)` into a functor {forward}`TauCeti.FunctorCocycle.extensionFunctor`
of $`D`, from $`C` to $`\mathcal{A}`, fitting into a
{name (full := CategoryTheory.ShortComplex)}`ShortComplex` of functors $`C \to \mathcal{A}`,
{forward}`TauCeti.FunctorCocycle.extension` of $`D`, with inclusion
{forward}`TauCeti.FunctorCocycle.extensionInl` of $`D`, from $`G` to
{forward}`TauCeti.FunctorCocycle.extensionFunctor`, projection
{forward}`TauCeti.FunctorCocycle.extensionSnd` of $`D`, from
{forward}`TauCeti.FunctorCocycle.extensionFunctor` to $`F`, objectwise sections
{forward}`TauCeti.FunctorCocycle.extensionInr` of $`D` at $`c`, from $`F(c)` to the value of
{forward}`TauCeti.FunctorCocycle.extensionFunctor` at $`c`, and universal morphism constructor
{forward}`TauCeti.FunctorCocycle.extensionDesc` of $`D`. When $`\mathcal{A}` also has a zero object,
{forward}`TauCeti.FunctorCocycle.extension` of $`D` is short exact
({forward (full := TauCeti.FunctorCocycle.shortExact_extension)}`shortExact_extension`).

## Main definitions and results

* {forward}`TauCeti.FunctorCocycle`, {forward}`TauCeti.FunctorCocycle.component_id`,
  {forward}`TauCeti.FunctorCocycle.whiskerLeft`,
  {forward}`TauCeti.FunctorCocycle.whiskerLeft_component`: 1-cocycles between functors, vanishing
  on identities, and restriction along $`\varphi : C' \to C`.
* {forward}`TauCeti.FunctorCocycle.extensionFunctor`,
  {forward}`TauCeti.FunctorCocycle.extensionInl`, {forward}`TauCeti.FunctorCocycle.extensionSnd`,
  {forward}`TauCeti.FunctorCocycle.extensionInr`,
  {forward}`TauCeti.FunctorCocycle.extensionInl_comp_extensionSnd`,
  {forward}`TauCeti.FunctorCocycle.extensionInr_comp_extensionSnd`,
  {forward}`TauCeti.FunctorCocycle.extensionInr_comp_map`,
  {forward}`TauCeti.FunctorCocycle.extensionDesc`,
  {forward}`TauCeti.FunctorCocycle.extensionInl_comp_extensionDesc`,
  {forward}`TauCeti.FunctorCocycle.extensionInr_comp_extensionDesc`,
  {forward}`TauCeti.FunctorCocycle.extensionFunctor_hom_ext`: the twisted middle functor and its
  characteristic API.
* {forward}`TauCeti.FunctorCocycle.biprodLift`,
  {forward}`TauCeti.FunctorCocycle.biprodLift_component`,
  {forward}`TauCeti.FunctorCocycle.biprodLift_component_comp_fst`,
  {forward}`TauCeti.FunctorCocycle.biprodLift_component_comp_snd`: combining two 1-cocycles into a
  binary biproduct target.
* {forward}`TauCeti.FunctorCocycle.extension`,
  {forward}`TauCeti.FunctorCocycle.shortExact_extension`: the short complex
  $`0 \longrightarrow G \longrightarrow \operatorname{extensionFunctor}(D) \longrightarrow F \longrightarrow 0`
  and its short exactness when $`\mathcal{A}` has a zero object.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), file
[src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean)
(the source's cocycle structure, {forward (full := TauCeti.FunctorCocycle.extension)}`extension`,
{forward (full := TauCeti.FunctorCocycle.shortExact_extension)}`shortExact_extension`).
-/

public section

open CategoryTheory Limits

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace TauCeti

/-- A 1-cocycle from {lean}`F` to {lean}`G`: morphisms
$`\operatorname{component}(f) : F(c) \longrightarrow G(d)` for $`f : c \longrightarrow d` satisfying
$`\operatorname{component}(f \gg g) = \operatorname{component}(f) \gg G(g) + F(f) \gg \operatorname{component}(g)`.
-/
@[ext]
structure FunctorCocycle {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
    [Preadditive 𝒜] (F G : C ⥤ 𝒜) where
  /-- The morphism {lean}`F.obj c ⟶ G.obj d` attached to $`f : c \longrightarrow d`. -/
  component {c d : C} : (c ⟶ d) → (F.obj c ⟶ G.obj d)
  /-- The cocycle rule $`D(f \gg g) = D(f) \gg G(g) + F(f) \gg D(g)`. -/
  cocycle_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
    component (f ≫ g) = component f ≫ G.map g + F.map f ≫ component g

namespace FunctorCocycle

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Preadditive 𝒜]
  {F G : C ⥤ 𝒜} (D : FunctorCocycle F G)

/-- Every 1-cocycle vanishes on identity morphisms. -/
@[simp]
theorem component_id (c : C) : D.component (𝟙 c) = 0 := by
  have h := D.cocycle_comp (𝟙 c) (𝟙 c)
  rw [Category.id_comp, G.map_id, F.map_id, Category.comp_id, Category.id_comp] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

/-- Restricting a 1-cocycle along a functor {lean}`φ : C' ⥤ C`. -/
def whiskerLeft {C' : Type u₃} [Category.{v₃} C'] (φ : C' ⥤ C) :
    FunctorCocycle (φ ⋙ F) (φ ⋙ G) where
  component f := D.component (φ.map f)
  cocycle_comp f g := by simp [D.cocycle_comp]

/-- The component of a restricted 1-cocycle {lean}`D.whiskerLeft φ` at {lean}`f` is
{lean}`D.component (φ.map f)`. -/
@[simp]
theorem whiskerLeft_component {C' : Type u₃} [Category.{v₃} C'] (φ : C' ⥤ C)
    {c d : C'} (f : c ⟶ d) : (D.whiskerLeft φ).component f = D.component (φ.map f) := by
  simp [whiskerLeft]

end Preadditive

section Extension

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Preadditive 𝒜]
  [HasBinaryBiproducts 𝒜] {F G : C ⥤ 𝒜} (D : FunctorCocycle F G)

/-- The middle functor $`E : C \to \mathcal{A}` of the twisted extension attached to {lean}`D`,
sending $`c` to $`G(c) \boxplus F(c)` and $`f : c \longrightarrow d` to
$`(y, x) \mapsto (G(f)(y) + D(f)(x), F(f)(x))`. -/
noncomputable def extensionFunctor : C ⥤ 𝒜 where
  obj c := G.obj c ⊞ F.obj c
  map f := biprod.desc (G.map f ≫ biprod.inl) (D.component f ≫ biprod.inl + F.map f ≫ biprod.inr)
  map_id c := by ext <;> simp
  map_comp f g := by ext <;> simp [D.cocycle_comp, Preadditive.add_comp, Preadditive.comp_add]

/-- The canonical inclusion {lean}`G ⟶ D.extensionFunctor`. -/
noncomputable def extensionInl : G ⟶ D.extensionFunctor where
  app _ := biprod.inl
  naturality _ _ _ := by simp [extensionFunctor]

/-- The canonical projection {lean}`D.extensionFunctor ⟶ F`. -/
noncomputable def extensionSnd : D.extensionFunctor ⟶ F where
  app _ := biprod.snd
  naturality _ _ _ := by apply biprod.hom_ext' <;> simp [extensionFunctor, Preadditive.add_comp]

/-- The objectwise section {lean}`F.obj c ⟶ D.extensionFunctor.obj c` of {lean}`D.extensionSnd`. -/
noncomputable def extensionInr (c : C) : F.obj c ⟶ D.extensionFunctor.obj c := biprod.inr

/-- The inclusion {lean}`D.extensionInl` followed by the projection {lean}`D.extensionSnd` is zero.
-/
@[reassoc (attr := simp)]
theorem extensionInl_comp_extensionSnd : D.extensionInl ≫ D.extensionSnd = 0 := by
  ext c
  simp [extensionInl, extensionSnd, extensionFunctor]

/-- {lean}`D.extensionInr c` is a section of {lean}`D.extensionSnd.app c`. -/
@[reassoc (attr := simp)]
theorem extensionInr_comp_extensionSnd (c : C) :
    D.extensionInr c ≫ D.extensionSnd.app c = 𝟙 (F.obj c) := by
  simp [extensionInr, extensionSnd, extensionFunctor]

/-- Failure of {lean}`D.extensionInr` to be natural along $`f : c \longrightarrow d` is given by
{lean}`D.component f`. -/
@[reassoc]
theorem extensionInr_comp_map {c d : C} (f : c ⟶ d) :
    D.extensionInr c ≫ D.extensionFunctor.map f =
      D.component f ≫ D.extensionInl.app d + F.map f ≫ D.extensionInr d := by
  dsimp only [extensionInr, extensionInl, extensionFunctor]
  exact biprod.inr_desc _ _

/-- Construct a natural transformation {lean}`D.extensionFunctor ⟶ H` from
$`u : G \longrightarrow H` and objectwise morphisms $`\sigma(c) : F(c) \longrightarrow H(c)` whose
failure of naturality matches {lean}`D`. -/
noncomputable def extensionDesc {H : C ⥤ 𝒜} (u : G ⟶ H) (σ : ∀ c : C, F.obj c ⟶ H.obj c)
    (hσ : ∀ {c d : C} (f : c ⟶ d), σ c ≫ H.map f = D.component f ≫ u.app d + F.map f ≫ σ d) :
    D.extensionFunctor ⟶ H where
  app c := biprod.desc (u.app c) (σ c)
  naturality c d f := by
    apply biprod.hom_ext'
    · simp [extensionFunctor, u.naturality]
    · simp [extensionFunctor, hσ, Preadditive.add_comp]

/-- Precomposing {lean}`D.extensionDesc u σ hσ` with {lean}`D.extensionInl` recovers {lean}`u`. -/
@[reassoc (attr := simp)]
theorem extensionInl_comp_extensionDesc {H : C ⥤ 𝒜} (u : G ⟶ H) (σ : ∀ c : C, F.obj c ⟶ H.obj c)
    (hσ : ∀ {c d : C} (f : c ⟶ d), σ c ≫ H.map f = D.component f ≫ u.app d + F.map f ≫ σ d) :
    D.extensionInl ≫ D.extensionDesc u σ hσ = u := by
  ext c
  simp [extensionInl, extensionDesc, extensionFunctor]

/-- Precomposing {lean}`(D.extensionDesc u σ hσ).app c` with {lean}`D.extensionInr c` recovers
{lean}`σ c`. -/
@[reassoc (attr := simp)]
theorem extensionInr_comp_extensionDesc {H : C ⥤ 𝒜} (u : G ⟶ H) (σ : ∀ c : C, F.obj c ⟶ H.obj c)
    (hσ : ∀ {c d : C} (f : c ⟶ d), σ c ≫ H.map f = D.component f ≫ u.app d + F.map f ≫ σ d)
    (c : C) : D.extensionInr c ≫ (D.extensionDesc u σ hσ).app c = σ c := by
  simp [extensionInr, extensionDesc, extensionFunctor]

/-- Two natural transformations out of {lean}`D.extensionFunctor` agree if they agree after
precomposing with {lean}`D.extensionInl` and every {lean}`D.extensionInr` $`c`. -/
theorem extensionFunctor_hom_ext {H : C ⥤ 𝒜} {φ ψ : D.extensionFunctor ⟶ H}
    (h₁ : D.extensionInl ≫ φ = D.extensionInl ≫ ψ)
    (h₂ : ∀ c : C, D.extensionInr c ≫ φ.app c = D.extensionInr c ≫ ψ.app c) : φ = ψ := by
  ext c
  apply biprod.hom_ext'
  · exact congrArg (fun η ↦ η.app c) h₁
  · exact h₂ c

/-- The extension
$`0 \longrightarrow G \longrightarrow \operatorname{extensionFunctor}(D) \longrightarrow F \longrightarrow 0`
attached to a 1-cocycle {lean}`D`. -/
noncomputable abbrev extension : ShortComplex (C ⥤ 𝒜) :=
  ShortComplex.mk D.extensionInl D.extensionSnd D.extensionInl_comp_extensionSnd

/-- The extension attached to a 1-cocycle is short exact in any preadditive category with a zero
object and binary biproducts. -/
theorem shortExact_extension [HasZeroObject 𝒜] : D.extension.ShortExact := by
  let split (c : C) : (D.extension.map ((evaluation C 𝒜).obj c)).Splitting :=
    ShortComplex.Splitting.mk (r := biprod.fst) (s := biprod.inr)
      (by simp [extensionInl, extensionFunctor])
      (by simp [extensionSnd, extensionFunctor]) biprod.total
  have hi : IsLimit (KernelFork.ofι D.extension.f D.extension.zero) :=
    evaluationJointlyReflectsLimits _ fun c ↦
      (isLimitMapConeForkEquiv _ _).symm (split c).fIsKernel
  have hp : IsColimit (CokernelCofork.ofπ D.extension.g D.extension.zero) :=
    evaluationJointlyReflectsColimits _ fun c ↦
      (isColimitMapCoconeCoforkEquiv _ _).symm (split c).gIsCokernel
  have h : TauCeti.IsKernelCokernelPair D.extension := ⟨⟨hi⟩, ⟨hp⟩⟩
  have := h.hasHomology
  exact h.shortExact

end Extension

section Biprod

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Preadditive 𝒜]
  [HasBinaryBiproducts 𝒜] {F G₁ G₂ : C ⥤ 𝒜}

/-- Combine two 1-cocycles {lean}`D₁ : FunctorCocycle F G₁` and {lean}`D₂ : FunctorCocycle F G₂`
into a 1-cocycle {lean}`F ⟶ G₁ ⊞ G₂` with coordinates {lean}`D₁` and {lean}`D₂`. -/
noncomputable def biprodLift (D₁ : FunctorCocycle F G₁) (D₂ : FunctorCocycle F G₂) :
    FunctorCocycle F (G₁ ⊞ G₂) where
  component {c d} f :=
    D₁.component f ≫ (Limits.biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app d +
      D₂.component f ≫ (Limits.biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app d
  cocycle_comp {c d e} f g := by
    simp only [D₁.cocycle_comp, D₂.cocycle_comp, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, NatTrans.naturality]
    abel

/-- The component of {lean}`D₁.biprodLift D₂` on a morphism {lean}`f`. -/
theorem biprodLift_component (D₁ : FunctorCocycle F G₁) (D₂ : FunctorCocycle F G₂)
    {c d : C} (f : c ⟶ d) :
    (D₁.biprodLift D₂).component f =
      D₁.component f ≫ (Limits.biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app d +
        D₂.component f ≫ (Limits.biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app d :=
  (rfl)

/-- Projecting the component of {lean}`D₁.biprodLift D₂` to the first summand recovers
{lean}`D₁.component f`.
-/
@[reassoc (attr := simp)]
theorem biprodLift_component_comp_fst (D₁ : FunctorCocycle F G₁)
    (D₂ : FunctorCocycle F G₂) {c d : C} (f : c ⟶ d) :
    (D₁.biprodLift D₂).component f ≫ (Limits.biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app d = D₁.component f :=
  Limits.biprod.add_inl_inr_app_comp_fst _ _

/-- Projecting the component of {lean}`D₁.biprodLift D₂` to the second summand recovers
{lean}`D₂.component f`.
-/
@[reassoc (attr := simp)]
theorem biprodLift_component_comp_snd (D₁ : FunctorCocycle F G₁)
    (D₂ : FunctorCocycle F G₂) {c d : C} (f : c ⟶ d) :
    (D₁.biprodLift D₂).component f ≫ (Limits.biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app d = D₂.component f :=
  Limits.biprod.add_inl_inr_app_comp_snd _ _

end Biprod

end FunctorCocycle

end TauCeti
