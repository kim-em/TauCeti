/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.ModPresheaf
public import TauCeti.Topology.Sheaves.Cech.LongExactSequence
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import scripts.DocRoles

set_option doc.verso true

/-!
# The short exact sequence $`0 \to \Lambda \to P/0 \to P/\Lambda \to 0`

Let $`B` be a manifold, let $`\Lambda(b) \le T^*_b B` be a family of additive subgroups of its
cotangent spaces, for instance the period lattices of a regular Lagrangian torus fibration over
$`B`, let $`P(b)` be a family of additive subgroups of the smooth one-forms on $`B`, and let
$`P/\Lambda` be the sheaf of local one-forms satisfying $`P` modulo $`\Lambda`
({name}`TauCeti.formModPresheaf`), so that $`P/0` is the sheaf of local one-forms satisfying $`P`.
This file builds the short exact sequence of sheaves of abelian groups

$`0 \to \Lambda \to P/0 \to P/\Lambda \to 0`

({forward}`TauCeti.formModSequence`, {forward}`TauCeti.formModSequence_shortExact`). For the
one-forms closed at each point
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic")}`TauCeti.closedAtForms`)
it is Duistermaat's sequence $`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0`, whose connecting map
$`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)` relates the Lagrangian class of a regular Lagrangian
torus fibration with classes with coefficients in its period lattice. For all one-forms
($`P b = \top`) it is the sequence $`0 \to \Lambda \to \Omega^1 \to \Omega^1/\Lambda \to 0`; when
$`\Lambda` is a smooth lattice subbundle of $`T\cdot B`, such as the period lattice of a regular
Lagrangian torus fibration, $`\Omega^1/\Lambda` is the sheaf of smooth sections of the torus bundle
$`T\cdot B/\Lambda`.

* *The reduction maps.* For $`\Lambda \le \Lambda'`, reducing classes modulo $`\Lambda'` is a
  morphism {forward}`TauCeti.formModSheafMap` from $`P/\Lambda` to $`P/\Lambda'` of the sheaves
  {name}`TauCeti.formModSheaf`.
* *Local surjectivity.* A section of $`P/\Lambda'` is near every point the class of a one-form
  satisfying $`P` near that point, whose class modulo $`\Lambda` is a local preimage. So
  $`P/\Lambda \longrightarrow P/\Lambda'` is locally surjective
  ({forward}`TauCeti.isLocallySurjective_formModPresheafMap`), hence an epimorphism of sheaves
  ({forward}`TauCeti.epi_formModSheafMap`), although it need not be surjective on sections.
* *The kernel.* The sheaf $`\Lambda` of the sequence is the kernel of
  $`P/0 \longrightarrow P/\Lambda` ({forward}`TauCeti.formLatticeSheaf`). A local one-form
  satisfying $`P` is killed by $`P/0 \longrightarrow P/\Lambda` exactly when its values lie in
  $`\Lambda` ({forward}`TauCeti.formModPresheafMap_bot_app_eq_zero_iff`), so the sections of
  $`\Lambda` are the local one-forms satisfying $`P` with values in $`\Lambda`
  ({forward}`TauCeti.mem_range_formModSequence_f_app_iff`).
* *Weakening the condition.* For $`P \le P'`, the inclusions of local one-forms satisfying $`P` into
  local one-forms satisfying $`P'` form a morphism of short exact sequences
  ({forward}`TauCeti.formModSequenceMap`). For the one-forms closed at each point and $`P' = \top`,
  it maps Duistermaat's sequence to $`0 \to \Lambda \to \Omega^1 \to \Omega^1/\Lambda \to 0`, so the
  connecting maps of the two sequences are compatible. When every local one-form satisfying $`P'`
  with values in $`\Lambda` satisfies $`P` locally, the map between the two sheaves $`\Lambda` is an
  isomorphism ({forward}`TauCeti.isIso_formModSequenceMap_τ₁`).

## Main definitions

* {forward}`TauCeti.formModSheafMap`: the reduction $`P/\Lambda \longrightarrow P/\Lambda'` for
  $`\Lambda \le \Lambda'`.
* {forward}`TauCeti.formLatticeSheaf`: the sheaf of local one-forms satisfying $`P` with values in
  $`\Lambda`.
* {forward}`TauCeti.formModSequence`: the sequence
  $`\Lambda \longrightarrow P/0 \longrightarrow P/\Lambda`.
* {forward}`TauCeti.formModSheafInclusion`: the inclusion $`P/\Lambda \longrightarrow P'/\Lambda`
  for $`P \le P'`.
* {forward}`TauCeti.formModSequenceMap`: the morphism of sequences induced by $`P \le P'`.

## Main results

* {forward}`TauCeti.epi_formModSheafMap`: the reduction $`P/\Lambda \longrightarrow P/\Lambda'` is
  an epimorphism of sheaves.
* {forward}`TauCeti.formModSequence_shortExact`: the sequence is short exact.
* {forward}`TauCeti.isIso_formModSequenceMap_τ₁`: the sheaves $`\Lambda` of the sequences for
  $`P \le P'` agree when $`P'` adds no local one-forms with values in $`\Lambda`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the sequence $`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0`).
* R. Sjamaar, _Hans Duistermaat's contributions to Poisson geometry_, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Filter
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti

section General

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J 1 B] (P : (b : B) → AddSubgroup (SmoothForm J B ℝ 1))
  {Λ Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-! ### The reduction maps of sheaves -/

/-- *The reduction $`P/\Lambda \longrightarrow P/\Lambda'`* modulo larger subgroups
$`\Lambda' b \ge \Lambda b`, as a morphism of sheaves. For $`\Lambda = 0` it is the projection
$`P/0 \longrightarrow P/\Lambda'`. -/
def formModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    formModSheaf J P Λ ⟶ formModSheaf J P Λ' where
  hom := formModPresheafMap J P hΛ

/-- The underlying morphism of presheaves of the reduction is
{lean}`TauCeti.formModPresheafMap J P hΛ`. -/
@[simp]
theorem formModSheafMap_hom (hΛ : ∀ b, Λ b ≤ Λ' b) :
    (formModSheafMap J P hΛ).hom = formModPresheafMap J P hΛ :=
  (rfl)

variable (Λ) in
/-- The reduction $`P/\Lambda \longrightarrow P/\Lambda` modulo the same subgroups is the identity.
-/
@[simp]
theorem formModSheafMap_id :
    formModSheafMap J P (fun b ↦ le_refl (Λ b)) = 𝟙 (formModSheaf J P Λ) :=
  Sheaf.hom_ext (formModPresheafMap_id J P Λ)

/-- Composing the reductions $`P/\Lambda \longrightarrow P/\Lambda'` and
$`P/\Lambda' \longrightarrow P/\Lambda''` gives the reduction
$`P/\Lambda \longrightarrow P/\Lambda''`. -/
@[reassoc (attr := simp)]
theorem formModSheafMap_comp
    {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hΛ' : ∀ b, Λ' b ≤ Λ'' b) :
    formModSheafMap J P hΛ ≫ formModSheafMap J P hΛ' =
      formModSheafMap J P fun b ↦ (hΛ b).trans (hΛ' b) :=
  Sheaf.hom_ext (formModPresheafMap_comp J P hΛ hΛ')

/-- *The reduction $`P/\Lambda \longrightarrow P/\Lambda'` is locally surjective.* Near every point,
a section of $`P/\Lambda'` is the class of a one-form $`\alpha` satisfying {lean}`P` near that
point, and the class of $`\alpha` modulo {lean}`Λ` is a local preimage. -/
theorem isLocallySurjective_formModPresheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of B))
      (formModPresheafMap J P hΛ) := by
  refine ⟨fun {U} τ y hyU ↦ ?_⟩
  obtain ⟨α, hα, hτα⟩ := formModPresheaf.exists_eventually_val_eq τ ⟨y, hyU⟩
  rw [nhds_subtype, eventually_comap] at hτα
  -- an open neighbourhood of `y` in `U` on which `α` satisfies `P` and represents `τ`
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 ((hα.and hτα).and (U.isOpen.mem_nhds hyU))
  let V : Opens (TopCat.of B) := ⟨W, hWo⟩
  have hVU : V ≤ U := fun z hz ↦ (hW z hz).2
  refine ⟨V, homOfLE hVU, ⟨formModPresheaf.mk (V := V)
    (fun z ↦ QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv α z))
    (mk_mem_formModSections J P Λ hWo α fun z hz ↦ (hW z hz).1.1), ?_⟩, hyW⟩
  exact formModPresheaf.ext fun z ↦ by
    simpa using ((hW z z.property).1.2 ⟨z, hVU z.property⟩ rfl).symm

/-- *The reduction $`P/\Lambda \longrightarrow P/\Lambda'` is an epimorphism of sheaves*, being
locally surjective. -/
theorem epi_formModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) : Epi (formModSheafMap J P hΛ) := by
  have : Sheaf.IsLocallySurjective (formModSheafMap J P hΛ) :=
    isLocallySurjective_formModPresheafMap J P hΛ
  infer_instance

/-- The projection $`P/0 \longrightarrow P/\Lambda` sends a section {lean}`τ` of $`P/0` to the
classes modulo {lean}`Λ` of its covectors ({name}`TauCeti.formModPresheaf.sectionRep`). -/
theorem formModPresheafMap_bot_app_val {V : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) (y : (V : Set B)) :
    formModPresheaf.val ((formModPresheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b)).app (op V) τ)
      y = QuotientAddGroup.mk (formModPresheaf.sectionRep τ y) := by
  -- `mk_sectionRep` is a simp lemma in the opposite direction, so it is rewritten backwards here
  rw [formModPresheafMap_app_apply, ← formModPresheaf.mk_sectionRep τ y.property]
  exact QuotientAddGroup.map_mk _ _ _ _ _

/-- *A local one-form satisfying {lean}`P` is killed by $`P/0 \longrightarrow P/\Lambda` exactly
when its values lie in {lean}`Λ`*: the projection kills a section {lean}`τ` of $`P/0` over {lean}`V`
exactly when at every point $`y` of {lean}`V` the covector $`\tau y`
({name}`TauCeti.formModPresheaf.sectionRep`) lies in $`\Lambda y`. -/
theorem formModPresheafMap_bot_app_eq_zero_iff {V : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (formModPresheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b)).app (op V) τ = 0 ↔
      ∀ y ∈ V, formModPresheaf.sectionRep τ y ∈ Λ y := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ formModPresheaf.ext fun y ↦ ?_⟩
  · simpa [formModPresheafMap_bot_app_val J P τ, QuotientAddGroup.eq_zero_iff] using
      congrArg (formModPresheaf.val · ⟨y, hy⟩) h
  · simpa [formModPresheafMap_bot_app_val J P τ, QuotientAddGroup.eq_zero_iff] using
      h y y.property

/-! ### Weakening the condition on the one-forms -/

variable {P} {P' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}

variable (Λ) in
/-- *The inclusion $`P/\Lambda \longrightarrow P'/\Lambda`* for a weaker condition $`P' \ge P` on
the one-forms, as a morphism of sheaves. For the one-forms closed at each point and $`P' = \top`, it
is the inclusion $`Z^1/\Lambda \longrightarrow \Omega^1/\Lambda`. -/
def formModSheafInclusion (hP : ∀ b, P b ≤ P' b) : formModSheaf J P Λ ⟶ formModSheaf J P' Λ where
  hom := formModPresheafInclusion J Λ hP

/-- The underlying morphism of presheaves of the inclusion is
{lean}`TauCeti.formModPresheafInclusion J Λ hP`. -/
@[simp]
theorem formModSheafInclusion_hom (hP : ∀ b, P b ≤ P' b) :
    (formModSheafInclusion J Λ hP).hom = formModPresheafInclusion J Λ hP :=
  (rfl)

variable (P Λ) in
/-- The inclusion $`P/\Lambda \longrightarrow P/\Lambda` for the same condition is the identity. -/
@[simp]
theorem formModSheafInclusion_id :
    formModSheafInclusion J Λ (fun b ↦ le_refl (P b)) = 𝟙 (formModSheaf J P Λ) :=
  Sheaf.hom_ext (formModPresheafInclusion_id J P Λ)

variable (Λ) in
/-- Composing the inclusions $`P/\Lambda \longrightarrow P'/\Lambda` and
$`P'/\Lambda \longrightarrow P''/\Lambda` gives the inclusion
$`P/\Lambda \longrightarrow P''/\Lambda`. -/
@[reassoc (attr := simp)]
theorem formModSheafInclusion_comp {P'' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}
    (hP : ∀ b, P b ≤ P' b) (hP' : ∀ b, P' b ≤ P'' b) :
    formModSheafInclusion J Λ hP ≫ formModSheafInclusion J Λ hP' =
      formModSheafInclusion J Λ fun b ↦ (hP b).trans (hP' b) :=
  Sheaf.hom_ext (formModPresheafInclusion_comp J Λ hP hP')

/-- The inclusion $`P/\Lambda \longrightarrow P'/\Lambda` commutes with the reductions modulo larger
subgroups $`\Lambda' \ge \Lambda`. -/
@[reassoc]
theorem formModSheafInclusion_comp_formModSheafMap (hP : ∀ b, P b ≤ P' b)
    (hΛ : ∀ b, Λ b ≤ Λ' b) :
    formModSheafInclusion J Λ hP ≫ formModSheafMap J P' hΛ =
      formModSheafMap J P hΛ ≫ formModSheafInclusion J Λ' hP :=
  Sheaf.hom_ext (formModPresheafInclusion_comp_formModPresheafMap hP hΛ)

end General

/-! ### The sheaf $`\Lambda` and the short exact sequence

The category of sheaves of $`\mathbb{Z}`-modules on $`B` is abelian when the modules live in the
universe of $`B`, so from here on the model space $`F` of $`B` lives in that universe too. -/

section Sequence

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J 1 B] (P : (b : B) → AddSubgroup (SmoothForm J B ℝ 1))
  (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- *The sheaf {lean}`Λ` of local one-forms satisfying {lean}`P` with values in {lean}`Λ`*: the
kernel of the projection $`P/0 \longrightarrow P/\Lambda`. By
{forward}`TauCeti.mem_range_formModSequence_f_app_iff`, its local sections are the local one-forms
satisfying {lean}`P` whose values lie in {lean}`Λ`. It is the first object of
{forward}`TauCeti.formModSequence` ({forward}`TauCeti.formModSequence_X₁`). -/
def formLatticeSheaf : TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B) :=
  kernel (formModSheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- *The sequence $`\Lambda \longrightarrow P/0 \longrightarrow P/\Lambda`* of sheaves of abelian
groups: the inclusion of the local one-forms satisfying {lean}`P` with values in {lean}`Λ` into the
local one-forms satisfying {lean}`P`, followed by the reduction modulo {lean}`Λ`. -/
abbrev formModSequence : ShortComplex (TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B)) :=
  ShortComplex.kernelSequence (formModSheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- The first object of the sequence $`\Lambda \longrightarrow P/0 \longrightarrow P/\Lambda` is the
sheaf {lean}`Λ` of local one-forms satisfying {lean}`P` with values in {lean}`Λ`. -/
theorem formModSequence_X₁ :
    (formModSequence J P Λ).X₁ = formLatticeSheaf J P Λ :=
  (rfl)

/-- *The sequence $`0 \to \Lambda \to P/0 \to P/\Lambda \to 0` is short exact*: {lean}`Λ` is the
kernel of the projection $`P/0 \longrightarrow P/\Lambda`, which is an epimorphism of sheaves. -/
theorem formModSequence_shortExact : (formModSequence J P Λ).ShortExact :=
  have : Epi (formModSequence J P Λ).g := epi_formModSheafMap J P fun _ ↦ bot_le
  { exact := ShortComplex.kernelSequence_exact _ }

/-- *The local sections of the sheaf {lean}`Λ` are the local one-forms satisfying {lean}`P` with
values in {lean}`Λ`*: a section {lean}`τ` of $`P/0` over {lean}`V` comes from a section of {lean}`Λ`
exactly when at every point $`y` of {lean}`V` the covector $`\tau y`
({name}`TauCeti.formModPresheaf.sectionRep`) lies in $`\Lambda y`. -/
theorem mem_range_formModSequence_f_app_iff {V : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (∃ σ, (formModSequence J P Λ).f.hom.app (op V) σ = τ) ↔
      ∀ y ∈ V, formModPresheaf.sectionRep τ y ∈ Λ y := by
  have hS := (formModSequence_shortExact J P Λ).exact.map_of_mono_of_preservesKernel
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)) inferInstance inferInstance
  -- membership in the range and the kernel unfold to the two sides; the rewrites
  -- `LinearMap.mem_range`/`LinearMap.mem_ker` do not fire, since `τ` is typed by the presheaf
  -- `formModPresheaf J P ⊥` rather than by the bundled sheaf it underlies
  exact (SetLike.ext_iff.1 hS.moduleCat_range_eq_ker τ).trans
    (formModPresheafMap_bot_app_eq_zero_iff J P τ)

/-- The covectors of a section of the sheaf {lean}`Λ`, seen as a section of $`P/0`, lie in
{lean}`Λ`. -/
theorem sectionRep_formModSequence_f_app_mem {V : Opens (TopCat.of B)}
    (σ : (formModSequence J P Λ).X₁.obj.obj (op V)) {y : B} (hy : y ∈ V) :
    formModPresheaf.sectionRep ((formModSequence J P Λ).f.hom.app (op V) σ) y ∈ Λ y :=
  (mem_range_formModSequence_f_app_iff J P Λ _).1 ⟨σ, rfl⟩ y hy

variable {P} {P' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}

/-- *The morphism of short exact sequences* from $`0 \to \Lambda \to P/0 \to P/\Lambda \to 0` to
$`0 \to \Lambda \to P'/0 \to P'/\Lambda \to 0` for a weaker condition $`P' \ge P` on the one-forms:
the inclusions of local one-forms satisfying {lean}`P` into local one-forms satisfying {lean}`P'`,
with and without values in {lean}`Λ`, and modulo {lean}`Λ`. For the one-forms closed at each point
and $`P' = \top`, it compares Duistermaat's sequence $`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0`
with $`0 \to \Lambda \to \Omega^1 \to \Omega^1/\Lambda \to 0`. -/
def formModSequenceMap (hP : ∀ b, P b ≤ P' b) :
    formModSequence J P Λ ⟶ formModSequence J P' Λ where
  τ₁ := kernel.map _ _ (formModSheafInclusion J _ hP) (formModSheafInclusion J Λ hP)
    (formModSheafInclusion_comp_formModSheafMap J hP _).symm
  τ₂ := formModSheafInclusion J _ hP
  τ₃ := formModSheafInclusion J Λ hP
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := formModSheafInclusion_comp_formModSheafMap J hP _

/-- The first component of {name}`TauCeti.formModSequenceMap` is the restriction of the inclusion
$`P/0 \longrightarrow P'/0` to the sheaves {lean}`Λ` of local one-forms with values in {lean}`Λ`: it
commutes with the inclusions {lean}`(formModSequence J P Λ).f` of {lean}`Λ`, which simp writes as
the kernel inclusions. -/
@[simp, reassoc]
theorem formModSequenceMap_τ₁_comp_kernel_ι (hP : ∀ b, P b ≤ P' b) :
    (formModSequenceMap J Λ hP).τ₁ ≫ kernel.ι (formModSheafMap J P' fun b ↦ (bot_le : ⊥ ≤ Λ b)) =
      kernel.ι (formModSheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b)) ≫ formModSheafInclusion J _ hP :=
  (formModSequenceMap J Λ hP).comm₁₂

/-- The middle component of {name}`TauCeti.formModSequenceMap` is the inclusion
$`P/0 \longrightarrow P'/0`. -/
@[simp]
theorem formModSequenceMap_τ₂ (hP : ∀ b, P b ≤ P' b) :
    (formModSequenceMap J Λ hP).τ₂ = formModSheafInclusion J _ hP :=
  (rfl)

/-- The last component of {name}`TauCeti.formModSequenceMap` is the inclusion
$`P/\Lambda \longrightarrow P'/\Lambda`. -/
@[simp]
theorem formModSequenceMap_τ₃ (hP : ∀ b, P b ≤ P' b) :
    (formModSequenceMap J Λ hP).τ₃ = formModSheafInclusion J Λ hP :=
  (rfl)

/-- *The morphism of the sheaves {lean}`Λ` keeps the local one-forms*: a section of the sheaf
{lean}`Λ` of the sequence for {lean}`P` and its image in the sheaf {lean}`Λ` of the sequence for
{lean}`P'` have the same class at every point. -/
theorem val_formModSequence_f_app_formModSequenceMap_τ₁_app (hP : ∀ b, P b ≤ P' b)
    {V : Opens (TopCat.of B)} (σ : (formModSequence J P Λ).X₁.obj.obj (op V)) (y : (V : Set B)) :
    formModPresheaf.val ((formModSequence J P' Λ).f.hom.app (op V)
        ((formModSequenceMap J Λ hP).τ₁.hom.app (op V) σ)) y =
      formModPresheaf.val ((formModSequence J P Λ).f.hom.app (op V) σ) y := by
  -- the two sides of the commutation `comm₁₂` are evaluated on `σ` by definition
  have e : (formModSequence J P' Λ).f.hom.app (op V)
        ((formModSequenceMap J Λ hP).τ₁.hom.app (op V) σ) =
      (formModPresheafInclusion J (fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) hP).app
        (op V) ((formModSequence J P Λ).f.hom.app (op V) σ) :=
    congr($((formModSequenceMap J Λ hP).comm₁₂).hom.app (op V) σ)
  rw [e]
  exact formModPresheafInclusion_app_apply hP _ y

/-- A section of the sheaf {lean}`Λ` of the sequence for {lean}`P'` is a family of classes of local
one-forms satisfying {lean}`P`, when every local one-form satisfying {lean}`P'` with values in
{lean}`Λ` satisfies {lean}`P` locally. -/
private theorem val_formModSequence_f_app_mem_formModSections
    (h : ∀ (γ : SmoothForm J B ℝ 1) (b : B), (∀ᶠ y in 𝓝 b, γ ∈ P' y) →
      (∀ᶠ y in 𝓝 b, SmoothForm.degreeOneEquiv γ y ∈ Λ y) → ∀ᶠ y in 𝓝 b, γ ∈ P y)
    {V : Opens (TopCat.of B)} (σ' : (formModSequence J P' Λ).X₁.obj.obj (op V)) :
    formModPresheaf.val ((formModSequence J P' Λ).f.hom.app (op V) σ') ∈
      formModSections J P ⊥ (V : Set B) := by
  refine mem_formModSections_iff.2 fun b ↦ ?_
  obtain ⟨γ, hγP, hγ⟩ := formModPresheaf.exists_eventually_sectionRep_eq
    ((formModSequence J P' Λ).f.hom.app (op V) σ') b.property
  have hΛγ : ∀ᶠ z in 𝓝 (b : B), SmoothForm.degreeOneEquiv γ z ∈ Λ z := by
    filter_upwards [hγ, V.isOpen.mem_nhds b.property] with z hz hzV
    exact hz ▸ sectionRep_formModSequence_f_app_mem J P' Λ σ' hzV
  refine ⟨γ, h γ b hγP hΛγ, ?_⟩
  rw [nhds_subtype, eventually_comap]
  filter_upwards [hγ] with z hz z' hz'
  subst hz'
  exact (formModPresheaf.sectionRep_eq_iff z'.property).1 hz

/-- *When the weaker condition adds no local one-forms with values in {lean}`Λ`, the sheaves
{lean}`Λ` agree.* If every local one-form satisfying {lean}`P'` near a point with values in
{lean}`Λ` near that point satisfies {lean}`P` near it, the first component of
{name}`TauCeti.formModSequenceMap`, the morphism of the sheaves {lean}`Λ` induced by the inclusion
$`P/0 \longrightarrow P'/0`, is an isomorphism. For a closed lattice family {lean}`Λ`, a local
one-form with values in {lean}`Λ` is closed, so the sequences
$`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0` and
$`0 \to \Lambda \to \Omega^1 \to \Omega^1/\Lambda \to 0` have the same sheaf {lean}`Λ`. -/
theorem isIso_formModSequenceMap_τ₁ (hP : ∀ b, P b ≤ P' b)
    (h : ∀ (γ : SmoothForm J B ℝ 1) (b : B), (∀ᶠ y in 𝓝 b, γ ∈ P' y) →
      (∀ᶠ y in 𝓝 b, SmoothForm.degreeOneEquiv γ y ∈ Λ y) → ∀ᶠ y in 𝓝 b, γ ∈ P y) :
    IsIso (formModSequenceMap J Λ hP).τ₁ := by
  -- On sections, the sheaves `Λ` embed into the local one-forms.
  have hf (Q : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)) (V : Opens (TopCat.of B)) :
      Function.Injective ((formModSequence J Q Λ).f.hom.app (op V)) := by
    have : Mono (formModSequence J Q Λ).f.hom := (sheafToPresheaf _ _).map_mono _
    exact (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this (op V))
  have : IsIso ((sheafToPresheaf _ _).map (formModSequenceMap J Λ hP).τ₁) := by
    rw [ObjectProperty.ι_map]
    refine (NatTrans.isIso_iff_isIso_app _).2 fun V ↦ ?_
    obtain ⟨V⟩ := V
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun σ₁ σ₂ hσ ↦ hf _ V (formModPresheaf.ext fun y ↦ ?_), fun σ' ↦ ?_⟩
    · rw [← val_formModSequence_f_app_formModSequenceMap_τ₁_app J Λ hP σ₁ y,
        ← val_formModSequence_f_app_formModSequenceMap_τ₁_app J Λ hP σ₂ y]
      exact congrArg (fun σ ↦ formModPresheaf.val ((formModSequence J P' Λ).f.hom.app (op V) σ)
        y) hσ
    -- A local one-form `τ'` satisfying `P'` with values in `Λ` is a local one-form `τ` satisfying
    -- `P`, with the same classes.
    set τ' := (formModSequence J P' Λ).f.hom.app (op V) σ'
    have hmem := val_formModSequence_f_app_mem_formModSections J Λ h σ'
    set τ := formModPresheaf.mk (V := V) _ hmem
    have hτ (y : B) (hy : y ∈ V) :
        formModPresheaf.sectionRep τ y = formModPresheaf.sectionRep τ' y :=
      (formModPresheaf.sectionRep_eq_iff hy).2
        ((formModPresheaf.val_mk _ _ _).trans ((formModPresheaf.sectionRep_eq_iff hy).1 rfl))
    obtain ⟨σ, hσ⟩ := (mem_range_formModSequence_f_app_iff J P Λ τ).2
      fun y hy ↦ hτ y hy ▸ sectionRep_formModSequence_f_app_mem J P' Λ σ' hy
    refine ⟨σ, hf _ V (formModPresheaf.ext fun y ↦ ?_)⟩
    rw [val_formModSequence_f_app_formModSequenceMap_τ₁_app, hσ]
    exact formModPresheaf.val_mk _ _ _
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

end Sequence

end TauCeti
