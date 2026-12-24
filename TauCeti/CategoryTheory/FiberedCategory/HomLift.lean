/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Opposites
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifts with fixed endpoints, composite projections, and opposite duality

When a morphism $`f` of the base already has the source $`p(a)` and target $`p(b)`, a morphism
$`\varphi : a \longrightarrow b` lifts $`f` through $`p` exactly when $`p(\varphi) = f`. For
arbitrary endpoints, $`\varphi` lifts $`f` exactly when $`p(\varphi)` and $`f` are the same arrow of
the base, and a morphism into the target of a lift $`\varphi` of $`f` lifts a composite $`g \gg f`
exactly when its image is $`g \gg p(\varphi)`.

Lifts through a composite projection are lifts of the image through the second functor
({forward (full := CategoryTheory.Functor.isHomLift_precomp_iff)}`isHomLift_precomp_iff`).
Postcomposing the projection preserves lifts
({forward (full := CategoryTheory.Functor.IsHomLift.map_comp)}`IsHomLift.map_comp`) and reflects
them when the second functor is faithful and injective on objects
({forward (full := CategoryTheory.Functor.isHomLift_comp_iff)}`isHomLift_comp_iff`).

For opposite functors, $`\varphi` lifts $`f` through $`p` iff $`\varphi^{\mathrm{op}}` lifts
$`f^{\mathrm{op}}` through $`p^{\mathrm{op}}`
({forward (full := CategoryTheory.IsHomLift.op)}`IsHomLift.op`,
{forward (full := CategoryTheory.IsHomLift.of_op)}`IsHomLift.of_op`,
{forward (full := CategoryTheory.IsHomLift.op_iff)}`IsHomLift.op_iff`), and dually
$`\operatorname{unop}(\varphi)` lifts $`\operatorname{unop}(f)` through $`p` iff $`\varphi` lifts
$`f` through $`p^{\mathrm{op}}` ({forward (full := CategoryTheory.IsHomLift.unop)}`IsHomLift.unop`,
{forward (full := CategoryTheory.IsHomLift.of_unop)}`IsHomLift.of_unop`,
{forward (full := CategoryTheory.IsHomLift.unop_iff)}`IsHomLift.unop_iff`).

For a strictly commuting square $`w : F \ggg q = p \ggg f`, $`F` carries $`p`-lifts of $`u` to
$`q`-lifts of $`f(u)`
({forward (full := CategoryTheory.IsHomLift.map_of_comp_eq)}`IsHomLift.map_of_comp_eq`,
{forward (full := CategoryTheory.IsHomLift.map_lift_id_of_comp_eq)}`IsHomLift.map_lift_id_of_comp_eq`),
and when $`f` is faithful it reflects lifts along known endpoint equalities
({forward (full := CategoryTheory.IsHomLift.of_map_of_comp_eq)}`IsHomLift.of_map_of_comp_eq`).
Additional helpers transport lifts along equal objects in a natural transformation
({forward (full := CategoryTheory.IsHomLift.of_app_eq)}`IsHomLift.of_app_eq`) and across
{name (full := CategoryTheory.Equivalence.changeFunctor)}`Equivalence.changeFunctor`
({forward (full := CategoryTheory.IsHomLift.changeFunctor_unit)}`IsHomLift.changeFunctor_unit`,
{forward (full := CategoryTheory.IsHomLift.changeFunctor_counit)}`IsHomLift.changeFunctor_counit`).
-/

public section

namespace CategoryTheory.Functor

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒳] [Category* 𝒮] {p : 𝒳 ⥤ 𝒮}

/-- A morphism $`\varphi : a \longrightarrow b` lifts a morphism {lean}`f : p.obj a ⟶ p.obj b`
exactly when {lean}`p.map φ = f`. -/
lemma isHomLift_iff_map_eq {a b : 𝒳} {f : p.obj a ⟶ p.obj b} {φ : a ⟶ b} :
    p.IsHomLift f φ ↔ p.map φ = f :=
  ⟨fun _ ↦ (IsHomLift.eq_of_isHomLift p f φ).symm, fun h ↦ h ▸ IsHomLift.map φ⟩

/-- A morphism $`\varphi : a \longrightarrow b` lifts a morphism $`f : R \longrightarrow S` exactly
when {lean}`p.map φ` and {lean}`f` are equal as arrows of the base. -/
lemma isHomLift_iff_arrow_mk_eq {R S : 𝒮} {a b : 𝒳} {f : R ⟶ S} {φ : a ⟶ b} :
    p.IsHomLift f φ ↔ Arrow.mk (p.map φ) = Arrow.mk f := by
  rw [Arrow.mk_eq_mk_iff]
  exact ⟨fun _ ↦ ⟨IsHomLift.domain_eq p f φ, IsHomLift.codomain_eq p f φ, IsHomLift.fac' p f φ⟩,
    fun ⟨ha, hb, h⟩ ↦ IsHomLift.of_fac' (p := p) f φ ha hb h⟩

/-- If $`\varphi : b \longrightarrow c` lies over {lean}`f : p.obj b ⟶ S`, then a morphism
$`\psi : a \longrightarrow c` lies over $`g \gg f` exactly when {lean}`p.map ψ = g ≫ p.map φ`. -/
lemma isHomLift_comp_iff_map_eq {a b c : 𝒳} {S : 𝒮} {f : p.obj b ⟶ S} {φ : b ⟶ c}
    (hφ : p.IsHomLift f φ) {g : p.obj a ⟶ p.obj b} {ψ : a ⟶ c} :
    p.IsHomLift (g ≫ f) ψ ↔ p.map ψ = g ≫ p.map φ := by
  obtain rfl := IsHomLift.codomain_eq p f φ
  obtain rfl := IsHomLift.eq_of_isHomLift p f φ
  exact isHomLift_iff_map_eq

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Lifting through a composite projection is lifting the image through the second functor. -/
@[simp]
lemma isHomLift_precomp_iff (p : D ⥤ E) (F : C ⥤ D) {R S : E} {a b : C}
    (f : R ⟶ S) (φ : a ⟶ b) :
    (F ⋙ p).IsHomLift f φ ↔ p.IsHomLift f (F.map φ) := by
  rw [isHomLift_iff_arrow_mk_eq, isHomLift_iff_arrow_mk_eq]
  rfl

/-- Postcomposing the projection sends a lift of {lean}`f` to a lift of its image. -/
instance IsHomLift.map_comp (p : C ⥤ D) (F : D ⥤ E) {R S : D} {a b : C}
    (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] :
    (p ⋙ F).IsHomLift (F.map f) φ := by
  subst_hom_lift p f φ
  exact IsHomLift.map φ

/-- A faithful functor injective on objects reflects lifts after postcomposition. -/
lemma isHomLift_comp_iff (p : C ⥤ D) (F : D ⥤ E) [F.Faithful]
    (hF : Function.Injective F.obj) {R S : D} {a b : C} (f : R ⟶ S) (φ : a ⟶ b) :
    (p ⋙ F).IsHomLift (F.map f) φ ↔ p.IsHomLift f φ := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  have ha := hF (IsHomLift.domain_eq (p ⋙ F) (F.map f) φ)
  have hb := hF (IsHomLift.codomain_eq (p ⋙ F) (F.map f) φ)
  subst R S
  apply isHomLift_iff_map_eq.mpr
  exact F.map_injective ((isHomLift_iff_map_eq (p := p ⋙ F)).mp h)

end CategoryTheory.Functor

open Opposite

namespace CategoryTheory

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] {p : 𝒳 ⥤ 𝒮}

namespace IsHomLift

/-- If {lean}`φ` lifts {lean}`f` through {lean}`p`, then {lean}`φ.op` lifts {lean}`f.op` through
{lean}`p.op`. -/
instance op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] :
    p.op.IsHomLift f.op φ.op := by
  subst_hom_lift p f φ
  exact IsHomLift.map (p := p.op) φ.op

/-- If {lean}`φ.op` lifts {lean}`f.op` through {lean}`p.op`, then {lean}`φ` lifts {lean}`f` through
{lean}`p`. -/
lemma of_op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.op.IsHomLift f.op φ.op] :
    p.IsHomLift f φ := by
  refine of_fac p f φ (congrArg unop (codomain_eq p.op f.op φ.op))
    (congrArg unop (domain_eq p.op f.op φ.op)) ?_
  have h := congrArg Quiver.Hom.unop (fac p.op f.op φ.op)
  simpa [Functor.op_map] using h

/-- A morphism {lean}`φ.op` lifts {lean}`f.op` through {lean}`p.op` iff {lean}`φ` lifts {lean}`f`
through {lean}`p`. -/
@[simp]
lemma op_iff {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsHomLift f.op φ.op ↔ p.IsHomLift f φ :=
  ⟨fun _ => of_op f φ, fun _ => inferInstance⟩

/-- If {lean}`φ` lifts {lean}`f` through {lean}`p.op`, then {lean}`φ.unop` lifts {lean}`f.unop`
through {lean}`p`. -/
instance unop {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) [p.op.IsHomLift f φ] :
    p.IsHomLift f.unop φ.unop := by
  have : p.op.IsHomLift f.unop.op φ.unop.op := ‹p.op.IsHomLift f φ›
  exact of_op f.unop φ.unop

/-- If {lean}`φ.unop` lifts {lean}`f.unop` through {lean}`p`, then {lean}`φ` lifts {lean}`f` through
{lean}`p.op`. -/
lemma of_unop {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f.unop φ.unop] :
    p.op.IsHomLift f φ :=
  IsHomLift.op f.unop φ.unop

/-- A morphism {lean}`φ.unop` lifts {lean}`f.unop` through {lean}`p` iff {lean}`φ` lifts {lean}`f`
through {lean}`p.op`. -/
@[simp]
lemma unop_iff {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsHomLift f.unop φ.unop ↔ p.op.IsHomLift f φ :=
  ⟨fun _ => of_unop f φ, fun _ => inferInstance⟩

section SquareLifts

variable {𝒯 𝒴 : Type*} [Category* 𝒯] [Category* 𝒴] {q : 𝒴 ⥤ 𝒯}

/-- A commuting square {lean}`w : F ⋙ q = p ⋙ f` carries a {lean}`p`-lift of {lean}`u` to a
{lean}`q`-lift of {lean}`f.map u`. -/
lemma map_of_comp_eq {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] : q.IsHomLift (f.map u) (F.map φ) := by
  subst_hom_lift p u φ
  refine IsHomLift.of_commsq q (f.map (p.map φ)) (F.map φ) (Functor.congr_obj w _)
    (Functor.congr_obj w _) ?_
  simpa using (eqToIso w).hom.naturality φ

/-- A commuting square {lean}`w : F ⋙ q = p ⋙ f` sends vertical morphisms over {lean}`S` to vertical
morphisms over {lean}`f.obj S`. -/
lemma map_lift_id_of_comp_eq {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) {S : 𝒮} {a b : 𝒳}
    (φ : a ⟶ b) [p.IsHomLift (𝟙 S) φ] : q.IsHomLift (𝟙 (f.obj S)) (F.map φ) := by
  simpa using map_of_comp_eq w (𝟙 S) φ

/-- When {lean}`f` is faithful, a commuting square {lean}`w : F ⋙ q = p ⋙ f` reflects
{name (full := CategoryTheory.Functor.IsHomLift)}`IsHomLift` along known endpoint equalities. -/
lemma of_map_of_comp_eq {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} [f.Faithful] (w : F ⋙ q = p ⋙ f)
    {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) (ha : p.obj a = R) (hb : p.obj b = S)
    [q.IsHomLift (f.map u) (F.map φ)] : p.IsHomLift u φ := by
  subst ha hb
  have : q.IsHomLift (f.map (p.map φ)) (F.map φ) := map_of_comp_eq w (p.map φ) φ
  have hmap : f.map (p.map φ) = f.map u :=
    (IsHomLift.fac q (f.map (p.map φ)) (F.map φ)).trans
      (IsHomLift.fac q (f.map u) (F.map φ)).symm
  exact (f.map_injective hmap) ▸ IsHomLift.map (p := p) φ

end SquareLifts

/-- Transport {lean}`p.IsHomLift (α.app A) φ` along an equality $`A = B`. -/
lemma of_app_eq {C : Type*} [Category* C] {F G : C ⥤ 𝒮} (α : F ⟶ G) {A B : C} {a b : 𝒳}
    {φ : a ⟶ b} (h : A = B) (hφ : p.IsHomLift (α.app A) φ) : p.IsHomLift (α.app B) φ := by
  subst h
  exact hφ

section ChangeFunctor

omit p

/-- Transport a lift of a morphism along the unit component of an equivalence when replacing its
forward functor by an equal one via {name}`Equivalence.changeFunctor`. -/
lemma changeFunctor_unit {𝒴 : Type*} [Category* 𝒴] {p : 𝒳 ⥤ 𝒮} (e : 𝒳 ≌ 𝒴) {G : 𝒳 ⥤ 𝒴}
    (h : e.functor = G) {R S : 𝒮} (u : R ⟶ S) (x : 𝒳) (hu : p.IsHomLift u (e.unit.app x)) :
    p.IsHomLift u ((e.changeFunctor (eqToIso h)).unit.app x) := by
  subst h
  simpa using hu

/-- Transport a lift of a morphism along the counit component of an equivalence when replacing its
forward functor by an equal one via {name}`Equivalence.changeFunctor`. -/
lemma changeFunctor_counit {𝒯 𝒴 : Type*} [Category* 𝒯] [Category* 𝒴] {q : 𝒴 ⥤ 𝒯}
    (e : 𝒳 ≌ 𝒴) {G : 𝒳 ⥤ 𝒴} (h : e.functor = G) {R S : 𝒯} (u : R ⟶ S) (y : 𝒴)
    (hc : q.IsHomLift u (e.counit.app y)) :
    q.IsHomLift u ((e.changeFunctor (eqToIso h)).counit.app y) := by
  subst h
  simpa using hc

end ChangeFunctor

end IsHomLift

end CategoryTheory
