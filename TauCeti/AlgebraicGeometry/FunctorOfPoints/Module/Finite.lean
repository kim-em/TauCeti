/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Affine

/-!
# Finitely generated and finitely presented modules over a functor

A module `M` over a presheaf `F` on the algebraic affine site is *of finite type*
(`TauCeti.FunctorOfPoints.Module.IsFiniteType`) if its value `M_x` at every point `x ∈ F(A)` is a
finitely generated `A`-module, and *finitely presented*
(`TauCeti.FunctorOfPoints.Module.IsFinitePresentation`) if every `M_x` is a finitely presented
`A`-module. These are local finiteness conditions on `F`: they do not assert generation by
finitely many global sections.

Both conditions are stable under base change along algebra maps, since the base change
isomorphisms identify `M_{F(φ) x}` with `B ⊗_A M_x`, and under pullback along natural
transformations. Over a corepresentable functor `h_B` they are finite generation and finite
presentation of the value at the universal point, that is, of the corresponding `B`-module.
Finite presentation implies finite type, and a module of finite type with projective values is
finitely presented. Finite type passes to quotients and to extensions in pointwise exact
sequences, and cokernels of morphisms from a module of finite type to a finitely presented module
are finitely presented, all checked pointwise.

## Main declarations

* `TauCeti.FunctorOfPoints.Module.IsFiniteType`,
  `TauCeti.FunctorOfPoints.Module.IsFinitePresentation`.
* `TauCeti.FunctorOfPoints.Module.finite_obj_map`,
  `TauCeti.FunctorOfPoints.Module.finitePresentation_obj_map`: finiteness of `M_x` passes to
  `M_{F(φ) x}`.
* `TauCeti.FunctorOfPoints.Module.IsFiniteType.isFinitePresentation_of_projective`: finite type
  with projective values implies finite presentation.
* `TauCeti.FunctorOfPoints.Module.IsFiniteType.pullback`,
  `TauCeti.FunctorOfPoints.Module.IsFinitePresentation.pullback`: stability under pullback.
* `TauCeti.FunctorOfPoints.Module.isFiniteType_iff_universal`,
  `TauCeti.FunctorOfPoints.Module.isFinitePresentation_iff_universal`: over `h_B`, the conditions
  hold iff they hold at the universal point.
* `TauCeti.FunctorOfPoints.Module.isFiniteType_ofModuleCat_iff`,
  `TauCeti.FunctorOfPoints.Module.isFinitePresentation_ofModuleCat_iff`: the module over `h_B`
  attached to a `B`-module `N` satisfies them iff `N` is finite, respectively finitely presented.
* `TauCeti.FunctorOfPoints.Module.IsFiniteType.of_surjective`,
  `TauCeti.FunctorOfPoints.Module.IsFiniteType.of_exact`,
  `TauCeti.FunctorOfPoints.Module.IsFinitePresentation.of_exact`: quotients, extensions and
  cokernels, for pointwise surjective and pointwise exact morphisms.

## References

* [Stacks Project, Tag 00EO](https://stacks.math.columbia.edu/tag/00EO)
* [Stacks Project, Tag 0519](https://stacks.math.columbia.edu/tag/0519)
-/

public section

universe u

open CategoryTheory Opposite

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- A module over `F` is of finite type if its value at every point is a finitely generated
module. -/
def IsFiniteType (M : Module F) : Prop :=
  ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), _root_.Module.Finite A (M.obj x)

/-- A module over `F` is finitely presented if its value at every point is a finitely presented
module. -/
def IsFinitePresentation (M : Module F) : Prop :=
  ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), _root_.Module.FinitePresentation A (M.obj x)

lemma IsFiniteType.finite {M : Module F} (hM : M.IsFiniteType) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : _root_.Module.Finite A (M.obj x) :=
  hM x

lemma IsFiniteType.of_finite {M : Module F}
    (h : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), _root_.Module.Finite A (M.obj x)) :
    M.IsFiniteType :=
  h

lemma IsFinitePresentation.finitePresentation {M : Module F} (hM : M.IsFinitePresentation)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    _root_.Module.FinitePresentation A (M.obj x) :=
  hM x

lemma IsFinitePresentation.of_finitePresentation {M : Module F}
    (h : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))),
      _root_.Module.FinitePresentation A (M.obj x)) :
    M.IsFinitePresentation :=
  h

section baseChange

variable (M : Module F) {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A)))

/-- Finite generation of the value of a module at a point passes to its base change. -/
lemma finite_obj_map [_root_.Module.Finite A (M.obj x)] :
    _root_.Module.Finite B (M.obj (F.map φ.op.op x)) :=
  _root_.Module.Finite.equiv (M.baseChange φ x).toLinearEquiv

/-- Finite presentation of the value of a module at a point passes to its base change. -/
lemma finitePresentation_obj_map [_root_.Module.FinitePresentation A (M.obj x)] :
    _root_.Module.FinitePresentation B (M.obj (F.map φ.op.op x)) :=
  letI := (φ.hom : A →+* B).toAlgebra
  have : _root_.Module.FinitePresentation B
      ((ModuleCat.extendScalars (φ.hom : A →+* B)).obj (M.obj x)) :=
    inferInstanceAs (_root_.Module.FinitePresentation B (TensorProduct A B (M.obj x)))
  _root_.Module.FinitePresentation.of_equiv (M.baseChange φ x).toLinearEquiv

end baseChange

/-- A finitely presented module is of finite type. -/
lemma IsFinitePresentation.isFiniteType {M : Module F} (hM : M.IsFinitePresentation) :
    M.IsFiniteType :=
  fun _ x ↦ have := hM x; inferInstance

/-- A module of finite type whose values are projective is finitely presented. -/
lemma IsFiniteType.isFinitePresentation_of_projective {M : Module F} (hM : M.IsFiniteType)
    (hP : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), _root_.Module.Projective A (M.obj x)) :
    M.IsFinitePresentation :=
  fun _ x ↦ have := hM x; have := hP x; _root_.Module.finitePresentation_of_projective _ _

/-- Pullback preserves modules of finite type. -/
lemma IsFiniteType.pullback {M : Module G} (hM : M.IsFiniteType) (α : F ⟶ G) :
    ((Module.pullback α).obj M).IsFiniteType :=
  fun _ x ↦ hM (α.app _ x)

/-- Pullback preserves finitely presented modules. -/
lemma IsFinitePresentation.pullback {M : Module G} (hM : M.IsFinitePresentation) (α : F ⟶ G) :
    ((Module.pullback α).obj M).IsFinitePresentation :=
  fun _ x ↦ hM (α.app _ x)

section affine

variable {B : CommAlgCat.{u} R}

/-- A module over `h_B` is of finite type iff its value at the universal point is a finitely
generated `B`-module. -/
lemma isFiniteType_iff_universal (M : Module (yoneda.obj (op B))) :
    M.IsFiniteType ↔ _root_.Module.Finite B (M.obj (𝟙 (op B))) :=
  ⟨fun h ↦ h _, fun _ _ x ↦ M.finite_obj_map x.unop (𝟙 (op B))⟩

/-- A module over `h_B` is finitely presented iff its value at the universal point is a finitely
presented `B`-module. -/
lemma isFinitePresentation_iff_universal (M : Module (yoneda.obj (op B))) :
    M.IsFinitePresentation ↔ _root_.Module.FinitePresentation B (M.obj (𝟙 (op B))) :=
  ⟨fun h ↦ h _, fun _ _ x ↦ M.finitePresentation_obj_map x.unop (𝟙 (op B))⟩

/-- The module over `h_B` attached to a `B`-module `N` is of finite type iff `N` is finitely
generated. -/
lemma isFiniteType_ofModuleCat_iff (N : ModuleCat.{u} B) :
    (ofModuleCat B N).IsFiniteType ↔ _root_.Module.Finite B N :=
  have e : (ofModuleCat B N).obj (𝟙 (op B)) ≃ₗ[B] N :=
    ((moduleCorepresentableEquiv B).counitIso.app N).toLinearEquiv
  (isFiniteType_iff_universal _).trans
    ⟨fun _ ↦ _root_.Module.Finite.equiv e, fun _ ↦ _root_.Module.Finite.equiv e.symm⟩

/-- The module over `h_B` attached to a `B`-module `N` is finitely presented iff `N` is finitely
presented. -/
lemma isFinitePresentation_ofModuleCat_iff (N : ModuleCat.{u} B) :
    (ofModuleCat B N).IsFinitePresentation ↔ _root_.Module.FinitePresentation B N :=
  have e : (ofModuleCat B N).obj (𝟙 (op B)) ≃ₗ[B] N :=
    ((moduleCorepresentableEquiv B).counitIso.app N).toLinearEquiv
  (isFinitePresentation_iff_universal _).trans
    ⟨fun _ ↦ _root_.Module.FinitePresentation.of_equiv e,
      fun _ ↦ _root_.Module.FinitePresentation.of_equiv e.symm⟩

end affine

section exact

variable {M N P : Module F}

/-- A module receiving a pointwise surjective morphism from a module of finite type is of finite
type. -/
lemma IsFiniteType.of_surjective (hM : M.IsFiniteType) (f : M ⟶ N)
    (hf : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), Function.Surjective (f.app x)) :
    N.IsFiniteType :=
  fun _ x ↦ have := hM x; _root_.Module.Finite.of_surjective (f.app x).hom (hf x)

/-- In a pointwise exact sequence `M → N → P → 0`, if `M` and `P` are of finite type then so is
`N`. -/
lemma IsFiniteType.of_exact (hM : M.IsFiniteType) (hP : P.IsFiniteType) (f : M ⟶ N) (g : N ⟶ P)
    (hfg : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), Function.Exact (f.app x) (g.app x))
    (hg : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), Function.Surjective (g.app x)) :
    N.IsFiniteType :=
  fun _ x ↦ have := hM x; have := hP x; _root_.Module.Finite.of_exact (hfg x) (hg x)

/-- In a pointwise exact sequence `M → N → P → 0` with `M` of finite type and `N` finitely
presented, `P` is finitely presented: the cokernel of a morphism from a module of finite type to
a finitely presented module is finitely presented. -/
lemma IsFinitePresentation.of_exact (hM : M.IsFiniteType) (hN : N.IsFinitePresentation)
    (f : M ⟶ N) (g : N ⟶ P)
    (hfg : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), Function.Exact (f.app x) (g.app x))
    (hg : ∀ ⦃A : CommAlgCat.{u} R⦄ (x : F.obj (op (op A))), Function.Surjective (g.app x)) :
    P.IsFinitePresentation := by
  intro A x
  have := hM x
  have := hN x
  refine _root_.Module.finitePresentation_of_surjective (g.app x).hom (hg x) ?_
  rw [LinearMap.exact_iff.mp (hfg x), LinearMap.range_eq_map]
  exact _root_.Module.Finite.fg_top.map _

end exact

end Module

end TauCeti.FunctorOfPoints
