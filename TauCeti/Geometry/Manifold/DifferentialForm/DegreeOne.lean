/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import scripts.DocRoles

set_option doc.verso true

/-!
# Degree-one forms as sections of the bundle of fibrewise linear maps

A degree-one form with values in a vector bundle $`V` assigns to each point an alternating map of
one tangent vector. Mathlib's {name}`ContinuousAlternatingMap.ofSubsingleton` identifies these with
continuous linear maps from the tangent space {name}`TangentSpace` $`I` $`x` to $`V(x)`, which are
the fibres of the smooth bundle of fibrewise linear maps. This file shows that the identification
preserves regularity, and packages it as a linear equivalence between smooth $`V`-valued one-forms
and smooth sections of that bundle.

For the trivial bundle $`V`, that is {name}`Bundle.Trivial` over $`M` with fibre $`\mathbb{R}` the
bundle of fibrewise linear maps is the cotangent bundle
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic")}`TauCeti.CotangentBundle`
of $`I` and $`M`, so smooth real one-forms are exactly smooth sections of the cotangent bundle.
This is the comparison used to treat a covector field, such as the tautological one-form of a
cotangent bundle, as a differential form to which the exterior derivative applies.

## Main declarations

* {forward}`TauCeti.mdifferentiableAt_ofSubsingleton_iff`: a family of linear maps is differentiable
  at a point as a section of the linear-map bundle exactly when its degree-one form is.
* {forward}`TauCeti.contMDiffAt_ofSubsingleton_iff`,
  {forward}`TauCeti.isSmoothBundleForm_ofSubsingleton_iff`: a family of linear maps has $`C^n` graph
  in the linear-map bundle, at a point or everywhere, exactly when the corresponding degree-one form
  does. More generally, a family of linear maps along a map $`b : N \to M` is $`C^n` exactly when
  its family of degree-one forms is
  ({forward}`TauCeti.contMDiffAt_sectionAlong_ofSubsingleton_iff`).
* {forward}`TauCeti.RoughForm.contMDiffAt_evalL_iff`: the covectors of a real one-form are $`C^n` at
  a point as a section of the cotangent bundle exactly when the form is.
* {forward}`TauCeti.SmoothBundleForm.degreeOneEquiv`: the linear equivalence between smooth
  degree-one forms and smooth sections of the bundle of fibrewise linear maps.
* {forward}`TauCeti.SmoothBundleForm.tangentIdentity`: the tangent-valued one-form sending a tangent
  vector to itself.
* {forward}`TauCeti.isSmoothForm_ofSubsingleton_iff`, {forward}`TauCeti.SmoothForm.degreeOneEquiv`:
  the same statements for fixed-coefficient forms. For $`F = \mathbb{R}` the bundle of fibrewise
  linear maps is
  {name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic")}`TauCeti.CotangentBundle`
  of $`I` and $`M`, so these identify smooth real one-forms with smooth sections of the cotangent
  bundle.
* {forward}`TauCeti.SmoothForm.contMDiffAt_apply_vectorField`,
  {forward}`TauCeti.SmoothForm.contMDiff_apply_vectorField`: a smooth real one-form evaluated on a
  vector field that is $`C^n` at a point (resp. everywhere) is $`C^n` there.
  {forward}`TauCeti.SmoothForm.contMDiff_apply_vectorField_uncurry` is the same for a jointly $`C^n`
  parametrized family of vector fields, such as a time-dependent one.
* {forward}`TauCeti.SmoothForm.degreeOneEquiv_apply_inj`: a smooth one-form at $`x` is determined by
  its section at $`x`.
* {forward}`TauCeti.SmoothForm.tsupport_degreeOneEquiv`: a smooth one-form and its section have the
  same closed support.
* {forward}`TauCeti.SmoothForm.degreeOneEquiv_mpullback_apply`,
  {forward}`TauCeti.SmoothForm.degreeOneEquiv_mpullback`: the section of a pulled-back one-form
  evaluates a tangent vector through the differential of the map, so it is the original section
  composed with the differential.
* {forward}`TauCeti.isLocalFrameOn_degreeOneEquiv_iff`: real one-forms are a frame of the cotangent
  bundle on a set exactly when their values are a basis of every cotangent space over it.
* {forward}`ContMDiffAt.contMDiffAt_mextDeriv_ofFunction`: the differential of a function that is
  $`C^{n+1}` at a point is a $`C^n` degree-one form there, on a $`C^1` manifold.
* {forward}`TauCeti.SmoothForm.degreeOneEquiv_mextDerivₗ`: the section of the exterior derivative
  $`df` of a smooth function is its manifold derivative.
* {forward}`ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv_uncurry`,
  {forward}`ContMDiff.contMDiff_totalSpaceMk_mvfderiv_uncurry`: the differentials of a family of
  functions which is jointly $`C^{n+1}` at a point (resp. everywhere) are jointly $`C^n` there.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

section OnceDifferentiable

variable [IsManifold I 1 M]

/-- A bundle-valued one-form is differentiable exactly when the corresponding section
of the bundle of continuous linear maps is differentiable. -/
theorem mdifferentiableAt_ofSubsingleton_iff
    {α : (x : M) → TangentSpace I x →L[ℝ] V x} {x₀ : M} :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) (fun x ↦
        TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) x
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) (0 : Fin 1) (α x)))
        x₀ ↔
      MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (α x)) x₀ := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
    (ι := Fin 1) 0).toContinuousLinearEquiv
  rw [mdifferentiableAt_totalSpace_iff, mdifferentiableAt_hom_bundle]
  simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.inCoordinates_ofSubsingleton]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ L.mdifferentiableAt.comp x₀ h⟩
  exact (L.symm.mdifferentiableAt.comp x₀ h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [L])

/-- A family of fibrewise linear maps along a map $`b : N \to M` is $`C^n` at {lean}`m₀` as a
section of the bundle of linear maps {lean}`fun x : M ↦ TangentSpace I x →L[ℝ] V x` along {lean}`b`
exactly when the family of degree-one forms it defines is $`C^n` at {lean}`m₀` along {lean}`b`. -/
theorem contMDiffAt_sectionAlong_ofSubsingleton_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} {b : N → M}
    {α : (m : N) → TangentSpace I (b m) →L[ℝ] V (b m)} {m₀ : N} :
    ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) n (fun m ↦
        TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] V x) (b m)
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I (b m)) (V (b m)) (0 : Fin 1)
            (α m))) m₀ ↔
      ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun m ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] V x) (b m) (α m)) m₀ := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
    (ι := Fin 1) 0).toContinuousLinearEquiv
  rw [contMDiffAt_continuousAlternatingMap_bundle, contMDiffAt_hom_bundle]
  refine and_congr Iff.rfl ?_
  simp only [ContinuousAlternatingMap.inCoordinates_ofSubsingleton]
  refine ⟨fun h ↦ ?_, fun h ↦ L.contDiff.comp_contMDiffAt h⟩
  exact (L.symm.contDiff.comp_contMDiffAt h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [L])

/-- A family of fibrewise linear maps is $`C^n` at {lean}`x₀` as a section of the bundle of linear
maps {lean}`fun x : M ↦ TangentSpace I x →L[ℝ] V x` exactly when the degree-one form it defines is
$`C^n` at {lean}`x₀`. -/
theorem contMDiffAt_ofSubsingleton_iff {n : WithTop ℕ∞}
    {α : (x : M) → TangentSpace I x →L[ℝ] V x} {x₀ : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) n (fun x ↦
        TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) x
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) (0 : Fin 1) (α x)))
        x₀ ↔
      ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (α x))
        x₀ :=
  contMDiffAt_sectionAlong_ofSubsingleton_iff (b := id)

/-- The covectors {lean}`fun x ↦ RoughForm.evalL α x` of a real one-form {lean}`α` are $`C^n` at
{lean}`x₀` as a section of the cotangent bundle exactly when {lean}`α` is $`C^n` at {lean}`x₀`. -/
theorem RoughForm.contMDiffAt_evalL_iff {n : WithTop ℕ∞} {α : RoughForm I M ℝ 1} {x₀ : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (α.evalL x)) x₀ ↔
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) n
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (α x)) x₀ := by
  simpa using (contMDiffAt_ofSubsingleton_iff (V := Bundle.Trivial M ℝ) (n := n)
    (α := α.evalL) (x₀ := x₀)).symm

/-- A family of fibrewise linear maps is a $`C^n` section of the bundle of linear maps
{lean}`fun x : M ↦ TangentSpace I x →L[ℝ] V x` exactly when the degree-one form it defines is
$`C^n`. -/
theorem isSmoothBundleForm_ofSubsingleton_iff {n : WithTop ℕ∞}
    {α : (x : M) → TangentSpace I x →L[ℝ] V x} :
    IsSmoothBundleForm I F V n (fun x ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) (0 : Fin 1) (α x)) ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (α x)) := by
  rw [isSmoothBundleForm_def]
  exact forall_congr' fun _ ↦ contMDiffAt_ofSubsingleton_iff

namespace SmoothBundleForm

/-- Smooth {lean}`V`-valued degree-one forms are smooth sections of the bundle of fibrewise linear
maps {lean}`fun x : M ↦ TangentSpace I x →L[ℝ] V x`, through
{name}`ContinuousAlternatingMap.ofSubsingleton` on each fibre. -/
def degreeOneEquiv :
    SmoothBundleForm I F V 1 ≃ₗ[ℝ]
      ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] V x) where
  toFun φ :=
    ⟨fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) 0).symm (φ.val x),
      isSmoothBundleForm_ofSubsingleton_iff.mp (by simpa using mem_smoothBundleForms.mp φ.property)⟩
  invFun s :=
    ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V x) 0 (s x),
      mem_smoothBundleForms.mpr (isSmoothBundleForm_ofSubsingleton_iff.mpr s.contMDiff)⟩
  map_add' φ ψ := by
    ext x v
    simp
  map_smul' c φ := by
    ext x v
    simp
  left_inv φ := by
    apply Subtype.ext
    ext x v
    simp
  right_inv s := by
    ext x v
    simp

/-- The section of a smooth degree-one form evaluates a tangent vector as the form does. -/
@[simp]
theorem degreeOneEquiv_apply_apply (φ : SmoothBundleForm I F V 1) (x : M)
    (v : TangentSpace I x) :
    degreeOneEquiv φ x v = φ.val x (fun _ ↦ v) :=
  (rfl)

/-- The degree-one form of a smooth section evaluates a single tangent vector as the section
does. -/
@[simp]
theorem degreeOneEquiv_symm_apply_apply
    (s : ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] V x)) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    (degreeOneEquiv.symm s).val x v = s x (v 0) :=
  (rfl)

/-- The canonical tangent-valued one-form: the identity on every tangent fibre. -/
def tangentIdentity : SmoothBundleForm I E (TangentSpace I : M → Type _) 1 :=
  degreeOneEquiv.symm ⟨fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x), by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, (contMDiffAt_const (c := ContinuousLinearMap.id ℝ E)
      (n := ∞)).congr_of_eventuallyEq ?_⟩
    let e := FiberBundle.trivializationAt E (TangentSpace I : M → Type _) x
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E
      (TangentSpace I : M → Type _) x)] with y hy
    ext v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    exact e.continuousLinearMapAt_symmL hy v⟩

/-- The tangent identity one-form evaluates to its sole tangent-vector argument. -/
@[simp]
theorem tangentIdentity_apply (x : M) (v : Fin 1 → TangentSpace I x) :
    (tangentIdentity (I := I)).val x v = v 0 := by
  simp only [tangentIdentity, degreeOneEquiv_symm_apply_apply]
  rfl

end SmoothBundleForm

/-- A family of linear functionals {lean}`fun x : M ↦ TangentSpace I x →L[ℝ] F` is a $`C^n` section
of the bundle of linear maps exactly when the fixed-coefficient degree-one form it defines is
$`C^n`. For $`F = \mathbb{R}` the total space of this bundle is
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic")}`TauCeti.CotangentBundle`
of $`I` and $`M`. -/
theorem isSmoothForm_ofSubsingleton_iff {n : WithTop ℕ∞}
    {α : (x : M) → TangentSpace I x →L[ℝ] F} :
    IsSmoothForm I n (fun x ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1) (α x)) ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (α x)) := by
  rw [isSmoothForm_def, ← isSmoothBundleForm_def]
  exact isSmoothBundleForm_ofSubsingleton_iff

/-- The differential of a function that is $`C^{n+1}` at {lean}`x` is a $`C^n` section at {lean}`x`.
-/
theorem _root_.ContMDiffAt.contMDiffAt_mextDeriv_ofFunction {n : WithTop ℕ∞} {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) (n + 1) f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (mextDeriv (RoughForm.ofFunction I f) y))
      x := by
  simp only [mextDeriv_ofFunction]
  exact contMDiffAt_ofSubsingleton_iff.2 hf.contMDiffAt_totalSpaceMk_mvfderiv

end OnceDifferentiable

section OnceDifferentiable

variable [IsManifold I 1 M]

/-- *The differential of a family which is jointly $`C^{n+1}` at a point is jointly $`C^n` there.*
For a family of functions $`f : N \to M \to F` which is jointly $`C^{n+1}` at $`q \in N \times M`,
the differentials $`(p, x) \mapsto d(f p)_x` form a map into the bundle of linear maps
{lean}`fun x : M ↦ TangentSpace I x →L[ℝ] F`, lying over the projection $`N \times M \to M`, which
is $`C^n` at {lean}`q`. -/
theorem _root_.ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv_uncurry {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {n : WithTop ℕ∞} {f : N → M → F} {q : N × M}
    (hf : ContMDiffAt (J.prod I) 𝓘(ℝ, F) (n + 1) (Function.uncurry f) q) :
    ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun q : N × M ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] F) q.2 (mvfderiv I (f q.1) q.2)) q := by
  have hf' : ContMDiffAt ((J.prod I).prod I) 𝓘(ℝ, F) (n + 1) (fun p : (N × M) × M ↦ f p.1.1 p.2)
      (q, q.2) :=
    hf.comp (q, q.2) ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hd := ContMDiffAt.mfderiv (fun p : N × M ↦ f p.1) Prod.snd hf' contMDiffAt_snd le_rfl
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  -- In the trivial bundle and in the tangent bundle of the model space `F`, the coordinate
  -- changes are the identity, and `mvfderiv` is `mfderiv` read in `F`.
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- *The differential of a jointly $`C^{n+1}` family is jointly $`C^n`.* For a family of functions
$`f : N \to M \to F` which is jointly $`C^{n+1}` on $`N \times M`, the differentials
$`(p, x) \mapsto d(f p)_x` form a $`C^n` map into the bundle of linear maps
{lean}`fun x : M ↦ TangentSpace I x →L[ℝ] F`, lying over the projection $`N \times M \to M`. For
$`N = \mathbb{R}` this is the regularity in time and space of the differential of a time-dependent
function. -/
theorem _root_.ContMDiff.contMDiff_totalSpaceMk_mvfderiv_uncurry {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {n : WithTop ℕ∞} {f : N → M → F}
    (hf : ContMDiff (J.prod I) 𝓘(ℝ, F) (n + 1) (Function.uncurry f)) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun q : N × M ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] F) q.2 (mvfderiv I (f q.1) q.2)) :=
  fun q ↦ (hf q).contMDiffAt_totalSpaceMk_mvfderiv_uncurry

namespace SmoothForm

/-- Smooth {lean}`F`-valued one-forms are smooth sections of the bundle of linear maps
{lean}`fun x : M ↦ TangentSpace I x →L[ℝ] F`, through
{name}`ContinuousAlternatingMap.ofSubsingleton` on each fibre. For $`F = \mathbb{R}` these are the
smooth sections of
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic")}`TauCeti.CotangentBundle`
of $`I` and $`M`. This is {name}`SmoothBundleForm.degreeOneEquiv` for the trivial bundle
{lean}`Bundle.Trivial M F`. -/
def degreeOneEquiv :
    SmoothForm I M F 1 ≃ₗ[ℝ]
      ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] F) :=
  SmoothBundleForm.degreeOneEquiv (V := Bundle.Trivial M F)

/-- The section of a smooth one-form evaluates a tangent vector as the form does. -/
theorem degreeOneEquiv_apply_apply (φ : SmoothForm I M F 1) (x : M) (v : TangentSpace I x) :
    degreeOneEquiv φ x v = φ.val x (fun _ ↦ v) :=
  (rfl)

/-- The section of a smooth one-form evaluates a tangent vector {lean}`v` as the form evaluates the
one-element family {lean}`![v]`. -/
@[simp]
theorem degreeOneEquiv_apply_apply_vec (φ : SmoothForm I M F 1) (x : M) (v : TangentSpace I x) :
    degreeOneEquiv φ x v = φ.val x ![v] := by
  rw [degreeOneEquiv_apply_apply, Matrix.vec_single_eq_const]

/-- *A smooth real one-form evaluated on a vector field that is $`C^n` at {lean}`x` is $`C^n` at
{lean}`x`*, for $`n \le \infty`. -/
theorem contMDiffAt_apply_vectorField {n : WithTop ℕ∞} [ENat.LEInfty n] (φ : SmoothForm I M ℝ 1)
    {V : Π x : M, TangentSpace I x} {x : M} (hV : ContMDiffAt I I.tangent n (T% V) x) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ φ.val y ![V y]) x := by
  have hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (degreeOneEquiv φ y)) x :=
    ((degreeOneEquiv φ).contMDiff x).of_le ENat.LEInfty.out
  simpa using hφ.clm_bundle_apply_scalar hV

/-- *A smooth real one-form evaluated on a $`C^n` vector field is a $`C^n` function*, for
$`n \le \infty`. -/
theorem contMDiff_apply_vectorField {n : WithTop ℕ∞} [ENat.LEInfty n] (φ : SmoothForm I M ℝ 1)
    {V : Π x : M, TangentSpace I x} (hV : ContMDiff I I.tangent n (T% V)) :
    ContMDiff I 𝓘(ℝ) n fun x ↦ φ.val x ![V x] := fun x ↦
  φ.contMDiffAt_apply_vectorField (hV x)

/-- A family of smooth one-forms $`\alpha m`, evaluated along a map $`b : N \to M`, is $`C^n` at
{lean}`m₀` as a section of the bundle of linear maps exactly when it is $`C^n` as a section of the
bundle of alternating maps. -/
theorem contMDiffAt_sectionAlong_degreeOneEquiv_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} {b : N → M} {α : N → SmoothForm I M F 1} {m₀ : N} :
    ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun m ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] F) (b m) (degreeOneEquiv (α m) (b m))) m₀ ↔
      ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) n (fun m ↦
        TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M F x) (b m)
          ((α m).val (b m))) m₀ := by
  rw [← contMDiffAt_sectionAlong_ofSubsingleton_iff (V := Trivial M F)]
  refine Iff.of_eq (congrArg (ContMDiffAt _ _ _ · m₀) (funext fun m ↦ ?_))
  refine congrArg (TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) (b m)) ?_
  ext u
  have hu : u = ![u 0] := by
    ext i
    fin_cases i
    rfl
  conv_rhs => rw [hu]
  simp

/-- The values of a smooth one-form along a smooth map form a smooth section of the bundle of
linear maps along that map. -/
theorem contMDiff_degreeOneEquiv_comp {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {b : N → M} (α : SmoothForm I M F 1) (hb : ContMDiff J I ∞ b) :
    ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] F) (b y) (degreeOneEquiv α (b y))) :=
  fun y ↦ contMDiffAt_sectionAlong_degreeOneEquiv_iff.2 ((α.contMDiff.comp hb) y)

/-- *A smooth real one-form evaluated on a jointly $`C^n` family of vector fields is jointly
$`C^n`*, for $`n \le \infty`. For a family {lean}`V` of vector fields on {lean}`M` parametrized by a
manifold {lean}`N`, such as a time-dependent vector field, $`(m, x) \mapsto \varphi_x(V_m x)` is
$`C^n` on $`N \times M` when $`(m, x) \mapsto V_m x` is. -/
theorem contMDiff_apply_vectorField_uncurry {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} [ENat.LEInfty n] (φ : SmoothForm I M ℝ 1)
    {V : N → Π x : M, TangentSpace I x}
    (hV : ContMDiff (J.prod I) I.tangent n
      (fun p : N × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (J.prod I) 𝓘(ℝ) n (Function.uncurry fun m x ↦ φ.val x ![V m x]) := fun q ↦
  ((φ.contMDiff_degreeOneEquiv_comp contMDiff_snd q).of_le ENat.LEInfty.out
    |>.clm_bundle_apply_scalar (hV q)).congr_of_eventuallyEq
      (.of_forall fun p ↦ (degreeOneEquiv_apply_apply_vec φ p.2 _).symm)

/-- A smooth one-form sends the one-element family {lean}`![-v]` to minus its value on {lean}`![v]`.
-/
@[simp]
theorem apply_neg_vec (φ : SmoothForm I M F 1) (x : M) (v : TangentSpace I x) :
    φ.val x ![-v] = -φ.val x ![v] := by
  rw [← degreeOneEquiv_apply_apply_vec, map_neg, degreeOneEquiv_apply_apply_vec]

/-- The section of a smooth one-form, read as a linear map, evaluates a tangent vector {lean}`v` as
the form evaluates the one-element family {lean}`![v]`. -/
theorem degreeOneEquiv_coe_apply (φ : SmoothForm I M F 1) (x : M) (v : TangentSpace I x) :
    (degreeOneEquiv φ x : TangentSpace I x →ₗ[ℝ] F) v = φ.val x ![v] := by
  rw [ContinuousLinearMap.coe_coe, degreeOneEquiv_apply_apply_vec]

/-- The section of a difference of smooth one-forms at {lean}`x` is the difference of their sections
at {lean}`x`. (Not a simp lemma: {tactic}`simp` proves it through {name}`map_sub`.) -/
theorem degreeOneEquiv_sub_apply (φ ψ : SmoothForm I M F 1) (x : M) :
    degreeOneEquiv (φ - ψ) x = degreeOneEquiv φ x - degreeOneEquiv ψ x := by
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply]

/-- The sections of two smooth one-forms agree at {lean}`x` exactly when the forms agree at
{lean}`x`. -/
theorem degreeOneEquiv_apply_inj {φ ψ : SmoothForm I M F 1} {x : M} :
    degreeOneEquiv φ x = degreeOneEquiv ψ x ↔ φ.val x = ψ.val x := by
  refine ⟨fun h ↦ ContinuousAlternatingMap.ext fun v ↦ ?_,
    fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · have hv : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [hv, ← degreeOneEquiv_apply_apply, ← degreeOneEquiv_apply_apply, h]
  · rw [degreeOneEquiv_apply_apply, degreeOneEquiv_apply_apply, h]

/-- The section of a smooth one-form vanishes at {lean}`x` exactly when the form vanishes at
{lean}`x`. -/
theorem degreeOneEquiv_apply_eq_zero_iff {φ : SmoothForm I M F 1} {x : M} :
    degreeOneEquiv φ x = 0 ↔ φ.val x = 0 := by
  have h := degreeOneEquiv_apply_inj (φ := φ) (ψ := 0) (x := x)
  rw [map_zero] at h
  simpa using h

/-- The section of a smooth one-form, read as a linear map, vanishes at {lean}`x` exactly when the
form vanishes at {lean}`x`. -/
theorem degreeOneEquiv_coe_eq_zero_iff {φ : SmoothForm I M F 1} {x : M} :
    (degreeOneEquiv φ x : TangentSpace I x →ₗ[ℝ] F) = 0 ↔ φ.val x = 0 := by
  rw [← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj,
    degreeOneEquiv_apply_eq_zero_iff]

/-- The section of a smooth one-form is nonzero at {lean}`x` when the form does not vanish at
{lean}`x`. -/
theorem degreeOneEquiv_ne_zero {φ : SmoothForm I M F 1} {x : M} (h : φ.val x ≠ 0) :
    degreeOneEquiv φ x ≠ 0 := fun h' ↦
  h (degreeOneEquiv_coe_eq_zero_iff.1 (congrArg ContinuousLinearMap.toLinearMap h'))

/-- The section of a smooth one-form vanishes exactly where the form does, so the two have the
same closed support. -/
theorem tsupport_degreeOneEquiv (φ : SmoothForm I M F 1) :
    (degreeOneEquiv φ).tsupport = _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] F) φ.val := by
  rw [ContMDiffSection.tsupport_def]
  exact congrArg closure (Set.ext fun _ ↦ degreeOneEquiv_apply_eq_zero_iff.not)

/-- If $`\psi = c \varphi` at {lean}`x`, the sections of {lean}`ψ` and {lean}`φ` at {lean}`x` differ
by the factor {lean}`c`. -/
theorem degreeOneEquiv_eq_smul {φ ψ : SmoothForm I M F 1} {x : M} {c : ℝ}
    (h : ψ.val x = c • φ.val x) : degreeOneEquiv ψ x = c • degreeOneEquiv φ x :=
  ContinuousLinearMap.ext fun v ↦ by simp [h]

/-- The sections of {lean}`ψ` and {lean}`φ` at {lean}`x` differ by the factor {lean}`c` exactly when
$`\psi = c \varphi` at {lean}`x`. -/
theorem degreeOneEquiv_eq_smul_iff {φ ψ : SmoothForm I M F 1} {x : M} {c : ℝ} :
    degreeOneEquiv ψ x = c • degreeOneEquiv φ x ↔ ψ.val x = c • φ.val x := by
  simpa using degreeOneEquiv_apply_inj (φ := ψ) (ψ := c • φ) (x := x)

/-- The linear functional {name}`RoughForm.eval` of a smooth real one-form at {lean}`x` is its
section, read as a linear map. -/
theorem eval_val (φ : SmoothForm I M ℝ 1) (x : M) :
    RoughForm.eval φ.val x = (degreeOneEquiv φ x : TangentSpace I x →ₗ[ℝ] ℝ) :=
  LinearMap.ext fun v ↦ by rw [RoughForm.eval_apply, degreeOneEquiv_coe_apply]

/-- The one-form of a smooth section evaluates a single tangent vector as the section does. -/
@[simp]
theorem degreeOneEquiv_symm_apply_apply
    (s : ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] F)) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    (degreeOneEquiv.symm s).val x v = s x (v 0) :=
  (rfl)

/-- The section of the pullback of a smooth one-form {lean}`φ` along {lean}`f` evaluates a tangent
vector {lean}`v` at {lean}`x` as the section of {lean}`φ` evaluates $`df_x v` at {lean}`f x`. -/
theorem degreeOneEquiv_mpullback_apply {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 1) (x : M) (v : TangentSpace I x) :
    degreeOneEquiv (mpullback f hf φ) x v = degreeOneEquiv φ (f x) (mfderiv I I' f x v) :=
  mpullback_apply f hf φ x _

/-- The section of the pullback of a smooth one-form {lean}`φ` along {lean}`f` at {lean}`x` is the
section of {lean}`φ` at {lean}`f x` composed with the differential $`df_x`. -/
theorem degreeOneEquiv_mpullback {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 1) (x : M) :
    degreeOneEquiv (mpullback f hf φ) x = degreeOneEquiv φ (f x) ∘L mfderiv I I' f x :=
  ContinuousLinearMap.ext (degreeOneEquiv_mpullback_apply hf φ x)

end SmoothForm

end OnceDifferentiable

section Coframe

variable [IsManifold I 1 M] {ι : Type*}

/-- Real one-forms form a frame of the cotangent bundle on a set {lean}`U` exactly when their values
form a basis of every cotangent space over {lean}`U`: smoothness of the frame is automatic. -/
theorem isLocalFrameOn_degreeOneEquiv_iff {α : ι → SmoothForm I M ℝ 1} {U : Set M} :
    IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i ↦ ⇑(SmoothForm.degreeOneEquiv (α i))) U ↔
      ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ SmoothForm.degreeOneEquiv (α i) x) ∧
        ⊤ ≤ Submodule.span ℝ (Set.range fun i ↦ SmoothForm.degreeOneEquiv (α i) x) :=
  ⟨fun h _ hx ↦ ⟨h.linearIndependent hx, h.generating hx⟩, fun h ↦
    { linearIndependent := fun hx ↦ (h _ hx).1
      generating := fun hx ↦ (h _ hx).2
      contMDiffOn := fun i ↦ (SmoothForm.degreeOneEquiv (α i)).contMDiff.contMDiffOn }⟩

end Coframe

namespace SmoothForm

variable [IsManifold I 2 M]

/-- The section of the exterior derivative $`df` of a smooth function is its differential: at each
point it is the manifold derivative of the function. -/
@[simp]
theorem degreeOneEquiv_mextDerivₗ (f : SmoothForm I M F 0) (x : M) :
    degreeOneEquiv (mextDerivₗ I 0 f) x = mvfderiv I (fun y ↦ f.val y 0) x := by
  ext v
  rw [degreeOneEquiv_apply_apply_vec, mextDerivₗ_zero_apply]

end SmoothForm

end TauCeti
