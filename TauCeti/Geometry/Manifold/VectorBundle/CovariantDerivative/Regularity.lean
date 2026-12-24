/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.IsManifold.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of covariant derivatives along vector fields

This file records the regularity of evaluating a smooth covariant derivative on a smooth vector
field. It turns the hom-bundle-valued regularity supplied by
{name}`CovariantDerivative.ContMDiffCovariantDerivative` into regularity of the resulting section.
That class asks for regularity of $`\nabla\sigma` only for sections $`\sigma` which are regular
everywhere, and {name}`ContMDiffCovariantDerivativeOn` on a set $`s` only for sections regular on
all of $`s`; on a smooth real manifold, cutting off by bump functions shows that this gives the same
regularity of $`\nabla\sigma` on every open subset where $`\sigma` is regular, which is the form
used to read a connection in a local frame.

## Main results

* {forward}`CovariantDerivative.contMDiff_covariantDerivative`: the covariant derivative
  $`\nabla\sigma` of a $`C^{n + 1}` section is a $`C^n` section of $`\operatorname{Hom}(TM, V)`.
* {forward}`ContMDiffCovariantDerivativeOn.contMDiff_univ`: the same for any operator which is
  $`C^n` on the whole manifold in the sense of {name}`ContMDiffCovariantDerivativeOn`.
* {forward}`CovariantDerivative.contMDiffAt_apply`: the pointwise version of the next result.
* {forward}`CovariantDerivative.contMDiff_apply`: applying a $`C^n` covariant derivative
  to a $`C^{n + 1}` section along a $`C^n` vector field produces a $`C^n` section.
* {forward}`CovariantDerivative.alongVectorField`: hence a smooth covariant derivative along a
  smooth vector field $`X` is a linear operator $`\nabla_X` on smooth sections.
* {forward}`CovariantDerivative.smoothCovariantDerivative`: a smooth covariant derivative is a
  linear operator $`\nabla` from smooth sections to smooth $`V`-valued one-forms.
* {forward}`CovariantDerivative.apply_smul`: the Leibniz rule
  $`\nabla(a \sigma) = a \nabla\sigma + da \otimes \sigma` for smooth sections.
* {forward}`CovariantDerivative.apply_smul_smul_sub`: hence the double commutator of $`\nabla` with
  multiplication by two smooth functions vanishes on smooth sections.
* {forward}`CovariantDerivative.alongVectorField_smul`: the Leibniz rule for $`\nabla_X`.
* {forward}`ContMDiffCovariantDerivativeOn.mono_of_isOpen_of_eventuallyEq`: on a smooth real
  manifold, an operator from sections to one-forms which is $`C^n` on a set and local at the points
  of an open subset is $`C^n` on that subset.
* {forward}`ContMDiffCovariantDerivativeOn.mono_of_isOpen`: on a smooth real manifold, a covariant
  derivative which is $`C^n` on a set is $`C^n` on each open subset where it is a covariant
  derivative.
* {forward}`CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen`: a $`C^n` covariant
  derivative is $`C^n` on every open set.
* {forward}`CovariantDerivative.contMDiffOn_apply`: hence it sends a section and a vector field
  which are $`C^{n + 1}` and $`C^n` on an open set to a section which is $`C^n` there.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [IsManifold I 1 M] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω}

/-- An operator which is $`C^n` over the whole manifold, in the sense of Mathlib's
{name}`ContMDiffCovariantDerivativeOn`, sends a $`C^{n + 1}` section to a $`C^n` section of the
bundle $`\operatorname{Hom}(TM, V)` of {lean}`V`-valued one-forms. The operator need not be a
covariant derivative.
-/
theorem _root_.ContMDiffCovariantDerivativeOn.contMDiff_univ
    {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[𝕜] V x}
    (hD : ContMDiffCovariantDerivativeOn F n D Set.univ) {σ : Π x : M, V x}
    (hσ : CMDiff (n + 1) (T% σ)) :
    ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] F) (E := fun y ↦ TangentSpace I y →L[𝕜] V y) x (D σ x)) :=
  contMDiffOn_univ.mp (hD.contMDiff hσ.contMDiffOn)

/-- The covariant derivative $`\nabla\sigma` of a $`C^{n + 1}` section for a $`C^n` covariant
derivative is a $`C^n` section of the bundle $`\operatorname{Hom}(TM, V)` of {lean}`V`-valued
one-forms. -/
theorem contMDiff_covariantDerivative
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n]
    {σ : Π x : M, V x} (hσ : CMDiff (n + 1) (T% σ)) :
    ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] F) (E := fun y ↦ TangentSpace I y →L[𝕜] V y) x (cov σ x)) :=
  ContMDiffCovariantDerivative.contMDiff.contMDiff_univ hσ

/-- Applying a $`C^n` covariant derivative to a $`C^{n + 1}` section along a vector field which is
$`C^n` at {lean}`x` produces a section which is $`C^n` at {lean}`x`. -/
theorem contMDiffAt_apply
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n]
    {X : Π x : M, TangentSpace I x} {σ : Π x : M, V x} {x : M}
    (hX : CMDiffAt n (T% X) x) (hσ : CMDiff (n + 1) (T% σ)) :
    CMDiffAt n (T% (fun x ↦ cov σ x (X x))) x :=
  (cov.contMDiff_covariantDerivative hσ x).clm_bundle_apply hX

/-- Applying a $`C^n` covariant derivative to a $`C^{n + 1}` section along a $`C^n` vector field
produces a $`C^n` section. -/
theorem contMDiff_apply
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n]
    {X : Π x : M, TangentSpace I x} {σ : Π x : M, V x}
    (hX : CMDiff n (T% X)) (hσ : CMDiff (n + 1) (T% σ)) :
    CMDiff n (T% (fun x ↦ cov σ x (X x))) :=
  fun x ↦ cov.contMDiffAt_apply (hX x) hσ

/-- The covariant derivative $`\nabla_X` along a smooth vector field {lean}`X`, as a linear operator
on the smooth sections: it sends $`\sigma` to $`x \mapsto \nabla_{X(x)} \sigma`. -/
def alongVectorField (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[𝕜] Cₛ^∞⟮I; F, V⟯ where
  toFun σ := ⟨fun x ↦ cov σ x (X x), cov.contMDiff_apply X.contMDiff (by simpa using σ.contMDiff)⟩
  map_add' σ τ := ContMDiffSection.ext fun x ↦ by
    simp [cov.isCovariantDerivativeOnUniv.add σ.mdifferentiableAt
      τ.mdifferentiableAt]
  map_smul' c σ := ContMDiffSection.ext fun x ↦ by
    simp [cov.isCovariantDerivativeOnUniv.smul_const c σ.mdifferentiableAt]

@[simp]
theorem alongVectorField_apply (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) : cov.alongVectorField X σ x = cov σ x (X x) :=
  (rfl)

/-- The covariant derivative $`\sigma \mapsto \nabla\sigma` of a smooth connection, as a linear
operator from the smooth sections of {lean}`V` to the smooth sections of the bundle
$`\operatorname{Hom}(TM, V)` of {lean}`V`-valued one-forms. Up to the identification of
$`\operatorname{Hom}(TM, V)` with the one-argument multilinear maps, it is the first iterated
covariant derivative
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative")}`CovariantDerivative.iteratedCovariantDerivativeLinearMap`
with $`j = 1`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative")}`CovariantDerivative.iteratedCovariantDerivativeLinearMap_one_apply`);
the $`\operatorname{Hom}(TM, V)` form is the one on which the formal adjoint
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint")}`CovariantDerivative.formalAdjoint`
and the Hilbert–Schmidt pairing of one-forms act. Over $`\mathbb{R}`,
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.One")}`CovariantDerivative.covariantOneForm`
transports it along
{name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne")}`SmoothBundleForm.degreeOneEquiv`
to smooth bundle-valued one-forms. -/
def smoothCovariantDerivative (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] :
    Cₛ^∞⟮I; F, V⟯ →ₗ[𝕜] Cₛ^∞⟮I; E →L[𝕜] F, fun x : M ↦ TangentSpace I x →L[𝕜] V x⟯ where
  toFun σ := ⟨cov σ, cov.contMDiff_covariantDerivative (by simpa using σ.contMDiff)⟩
  map_add' σ τ := ContMDiffSection.ext fun x ↦ by
    simp [cov.isCovariantDerivativeOnUniv.add σ.mdifferentiableAt τ.mdifferentiableAt]
  map_smul' c σ := ContMDiffSection.ext fun x ↦ by
    simp [cov.isCovariantDerivativeOnUniv.smul_const c σ.mdifferentiableAt]

@[simp]
theorem coe_smoothCovariantDerivative (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (σ : Cₛ^∞⟮I; F, V⟯) :
    ⇑(cov.smoothCovariantDerivative σ) = cov σ :=
  (rfl)

theorem smoothCovariantDerivative_apply (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov.smoothCovariantDerivative σ x = cov σ x :=
  (rfl)

omit [IsManifold I 1 M] in
/-- *The Leibniz rule for smooth sections*: $`\nabla(a \sigma) = a \nabla\sigma + da \otimes \sigma`
for a smooth function {lean}`a` and a smooth section {lean}`σ`. -/
theorem apply_smul (cov : CovariantDerivative I F V) (a : C^∞⟮I, M; 𝕜⟯) (σ : Cₛ^∞⟮I; F, V⟯)
    (x : M) : cov ⇑(a • σ) x = a x • cov σ x + (mvfderiv I a x).smulRight (σ x) := by
  rw [ContMDiffSection.coe_smul_contMDiffMap,
    cov.isCovariantDerivativeOnUniv.leibniz σ.mdifferentiableAt
      (a.contMDiff.mdifferentiableAt (by simp))]

omit [IsManifold I 1 M] in
/-- The double commutator of a connection $`\nabla` with multiplication by smooth functions
{lean}`f` and {lean}`g` vanishes on smooth sections: $`\nabla` is a first-order operator. -/
theorem apply_smul_smul_sub (cov : CovariantDerivative I F V) (f g : C^∞⟮I, M; 𝕜⟯)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov ⇑(f • g • σ) x - f x • cov ⇑(g • σ) x - g x • cov ⇑(f • σ) x + (f x * g x) • cov σ x =
      0 := by
  simp only [cov.apply_smul, ContMDiffSection.smul_apply]
  ext u
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply]
  module

/-- *The Leibniz rule for $`\nabla_X`*: $`\nabla_X (a \sigma) = a \nabla_X \sigma + X(a) \sigma` for
a smooth function {lean}`a`. -/
theorem alongVectorField_smul (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (a : C^∞⟮I, M; 𝕜⟯) (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov.alongVectorField X (a • σ) x =
      a x • cov.alongVectorField X σ x + mvfderiv I a x (X x) • σ x := by
  simp [cov.apply_smul]

/-- Adding a $`C^n` endomorphism-valued one-form preserves the regularity of a connection.
The model fibre need not have finite dimension. -/
theorem ContMDiffCovariantDerivative.addOneForm
    {cov : CovariantDerivative I F V} (hcov : ContMDiffCovariantDerivative cov n)
    {A : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x}
    (hA : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun y ↦ V y →L[𝕜] TangentSpace I y →L[𝕜] V y) x (A x))) :
    ContMDiffCovariantDerivative (cov.addOneForm A) n where
  contMDiff.contMDiff {σ} hσ := by
    have h := hA.contMDiffOn.clm_bundle_apply (hσ.of_le le_self_add)
    exact hcov.contMDiff.contMDiff hσ |>.add_section h

section Real

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- *Locality of regularity.* On a smooth real manifold, let {lean}`cov` send sections of {lean}`V`
to {lean}`V`-valued one-forms, and suppose that at each point of an open set {lean}`u` its value on
a section differentiable there depends only on the germ of the section. If {lean}`cov` is $`C^n` on
a set $`s \supseteq u`, then it is $`C^n` on {lean}`u`: it sends sections which are $`C^{n + 1}` on
{lean}`u` to one-forms which are $`C^n` on {lean}`u`. -/
theorem _root_.ContMDiffCovariantDerivativeOn.mono_of_isOpen_of_eventuallyEq {n : ℕ∞ω}
    [ENat.LEInfty n] {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)}
    {s u : Set M} (h : ContMDiffCovariantDerivativeOn F n cov s)
    (hloc : ∀ ⦃σ σ' : Π x : M, V x⦄ ⦃x : M⦄, x ∈ u → MDiffAt (T% σ) x → MDiffAt (T% σ') x →
      (∀ᶠ y in 𝓝 x, σ y = σ' y) → cov σ x = cov σ' x)
    (hu : IsOpen u) (hus : u ⊆ s) :
    ContMDiffCovariantDerivativeOn F n cov u where
  contMDiff {σ} hσ y hy := by
    lift n to ℕ∞ using ENat.LEInfty.ne_top n
    -- Cut `σ` off by a bump function equal to one near `y` and supported in `u`.
    obtain ⟨ρ, -, hρ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.mp (hu.mem_nhds hy)
    have hρσ : CMDiff (n + 1) (T% ((ρ : M → ℝ) • σ)) :=
      (ρ.contMDiff.of_le (mod_cast le_top)).contMDiffOn.smul_section_of_tsupport hu hρ hσ
    have hρσ' := (h.contMDiff hρσ.contMDiffOn y (hus hy)).contMDiffAt
      (Filter.mem_of_superset (hu.mem_nhds hy) hus)
    -- Near `y` the cut-off section agrees with `σ`, so `cov` agrees on them there.
    have heq : ∀ᶠ z in 𝓝 y, cov ((ρ : M → ℝ) • σ) z = cov σ z := by
      filter_upwards [hu.mem_nhds hy, ρ.eventuallyEq_one.eventually_nhds] with z hz hρz
      refine hloc hz ((hρσ z).mdifferentiableAt (by simp))
        (((hσ z hz).contMDiffAt (hu.mem_nhds hz)).mdifferentiableAt (by simp)) ?_
      filter_upwards [hρz] with w hw
      simp [hw]
    exact (hρσ'.congr_of_eventuallyEq (heq.mono fun z hz ↦ by simp only [hz])).contMDiffWithinAt

/-- *Locality of the regularity of a connection.* On a smooth real manifold, if {lean}`cov` is
$`C^n` on a set {lean}`s` and is a covariant derivative on an open subset $`u \subseteq s`, then
{lean}`cov` is also $`C^n` on {lean}`u`: it sends sections which are $`C^{n + 1}` on {lean}`u` to
covariant derivatives which are $`C^n` on {lean}`u`. -/
theorem _root_.ContMDiffCovariantDerivativeOn.mono_of_isOpen {n : ℕ∞ω} [ENat.LEInfty n]
    {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)} {s u : Set M}
    (h : ContMDiffCovariantDerivativeOn F n cov s) (hcov : IsCovariantDerivativeOn F cov u)
    (hu : IsOpen u) (hus : u ⊆ s) :
    ContMDiffCovariantDerivativeOn F n cov u :=
  h.mono_of_isOpen_of_eventuallyEq
    (fun _ _ _ hx hσ hσ' hσσ' ↦ hcov.congr_of_eventuallyEq hσ hσ' (hu.mem_nhds hx) hσσ') hu hus

/-- *Locality of the regularity of a connection.* A $`C^n` covariant derivative on a smooth real
manifold is $`C^n` on every open set {lean}`u`: it sends sections which are $`C^{n + 1}` on
{lean}`u` to covariant derivatives which are $`C^n` on {lean}`u`. -/
theorem contMDiffCovariantDerivativeOn_of_isOpen {n : ℕ∞ω} [ENat.LEInfty n]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n] {u : Set M}
    (hu : IsOpen u) : ContMDiffCovariantDerivativeOn F n cov.toFun u :=
  ContMDiffCovariantDerivative.contMDiff.mono_of_isOpen cov.isCovariantDerivativeOn hu
    (Set.subset_univ u)

/-- Applying a $`C^n` covariant derivative on a smooth real manifold to a section which is
$`C^{n + 1}` on an open set {lean}`u`, along a vector field which is $`C^n` on {lean}`u`, produces a
section which is $`C^n` on {lean}`u`. -/
theorem contMDiffOn_apply {n : ℕ∞ω} [ENat.LEInfty n]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n] {u : Set M}
    (hu : IsOpen u) {X : Π x : M, TangentSpace I x} {σ : Π x : M, V x}
    (hX : CMDiff[u] n (T% X)) (hσ : CMDiff[u] (n + 1) (T% σ)) :
    CMDiff[u] n (T% (fun x ↦ cov σ x (X x))) :=
  ((cov.contMDiffCovariantDerivativeOn_of_isOpen hu).contMDiff hσ).clm_bundle_apply hX

end Real

end CovariantDerivative
