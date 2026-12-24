/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Geometry.Lie.TestFunction.L2
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
import TauCeti.Geometry.Manifold.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The initial Laplacian on compactly supported smooth functions

Let $`M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, with its
Riemannian volume $`dV`. The test functions, the compactly supported smooth complex functions
({name}`TauCeti.LieTestFunction` of $`I` and $`M`), embed injectively into $`L^2(M, dV)`
({name}`TauCeti.LieTestFunction.toL2`), since $`dV` charges every nonempty open set, and their
classes are dense ({name}`TauCeti.LieTestFunction.denseRange_toL2`) by the fundamental lemma of the
calculus of variations on manifolds.

The *initial Laplacian* $`\Delta_0` ({forward}`TauCeti.Manifold.initialNegLaplacian`) is the partial
operator on $`L^2(M, dV)` with domain the classes of compactly supported smooth functions and action
$`[u] \mapsto [\Delta u]` (built with {name}`LinearMap.domainOperator`), where
$`\Delta = -\operatorname{div} \operatorname{grad}` is the nonnegative Laplacian
{name}`TauCeti.Manifold.complexNegLaplacian`. It is densely defined, symmetric by Green's formula,
and nonnegative: $`\langle u, \Delta_0 u \rangle = \int \langle du, du \rangle_g \, dV`. Hence it is
closable, with closure the minimal Laplacian, and contained in its adjoint, the maximal Laplacian.

## Main definitions

* {forward}`TauCeti.Manifold.testNegLaplacian` of $`I` and $`M`: the Laplacian as a linear
  endomorphism of the test functions {name}`TauCeti.LieTestFunction` of $`I` and $`M`.
* {forward}`TauCeti.Manifold.initialNegLaplacian` of $`I` and $`M`: the initial Laplacian
  $`\Delta_0`.

## Main results

* {forward}`TauCeti.Manifold.dense_domain_initialNegLaplacian`: $`\Delta_0` is densely defined.
* {forward}`TauCeti.Manifold.isFormalAdjoint_initialNegLaplacian`: $`\Delta_0` is symmetric.
* {forward}`TauCeti.Manifold.inner_initialNegLaplacian`:
  $`\langle u, \Delta_0 v \rangle = \int \langle du, dv \rangle_g \, dV`,
  {forward}`TauCeti.Manifold.inner_initialNegLaplacian_self`:
  $`\langle u, \Delta_0 u \rangle = \int \langle du, du \rangle_g \, dV`, and
  {forward}`TauCeti.Manifold.re_inner_initialNegLaplacian_self_nonneg`: this is nonnegative.
* {forward}`TauCeti.Manifold.initialNegLaplacian_le_adjoint`,
  {forward}`TauCeti.Manifold.isClosable_initialNegLaplacian`: $`\Delta_0 \le \Delta_0^\dagger`, so
  $`\Delta_0` is closable.
* {forward}`TauCeti.Manifold.testNegLaplacian_conj`:
  $`\Delta(\bar{u}) = \operatorname{conj}(\Delta u)` on test functions, and
  {forward}`TauCeti.Manifold.star_mem_domain_initialNegLaplacian_iff`,
  {forward}`TauCeti.Manifold.initialNegLaplacian_star`: the domain of $`\Delta_0` is closed under
  {name}`star` and $`\Delta_0(\operatorname{star}(f)) = \operatorname{star}(\Delta_0(f))`.

## References

* A. Grigor'yan, _Heat Kernel and Analysis on Manifolds_, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 3.
* M. Braverman, O. Milatovic, M. Shubin, *Essential self-adjointness of Schrödinger-type
  operators on manifolds*, Russian Math. Surveys 57 (2002), arXiv:math/0201231, §2.1 (the
  minimal and maximal operators).
-/

public section

noncomputable section

open Bundle MeasureTheory ComplexConjugate
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

variable {I M} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The nonnegative Laplacian $`\Delta = -\operatorname{div} \operatorname{grad}` of a smooth
Riemannian manifold, as a complex-linear map of the compactly supported smooth functions. -/
def testNegLaplacian : LieTestFunction I M →ₗ[ℂ] LieTestFunction I M where
  toFun u := ⟨complexNegLaplacian I u,
    contMDiff_complexNegLaplacian (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (u.contMDiff.of_le (by simp)),
    u.hasCompactSupport.complexNegLaplacian I⟩
  map_add' u v := LieTestFunction.ext fun x ↦
    complexNegLaplacian_add I (u.contMDiff_natCast 2) (v.contMDiff_natCast 2) x
  map_smul' c u := LieTestFunction.ext fun x ↦
    complexNegLaplacian_smul I c (u.contMDiff_natCast 2) x

/-- {name}`testNegLaplacian` is the nonnegative Laplacian {name}`complexNegLaplacian`. -/
@[simp]
theorem coe_testNegLaplacian (u : LieTestFunction I M) :
    (testNegLaplacian I M u : M → ℂ) = complexNegLaplacian I u :=
  (rfl)

/-- A smooth Riemannian metric is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceInitial :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- The Laplacian of test functions commutes with complex conjugation:
$`\Delta(\bar{u}) = \operatorname{conj}(\Delta u)`. -/
@[simp]
theorem testNegLaplacian_conj (u : LieTestFunction I M) :
    testNegLaplacian I M (LieTestFunction.conj u) =
      LieTestFunction.conj (testNegLaplacian I M u) :=
  LieTestFunction.ext fun x ↦ by
    have hu : ⇑(LieTestFunction.conj u) = fun y ↦ conj (u y) :=
      funext (LieTestFunction.conj_apply u)
    rw [LieTestFunction.conj_apply, coe_testNegLaplacian, coe_testNegLaplacian, hu]
    exact complexNegLaplacian_conj I (u.contMDiff_natCast 2) x

section Definition

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

variable (I M) in
/-- The *initial Laplacian* $`\Delta_0` of a smooth Riemannian manifold without boundary: the
partial operator on $`L^2(M, dV)` whose domain is the space of classes of compactly supported smooth
functions and which maps the class of $`u` to the class of $`\Delta u`, where
$`\Delta = -\operatorname{div} \operatorname{grad}` is the nonnegative Laplacian. Its closure is the
minimal Laplacian. -/
def initialNegLaplacian :
    Lp ℂ 2 (riemannianVolume I M) →ₗ.[ℂ] Lp ℂ 2 (riemannianVolume I M) :=
  (LieTestFunction.toL2 (riemannianVolume I M)).domainOperator
    (LieTestFunction.toL2 (riemannianVolume I M) ∘ₗ testNegLaplacian I M)
    (LieTestFunction.toL2_injective _)

/-- The domain of the initial Laplacian is the space of classes of test functions. -/
@[simp]
theorem domain_initialNegLaplacian :
    (initialNegLaplacian I M).domain =
      LinearMap.range (LieTestFunction.toL2 (I := I) (riemannianVolume I M)) :=
  LinearMap.domain_domainOperator _ _ _

/-- A class lies in the domain of the initial Laplacian exactly when it is the class of a test
function. -/
theorem mem_domain_initialNegLaplacian_iff {f : Lp ℂ 2 (riemannianVolume I M)} :
    f ∈ (initialNegLaplacian I M).domain ↔
      ∃ u : LieTestFunction I M, LieTestFunction.toL2 (riemannianVolume I M) u = f :=
  LinearMap.mem_domain_domainOperator_iff _ _ _

/-- The initial Laplacian maps the class of a test function {lean}`u` to the class of $`\Delta u`.
-/
theorem initialNegLaplacian_apply {x : (initialNegLaplacian I M).domain} {u : LieTestFunction I M}
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u = x) :
    initialNegLaplacian I M x =
      LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M u) :=
  LinearMap.domainOperator_apply _ _ _ hu

/-- The initial Laplacian maps the class of a test function {lean}`u` to the class of $`\Delta u`.
-/
@[simp]
theorem initialNegLaplacian_toL2 (u : LieTestFunction I M)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u ∈ (initialNegLaplacian I M).domain) :
    initialNegLaplacian I M ⟨LieTestFunction.toL2 (riemannianVolume I M) u, hu⟩ =
      LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M u) :=
  LinearMap.domainOperator_apply_mk _ _ _ u hu

/-- The domain of the initial Laplacian is closed under complex conjugation. -/
theorem star_mem_domain_initialNegLaplacian {f : Lp ℂ 2 (riemannianVolume I M)}
    (hf : f ∈ (initialNegLaplacian I M).domain) :
    star f ∈ (initialNegLaplacian I M).domain := by
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  exact mem_domain_initialNegLaplacian_iff.2 ⟨_, LieTestFunction.toL2_conj _ u⟩

/-- A class lies in the domain of the initial Laplacian exactly when its complex conjugate does. -/
theorem star_mem_domain_initialNegLaplacian_iff {f : Lp ℂ 2 (riemannianVolume I M)} :
    star f ∈ (initialNegLaplacian I M).domain ↔ f ∈ (initialNegLaplacian I M).domain :=
  ⟨fun h ↦ star_star f ▸ star_mem_domain_initialNegLaplacian h,
    star_mem_domain_initialNegLaplacian⟩

/-- *The initial Laplacian commutes with complex conjugation:*
$`\Delta_0(\operatorname{star}(f)) = \operatorname{star}(\Delta_0(f))`. -/
theorem initialNegLaplacian_star (f : (initialNegLaplacian I M).domain) :
    initialNegLaplacian I M ⟨star (f : Lp ℂ 2 (riemannianVolume I M)),
        star_mem_domain_initialNegLaplacian f.property⟩ =
      star (initialNegLaplacian I M f) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  rw [initialNegLaplacian_toL2, initialNegLaplacian_apply (LieTestFunction.toL2_conj _ u),
    testNegLaplacian_conj, LieTestFunction.toL2_conj]

end Definition

variable [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The initial Laplacian is densely defined. -/
theorem dense_domain_initialNegLaplacian :
    Dense ((initialNegLaplacian I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) := by
  rw [domain_initialNegLaplacian, LinearMap.coe_range]
  exact LieTestFunction.denseRange_toL2 _

variable [I.Boundaryless]

/-- *The initial Laplacian is symmetric*, by Green's formula. -/
theorem isFormalAdjoint_initialNegLaplacian :
    (initialNegLaplacian I M).IsFormalAdjoint (initialNegLaplacian I M) :=
  LinearMap.isFormalAdjoint_domainOperator_iff.2 fun u v ↦ by
  simp only [LinearMap.comp_apply, LieTestFunction.inner_toL2, coe_testNegLaplacian]
  exact (integral_conj_mul_complexNegLaplacian_right_eq_left I
    (v.contMDiff_natCast 2) (u.contMDiff_natCast 2) (.inl u.hasCompactSupport)).symm

/-- The sesquilinear form of the initial Laplacian is the Dirichlet form:
$`\langle u, \Delta_0 v \rangle = \int \langle du, dv \rangle_g \, dV`. -/
theorem inner_initialNegLaplacian (u v : LieTestFunction I M) :
    ⟪LieTestFunction.toL2 (riemannianVolume I M) u,
        initialNegLaplacian I M ⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨v, rfl⟩⟩⟫_ℂ =
      ∫ x, gradientPairing I u v x ∂riemannianVolume I M := by
  rw [initialNegLaplacian_toL2, LieTestFunction.inner_toL2, coe_testNegLaplacian]
  exact integral_conj_mul_complexNegLaplacian I (v.contMDiff_natCast 2) (u.contMDiff_natCast 1)
    (.inl u.hasCompactSupport)

/-- The quadratic form of the initial Laplacian is the Dirichlet energy:
$`\langle u, \Delta_0 u \rangle = \int \langle du, du \rangle_g \, dV`. -/
theorem inner_initialNegLaplacian_self (u : LieTestFunction I M) :
    ⟪LieTestFunction.toL2 (riemannianVolume I M) u,
        initialNegLaplacian I M ⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨u, rfl⟩⟩⟫_ℂ =
      ∫ x, gradientPairing I u u x ∂riemannianVolume I M :=
  inner_initialNegLaplacian u u

/-- *The initial Laplacian is nonnegative.* -/
theorem re_inner_initialNegLaplacian_self_nonneg (x : (initialNegLaplacian I M).domain) :
    0 ≤ RCLike.re ⟪(x : Lp ℂ 2 (riemannianVolume I M)), initialNegLaplacian I M x⟫_ℂ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hx
  simp only [inner_initialNegLaplacian_self, gradientPairing_self, integral_complex_ofReal,
    RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ by positivity

/-- The initial Laplacian is contained in its adjoint, the maximal Laplacian. -/
theorem initialNegLaplacian_le_adjoint :
    initialNegLaplacian I M ≤ (initialNegLaplacian I M).adjoint :=
  isFormalAdjoint_initialNegLaplacian.le_adjoint dense_domain_initialNegLaplacian

/-- The initial Laplacian is closable; its closure is the minimal Laplacian. -/
theorem isClosable_initialNegLaplacian : (initialNegLaplacian I M).IsClosable :=
  LinearPMap.isClosable_of_dense_adjoint_domain dense_domain_initialNegLaplacian
    (dense_domain_initialNegLaplacian.mono initialNegLaplacian_le_adjoint.1)

end TauCeti.Manifold
