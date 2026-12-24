/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.Complex.Basic
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise inner products of sections of Riemannian bundles

Let $`V` be a real vector bundle over a manifold $`M` whose fibres carry inner products. Two
sections $`s` and $`t` of $`V` have a pointwise inner product
$`x \mapsto \langle s(x), t(x) \rangle`. If one of them has compact support, so does this function,
and for a continuous Riemannian bundle it is continuous, hence integrable for every measure that is
finite on compact sets. For a $`C^n` Riemannian bundle, pairing with a fixed $`C^n` section $`\tau`
is a map $`t \mapsto \langle t, \tau \rangle` from $`C^n` sections to $`C^n` functions, linear over
$`C^n(M)` ({forward}`ContMDiffSection.innerSection`). If $`V` is a complex bundle, the
complex-linear extension
$`\langle s(x), r(x) \rangle_{\mathbb{C}} = \langle s(x), r(x) \rangle - i \langle s(x), i r(x) \rangle`
of $`\langle s(x), \cdot \rangle` is a complex-valued $`C^n` function
({forward}`ContMDiffSection.complexInner`, and {forward}`ContMDiffOn.extendRCLike_innerₗ_bundle` on
a set), complex-linear in $`r` ({forward}`ContMDiffSection.complexInnerSection`); when
multiplication by $`i` preserves the inner products, it is the Hermitian metric whose real part they
are.

If sections $`s(k)` form a _Parseval frame_ over a set $`K`, with
$`y = \sum_k \langle s(k)(x), y \rangle_{\mathbb{C}} \cdot s(k)(x)` for every vector $`y` of every
fibre over $`K`, then every section $`u` supported in $`K` is the finite sum
$`\sum_k \langle s(k), u \rangle_{\mathbb{C}} \cdot s(k)` of the frame sections with smooth
coefficients ({forward}`ContMDiffSection.sum_complexInnerSection_smul_eq_of_tsupport_subset`).
Finite Parseval frames exist over every compact set
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame")}`IsCompact.exists_sum_extendRCLike_innerₗ_smul_eq`,
in {module -checked}`TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame`); over a compact
manifold, take $`K = \operatorname{univ}`.

For a locally finite measure that is positive on open sets of a Hausdorff σ-compact manifold, the
pairing $`\int \langle s, u \rangle \, d\mu` with compactly supported smooth sections $`s` separates
smooth sections ({forward}`ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero`): pairing $`u`
with $`\varphi u` for compactly supported smooth functions $`\varphi` shows that the continuous
function $`\langle u, u \rangle` vanishes.

## Main results

* {forward}`ContMDiffSection.innerSection`: pairing with a fixed section, linear over the smooth
  functions.
* {forward}`ContMDiffSection.complexInnerSection`: the complex pairing with a fixed section of a
  complex bundle, complex-linear.
* {forward}`ContMDiffOn.extendRCLike_innerₗ_bundle`: the complex pairing of two maps into the total
  space that are $`C^n` on a set is $`C^n` on that set.
* {forward}`Bundle.Trivialization.contMDiffOn_inner_symm_symm`: for a $`C^n` Hermitian metric, the
  Hermitian pairing $`x \mapsto \langle t_x^{-1} v, t_x^{-1} v' \rangle` of two frame vectors of a
  trivialization is $`C^n` on its base set.
* {forward}`ContMDiffSection.complexInnerSection_smul_function_of_normedAlgebra`: it is linear over
  the complex-valued $`C^n` functions.
* {forward}`ContMDiffSection.integrable_inner`: the pointwise inner product of two sections, one of
  which has compact support, is integrable; {forward}`ContMDiff.integrable_inner_bundle` is its form
  for sections given as functions; {forward}`ContMDiffSection.integrable_complexInnerSection` is its
  form for the complex pairing, which then has compact support
  ({forward}`ContMDiffSection.hasCompactSupport_complexInnerSection`).
* {forward}`ContMDiffSection.integrable_inner_complex`: the Hermitian inner product of two sections
  of a Hermitian bundle, one of which has compact support, is integrable.
* {forward}`ContMDiffSection.re_integral_complexInnerSection`: the real part of
  $`\int \langle s, r \rangle_{\mathbb{C}} \, d\mu` is $`\int \langle s, r \rangle \, d\mu`.
* {forward}`ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero`: a compactly supported section
  with $`\int \|s\|^2 \, d\mu = 0` vanishes.
* {forward}`ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero`: the fundamental lemma for
  sections, a smooth section pairing to zero with every compactly supported smooth section vanishes.
* {forward}`ContMDiffSection.eq_zero_of_integral_complexInnerSection_self_eq_zero`: a compactly
  supported section $`s` with $`\int \langle s, s \rangle_{\mathbb{C}} \, d\mu = 0` vanishes, for a
  measure positive on nonempty open sets.
* {forward}`ContMDiffSection.forall_integral_complexInnerSection_eq_zero_iff`: for Hermitian fibres,
  orthogonality to a complex space of sections for the complex and for the real pairing agree.
* {forward}`ContMDiffSection.real_inner_smul_function_left_eq_real_inner_smul_function_right`:
  multiplication by a real-valued function is symmetric for the fibre inner products.
* {forward}`ContMDiffSection.sum_complexInnerSection_smul_eq_of_tsupport_subset`: the expansion
  $`u = \sum_k \langle s(k), u \rangle_{\mathbb{C}} \cdot s(k)` of a section supported in a set over
  which the $`s(k)` form a Parseval frame.
-/

public section

open MeasureTheory Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω}

omit [VectorBundle ℝ F V] in
/-- The pointwise inner product of two sections, one of which has compact support, has compact
support. -/
theorem hasCompactSupport_inner {s t : Cₛ^n⟮I; F, V⟯}
    (h : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    HasCompactSupport fun x ↦ ⟪s x, t x⟫ := by
  rcases h with h | h
  · exact .intro' h s.isClosed_tsupport fun x hx ↦ by simp [s.eq_zero_of_notMem_tsupport hx]
  · exact .intro' h t.isClosed_tsupport fun x hx ↦ by simp [t.eq_zero_of_notMem_tsupport hx]

section InnerSection

variable [IsContMDiffRiemannianBundle I n F V]

/-- Pairing with a fixed $`C^n` section {lean}`τ` of a $`C^n` Riemannian bundle,
$`t \mapsto \langle t, \tau \rangle`, as a map from $`C^n` sections to $`C^n` functions, linear over
the $`C^n` functions. -/
def innerSection (τ : Cₛ^n⟮I; F, V⟯) : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; ℝ⟯] C^n⟮I, M; ℝ⟯ where
  toFun t := ⟨fun x ↦ ⟪t x, τ x⟫, t.contMDiff.inner_bundle τ.contMDiff⟩
  -- On the right, the functions built by the anonymous constructor elaborate as subtype elements,
  -- which `ContMDiffMap.coe_add` and `ContMDiffMap.coe_mul` do not match, so the pointwise sum and
  -- product of the two sides are identified by unfolding.
  map_add' t₁ t₂ := by
    ext x
    simp only [coe_add, Pi.add_apply, ContMDiffMap.coeFn_mk, inner_add_left]
    rfl
  map_smul' g t := by
    ext x
    simp only [smul_apply, ContMDiffMap.coeFn_mk, RingHom.id_apply, real_inner_smul_left]
    rfl

@[simp]
theorem innerSection_apply (τ t : Cₛ^n⟮I; F, V⟯) (x : M) : innerSection τ t x = ⟪t x, τ x⟫ :=
  (rfl)

end InnerSection

variable [IsContinuousRiemannianBundle F V]

/-- The pointwise inner product of two continuous sections of a continuous Riemannian bundle is
continuous. -/
theorem continuous_inner (s t : Cₛ^n⟮I; F, V⟯) : Continuous fun x ↦ ⟪s x, t x⟫ :=
  s.contMDiff.continuous.inner_bundle t.contMDiff.continuous

/-- The pointwise inner product of two sections of a continuous Riemannian bundle, one of which has
compact support, is integrable for a measure that is finite on compact sets. -/
theorem integrable_inner [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ]
    {s t : Cₛ^n⟮I; F, V⟯} (h : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    Integrable (fun x ↦ ⟪s x, t x⟫) μ :=
  (continuous_inner s t).integrable_of_hasCompactSupport (hasCompactSupport_inner h)

/-- A compactly supported section {lean}`s` of a continuous Riemannian bundle with
$`\int \|s\|^2 \, d\mu = 0`, for a measure that is finite on compact sets and positive on nonempty
open sets, vanishes. -/
theorem eq_zero_of_integral_inner_self_eq_zero [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {s : Cₛ^n⟮I; F, V⟯}
    (hs : IsCompact s.tsupport) (h : ∫ x, ⟪s x, s x⟫ ∂μ = 0) : s = 0 := by
  ext x
  by_contra hx
  exact ((continuous_inner s s).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ) (x := x)
    (hasCompactSupport_inner (.inl hs)) (fun _ ↦ real_inner_self_nonneg)
    (by simpa using hx)).ne' h

/-- The pointwise inner product of two $`C^n` sections of a continuous Riemannian bundle, given as
functions, one of which has compact support, is integrable for a measure that is finite on compact
sets. This is {name}`ContMDiffSection.integrable_inner` for sections that are not bundled. -/
theorem _root_.ContMDiff.integrable_inner_bundle [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {s t : Π x, V x} (hs : CMDiff n (T% s))
    (ht : CMDiff n (T% t))
    (h : IsCompact (closure {x | s x ≠ 0}) ∨ IsCompact (closure {x | t x ≠ 0})) :
    Integrable (fun x ↦ ⟪s x, t x⟫) μ :=
  integrable_inner (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)
    (by simpa only [tsupport_def, coeFn_mk] using h)

/-- *The fundamental lemma for sections.* For a locally finite measure that is positive on open
sets of a Hausdorff σ-compact manifold, a smooth section of a continuous Riemannian bundle that
pairs to zero with every compactly supported smooth section vanishes. -/
theorem eq_zero_of_forall_integral_inner_eq_zero [MeasurableSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BorelSpace M] {μ : Measure M}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {u : Cₛ^∞⟮I; F, V⟯}
    (h : ∀ s : Cₛ^∞⟮I; F, V⟯, IsCompact s.tsupport → ∫ x, ⟪s x, u x⟫ ∂μ = 0) : u = 0 := by
  have hcont := continuous_inner u u
  -- The continuous function `⟪u, u⟫` has zero integral against every test function `φ`, since
  -- this integral is the pairing of `u` with the compactly supported section `φ u`.
  have hae : ∀ᵐ x ∂μ, ⟪u x, u x⟫ = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hcont.locallyIntegrable
      fun φ hφ hφc ↦ ?_
    let ψ : C^∞⟮I, M; ℝ⟯ := ⟨φ, hφ⟩
    have hc := smul_function_mem_compactlySupported_of_hasCompactSupport ψ hφc u
    rw [← h _ (mem_compactlySupported.1 hc)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_apply, real_inner_smul_left, smul_eq_mul]
    simp only [ψ, ContMDiffMap.coeFn_mk]
  have hu := (hcont.ae_eq_iff_eq μ continuous_const).1 hae
  exact ext fun x ↦ inner_self_eq_zero.1 (congr_fun hu x)

end ContMDiffSection

/-! ### The complex pairing of sections of complex bundles -/

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]

/-- The complex pairing $`x \mapsto \langle s(x), r(x) \rangle - i \langle s(x), i r(x) \rangle` of
two maps {lean}`s` and {lean}`r` into the fibres of a complex bundle whose fibres carry real inner
products, the complex-linear extension of $`\langle s(x), \cdot \rangle`
({name}`Module.Dual.extendRCLike`), is $`C^n` on every set on which {lean}`s` and {lean}`r` are
$`C^n` as maps into the total space. -/
theorem _root_.ContMDiffOn.extendRCLike_innerₗ_bundle {s r : Π x, V x} {U : Set M}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (fun x ↦ (s x : TotalSpace F V)) U)
    (hr : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (fun x ↦ (r x : TotalSpace F V)) U) :
    ContMDiffOn I 𝓘(ℝ, ℂ) n
      (fun x ↦ Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s x)) (r x)) U := by
  have h₁ := hs.inner_bundle hr
  have h₂ := hs.inner_bundle ((contMDiffOn_const (c := Complex.I)).smul_totalSpace hr)
  refine ((Complex.ofRealCLM.contMDiff.comp_contMDiffOn h₁).sub
    ((contMDiffOn_const (c := Complex.I)).mul
      (Complex.ofRealCLM.contMDiff.comp_contMDiffOn h₂))).congr fun x _ ↦ ?_
  simp [TauCeti.extendRCLike_innerₗ_apply]

/-- The complex pairing
$`x \mapsto \langle s(x), r(x) \rangle_{\mathbb{C}} = \langle s(x), r(x) \rangle - i \langle s(x), i r(x) \rangle`
of two $`C^n` sections of a complex bundle whose fibres carry real inner products, the
complex-linear extension of $`\langle s(x), \cdot \rangle` ({name}`Module.Dual.extendRCLike`), as a
complex-valued $`C^n` function. When multiplication by $`i` preserves the inner products, it is the
Hermitian metric whose real part they are ({name}`TauCeti.extendRCLike_innerₗ_smul_left`,
{name}`TauCeti.conj_extendRCLike_innerₗ`). -/
noncomputable def complexInner (s r : Cₛ^n⟮I; F, V⟯) : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s x)) (r x),
    contMDiffOn_univ.1 (s.contMDiff.contMDiffOn.extendRCLike_innerₗ_bundle r.contMDiff.contMDiffOn)⟩

@[simp]
theorem complexInner_apply (s r : Cₛ^n⟮I; F, V⟯) (x : M) :
    complexInner s r x = Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s x)) (r x) :=
  (rfl)

/-- Pairing with a fixed $`C^n` section {lean}`s` of a complex bundle,
$`r \mapsto (x \mapsto \langle s(x), r(x) \rangle_{\mathbb{C}})`
({name}`ContMDiffSection.complexInner`), as a complex-linear map from $`C^n` sections to
complex-valued $`C^n` functions. -/
noncomputable def complexInnerSection (s : Cₛ^n⟮I; F, V⟯) :
    Cₛ^n⟮I; F, V⟯ →ₗ[ℂ] C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := complexInner s
  map_add' r r' := by
    ext x
    simp
  map_smul' c r := by
    ext x
    simp [ContMDiffMap.complex_smul_apply]

@[simp]
theorem complexInnerSection_apply (s r : Cₛ^n⟮I; F, V⟯) (x : M) :
    complexInnerSection s r x = Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s x)) (r x) :=
  (rfl)

/-- The complex pairing with a fixed section is linear over the complex-valued $`C^n` functions:
$`\langle s, f r \rangle_{\mathbb{C}} = f \langle s, r \rangle_{\mathbb{C}}`. -/
theorem complexInnerSection_smul_function_of_normedAlgebra (s : Cₛ^n⟮I; F, V⟯)
    (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (r : Cₛ^n⟮I; F, V⟯) :
    complexInnerSection s (f • r) = f * complexInnerSection s r := by
  ext x
  simp [smul_apply_of_normedAlgebra]

/-- The complex pairing $`x \mapsto \langle s(x), r(x) \rangle_{\mathbb{C}}` of two sections of a
complex bundle, one of which has compact support, has compact support. -/
theorem hasCompactSupport_complexInnerSection {s r : Cₛ^n⟮I; F, V⟯}
    (h : IsCompact s.tsupport ∨ IsCompact r.tsupport) :
    HasCompactSupport (complexInnerSection s r) := by
  rcases h with h | h
  · exact .intro' h s.isClosed_tsupport fun x hx ↦ by
      simp [Module.Dual.extendRCLike_apply, s.eq_zero_of_notMem_tsupport hx]
  · exact .intro' h r.isClosed_tsupport fun x hx ↦ by simp [r.eq_zero_of_notMem_tsupport hx]

/-- The complex pairing $`x \mapsto \langle s(x), r(x) \rangle_{\mathbb{C}}` of two sections of a
complex bundle, one of which has compact support, is integrable for a measure that is finite on
compact sets. -/
theorem integrable_complexInnerSection [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {s r : Cₛ^n⟮I; F, V⟯}
    (h : IsCompact s.tsupport ∨ IsCompact r.tsupport) :
    Integrable (fun x ↦ complexInnerSection s r x) μ :=
  (complexInnerSection s r).contMDiff.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_complexInnerSection h)

/-- The real part of the integral of the complex pairing $`\langle s, r \rangle_{\mathbb{C}}`
({name}`ContMDiffSection.complexInnerSection`) of two sections, one of which has compact support, is
the integral $`\int \langle s(x), r(x) \rangle \, d\mu` of the real inner products. -/
theorem re_integral_complexInnerSection [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {s r : Cₛ^n⟮I; F, V⟯}
    (h : IsCompact s.tsupport ∨ IsCompact r.tsupport) :
    (∫ x, complexInnerSection s r x ∂μ).re = ∫ x, ⟪s x, r x⟫ ∂μ := by
  rw [← RCLike.re_to_complex, ← integral_re (integrable_complexInnerSection h)]
  simp [TauCeti.extendRCLike_innerₗ_apply]

/-- A compactly supported section {lean}`s` with
$`\int \langle s, s \rangle_{\mathbb{C}} \, d\mu = 0` for the complex pairing
({name}`ContMDiffSection.complexInnerSection`), for a measure that is finite on compact sets and
positive on nonempty open sets, vanishes. -/
theorem eq_zero_of_integral_complexInnerSection_self_eq_zero [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {s : Cₛ^n⟮I; F, V⟯} (hs : IsCompact s.tsupport)
    (h : ∫ x, complexInnerSection s s x ∂μ = 0) : s = 0 := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
  exact eq_zero_of_integral_inner_self_eq_zero (μ := μ) hs
    (by rw [← re_integral_complexInnerSection (.inl hs), h, Complex.zero_re])

/-- When multiplication by $`i` preserves the inner products of the fibres, the complex pairing
$`\langle s, r \rangle_{\mathbb{C}}` ({name}`ContMDiffSection.complexInnerSection`) is
conjugate-linear in {lean}`s`:
$`\langle c s, r \rangle_{\mathbb{C}} = \operatorname{conj}(c) \langle s, r \rangle_{\mathbb{C}}`.
-/
theorem complexInnerSection_smul_left
    (hV : ∀ x (v w : V x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫) (c : ℂ)
    (s r : Cₛ^n⟮I; F, V⟯) (x : M) :
    complexInnerSection (c • s) r x = starRingEnd ℂ c * complexInnerSection s r x := by
  rw [complexInnerSection_apply, complexInnerSection_apply, coe_smul_of_normedAlgebra,
    Pi.smul_apply, TauCeti.extendRCLike_innerₗ_smul_left (hV x)]

/-- *Real and Hermitian orthogonality to a complex space of sections.* When multiplication by $`i`
preserves the inner products of the fibres, a compactly supported section {lean}`r` satisfies
$`\int \langle s, r \rangle_{\mathbb{C}} \, d\mu = 0` for every $`s` in a complex space {lean}`K` of
sections exactly when it satisfies $`\int \langle s(x), r(x) \rangle \, d\mu = 0` for every
$`s \in K`. -/
theorem forall_integral_complexInnerSection_eq_zero_iff [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hV : ∀ x (v w : V x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (K : Submodule ℂ Cₛ^n⟮I; F, V⟯) {r : Cₛ^n⟮I; F, V⟯} (hr : IsCompact r.tsupport) :
    (∀ s ∈ K, ∫ x, complexInnerSection s r x ∂μ = 0) ↔ ∀ s ∈ K, ∫ x, ⟪s x, r x⟫ ∂μ = 0 := by
  refine ⟨fun h s hs ↦ by rw [← re_integral_complexInnerSection (.inr hr), h s hs, Complex.zero_re],
    fun h s hs ↦ ?_⟩
  -- The complex pairing with `i s` is `-i` times the complex pairing with `s`.
  have hI : ∫ x, complexInnerSection (Complex.I • s) r x ∂μ =
      -Complex.I * ∫ x, complexInnerSection s r x ∂μ := by
    simp only [complexInnerSection_smul_left hV, Complex.conj_I, integral_const_mul]
  have him := re_integral_complexInnerSection (μ := μ) (s := Complex.I • s) (.inr hr)
  rw [hI, h _ (K.smul_mem _ hs)] at him
  refine Complex.ext ?_ ?_
  · rw [re_integral_complexInnerSection (.inr hr), h s hs, Complex.zero_re]
  · simpa using him

omit [IsContMDiffRiemannianBundle I n F V] in
/-- Multiplication by a complex-valued function {lean}`f` with real values is symmetric for the
fibre inner products: {lean}`⟪(f • s) x, r x⟫ = ⟪s x, (f • r) x⟫`. -/
theorem real_inner_smul_function_left_eq_real_inner_smul_function_right
    {f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : ∀ x, starRingEnd ℂ (f x) = f x) (s r : Cₛ^n⟮I; F, V⟯)
    (x : M) : ⟪(f • s) x, r x⟫ = ⟪s x, (f • r) x⟫ := by
  simp only [smul_apply_of_normedAlgebra]
  exact TauCeti.real_inner_smul_left_eq_real_inner_smul_right (hf x) _ _

/-- *Expansion of sections in a local Parseval frame.* If sections $`s(k)` satisfy
$`y = \sum_k \langle s(k)(x), y \rangle_{\mathbb{C}} \cdot s(k)(x)` for every vector $`y` of every
fibre over a set {lean}`K`, then every section {lean}`u` supported in {lean}`K` is the finite sum
$`\sum_k \langle s(k), u \rangle_{\mathbb{C}} \cdot s(k)` of the $`s(k)` with complex-valued $`C^n`
coefficients. Such frames exist over every compact set
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame")}`IsCompact.exists_sum_extendRCLike_innerₗ_smul_eq`).
-/
theorem sum_complexInnerSection_smul_eq_of_tsupport_subset {ι : Type*} [Fintype ι]
    {s : ι → Cₛ^n⟮I; F, V⟯} {K : Set M}
    (hs : ∀ x ∈ K, ∀ y : V x,
      ∑ k, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x = y)
    {u : Cₛ^n⟮I; F, V⟯} (hu : u.tsupport ⊆ K) : ∑ k, complexInnerSection (s k) u • s k = u :=
  ext fun x ↦ by
    by_cases hx : x ∈ u.tsupport
    · simp [smul_apply_of_normedAlgebra, hs x (hu hx)]
    · simp [smul_apply_of_normedAlgebra, u.eq_zero_of_notMem_tsupport hx]

end ContMDiffSection

/-! ### The Hermitian pairing of sections of Hermitian bundles -/

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] {n : ℕ∞ω}

/-- The pointwise Hermitian inner product $`x \mapsto \langle s(x), t(x) \rangle_{\mathbb{C}}` of
two sections of a complex bundle with Hermitian fibres whose real parts form a continuous Riemannian
metric, one of which has compact support, is integrable for a measure that is finite on compact
sets. This is the Hermitian counterpart of {name}`ContMDiffSection.integrable_inner`. -/
theorem integrable_inner_complex [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ]
    (hV : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
      IsContinuousRiemannianBundle F V)
    {s t : Cₛ^n⟮I; F, V⟯} (h : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    Integrable (fun x ↦ inner ℂ (s x) (t x)) μ := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
  have := hV
  -- The real and imaginary parts are the real inner products with `t` and with `i t`.
  have hI : IsCompact s.tsupport ∨ IsCompact (Complex.I • t).tsupport :=
    h.imp_right fun ht ↦ ht.of_isClosed_subset (Complex.I • t).isClosed_tsupport
      ((tsupport_subset_iff t.isClosed_tsupport).2 fun x hx ↦ by
        simp [t.eq_zero_of_notMem_tsupport hx])
  refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
  · simpa [real_inner_eq_re_inner ℂ] using integrable_inner (μ := μ) h
  · simpa [real_inner_eq_re_inner ℂ, inner_smul_right] using (integrable_inner (μ := μ) hI).neg

end ContMDiffSection

/-! ### Hermitian pairings of frame vectors -/

open scoped InnerProductSpace

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F E I]

/-- *Hermitian pairings of frame vectors are $`C^n`.* For a complex vector bundle {lean}`E` whose
Hermitian metric is $`C^n`, in the sense that its real part is a $`C^n` Riemannian metric, the
Hermitian pairing $`x \mapsto \langle t_x^{-1} v, t_x^{-1} v' \rangle` of two frame vectors of an
atlas trivialization {lean}`t` is $`C^n` on the base set of {lean}`t`. -/
theorem contMDiffOn_inner_symm_symm
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle I n F E)
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t] (v v' : F) :
    ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ ⟪t.symm x v, t.symm x v'⟫_ℂ) t.baseSet := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle I n F E := hE
  exact ((t.contMDiffOn_section_symm subset_rfl (contMDiffOn_const (c := v))
    ).extendRCLike_innerₗ_bundle (t.contMDiffOn_section_symm subset_rfl
      (contMDiffOn_const (c := v')))).congr fun x _ ↦
        (TauCeti.extendRCLike_innerₗ_eq_inner _ _).symm

end Bundle.Trivialization
