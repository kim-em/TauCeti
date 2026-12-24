/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import scripts.DocRoles

set_option doc.verso true

/-!
# Density transposes of continuous linear maps between bundle tests

Let $`M` and $`N` be smooth manifolds with finite-dimensional models, with density lines
$`|\Lambda|_M` and $`|\Lambda|_N`, and let $`V \to M` and $`W \to N` be smooth real vector bundles.
A *density transpose* of a continuous linear map $`A : \Gamma_c(W) \to \Gamma_c(V)` between bundle
tests is a continuous linear map
$`B : \Gamma_c(\operatorname{Hom}(V, |\Lambda|_M)) \to \Gamma_c(\operatorname{Hom}(W, |\Lambda|_N))`
between the dual-density tests with

$`\int (B \varphi)(t) = \int \varphi(A(t))`

for every dual-density test $`\varphi` of $`V` and every test $`t` of $`W`
({forward}`ContinuousLinearMap.IsDensityTranspose`). The integrals are integrals of compactly
supported densities ({name}`TauCeti.integralDensity`), with no choice of measure or metric. The
density transpose is the operator through which $`A` acts on distributional sections of $`W`, which
are functionals on the dual-density tests.

When $`N` is a boundaryless Hausdorff $`\sigma`-compact manifold and $`W` has finite rank, a density
transpose is unique when it exists ({forward}`ContinuousLinearMap.IsDensityTranspose.unique`), since
a dual-density test is determined by its pairings with the bundle tests
({name}`TauCeti.BundleTest.ofSectionApplyCLM_injective`). The density transpose
{forward}`ContinuousLinearMap.densityTranspose` picks it, and is $`0` if there is none. This mirrors
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic")}`LinearMap.IsDensityTranspose`
and
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic")}`LinearMap.densityTranspose`
for operators on all smooth sections.

The density transpose is what extends $`A` to distributional sections, the continuous linear
functionals on the dual-density tests ({name}`TauCeti.BundleDistribution`): the continuous linear
map {forward}`ContinuousLinearMap.extendBundleDistributionCLM` applied to $`A` sends $`T` to
$`T \circ A^t`. When $`A` has a density transpose this extends $`A`: the distributional section of a
test $`t` goes to that of $`A(t)`
({forward}`ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`), through
the criterion that $`T \mapsto T \circ A^t` sends the distributional section of $`u` to that of $`v`
when $`\int (A^t \varphi)(u) = \int \varphi(v)` for every $`\varphi`
({forward}`ContinuousLinearMap.extendBundleDistributionCLM_ofSection_of_integralDensity_eq`). If
$`A^t` has finite propagation, so that for each compact $`L \subseteq N` the values of
$`A^t \varphi` on $`L` only depend on $`\varphi` near a fixed compact set, then
$`T \mapsto T \circ A^t` sends distributional sections of compact support to distributional sections
of compact support ({forward}`ContinuousLinearMap.isCompact_dsupport_extendBundleDistributionCLM`).

## Main declarations

* {forward}`ContinuousLinearMap.IsDensityTranspose`: $`B` is a density transpose of $`A`.
* {forward}`ContinuousLinearMap.densityTranspose`: the density transpose of a continuous linear map
  between bundle tests, when there is one, and $`0` otherwise.
* {forward}`ContinuousLinearMap.integralDensity_densityTranspose_apply`: its defining identity.
* {forward}`ContinuousLinearMap.IsDensityTranspose.unique`: a density transpose is unique.
* {forward}`ContinuousLinearMap.IsDensityTranspose.densityTranspose_eq_iff`: the defining identity
  characterizes the density transpose.
* {forward}`ContinuousLinearMap.IsDensityTranspose.comp`,
  {forward}`ContinuousLinearMap.densityTranspose_comp`: density transposition reverses composition.
* {forward}`ContinuousLinearMap.IsDensityTranspose.sub`,
  {forward}`ContinuousLinearMap.densityTranspose_sub`: density transposition is compatible with
  differences.
* {forward}`ContinuousLinearMap.extendBundleDistributionCLM`: the action $`T \mapsto T \circ A^t` of
  $`A` on distributional sections, compatible with composition and differences
  ({forward}`ContinuousLinearMap.extendBundleDistributionCLM_comp`,
  {forward}`ContinuousLinearMap.extendBundleDistributionCLM_sub`).
* {forward}`ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`: when $`A`
  has a density transpose, this action extends $`A` from tests to distributional sections.
* {forward}`ContinuousLinearMap.isCompact_dsupport_extendBundleDistributionCLM`: when $`A^t` has
  finite propagation, this action preserves compactly supported distributional sections.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §5.2 (properly supported kernels and their action on distributions of compact
  support) and §6.3 (operators between sections of vector bundles and their transposes on
  dual-density sections).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff CompactConvergenceCLM

namespace ContinuousLinearMap

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- A continuous linear map
$`B : \Gamma_c(\operatorname{Hom}(V, |\Lambda|_M)) \to \Gamma_c(\operatorname{Hom}(W, |\Lambda|_N))`
between the dual-density tests is a _density transpose_ of a continuous linear map
$`A : \Gamma_c(W) \to \Gamma_c(V)` between bundle tests if
$`\int (B \varphi)(t) = \int \varphi(A(t))` for every dual-density test $`\varphi` of {lean}`V` and
every test $`t` of {lean}`W`. The integrals are integrals of densities
({name}`TauCeti.integralDensity`), with no choice of measure or metric. This mirrors
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic")}`LinearMap.IsDensityTranspose`
for operators on all smooth sections. -/
def IsDensityTranspose (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W) : Prop :=
  ∀ φ t, integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x)

open Classical in
/-- The *density transpose* $`A^t` of a continuous linear map $`A : \Gamma_c(W) \to \Gamma_c(V)`
between bundle tests: a continuous linear map between the dual-density tests with
$`\int (A^t \varphi)(t) = \int \varphi(A(t))` ({name}`ContinuousLinearMap.IsDensityTranspose`), if
there is one, and $`0` otherwise. It is unique when it exists
({forward}`ContinuousLinearMap.IsDensityTranspose.unique`). This mirrors
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic")}`LinearMap.densityTranspose`,
the density transpose of an operator on all smooth sections. -/
def densityTranspose (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W :=
  if h : ∃ B, A.IsDensityTranspose B then h.choose else 0

variable {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
  {B B₁ : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}

/-- Unfolding {name}`ContinuousLinearMap.IsDensityTranspose`: {lean}`B` is a density transpose of
{lean}`A` if and only if $`\int (B \varphi)(t) = \int \varphi(A(t))` for every dual-density test
$`\varphi` of {lean}`V` and every test $`t` of {lean}`W`. -/
theorem isDensityTranspose_iff : A.IsDensityTranspose B ↔
    ∀ φ t, integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x) :=
  Iff.rfl

/-- A continuous linear map between bundle tests without a density transpose has density
transpose $`0` by convention. -/
theorem densityTranspose_eq_zero_of_not_exists (h : ¬∃ B, A.IsDensityTranspose B) :
    A.densityTranspose = 0 := by
  simp only [densityTranspose, h, ↓reduceDIte]

/-- If {lean}`A` has a density transpose, then {lean}`ContinuousLinearMap.densityTranspose A` is
one. -/
theorem IsDensityTranspose.isDensityTranspose_densityTranspose (h : A.IsDensityTranspose B) :
    A.IsDensityTranspose A.densityTranspose := by
  have h' : ∃ B, A.IsDensityTranspose B := ⟨B, h⟩
  simp only [densityTranspose, h', ↓reduceDIte]
  exact h'.choose_spec

/-- *The defining identity of the density transpose*: if {lean}`A` has a density transpose, then
$`\int (A^t \varphi)(t) = \int \varphi(A(t))` for every dual-density test {lean}`φ` of {lean}`V` and
every test {lean}`t` of {lean}`W`. -/
theorem integralDensity_densityTranspose_apply (hA : ∃ B, A.IsDensityTranspose B)
    (φ : DualDensityTest I M F V) (t : BundleTest J F' W) :
    integralDensity (fun y ↦ A.densityTranspose φ y (t y)) =
      integralDensity fun x ↦ φ x (A t x) :=
  hA.choose_spec.isDensityTranspose_densityTranspose φ t

section Comp

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H'' L] [IsManifold K ∞ L]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [ContMDiffVectorBundle ∞ F'' U K]
  {R : BundleTest I F V →L[ℝ] BundleTest K F'' U}
  {S : DualDensityTest K L F'' U →L[ℝ] DualDensityTest I M F V}

/-- *Density transposition reverses composition.* If {lean}`B` is a density transpose of {lean}`A`
and {lean}`S` one of {lean}`R`, then $`B \circ S` is a density transpose of $`R \circ A`. Unlike
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.Basic")}`LinearMap.IsDensityTranspose.comp`,
no support condition is needed, since the pairings of bundle tests with dual-density tests are
always defined. -/
theorem IsDensityTranspose.comp (hR : R.IsDensityTranspose S) (hA : A.IsDensityTranspose B) :
    (R ∘L A).IsDensityTranspose (B ∘L S) := fun φ t ↦
  (hA (S φ) t).trans (hR φ (A t))

end Comp

/-- The identity is its own density transpose. -/
theorem isDensityTranspose_id :
    (ContinuousLinearMap.id ℝ (BundleTest I F V)).IsDensityTranspose
      (ContinuousLinearMap.id ℝ (DualDensityTest I M F V)) := fun _ _ ↦ rfl

/-! ### The action on distributional sections -/

/-- *The action of an operator between bundle tests on distributional sections.* A continuous linear
map $`A : \Gamma_c(W) \to \Gamma_c(V)` sends a distributional section $`T` of {lean}`W`, a
continuous linear functional on the dual-density tests of {lean}`W`, to the distributional section
$`T \circ A^t` of {lean}`V`, where $`A^t` is its density transpose
({name}`ContinuousLinearMap.densityTranspose`). When {lean}`A` has a density transpose this extends
{lean}`A` ({forward}`ContinuousLinearMap.IsDensityTranspose.extendBundleDistributionCLM_ofSection`).
-/
def extendBundleDistributionCLM (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    BundleDistribution J N F' W →L[ℝ] BundleDistribution I M F V :=
  A.densityTranspose.precompCompactConvergenceCLM ℝ

/-- The action of {lean}`A` on a distributional section {lean}`T` evaluates {lean}`T` at the density
transpose of the test. -/
@[simp]
theorem extendBundleDistributionCLM_apply (T : BundleDistribution J N F' W)
    (φ : DualDensityTest I M F V) :
    A.extendBundleDistributionCLM T φ = T (A.densityTranspose φ) :=
  precompCompactConvergenceCLM_apply_apply _ _ _

variable [T2Space M] [T2Space N] in
open BundleTest Filter Topology in
/-- *An operator whose density transpose has finite propagation preserves compactly supported
distributional sections.* Let $`A : \Gamma_c(W) \to \Gamma_c(V)` be a continuous linear map between
bundle tests, and suppose that for every compact $`L \subseteq N` there is a compact
$`L' \subseteq M` such that $`A^t \varphi` vanishes on $`L` whenever the dual-density test
$`\varphi` vanishes near $`L'`. Then its action $`T \mapsto T \circ A^t` on distributional sections
({name}`ContinuousLinearMap.extendBundleDistributionCLM`) sends a distributional section of compact
support to one of compact support. -/
theorem isCompact_dsupport_extendBundleDistributionCLM
    (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (hA : ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ ∀ φ : DualDensityTest I M F V,
      (∀ᶠ x in 𝓝ˢ L', φ x = 0) → ∀ y ∈ L, A.densityTranspose φ y = 0)
    {T : BundleDistribution J N F' W} (hT : IsCompact (dsupport T)) :
    IsCompact (dsupport (A.extendBundleDistributionCLM T)) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  -- A compact neighbourhood `L` of the support of `T`, and the compact `L' ⊆ M` such that `Aᵗ φ`
  -- vanishes on `L` whenever `φ` vanishes near `L'`.
  obtain ⟨L, hL, hTL⟩ := exists_compact_superset hT
  obtain ⟨L', hL', hAL'⟩ := hA L hL
  refine hL'.of_isClosed_subset (isClosed_dsupport _) fun x hx ↦ by_contra fun hxL' ↦ ?_
  -- `A T` vanishes off `L'`: a dual-density test `φ` supported off `L'` vanishes near `L'`, so
  -- `Aᵗ φ` vanishes on `L`, a neighbourhood of the support of `T`.
  refine (notMem_dsupport_iff.2 ⟨L'ᶜ, hL'.isClosed.isOpen_compl, hxL',
    isVanishingOn_iff.2 fun φ hφ ↦ ?_⟩) hx
  have hAφ : ∀ y ∈ L, A.densityTranspose φ y = 0 := hAL' φ <| mem_nhdsSet_iff_exists.2
    ⟨(closure {x | φ x ≠ 0})ᶜ, isClosed_closure.isOpen_compl, Set.subset_compl_comm.1 hφ,
      fun x hx ↦ not_not.1 fun h ↦ hx (subset_closure h)⟩
  rw [extendBundleDistributionCLM_apply]
  refine map_eq_zero_of_disjoint_dsupport T (Set.disjoint_of_subset_right hTL
    (Set.subset_compl_iff_disjoint_right.1 ?_))
  exact closure_minimal (fun y hy hyL ↦ hy (hAφ y (interior_subset hyL)))
    isOpen_interior.isClosed_compl

section Extension

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]

/-- The action of {lean}`A` on distributional sections sends the distributional section of a locally
integrable section {lean}`u` of {lean}`W` to that of a locally integrable section {lean}`v` of
{lean}`V` as soon as $`\int (A^t \varphi)(u) = \int \varphi(v)` for every dual-density test
$`\varphi` of {lean}`V`.
-/
theorem extendBundleDistributionCLM_ofSection_of_integralDensity_eq {u : (y : N) → W y}
    {v : (x : M) → V x} (hu : LocallyIntegrableSection J F' u)
    (hv : LocallyIntegrableSection I F v)
    (h : ∀ φ, integralDensity (fun y ↦ A.densityTranspose φ y (u y)) =
      integralDensity fun x ↦ φ x (v x)) :
    A.extendBundleDistributionCLM (BundleDistribution.ofSection J F' u) =
      BundleDistribution.ofSection I F v := by
  refine DFunLike.ext _ _ fun φ ↦ ?_
  rw [extendBundleDistributionCLM_apply, BundleDistribution.ofSection_apply hu,
    BundleDistribution.ofSection_apply hv]
  exact h φ

/-- *Operators with a density transpose extend to distributional sections.* If {lean}`A` has a
density transpose, its action on distributional sections sends the distributional section of a
test {lean}`t` of {lean}`W` to the distributional section of {lean}`A t`. -/
theorem IsDensityTranspose.extendBundleDistributionCLM_ofSection (h : A.IsDensityTranspose B)
    (t : BundleTest J F' W) :
    A.extendBundleDistributionCLM (BundleDistribution.ofSection J F' (⇑t)) =
      BundleDistribution.ofSection I F (⇑(A t)) :=
  extendBundleDistributionCLM_ofSection_of_integralDensity_eq
    (t.contMDiff.continuous.locallyIntegrableSection J)
    ((A t).contMDiff.continuous.locallyIntegrableSection I) fun φ ↦
      h.isDensityTranspose_densityTranspose φ t

end Extension

/-- *Density transposition is compatible with differences.* If {lean}`B` is a density transpose of
{lean}`A` and {lean}`B'` one of {lean}`A'`, then $`B - B'` is a density transpose of $`A - A'`. -/
theorem IsDensityTranspose.sub {A' : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {B' : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}
    (hA : A.IsDensityTranspose B) (hA' : A'.IsDensityTranspose B') :
    (A - A').IsDensityTranspose (B - B') := fun φ t ↦ by
  borelize E
  borelize E'
  have hl : (fun y ↦ (B - B') φ y (t y) : RoughDensity J N (Module.finrank ℝ E')) =
      (fun y ↦ B φ y (t y)) - fun y ↦ B' φ y (t y) := by
    funext y
    rw [_root_.sub_apply, BundleTest.sub_apply, _root_.sub_apply, Pi.sub_apply]
  have hr : (fun x ↦ φ x ((A - A') t x) : RoughDensity I M (Module.finrank ℝ E)) =
      (fun x ↦ φ x (A t x)) - fun x ↦ φ x (A' t x) := by
    funext x
    rw [_root_.sub_apply, BundleTest.sub_apply, map_sub, Pi.sub_apply]
  -- The pairings of dual-density tests with bundle tests are integrable, so the defining
  -- identity of a density transpose is additive.
  have ht := t.contMDiff.continuous.locallyIntegrableSection J
  rw [hl, hr, integralDensity_sub (ht.integrableDensity _) (ht.integrableDensity _),
    integralDensity_sub
      ((A t).contMDiff.continuous.locallyIntegrableSection I |>.integrableDensity φ)
      ((A' t).contMDiff.continuous.locallyIntegrableSection I |>.integrableDensity φ),
    hA φ t, hA' φ t]

end

section Uniqueness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
  {B B₁ B₂ : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}

/-- *Uniqueness of the density transpose*: a continuous linear map between bundle tests has at
most one density transpose, since a dual-density test is determined by its pairings with the
bundle tests ({name}`TauCeti.BundleTest.ofSectionApplyCLM_injective`). -/
theorem IsDensityTranspose.unique (h₁ : A.IsDensityTranspose B₁) (h₂ : A.IsDensityTranspose B₂) :
    B₁ = B₂ := by
  refine ext fun φ ↦ BundleTest.ofSectionApplyCLM_injective (ext fun t ↦ ?_)
  rw [BundleTest.ofSectionApplyCLM_apply, BundleTest.ofSectionApplyCLM_apply,
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    h₁, h₂]

/-- A density transpose of {lean}`A` is {lean}`ContinuousLinearMap.densityTranspose A`. -/
theorem IsDensityTranspose.densityTranspose_eq (h : A.IsDensityTranspose B) :
    A.densityTranspose = B :=
  h.isDensityTranspose_densityTranspose.unique h

/-- If {lean}`A` has a density transpose, then {lean}`ContinuousLinearMap.densityTranspose A` is
characterized as the density transpose of {lean}`A`. -/
theorem IsDensityTranspose.densityTranspose_eq_iff (h : A.IsDensityTranspose B) :
    A.densityTranspose = B₁ ↔ A.IsDensityTranspose B₁ := by
  rw [h.densityTranspose_eq]
  exact ⟨fun h' ↦ h' ▸ h, h.unique⟩

/-- {lean}`B` is a density transpose of {lean}`A` exactly when {lean}`A` has one and {lean}`B` is
{lean}`A.densityTranspose`. -/
theorem isDensityTranspose_iff_densityTranspose_eq :
    A.IsDensityTranspose B ↔ (∃ B', A.IsDensityTranspose B') ∧ A.densityTranspose = B :=
  ⟨fun h ↦ ⟨⟨B, h⟩, h.densityTranspose_eq⟩, fun ⟨⟨_, h⟩, hB⟩ ↦
    hB ▸ h.isDensityTranspose_densityTranspose⟩

/-- The density transpose of the identity is the identity. -/
@[simp]
theorem densityTranspose_id :
    (ContinuousLinearMap.id ℝ (BundleTest J F' W)).densityTranspose =
      ContinuousLinearMap.id ℝ (DualDensityTest J N F' W) :=
  isDensityTranspose_id.densityTranspose_eq

/-- The action on distributional sections of the identity is the identity. -/
@[simp]
theorem extendBundleDistributionCLM_id :
    (ContinuousLinearMap.id ℝ (BundleTest J F' W)).extendBundleDistributionCLM =
      ContinuousLinearMap.id ℝ (BundleDistribution J N F' W) := by
  ext T φ
  simp

section Sub

omit [MeasurableSpace E'] [BorelSpace E']

variable {A' : BundleTest J F' W →L[ℝ] BundleTest I F V}

/-- *The density transpose of a difference* of operators with density transposes is the
difference of their density transposes. -/
theorem densityTranspose_sub (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) :
    (A - A').densityTranspose = A.densityTranspose - A'.densityTranspose := by
  borelize E'
  exact (hA.choose_spec.isDensityTranspose_densityTranspose.sub
    hA'.choose_spec.isDensityTranspose_densityTranspose).densityTranspose_eq

/-- *The action on distributional sections of a difference* is the difference of the actions,
when both operators have density transposes. -/
theorem extendBundleDistributionCLM_sub (hA : ∃ B, A.IsDensityTranspose B)
    (hA' : ∃ B, A'.IsDensityTranspose B) :
    (A - A').extendBundleDistributionCLM =
      A.extendBundleDistributionCLM - A'.extendBundleDistributionCLM := by
  ext T φ
  simp [densityTranspose_sub hA hA']

end Sub

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H'' L] [IsManifold K ∞ L]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [ContMDiffVectorBundle ∞ F'' U K] {R : BundleTest I F V →L[ℝ] BundleTest K F'' U}

/-- *Density transposition reverses composition.* If $`A : \Gamma_c(W) \to \Gamma_c(V)` and
$`R : \Gamma_c(V) \to \Gamma_c(U)` have density transposes, then the density transpose of
$`R \circ A` is $`A^t \circ R^t`. -/
theorem densityTranspose_comp (hR : ∃ S, R.IsDensityTranspose S)
    (hA : ∃ B, A.IsDensityTranspose B) :
    (R ∘L A).densityTranspose = A.densityTranspose ∘L R.densityTranspose :=
  (hR.choose_spec.isDensityTranspose_densityTranspose.comp
    hA.choose_spec.isDensityTranspose_densityTranspose).densityTranspose_eq

/-- *The action on distributional sections of a composite* is the composite of the actions, when
both operators have density transposes. The operators may pass through bundle tests over a third
manifold. -/
theorem extendBundleDistributionCLM_comp (hR : ∃ S, R.IsDensityTranspose S)
    (hA : ∃ B, A.IsDensityTranspose B) :
    (R ∘L A).extendBundleDistributionCLM =
      R.extendBundleDistributionCLM ∘L A.extendBundleDistributionCLM := by
  ext T φ
  simp [densityTranspose_comp hR hA]

end Uniqueness

end ContinuousLinearMap
