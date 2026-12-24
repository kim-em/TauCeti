/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.ProperSupport
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schwartz kernel of a pseudodifferential operator between vector bundles

Let $`M` be a σ-compact manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex
vector bundles over $`M` with finite-dimensional model fibres $`V` and $`W`, and let
$`P : \Gamma(E) \to \Gamma(F)` be a classical pseudodifferential operator of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`). It acts continuously on the bundle
tests ({name}`TauCeti.BundleTest.sectionPseudodifferentialCLM`), and each output $`P s` is a
distributional section of $`F` ({name}`TauCeti.BundleDistribution.ofSection`), a functional on the
tests $`\varphi` of the $`F`-dual densities $`\operatorname{Hom}(F, |\Lambda|)`. By the Schwartz
kernel theorem with coefficients in vector bundles, $`P` has a distribution kernel that needs no
choice of measure: the Schwartz kernel ({name}`ContinuousLinearMap.sectionSchwartzKernel`) of its
action on bundle tests, the continuous linear map $`K_P` on the bundle tests of the external tensor
product $`\operatorname{Hom}(F, |\Lambda|) \boxtimes E` over $`M \times M`
({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel`), such that

$`K_P(\varphi \boxtimes s) = \int \varphi(P s)`

for every dual-density test $`\varphi` of $`F` and every bundle test $`s` of $`E`
({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`). These values
determine $`K_P` ({forward}`TauCeti.BundleTest.eq_sectionPseudodifferentialKernel_iff`), $`K_P` does
not depend on the order at which $`P` is taken
({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_congr`), and $`K_P` is real-linear in
$`P`. Formally $`P s(x) = \int K_P(x, y) s(y)`.

Through $`|\Lambda_{M\times M}| \cong |\Lambda_M| \boxtimes |\Lambda_M|` this is the kernel with
coefficients in $`F \boxtimes (E^* \otimes |\Lambda|)` of Hörmander, §6.3: the distributional
section $`K_P` of $`F \boxtimes \operatorname{Hom}(E, |\Lambda|)` over $`M \times M`
({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution`) with

$`K_P(\varphi \otimes s) = \int \varphi(P s)`

on the products $`\varphi \otimes s` of a dual-density test $`\varphi` of $`F` and a test $`s` of
$`E` ({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_dualDensityProd`),
which determine it
({forward}`TauCeti.BundleTest.eq_sectionPseudodifferentialKernelDistribution_iff`). Both kernels are
read from each other through the isomorphism of the two spaces of kernel tests
({name}`TauCeti.BundleTest.dualDensityExternalTensorEquiv`), which preserves supports, so they have
the same support
({forward}`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernelDistribution`). So the support
statements below hold for both kernels, and so does the description off the diagonal
({forward}`TauCeti.BundleTest.exists_sectionPseudodifferentialKernelDistribution_eq_of_ne`).

The kernel is singular only along the diagonal, in the following sense.

* *Off the diagonal.* Each pair $`(x, y)` with $`x \ne y` has a neighbourhood $`U` on which $`K_P`
  is the kernel of an operator of order $`-\infty`: there is $`Q` of order $`-\infty` with
  $`K_P \Phi = K_Q \Phi` for every test $`\Phi` supported in $`U`
  ({forward}`TauCeti.BundleTest.exists_sectionPseudodifferentialKernel_eq_of_ne`). Near $`(x, y)`
  the kernel of any continuous operator is the kernel of $`f_1 P g_1`, for smooth cutoffs $`f_1` and
  $`g_1` with disjoint supports ({name}`ContinuousLinearMap.exists_sectionSchwartzKernel_eq_of_ne`),
  and $`Q = f_1 P g_1` has order $`-\infty` by pseudolocality
  ({name}`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`). On a compact
  manifold of positive dimension, with a measure of smooth nonvanishing chart densities, the
  operators of order $`-\infty` are the integral operators with smooth kernels
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel")}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral`).
* *Local operators.* For a local operator $`P`, such as a differential operator or the identity, the
  operator $`f_1 P g_1` is zero, so $`K_P` is supported on the diagonal
  ({forward}`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`). The
  kernel of the identity is the delta section along the diagonal,
  $`K(\varphi \boxtimes s) = \int \varphi(s)`
  ({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_id_externalTensor`,
  {forward}`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_id_subset_diagonal`).

*Cutoffs and restriction to open sets.* The kernel of $`f P g`, for smooth real functions $`f` and
$`g`, is $`K_P` multiplied by $`(x, y) \mapsto f(x) \cdot g(y)`
({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_smul_comp_smul`). For open sets $`O_1`
and $`O_2` of $`M`, the restriction of $`K_P` to $`O_1 \times O_2` and the restriction of $`P` to
the sections supported in $`O_2`, read on $`O_1`, determine each other: $`K_P` vanishes on
$`O_1 \times O_2` exactly when $`P s` vanishes on $`O_1` for every compactly supported section $`s`
supported in $`O_2`
({forward}`TauCeti.BundleTest.disjoint_prod_dsupport_sectionPseudodifferentialKernel_iff`), and the
kernels of $`P` and $`Q` agree on $`O_1 \times O_2` exactly when $`P s` and $`Q s` agree on $`O_1`
for all such $`s` ({forward}`TauCeti.BundleTest.forall_sectionPseudodifferentialKernel_eq_iff`).

Since $`P` is properly supported ({name}`TauCeti.IsSectionProperlySupported`), its kernel has proper
support: the support of $`K_P` meets each $`M \times L` and each $`L \times M`, for $`L \subseteq M`
compact, in a compact set
({forward}`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod`,
{forward}`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ`).
These are the two halves of the comparison between proper support of an operator on bundle tests and
of its kernel
({name}`ContinuousLinearMap.forall_isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod_iff`,
{name}`ContinuousLinearMap.forall_isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ_iff`).

This is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.SchwartzKernel")}`TauCeti.BundleTest.pseudodifferentialKernel`
for operators on scalar functions, which is taken relative to a measure.

## Main declarations

* {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel`: the Schwartz kernel of $`P`.
* {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`,
  {forward}`TauCeti.BundleTest.eq_sectionPseudodifferentialKernel_iff`: its values on external
  tensor products, which determine it; it is independent of the order
  ({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_congr`) and additive and
  real-homogeneous in the operator
  ({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_add`,
  {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_zero`,
  {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_ofReal_smul`).
* {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution`: the Schwartz kernel of
  $`P` as a distributional section of $`F \boxtimes \operatorname{Hom}(E, |\Lambda|)`, with its
  values {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_dualDensityProd`
  on products, which determine it
  ({forward}`TauCeti.BundleTest.eq_sectionPseudodifferentialKernelDistribution_iff`), its
  real-linearity in the operator
  ({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_add`,
  {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_zero`,
  {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_ofReal_smul`), and its
  support {forward}`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernelDistribution`.
* {forward}`TauCeti.BundleTest.exists_sectionPseudodifferentialKernel_eq_of_ne`,
  {forward}`TauCeti.BundleTest.exists_sectionPseudodifferentialKernelDistribution_eq_of_ne`: off the
  diagonal, the kernel is the kernel of an operator of order $`-\infty`.
* {forward}`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`: the kernel
  of a local operator is supported on the diagonal.
* {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_id_externalTensor`: the kernel of the
  identity.
* {forward}`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod`,
  {forward}`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ`:
  the kernel has proper support.
* {forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_smul_comp_smul`: the kernel of a
  cut-off operator.
* {forward}`TauCeti.BundleTest.disjoint_prod_dsupport_sectionPseudodifferentialKernel_iff`,
  {forward}`TauCeti.BundleTest.forall_sectionPseudodifferentialKernel_eq_iff`: the restriction of
  the kernel to $`O_1 \times O_2` and the restriction of the operator determine each other.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §5.2 and §6.3 (the Schwartz kernel theorem, with coefficients in vector bundles
  and densities).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (pseudolocality, and the kernel of a pseudodifferential operator is smooth off the
  diagonal).
-/

public section

noncomputable section

open Bundle Set Filter Topology ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

/-- The *Schwartz kernel* of a classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)`
between vector bundles: the Schwartz kernel ({name}`ContinuousLinearMap.sectionSchwartzKernel`) of
its action on bundle tests, the continuous linear map on the bundle tests of
$`\operatorname{Hom}(F, |\Lambda|) \boxtimes E` over $`M \times M` taking the value
$`\int \varphi(P s)` on $`\varphi \boxtimes s`
({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`). Formally
$`P s(x) = \int K_P(x, y) s(y)`. -/
def sectionPseudodifferentialKernel (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
      (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E) →L[ℝ]
        ℝ :=
  (sectionPseudodifferentialCLM P hP).sectionSchwartzKernel

/-- The Schwartz kernel of {lean}`P` is the Schwartz kernel of its action on bundle tests, so the
API of {name}`ContinuousLinearMap.sectionSchwartzKernel` applies to it. -/
theorem sectionPseudodifferentialKernel_eq_sectionSchwartzKernel
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionPseudodifferentialKernel hP =
      (sectionPseudodifferentialCLM P hP).sectionSchwartzKernel :=
  (rfl)

/-- The defining property of the Schwartz kernel of {lean}`P`: on $`\varphi \boxtimes s` it is the
distributional section $`P s` evaluated on {lean}`φ`. -/
@[simp]
theorem sectionPseudodifferentialKernel_externalTensor
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernel hP (φ.externalTensor s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  (sectionPseudodifferentialCLM P hP).sectionSchwartzKernel_externalTensor φ s

/-- A continuous linear map on the tests of $`\operatorname{Hom}(F, |\Lambda|) \boxtimes E` is the
Schwartz kernel of {lean}`P` exactly when it takes the value $`\int \varphi(P s)` on every
$`\varphi \boxtimes s`. -/
theorem eq_sectionPseudodifferentialKernel_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {K : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
      (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E) →L[ℝ]
        ℝ} :
    K = sectionPseudodifferentialKernel hP ↔ ∀ φ s, K (φ.externalTensor s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  ContinuousLinearMap.eq_sectionSchwartzKernel_iff

/-- The Schwartz kernel of {lean}`P` does not depend on the order {lean}`m` at which {lean}`P` is
taken: kernels of equal operators taken at different orders are equal. -/
theorem sectionPseudodifferentialKernel_congr {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (h : P = Q) :
    sectionPseudodifferentialKernel hP = sectionPseudodifferentialKernel hQ := by
  subst h
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel]
  congr 1
  ext
  simp

/-- The Schwartz kernel is additive in the operator, at any orders. -/
theorem sectionPseudodifferentialKernel_add {m' m'' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : P + Q ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialKernel hPQ =
      sectionPseudodifferentialKernel hP + sectionPseudodifferentialKernel hQ := by
  simp only [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_add hP hQ hPQ, ContinuousLinearMap.sectionSchwartzKernel_add]

/-- The Schwartz kernel of the zero operator is zero. -/
@[simp]
theorem sectionPseudodifferentialKernel_zero
    (h : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialKernel h = 0 := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel, sectionPseudodifferentialCLM_zero,
    ContinuousLinearMap.sectionSchwartzKernel_zero]

/-- The Schwartz kernel is homogeneous in the operator, for real scalars, at any orders. -/
theorem sectionPseudodifferentialKernel_ofReal_smul (c : ℝ) {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : (c : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernel hcP = c • sectionPseudodifferentialKernel hP := by
  simp only [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_ofReal_smul c hP hcP,
    ContinuousLinearMap.sectionSchwartzKernel_smul]

/-! ### The diagonal -/

/-- *The kernel off the diagonal.* Every pair $`(x, y)` with $`x \ne y` has a neighbourhood $`U` on
which the Schwartz kernel of {lean}`P` is the kernel of an operator $`Q` of order $`-\infty`:
$`K_P \Phi = K_Q \Phi` for every test $`\Phi` supported in $`U`. -/
theorem exists_sectionPseudodifferentialKernel_eq_of_ne
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x y : M} (hxy : x ≠ y) :
    ∃ U ∈ 𝓝 (x, y), ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (hQ : Q ∈ sectionSmoothingPseudodifferentialOperators),
      ∀ Φ : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
          (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
          (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E),
        closure {p | Φ p ≠ 0} ⊆ U → sectionPseudodifferentialKernel hP Φ =
          sectionPseudodifferentialKernel
            (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hQ m) Φ := by
  obtain ⟨f₁, g₁, hfg, U, hU, hK⟩ :=
    (sectionPseudodifferentialCLM P hP).exists_sectionSchwartzKernel_eq_of_ne hxy
  -- By pseudolocality `Q = f₁ P g₁` has order `-∞`.
  have hQ : ContMDiffMap.ofReal f₁ • (P ∘ₗ (ContMDiffMap.ofReal g₁ • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators :=
    smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP (by
      rwa [ContMDiffMap.tsupport_ofReal, ContMDiffMap.tsupport_ofReal])
  refine ⟨U, hU, _, hQ, fun Φ hΦ ↦ ?_⟩
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel, hK Φ hΦ,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_smul_comp_smul hP]

/-- *The kernel of a local operator is supported on the diagonal.* If {lean}`P` is local, as
differential operators are, so that $`P s` vanishes near every point near which $`s` vanishes, then
the Schwartz kernel of {lean}`P` vanishes on the tests supported off the diagonal of $`M \times M`.
-/
theorem dsupport_sectionPseudodifferentialKernel_subset_diagonal
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) →
      P s x = 0) :
    dsupport (sectionPseudodifferentialKernel hP) ⊆ diagonal M :=
  (sectionPseudodifferentialCLM P hP).dsupport_sectionSchwartzKernel_subset_diagonal
    fun s x hs ↦ by
      rw [sectionPseudodifferentialCLM_apply]
      exact hloc _ x (hs.mono fun y hy ↦ by simpa using hy)

/-- *The kernel of the identity* is the delta section along the diagonal: on $`\varphi \boxtimes s`
it is the pairing $`\int \varphi(s)` of {lean}`φ` with the values of {lean}`s` on the diagonal. -/
theorem sectionPseudodifferentialKernel_id_externalTensor
    (h : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
      id_mem_sectionClassicalPseudodifferentialOperators)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernel h (φ.externalTensor s) =
      BundleDistribution.ofSection _ V (⇑s) φ := by
  rw [sectionPseudodifferentialKernel_externalTensor, sectionPseudodifferentialCLM_id,
    ContinuousLinearMap.id_apply]

/-- The kernel of the identity is supported on the diagonal. -/
theorem dsupport_sectionPseudodifferentialKernel_id_subset_diagonal
    (h : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
      id_mem_sectionClassicalPseudodifferentialOperators) :
    dsupport (sectionPseudodifferentialKernel h) ⊆ diagonal M :=
  dsupport_sectionPseudodifferentialKernel_subset_diagonal h fun _ _ hs ↦ hs.self_of_nhds

/-! ### Cutoffs and restriction to open sets -/

/-- *The kernel of a cut-off operator.* The Schwartz kernel of $`f P g`, for smooth real functions
{lean}`f` and {lean}`g`, is the kernel of {lean}`P` multiplied by $`(x, y) \mapsto f(x) \cdot g(y)`:
$`K_{f P g}(x, y) = f(x) K_P(x, y) g(y)`. -/
theorem sectionPseudodifferentialKernel_smul_comp_smul
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ContMDiffMap.ofReal f • (P ∘ₗ (ContMDiffMap.ofReal g • LinearMap.id)) ∈
      sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernel hQ =
      sectionPseudodifferentialKernel hP ∘L smulLeftCLM (F := ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
        (V := ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E)
        (f.mulProd g) := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_smul_comp_smul hP,
    ContinuousLinearMap.sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel]

omit [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- The compactly supported sections supported in a set {lean}`O` are the sections underlying the
bundle tests supported in {lean}`O`, and {lean}`P` acts on them as on bundle tests. -/
private theorem forall_sectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {O : Set M}
    {p : (x : M) → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → F x → Prop} :
    (∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E, closure {y | t y ≠ 0} ⊆ O →
      ∀ x, p x ((ofCompactlySupported _ V E).symm t).val (sectionPseudodifferentialCLM P hP t x)) ↔
      ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ O →
        ∀ x, p x s (P s x) := by
  refine ⟨fun h s hs hsO x ↦ ?_, fun h t ht x ↦ ?_⟩
  · -- The bundle test of `s` has `s` as its underlying section.
    have h' := h (ofCompactlySupported _ V E ⟨s, ContMDiffSection.mem_compactlySupported.2 hs⟩)
      (by simpa [ContMDiffSection.tsupport_def] using hsO) x
    rwa [sectionPseudodifferentialCLM_apply, LinearEquiv.symm_apply_apply] at h'
  · rw [sectionPseudodifferentialCLM_apply]
    exact h _ (ContMDiffSection.mem_compactlySupported.1
      ((ofCompactlySupported _ V E).symm t).property) (by rwa [ContMDiffSection.tsupport_def]) x

/-- *The kernel vanishes on $`O_1 \times O_2` exactly when the restriction of the operator does.*
For open sets {lean}`O₁` and {lean}`O₂` of {lean}`M`, the support of the Schwartz kernel of
{lean}`P` misses $`O_1 \times O_2` exactly when $`P s` vanishes on {lean}`O₁` for every compactly
supported section $`s` supported in {lean}`O₂`. -/
theorem disjoint_prod_dsupport_sectionPseudodifferentialKernel_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {O₁ O₂ : Set M} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) :
    Disjoint (O₁ ×ˢ O₂) (dsupport (sectionPseudodifferentialKernel hP)) ↔
      ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ O₂ →
        ∀ x ∈ O₁, P s x = 0 := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    ContinuousLinearMap.disjoint_prod_dsupport_sectionSchwartzKernel_iff _ hO₁ hO₂]
  exact forall_sectionPseudodifferentialCLM_iff hP (p := fun x _ v ↦ x ∈ O₁ → v = 0)

/-- *The restriction of the kernel to $`O_1 \times O_2` is determined by the restriction of the
operator, and conversely.* For open sets {lean}`O₁` and {lean}`O₂` of {lean}`M`, the Schwartz
kernels of {lean}`P` and {lean}`Q`, taken at any orders, agree on the tests supported in
$`O_1 \times O_2` exactly when $`P s` and $`Q s` agree on {lean}`O₁` for every compactly supported
section $`s` supported in {lean}`O₂`. -/
theorem forall_sectionPseudodifferentialKernel_eq_iff {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') {O₁ O₂ : Set M} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) :
    (∀ Φ : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
        (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
        (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E),
        closure {p | Φ p ≠ 0} ⊆ O₁ ×ˢ O₂ →
          sectionPseudodifferentialKernel hP Φ = sectionPseudodifferentialKernel hQ Φ) ↔
      ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ O₂ →
        ∀ x ∈ O₁, P s x = Q s x := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    ContinuousLinearMap.forall_sectionSchwartzKernel_eq_iff _ _ hO₁ hO₂]
  refine Iff.trans (forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_)
    (forall_sectionPseudodifferentialCLM_iff hP (p := fun x s v ↦ x ∈ O₁ → v = Q s x))
  rw [sectionPseudodifferentialCLM_apply hQ]

/-! ### Proper support -/

/-- *The kernel of a pseudodifferential operator has proper support over the second factor.* The
support of the Schwartz kernel of {lean}`P` meets each $`M \times L`, for $`L \subseteq M` compact,
in a compact set. -/
theorem isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {L : Set M} (hL : IsCompact L) :
    IsCompact (dsupport (sectionPseudodifferentialKernel hP) ∩ univ ×ˢ L) :=
  ContinuousLinearMap.isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod _
    (fun _ hL ↦ exists_isCompact_forall_tsupport_sectionPseudodifferentialCLM_subset hP hL) hL

/-- *The kernel of a pseudodifferential operator has proper support over the first factor.* The
support of the Schwartz kernel of {lean}`P` meets each $`K \times M`, for $`K \subseteq M` compact,
in a compact set. -/
theorem isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K : Set M} (hK : IsCompact K) :
    IsCompact (dsupport (sectionPseudodifferentialKernel hP) ∩ K ×ˢ univ) :=
  ContinuousLinearMap.isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ _
    (fun _ hK ↦ exists_isCompact_forall_sectionPseudodifferentialCLM_apply_eq_zero hP hK) hK

/-! ### The kernel as a distributional section -/

/-- The *Schwartz kernel* of a classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)`
as a distributional section of $`F \boxtimes \operatorname{Hom}(E, |\Lambda|)` over $`M \times M`,
the kernel with coefficients in $`F \boxtimes (E^* \otimes |\Lambda|)` of Hörmander, §6.3: it takes
the value $`\int \varphi(P s)` on the product $`\varphi \otimes s` of a dual-density test $`\varphi`
of {lean}`F` and a test $`s` of {lean}`E`
({forward}`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_dualDensityProd`). It is
the kernel {name}`TauCeti.BundleTest.sectionPseudodifferentialKernel`, read on the isomorphic tests
of the $`F \boxtimes \operatorname{Hom}(E, |\Lambda|)`-dual densities. -/
def sectionPseudodifferentialKernelDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleDistribution (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
      (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E) :=
  (sectionPseudodifferentialCLM P hP).sectionSchwartzKernelDistribution

/-- The kernel of {lean}`P` as a distributional section is the kernel of its action on bundle tests,
so the API of {name}`ContinuousLinearMap.sectionSchwartzKernelDistribution` applies to it. -/
theorem sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionPseudodifferentialKernelDistribution hP =
      (sectionPseudodifferentialCLM P hP).sectionSchwartzKernelDistribution :=
  (rfl)

/-- The kernel of {lean}`P` as a distributional section is its Schwartz kernel on the tests of
$`\operatorname{Hom}(F, |\Lambda|) \boxtimes E`, read through
{name}`TauCeti.BundleTest.dualDensityExternalTensorEquiv`. -/
theorem sectionPseudodifferentialKernelDistribution_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (Φ : DualDensityTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
      (ProjectiveTensor ℝ W (V →L[ℝ] ℝ))
      (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E)) :
    sectionPseudodifferentialKernelDistribution hP Φ = sectionPseudodifferentialKernel hP
      ((dualDensityExternalTensorEquiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) W F V
        E).symm Φ) :=
  ContinuousLinearMap.sectionSchwartzKernelDistribution_apply _ Φ

/-- The defining property of the kernel of {lean}`P` as a distributional section: on the product
$`\varphi \otimes s` it is the distributional section $`P s` evaluated on {lean}`φ`. -/
@[simp]
theorem sectionPseudodifferentialKernelDistribution_dualDensityProd
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernelDistribution hP (φ.dualDensityProd s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  ContinuousLinearMap.sectionSchwartzKernelDistribution_dualDensityProd _ φ s

/-- A distributional section of $`F \boxtimes \operatorname{Hom}(E, |\Lambda|)` is the kernel of
{lean}`P` exactly when it takes the value $`\int \varphi(P s)` on every product
$`\varphi \otimes s`. -/
theorem eq_sectionPseudodifferentialKernelDistribution_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {K : BundleDistribution (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
      (ProjectiveTensor ℝ W (V →L[ℝ] ℝ))
      (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E)} :
    K = sectionPseudodifferentialKernelDistribution hP ↔ ∀ φ s, K (φ.dualDensityProd s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  ContinuousLinearMap.eq_sectionSchwartzKernelDistribution_iff

/-- The kernel of {lean}`P` as a distributional section does not depend on the order {lean}`m` at
which {lean}`P` is taken. -/
theorem sectionPseudodifferentialKernelDistribution_congr {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (h : P = Q) :
    sectionPseudodifferentialKernelDistribution hP =
      sectionPseudodifferentialKernelDistribution hQ := by
  subst h
  rw [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution]
  congr 1
  ext
  simp

/-- The kernel of {lean}`P` as a distributional section is additive in the operator, at any orders.
-/
theorem sectionPseudodifferentialKernelDistribution_add {m' m'' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : P + Q ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialKernelDistribution hPQ =
      sectionPseudodifferentialKernelDistribution hP +
        sectionPseudodifferentialKernelDistribution hQ := by
  simp only [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialCLM_add hP hQ hPQ,
    ContinuousLinearMap.sectionSchwartzKernelDistribution_add]

/-- The kernel of the zero operator as a distributional section is zero. -/
@[simp]
theorem sectionPseudodifferentialKernelDistribution_zero
    (h : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialKernelDistribution h = 0 := by
  rw [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialCLM_zero, ContinuousLinearMap.sectionSchwartzKernelDistribution_zero]

/-- The kernel of {lean}`P` as a distributional section is homogeneous in the operator, for real
scalars, at any orders. -/
theorem sectionPseudodifferentialKernelDistribution_ofReal_smul (c : ℝ) {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : (c : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernelDistribution hcP =
      c • sectionPseudodifferentialKernelDistribution hP := by
  simp only [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialCLM_ofReal_smul c hP hcP,
    ContinuousLinearMap.sectionSchwartzKernelDistribution_smul]

/-- The kernel of {lean}`P` as a distributional section has the support of its Schwartz kernel on
the tests of $`\operatorname{Hom}(F, |\Lambda|) \boxtimes E`. So it is supported on the diagonal
when {lean}`P` is local
({name}`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`) and has proper
support
({name}`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod`,
{name}`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ`). -/
@[simp]
theorem dsupport_sectionPseudodifferentialKernelDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    dsupport (sectionPseudodifferentialKernelDistribution hP) =
      dsupport (sectionPseudodifferentialKernel hP) :=
  ContinuousLinearMap.dsupport_sectionSchwartzKernelDistribution _

/-- *The kernel off the diagonal*, as a distributional section. Each pair $`(x, y)` with $`x \ne y`
has a neighbourhood $`U` on which the kernel of {lean}`P` is the kernel of an operator $`Q` of order
$`-\infty`: $`K_P \Phi = K_Q \Phi` for every test $`\Phi` of the
$`F \boxtimes \operatorname{Hom}(E, |\Lambda|)`-dual densities supported in $`U`. -/
theorem exists_sectionPseudodifferentialKernelDistribution_eq_of_ne
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x y : M} (hxy : x ≠ y) :
    ∃ U ∈ 𝓝 (x, y), ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (hQ : Q ∈ sectionSmoothingPseudodifferentialOperators),
      ∀ Φ : DualDensityTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
          (ProjectiveTensor ℝ W (V →L[ℝ] ℝ))
          (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E),
        closure {p | Φ p ≠ 0} ⊆ U → sectionPseudodifferentialKernelDistribution hP Φ =
          sectionPseudodifferentialKernelDistribution
            (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hQ m) Φ := by
  obtain ⟨U, hU, Q, hQ, hK⟩ := exists_sectionPseudodifferentialKernel_eq_of_ne hP hxy
  refine ⟨U, hU, Q, hQ, fun Φ hΦ ↦ ?_⟩
  rw [sectionPseudodifferentialKernelDistribution_apply,
    sectionPseudodifferentialKernelDistribution_apply]
  exact hK _ (by rwa [tsupport_dualDensityExternalTensorEquiv_symm])

end TauCeti.BundleTest
