/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.KernelOperator
import scripts.DocRoles

set_option doc.verso true

/-!
# The transpose of a Schwartz kernel on vector bundles

Let $`M` and $`N` be boundaryless Hausdorff $`\sigma`-compact smooth manifolds with
finite-dimensional models, with density lines $`|\Lambda|_M` and $`|\Lambda|_N`, and let $`V \to M`
and $`W \to N` be finite-rank smooth real vector bundles. A distributional section $`K` of
$`V \boxtimes \operatorname{Hom}(W, |\Lambda|_N)` over $`M \times N`
({name}`TauCeti.DensityBundle.KernelCoeff`) is the Schwartz kernel of the operator
$`A_K` = {name}`TauCeti.BundleDistribution.sectionKernelOperator` $`K` from the tests of $`W` to the
distributional sections of $`V`, $`\langle A_K s, \varphi\rangle = K (\varphi \otimes s)`.

The *transpose* of $`A_K` goes the other way, from the tests of the dual densities
$`\operatorname{Hom}(V, |\Lambda|_M)` to the distributional sections of
$`\operatorname{Hom}(W, |\Lambda|_N)`: it sends a dual-density test $`\varphi` of $`V` to the
distributional section $`s \mapsto \langle A_K s, \varphi\rangle`. Here a test $`s` of $`W` is read
as a test of $`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N)`, the dual
densities of $`\operatorname{Hom}(W, |\Lambda|_N)`, through fibrewise evaluation
({name}`TauCeti.DualDensityTest.doubleDualEquiv`). By the Schwartz kernel theorem the transpose has
a kernel, the *transposed kernel* $`K^t` ({forward}`TauCeti.BundleDistribution.transposeKernel`), a
distributional section of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
over $`N \times M`. It is characterized by

$`K^t (\psi \otimes \varphi) = K (\varphi \otimes \psi)`,

for a dual-density test $`\psi` of $`\operatorname{Hom}(W, |\Lambda|_N)`, read on the right as a
test of $`W` ({forward}`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`,
{forward}`TauCeti.BundleDistribution.eq_transposeKernel_iff`). So transposing an operator swaps the
two variables of its kernel, and exchanges the coefficient bundles $`V` and
$`\operatorname{Hom}(W, |\Lambda|_N)` for $`\operatorname{Hom}(W, |\Lambda|_N)` and
$`\operatorname{Hom}(V, |\Lambda|_M)`: each factor is replaced by its density dual, which is what
pairs with it. In operator form,
$`\langle A_{K^t} \varphi, s\rangle = \langle A_K s, \varphi\rangle`
({forward}`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply_doubleDualEquiv_symm`).
Transposition is linear and injective.

Two comparisons connect the transposed kernel with the existing ones.

* *Kernels of operators between tests.* If $`A : \Gamma_c(W) \to \Gamma_c(V)` has a density
  transpose
  $`B : \Gamma_c(\operatorname{Hom}(V, |\Lambda|_M)) \to \Gamma_c(\operatorname{Hom}(W, |\Lambda|_N))`,
  $`\int (B \varphi)(t) = \int \varphi(A(t))` ({name}`ContinuousLinearMap.IsDensityTranspose`), then
  the kernel of $`B` as a distributional section is the transposed kernel of that of $`A`
  ({forward}`ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel`).
* *Kernels as functionals on tests of external tensor products.* Read on the tests of
  $`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N) \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`
  ({name}`TauCeti.BundleTest.dualDensityExternalTensorEquiv`), the transposed kernel is the
  transposed kernel {name}`TauCeti.BundleTest.transposeKernel` of $`K` read on the tests of
  $`\operatorname{Hom}(V, |\Lambda|_M) \boxtimes W`, after evaluation
  $`W \cong \operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N)` on the first factor
  ({name}`TauCeti.BundleTest.doubleDualExternalTensorEquiv`)
  ({forward}`TauCeti.BundleDistribution.transposeKernel_apply_dualDensityExternalTensorEquiv`). This
  relates the transposed kernel to the test-level transposition, whose support is the swap of the
  support of the kernel ({name}`TauCeti.BundleTest.dsupport_transposeKernel`).

## Main declarations

* {forward}`TauCeti.BundleDistribution.transposeKernel`: the transposed kernel $`K^t`.
* {forward}`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`,
  {forward}`TauCeti.BundleDistribution.eq_transposeKernel_iff`:
  $`K^t (\psi \otimes \varphi) = K (\varphi \otimes \psi)` characterizes it.
* {forward}`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`: its operator is
  the transpose of the operator of $`K`.
* {forward}`ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel`:
  the kernel of a density transpose is the transposed kernel.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (kernels of operators between
  sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "Wᵈ" => fun y ↦ W y →L[ℝ] DensityBundle J N y
local notation "Vᵈ" => fun x ↦ V x →L[ℝ] DensityBundle I M x

namespace TauCeti.BundleDistribution

open BundleTest

/-- The transpose of the operator with kernel {lean}`K`: it sends a dual-density test $`\varphi` of
{lean}`V` to the distributional section $`\psi \mapsto K (\varphi \otimes \psi)` of
$`\operatorname{Hom}(W, |\Lambda|_N)`, where the dual-density test $`\psi` of
$`\operatorname{Hom}(W, |\Lambda|_N)` is read as a test of {lean}`W`. -/
private def transposeOperator
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    DualDensityTest I M F V →ₗ[ℝ] BundleDistribution J N (G →L[ℝ] ℝ) Wᵈ where
  toFun φ := ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _
    ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K ∘L dualDensityProdLeftCLM φ ∘L
      DualDensityTest.doubleDualEquiv.toContinuousLinearMap)
  map_add' φ φ' := by ext ψ; simp [add_dualDensityProd]
  map_smul' c φ := by ext ψ; simp [smul_dualDensityProd]

private theorem transposeOperator_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) :
    transposeOperator K φ ψ = K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  simp [transposeOperator]

/-- The transpose is continuous for the weak topology of distributional sections. -/
private theorem continuous_transposeOperator_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) :
    Continuous fun φ ↦ transposeOperator K φ ψ := by
  refine ((map_continuous K).comp
    (dualDensityProdRightCLM (DualDensityTest.doubleDualEquiv ψ)).continuous).congr fun φ ↦ ?_
  rw [Function.comp_apply, dualDensityProdRightCLM_apply, transposeOperator_apply]

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- The *transposed kernel* $`K^t` of a distributional section {lean}`K` of
$`V \boxtimes \operatorname{Hom}(W, |\Lambda|_N)` over $`M \times N`: the distributional section of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
over $`N \times M` with $`K^t (\psi \otimes \varphi) = K (\varphi \otimes \psi)`
({forward}`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`), where the dual-density test
$`\psi` of $`\operatorname{Hom}(W, |\Lambda|_N)` is read on the right as a test of {lean}`W`
({name}`TauCeti.DualDensityTest.doubleDualEquiv`). It is the Schwartz kernel of the transpose
$`\varphi \mapsto (s \mapsto \langle A_K s, \varphi\rangle)` of the operator $`A_K` with kernel
{lean}`K` ({forward}`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`).

Its type is left to elaboration, from the Schwartz kernel theorem
{name}`LinearMap.existsUnique_sectionKernelOperator_eq`: instance search does not find the bundle
structure of the dual densities of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
from a written type, which that theorem supplies. -/
def transposeKernel (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :=
  ((transposeOperator K).existsUnique_sectionKernelOperator_eq
    (continuous_transposeOperator_apply K)).exists.choose

private theorem sectionKernelOperator_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    sectionKernelOperator (transposeKernel K) = transposeOperator K :=
  ((transposeOperator K).existsUnique_sectionKernelOperator_eq
    (continuous_transposeOperator_apply K)).exists.choose_spec

/-- The transposed kernel on products: $`K^t (\psi \otimes \varphi) = K (\varphi \otimes \psi)`,
with the dual-density test {lean}`ψ` of $`\operatorname{Hom}(W, |\Lambda|_N)` read on the right as a
test of {lean}`W`. -/
@[simp]
theorem transposeKernel_dualDensityProd
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) (φ : DualDensityTest I M F V) :
    transposeKernel K (ψ.dualDensityProd φ) =
      K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  rw [← sectionKernelOperator_apply, sectionKernelOperator_transposeKernel,
    transposeOperator_apply]

/-- A distributional section of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
is the transposed kernel of {lean}`K` exactly when it takes the value $`K (\varphi \otimes \psi)` on
every product $`\psi \otimes \varphi`. -/
theorem eq_transposeKernel_iff
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {K'} :
    K' = transposeKernel K ↔ ∀ (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ)
      (φ : DualDensityTest I M F V),
      K' (ψ.dualDensityProd φ) = K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  refine ⟨fun h ↦ h ▸ transposeKernel_dualDensityProd K, fun h ↦ sectionKernelOperator_injective ?_⟩
  rw [sectionKernelOperator_transposeKernel, sectionKernelOperator_eq_iff]
  intro ψ φ
  rw [h, transposeOperator_apply]

/-- *The operator with the transposed kernel is the transpose.* It pairs a dual-density test
{lean}`φ` of {lean}`V` with a dual-density test {lean}`ψ` of $`\operatorname{Hom}(W, |\Lambda|_N)`
as the operator with kernel {lean}`K` pairs {lean}`ψ`, read as a test of {lean}`W`, with {lean}`φ`.
-/
theorem sectionKernelOperator_transposeKernel_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) :
    sectionKernelOperator (transposeKernel K) φ ψ =
      sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ := by
  rw [sectionKernelOperator_transposeKernel, transposeOperator_apply, sectionKernelOperator_apply]

/-- The transpose in terms of the tests of {lean}`W`:
$`\langle A_{K^t} \varphi, s\rangle = \langle A_K s, \varphi\rangle`, where the test {lean}`s` of
{lean}`W` is read as a dual-density test of $`\operatorname{Hom}(W, |\Lambda|_N)`. -/
theorem sectionKernelOperator_transposeKernel_apply_doubleDualEquiv_symm
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    sectionKernelOperator (transposeKernel K) φ (DualDensityTest.doubleDualEquiv.symm s) =
      sectionKernelOperator K s φ := by
  simp

/-- *The transposed kernel exists and is unique.* For a distributional section {lean}`K` of
$`V \boxtimes \operatorname{Hom}(W, |\Lambda|_N)` over $`M \times N` there is exactly one
distributional section $`L` over $`N \times M` whose operator is the transpose of the operator of
{lean}`K`: $`\langle A_L \varphi, \psi\rangle = \langle A_K \psi, \varphi\rangle` for every
dual-density test $`\varphi` of {lean}`V` and every dual-density test $`\psi` of
$`\operatorname{Hom}(W, |\Lambda|_N)`, read on the right as a test of {lean}`W`
({name}`TauCeti.DualDensityTest.doubleDualEquiv`). It is
{name}`TauCeti.BundleDistribution.transposeKernel`. -/
theorem existsUnique_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    ∃! L, ∀ (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ),
      sectionKernelOperator L φ ψ =
        sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ :=
  ⟨transposeKernel K, sectionKernelOperator_transposeKernel_apply K,
    fun _ h ↦ eq_transposeKernel_iff.2 fun ψ φ ↦ by simpa using h φ ψ⟩

/-- The transposed kernel of a sum is the sum of the transposed kernels. -/
@[simp]
theorem transposeKernel_add
    (K₁ K₂ : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (K₁ + K₂) = transposeKernel K₁ + transposeKernel K₂ :=
  (eq_transposeKernel_iff.2 fun _ _ ↦ by simp).symm

/-- The transposed kernel of a multiple is the multiple of the transposed kernel. -/
@[simp]
theorem transposeKernel_smul (c : ℝ)
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (c • K) = c • transposeKernel K :=
  (eq_transposeKernel_iff.2 fun _ _ ↦ by simp).symm

/-- The transposed kernel of zero is zero. -/
@[simp]
theorem transposeKernel_zero :
    transposeKernel (0 : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) = 0 :=
  (eq_transposeKernel_iff.2 fun _ _ ↦ by simp).symm

/-- A kernel is determined by its transposed kernel. -/
theorem transposeKernel_injective :
    Function.Injective (transposeKernel (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)) := by
  intro K K' h
  refine (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective
    (ext_dualDensityProd fun φ s ↦ ?_)
  -- Evaluate both transposed kernels on `s ⊗ φ`, with `s` read as a dual-density test.
  simpa using congrArg (fun T ↦ T ((DualDensityTest.doubleDualEquiv.symm s).dualDensityProd φ)) h

/-- *The transposed kernel as a functional on tests of external tensor products.* Read on the tests
of
$`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N) \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`
({name}`TauCeti.BundleTest.dualDensityExternalTensorEquiv`), the transposed kernel of {lean}`K` is
{name}`TauCeti.BundleTest.transposeKernel` of {lean}`K` read on the tests of
$`\operatorname{Hom}(V, |\Lambda|_M) \boxtimes W`, after evaluation
$`W \cong \operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N)` on the first factor
({name}`TauCeti.BundleTest.doubleDualExternalTensorEquiv`). -/
theorem transposeKernel_apply_dualDensityExternalTensorEquiv
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    ∀ Φ, transposeKernel K (dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) Wᵈ (F →L[ℝ] ℝ) Vᵈ Φ) =
      BundleTest.transposeKernel
        (((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K).comp
          (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap)
        (doubleDualExternalTensorEquiv I J G W Vᵈ (G := F →L[ℝ] ℝ) Φ) := by
  -- Instance search does not find the norm on the model fibre `(G →L[ℝ] ℝ) →L[ℝ] ℝ` of the
  -- double-dual bundle while it unifies the scalar ring homomorphism, so it is supplied here.
  let : NormedAddCommGroup ((G →L[ℝ] ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have h : ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm (transposeKernel K)).comp
      (dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) Wᵈ (F →L[ℝ] ℝ) Vᵈ).toContinuousLinearMap =
      (BundleTest.transposeKernel
        (((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K).comp
          (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap)).comp
        (doubleDualExternalTensorEquiv I J G W Vᵈ (G := F →L[ℝ] ℝ)).toContinuousLinearMap :=
    ext_externalTensor fun _ _ ↦ by simp
  exact fun Φ ↦ DFunLike.congr_fun h Φ

end TauCeti.BundleDistribution

open TauCeti.BundleDistribution

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [SigmaCompactSpace N] [T2Space N]

/-- *The kernel of a density transpose is the transposed kernel.* Let
$`A : \Gamma_c(W) \to \Gamma_c(V)` be a continuous linear map between bundle tests over {lean}`N`
and {lean}`M`, and
$`B : \Gamma_c(\operatorname{Hom}(V, |\Lambda|_M)) \to \Gamma_c(\operatorname{Hom}(W, |\Lambda|_N))`
a density transpose of it, $`\int (B \varphi)(t) = \int \varphi(A(t))`
({name}`ContinuousLinearMap.IsDensityTranspose`). Then the Schwartz kernel of {lean}`B`, a
distributional section of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
over $`N \times M`, is the transposed kernel of the Schwartz kernel of {lean}`A`. -/
theorem ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel
    {A : BundleTest J G W →L[ℝ] BundleTest I F V}
    {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N G W} (hAB : A.IsDensityTranspose B) :
    B.sectionSchwartzKernelDistribution = transposeKernel A.sectionSchwartzKernelDistribution := by
  refine eq_transposeKernel_iff.2 fun ψ φ ↦ ?_
  -- Both sides integrate the density `y ↦ (B φ) y (u y)`, `u` the test of `W` read from `ψ`.
  rw [sectionSchwartzKernelDistribution_dualDensityProd,
    sectionSchwartzKernelDistribution_dualDensityProd,
    BundleDistribution.ofSection_apply ((B φ).contMDiff.continuous.locallyIntegrableSection J),
    BundleDistribution.ofSection_apply
      ((A (DualDensityTest.doubleDualEquiv ψ)).contMDiff.continuous.locallyIntegrableSection I)]
  -- Evaluating `B φ y` at the test of `W` read from `ψ` is evaluating `ψ y` at `B φ y`.
  simpa only [DualDensityTest.apply_doubleDualEquiv_apply] using
    isDensityTranspose_iff.1 hAB φ (DualDensityTest.doubleDualEquiv ψ)
