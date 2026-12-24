/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairing bundle tests with dual-density tests

Let $`V \to M` be a finite-rank smooth real vector bundle with density line $`|\Lambda|`. A bundle
test $`u` of $`V` and a dual-density test $`\varphi`, a bundle test of
$`\operatorname{Hom}(V, |\Lambda|)`, pair to the number $`\int \varphi(u)`, the integral of the
compactly supported smooth density $`x \mapsto \varphi(x)(u(x))`. It can be read in two ways: as the
distributional section of $`u` ({name}`TauCeti.BundleDistribution.ofSection`) evaluated on
$`\varphi`, or as the distributional section of $`\varphi`, a section of the bundle
$`\operatorname{Hom}(V, |\Lambda|)`, evaluated on the dual-density test of
$`\operatorname{Hom}(V, |\Lambda|)` that corresponds to $`u` under
{name}`TauCeti.DualDensityTest.doubleDualEquiv`
({forward}`TauCeti.BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm`). The first
reading is continuous and linear in $`\varphi`, and the second in $`u`: for fixed $`\varphi`, the
pairing is the continuous linear functional on the bundle tests given by
{forward}`TauCeti.BundleTest.ofSectionApplyCLM` applied to $`\varphi`. So the pairing is continuous
in each variable, the separate continuity that the Schwartz kernel theorem asks of a bilinear map
on bundle tests
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel")}`LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous`).

On continuous sections {name (full := TauCeti.BundleDistribution.ofSection)}`ofSection` is injective
({name}`TauCeti.BundleDistribution.ofSection_injective_of_continuous`). Applied to the dual-density
bundle, this says that a dual-density test $`\varphi` is determined by its pairings
$`u \mapsto \int \varphi(u)` with the bundle tests
({forward}`TauCeti.BundleTest.ofSectionApplyCLM_injective`).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- *Two readings of the pairing $`\int \varphi(u)`.* The distributional section of a bundle test
{lean}`u` evaluated on a dual-density test {lean}`φ` is the distributional section of {lean}`φ`, as
a section of $`\operatorname{Hom}(V, |\Lambda|)`, evaluated on the dual-density test corresponding
to {lean}`u`: both integrate the density $`x \mapsto \varphi(x)(u(x))`. -/
theorem BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
    (u : BundleTest I F V) (φ : DualDensityTest I M F V) :
    BundleDistribution.ofSection I F (⇑u) φ =
      BundleDistribution.ofSection I (F →L[ℝ] ℝ) (⇑φ) (DualDensityTest.doubleDualEquiv.symm u) := by
  rw [BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection I),
    BundleDistribution.ofSection_apply (φ.contMDiff.continuous.locallyIntegrableSection I)]
  simp only [DualDensityTest.doubleDualEquiv_symm_apply_apply]

/-- *The pairing $`u \mapsto \int \varphi(u)` with a fixed dual-density test {lean}`φ`*, as a
continuous linear functional on the bundle tests: the distributional section of {lean}`φ`, a section
of $`\operatorname{Hom}(V, |\Lambda|)`, evaluated on the dual-density test of
$`\operatorname{Hom}(V, |\Lambda|)` corresponding to $`u`. Its value on $`u` is the distributional
section of $`u` evaluated on {lean}`φ` ({forward}`TauCeti.BundleTest.ofSectionApplyCLM_apply`). -/
def BundleTest.ofSectionApplyCLM (φ : DualDensityTest I M F V) : BundleTest I F V →L[ℝ] ℝ :=
  BundleDistribution.ofSection I (F →L[ℝ] ℝ) (⇑φ) ∘L
    (DualDensityTest.doubleDualEquiv.symm : BundleTest I F V ≃L[ℝ] _).toContinuousLinearMap

/-- The pairing of {lean}`φ` with a bundle test {lean}`u` is the distributional section of {lean}`u`
evaluated on {lean}`φ`. -/
@[simp]
theorem BundleTest.ofSectionApplyCLM_apply (φ : DualDensityTest I M F V) (u : BundleTest I F V) :
    BundleTest.ofSectionApplyCLM φ u = BundleDistribution.ofSection I F (⇑u) φ :=
  (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm u φ).symm

end

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- *A dual-density test is determined by its pairings with the bundle tests*: if
$`\int \varphi(u) = \int \psi(u)` for every bundle test $`u` of {lean}`V`, then $`\varphi = \psi`.
Through the identification of the bundle tests of {lean}`V` with the dual-density tests of
$`\operatorname{Hom}(V, |\Lambda|)` ({name}`TauCeti.DualDensityTest.doubleDualEquiv`), the
hypothesis says that $`\varphi` and $`\psi`, as continuous sections of
$`\operatorname{Hom}(V, |\Lambda|)`, have the same distributional section. -/
theorem BundleTest.ofSectionApplyCLM_injective :
    Function.Injective (BundleTest.ofSectionApplyCLM (I := I) (F := F) (V := V)) := by
  intro φ ψ h
  have h' : BundleDistribution.ofSection I (F →L[ℝ] ℝ) ⇑φ =
      BundleDistribution.ofSection I (F →L[ℝ] ℝ) ⇑ψ := by
    refine DFunLike.ext _ _ fun χ ↦ ?_
    -- The pairing of `φ` with `u` is the distributional section of `φ` at the test of `u`.
    have key (φ : DualDensityTest I M F V) (u : BundleTest I F V) :
        BundleTest.ofSectionApplyCLM φ u = BundleDistribution.ofSection I (F →L[ℝ] ℝ) ⇑φ
          (DualDensityTest.doubleDualEquiv.symm u) :=
      (BundleTest.ofSectionApplyCLM_apply φ u).trans
        (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm u φ)
    have hχ := DFunLike.congr_fun h (DualDensityTest.doubleDualEquiv χ)
    rwa [key, key, ContinuousLinearEquiv.symm_apply_apply] at hχ
  exact BundleTest.ext fun x ↦ congrFun (BundleDistribution.ofSection_injective_of_continuous
    φ.contMDiff.continuous ψ.contMDiff.continuous h') x

end TauCeti
