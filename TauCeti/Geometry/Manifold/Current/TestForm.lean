/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.TestDual
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Test forms and currents on a manifold

Let $`M` be a smooth manifold modelled on a finite-dimensional real space $`E`, let
$`A_k = \Lambda^k(T)\cdot M` be its bundle of alternating $`k`-forms and $`D = |\Lambda|` its
density line. A $`k`-current is a distributional section of $`V_k = \operatorname{Hom}(A_k, D)`, the
bundle of $`D`-valued $`k`-vectors, so it acts on the compactly supported smooth sections of
$`V_k^* \otimes D = \operatorname{Hom}(V_k, D)`. These are the *test $`k`-forms*
{forward}`TauCeti.TestForm` applied to $`I`, $`M` and $`k`, with the test topology of bundle tests,
and the *$`k`-currents* {forward}`TauCeti.Current` applied to $`I`, $`M` and $`k` are the continuous
linear functionals on them, {name}`TauCeti.BundleDistribution` applied to $`I` and $`M` for the
bundle $`V_k`. The density factor is what lets a smooth $`D`-valued $`k`-vector field act on a test
form without a choice of measure, orientation or metric.

Fibrewise evaluation $`A_k \cong \operatorname{Hom}(\operatorname{Hom}(A_k, D), D)`
({name}`ModelWithCorners.formDensityDoubleDualEquiv`) identifies test forms with the compactly
supported smooth $`k`-forms: {forward}`TauCeti.TestForm.formEquiv` is the case $`V = A_k` of
{name}`TauCeti.DualDensityTest.doubleDualEquiv`, and it sends a test form $`s` to the form $`\alpha`
with $`\varphi(\alpha(x)) = s(x)(\varphi)` for every $`\varphi : A_k x \to D x`. The identification
is an isomorphism of topological vector spaces for the test topologies on both sides, and it
preserves the exact support. It involves no orientation, metric or choice of frame.

Since an alternating $`k`-form on $`E` vanishes when $`k` exceeds the dimension of $`E`, every test
$`k`-form and every $`k`-current is then zero ({forward}`TauCeti.TestForm.eq_zero_of_finrank_lt`,
{forward}`TauCeti.Current.eq_zero_of_finrank_lt`). This is the manifold counterpart of the Euclidean
{name (scope := "TauCeti.Analysis.Distribution.TestFunction.TopDegree")}`TauCeti.TestFunction.eq_zero_of_finrank_lt`
({module -checked}`TauCeti.Analysis.Distribution.TestFunction.TopDegree`).

## Main definitions

* {forward}`TauCeti.TestForm` applied to $`I`, $`M` and $`k`: the test $`k`-forms, the bundle tests
  of $`\operatorname{Hom}(\operatorname{Hom}(\Lambda^k T^*M, |\Lambda|), |\Lambda|)`.
* {forward}`TauCeti.Current` applied to $`I`, $`M` and $`k`: the $`k`-currents, the distributional
  sections of $`\operatorname{Hom}(\Lambda^k T^*M, |\Lambda|)`.
* {forward}`TauCeti.TestForm.formEquiv`: the identification of test forms with compactly supported
  smooth $`k`-forms, as topological vector spaces. It commutes with multiplication by smooth
  functions ({forward}`TauCeti.TestForm.formEquiv_smulLeftCLM`).
* {forward}`TauCeti.TestForm.ofFunction`: the test zero-form of a compactly supported smooth
  function.

## References

* G. de Rham, _Variétés différentiables_, Hermann, 1955, Chapter III (currents on manifolds as
  continuous linear functionals on compactly supported smooth forms).
* H. Federer, _Geometric Measure Theory_, §4.1.7 (currents in Euclidean open sets).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ)

/-- The *test {lean}`k`-forms* on {lean}`M`: the compactly supported smooth sections of
$`\operatorname{Hom}(\operatorname{Hom}(\Lambda^k T^*M, |\Lambda|), |\Lambda|)`, the dual densities
of the bundle of density-valued {lean}`k`-vectors, with the test topology of bundle tests. They are
identified with compactly supported smooth {lean}`k`-forms by {forward}`TauCeti.TestForm.formEquiv`.
-/
abbrev TestForm :=
  DualDensityTest I M ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x)

/-- The real *{lean}`k`-currents* on {lean}`M`: the continuous linear functionals on test
{lean}`k`-forms, that is the distributional sections of the bundle
$`\operatorname{Hom}(\Lambda^k T^*M, |\Lambda|)` of density-valued {lean}`k`-vectors. -/
abbrev Current :=
  BundleDistribution I M ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x)

namespace TestForm

variable {I M k}

/-- Test {lean}`k`-forms are the compactly supported smooth {lean}`k`-forms, as topological vector
spaces. A test form $`s` corresponds to the form $`\alpha` with
$`\varphi(\alpha(x)) = s(x)(\varphi)` for every density-valued {lean}`k`-vector $`\varphi` at $`x`
({forward}`TauCeti.TestForm.apply_formEquiv_apply`): the inverse of fibrewise evaluation
{name}`ModelWithCorners.formDensityDoubleDualEquiv` is applied pointwise. -/
def formEquiv : TestForm I M k ≃L[ℝ]
    BundleTest I (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  DualDensityTest.doubleDualEquiv (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)

/-- The {lean}`k`-form of a test form {lean}`s` is characterized by its pairings: a density-valued
{lean}`k`-vector {lean}`φ` at {lean}`x` takes on it the value {lean}`s x φ`. -/
@[simp]
theorem apply_formEquiv_apply (s : TestForm I M k) (x : M)
    (φ : (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x) :
    φ (formEquiv s x) = s x φ :=
  DualDensityTest.apply_doubleDualEquiv_apply (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) s x φ

/-- Fibrewise evaluation of the {lean}`k`-form of a test form recovers the test form. -/
@[simp]
theorem formDensityDoubleDualEquiv_formEquiv_apply (s : TestForm I M k) (x : M) :
    I.formDensityDoubleDualEquiv k x (formEquiv s x) = s x := by
  ext φ
  rw [ModelWithCorners.formDensityDoubleDualEquiv_apply, apply_formEquiv_apply]

/-- The test form of a compactly supported smooth {lean}`k`-form {lean}`α` pairs a density-valued
{lean}`k`-vector {lean}`φ` at {lean}`x` with {lean}`α x`. -/
@[simp]
theorem formEquiv_symm_apply_apply
    (α : BundleTest I (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    (x : M) (φ : (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x) :
    formEquiv.symm α x φ = φ (α x) :=
  DualDensityTest.doubleDualEquiv_symm_apply_apply (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) α x φ

/-- The test form of a compactly supported smooth {lean}`k`-form is computed pointwise by fibrewise
evaluation. -/
theorem formEquiv_symm_apply
    (α : BundleTest I (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    (x : M) :
    formEquiv.symm α x = I.formDensityDoubleDualEquiv k x (α x) := by
  ext φ
  rw [formEquiv_symm_apply_apply, ModelWithCorners.formDensityDoubleDualEquiv_apply]

/-- A test form and its {lean}`k`-form vanish at the same points, so they have the same support. -/
@[simp]
theorem formEquiv_apply_eq_zero_iff {s : TestForm I M k} {x : M} :
    formEquiv s x = 0 ↔ s x = 0 :=
  DualDensityTest.doubleDualEquiv_apply_eq_zero_iff (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)

/-- A test form and its {lean}`k`-form have the same closed support. -/
theorem closure_support_formEquiv (s : TestForm I M k) :
    closure {x | formEquiv s x ≠ 0} = closure {x | s x ≠ 0} :=
  congrArg closure (Set.ext fun _ ↦ not_congr formEquiv_apply_eq_zero_iff)

/-- A test {lean}`k`-form is zero when {lean}`k` exceeds the dimension. -/
theorem eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (s : TestForm I M k) : s = 0 := by
  apply formEquiv.injective
  rw [formEquiv.map_zero]
  refine BundleTest.ext fun x ↦ ?_
  rw [BundleTest.zero_apply]
  -- `TangentSpace I x` is the model space `E` by definition.
  have hx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  exact (formEquiv s x).eq_zero_of_finrank_lt (by simpa [hx] using h)

/-- The test {lean}`k`-forms form a subsingleton when {lean}`k` exceeds the dimension. -/
theorem subsingleton_of_finrank_lt (h : Module.finrank ℝ E < k) :
    Subsingleton (TestForm I M k) :=
  ⟨fun s t ↦ (eq_zero_of_finrank_lt h s).trans (eq_zero_of_finrank_lt h t).symm⟩

/-- The identification of test forms with compactly supported smooth forms commutes with
multiplication by smooth functions. -/
@[simp]
theorem formEquiv_smulLeftCLM (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) :
    formEquiv (BundleTest.smulLeftCLM ρ s) = BundleTest.smulLeftCLM ρ (formEquiv s) := by
  apply formEquiv.symm.injective
  ext x : 1
  rw [ContinuousLinearEquiv.symm_apply_apply, BundleTest.smulLeftCLM_apply, formEquiv_symm_apply,
    BundleTest.smulLeftCLM_apply, map_smul, formDensityDoubleDualEquiv_formEquiv_apply]

/-- The test zero-form of a compactly supported smooth function {lean}`χ`: its zero-form at $`x` is
the constant $`\chi x`. -/
def ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) : TestForm I M 0 :=
  formEquiv.symm <| BundleTest.ofCompactlySupported I _ _
    ⟨χ • (SmoothForm.ofFunction (I := I) (1 : C^∞⟮I, M; ℝ⟯)).toContMDiffSection,
      ContMDiffSection.smul_function_mem_compactlySupported_of_hasCompactSupport χ hχ _⟩

/-- The zero-form of {lean}`TauCeti.TestForm.ofFunction χ` at {lean}`x` is the constant {lean}`χ x`.
-/
theorem formEquiv_ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (x : M) :
    formEquiv (ofFunction χ hχ) x =
      χ x • ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℝ) := by
  simp only [ofFunction, ContinuousLinearEquiv.apply_symm_apply,
    BundleTest.coe_ofCompactlySupported, ContMDiffSection.smul_apply,
    SmoothForm.toContMDiffSection_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply_eq_constOfIsEmpty]
  simp only [ContMDiffMap.coe_one, Pi.one_apply]

/-- The zero-form of {lean}`TauCeti.TestForm.ofFunction χ` evaluates to {lean}`χ`. -/
@[simp]
theorem formEquiv_ofFunction_apply (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (x : M)
    (v : Fin 0 → TangentSpace I x) : formEquiv (ofFunction χ hχ) x v = χ x := by
  simp [formEquiv_ofFunction]

/-- The zero-form of {lean}`TauCeti.TestForm.ofFunction χ` is the zero-form of the function
{lean}`χ`. -/
theorem coe_formEquiv_ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) :
    ⇑(formEquiv (ofFunction χ hχ)) = RoughForm.ofFunction I χ := by
  funext x
  ext v
  rw [formEquiv_ofFunction_apply, RoughForm.ofFunction_apply]

/-- Two test zero-forms of functions agree at a point where the functions agree. -/
theorem ofFunction_apply_eq {χ ψ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) {x : M} (h : χ x = ψ x) :
    ofFunction χ hχ x = ofFunction ψ hψ x := by
  rw [← formDensityDoubleDualEquiv_formEquiv_apply, formEquiv_ofFunction, h,
    ← formEquiv_ofFunction ψ hψ, formDensityDoubleDualEquiv_formEquiv_apply]

end TestForm

namespace Current

variable {I M k}

/-- A {lean}`k`-current is zero when {lean}`k` exceeds the dimension. -/
theorem eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (T : Current I M k) : T = 0 := by
  ext s
  rw [TestForm.eq_zero_of_finrank_lt h s, map_zero, _root_.zero_apply]

/-- The {lean}`k`-currents form a subsingleton when {lean}`k` exceeds the dimension. -/
theorem subsingleton_of_finrank_lt (h : Module.finrank ℝ E < k) :
    Subsingleton (Current I M k) :=
  ⟨fun T S ↦ (eq_zero_of_finrank_lt h T).trans (eq_zero_of_finrank_lt h S).symm⟩

end Current

end TauCeti
