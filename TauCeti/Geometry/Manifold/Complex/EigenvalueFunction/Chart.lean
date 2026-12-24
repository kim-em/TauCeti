/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Matrix
public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.LinearEquiv
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.Complex.TwoFormHermitianForm.Continuity
import TauCeti.Topology.VectorBundle.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenvalue function in a chart

Let $`X` be a complex manifold modelled on $`\mathcal{I}(\mathbb{C}, E)`. The forms $`H(y)` at
points $`y` of the source of the chart at $`x_0` act on the tangent space at $`y`, which is $`E`
read in the chart at $`y`. Transporting the basis {name}`Module.finBasis` of $`E` over $`\mathbb{C}`
from the chart at $`x_0` to $`y` by the tangent coordinate change gives a square matrix,
$`\operatorname{chartFormMatrix}(x_0, H, y)`.

For a Hermitian metric $`\kappa` this matrix is positive definite, and for
$`\alpha + i \partial\partial\operatorname{bar}(\varphi)` with $`\alpha` of type (1,1) it is
Hermitian ({forward}`TauCeti.ddbarChartHermitian`). On the chart source the eigenvalue function
$`\lambda_\kappa[\alpha + i \partial\partial\operatorname{bar}(\varphi)]` is the sorted spectrum of
the second matrix normalized by the first
({forward}`TauCeti.relEigenvalueFunction_eq_chartFormMatrix`). Both matrices are continuous on the
chart source, and the difference of the matrices for two potentials is twice the coordinate Levi
matrix of their difference.

## Main declarations

* {forward}`TauCeti.chartFormMatrix`: the matrix of the forms $`H(y)` on the coordinate frame of a
  chart.
* {forward}`TauCeti.posDef_chartFormMatrix_twoFormHermitianForm`: the matrix of a Hermitian metric
  is positive definite.
* {forward}`TauCeti.ddbarChartHermitian`: the matrix of
  $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}`, as a Hermitian matrix.
* {forward}`TauCeti.relEigenvalueFunction_eq_chartFormMatrix`: the eigenvalue function read in a
  chart.
* {forward}`TauCeti.chartFormMatrix_ddbarHermitianForm_sub`: the difference of two such matrices is
  twice a coordinate Levi matrix.
-/

public section

open Complex Module Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ ψ : X → ℝ}

/-- The matrix of the forms {lean}`H y` on the coordinate frame of the chart at {lean}`x₀`,
transported to {lean}`y` by the tangent coordinate change. -/
noncomputable def chartFormMatrix (x₀ : X) (H : X → E → E → ℂ) (y : X) :
    Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ :=
  Matrix.of fun i j ↦ H y (tangentCoordChange 𝓘(ℂ, E) x₀ y y (Module.finBasis ℂ E i))
    (tangentCoordChange 𝓘(ℂ, E) x₀ y y (Module.finBasis ℂ E j))

/-- The entries of {name}`TauCeti.chartFormMatrix` are the values of {lean}`H y` on the transported
basis vectors. -/
@[simp]
theorem chartFormMatrix_apply (x₀ : X) (H : X → E → E → ℂ) (y : X)
    (i j : Fin (finrank ℂ E)) :
    chartFormMatrix x₀ H y i j = H y (tangentCoordChange 𝓘(ℂ, E) x₀ y y (Module.finBasis ℂ E i))
      (tangentCoordChange 𝓘(ℂ, E) x₀ y y (Module.finBasis ℂ E j)) := by
  rw [chartFormMatrix, Matrix.of_apply]

/-- On the source of the chart at {lean}`x₀`, the tangent coordinate change to the chart at
{lean}`y` is a linear equivalence $`e`. The coordinate matrix of $`H` at {lean}`y` is then the
matrix, in the basis {lean}`Module.finBasis ℂ E`, of any sesquilinear form agreeing with $`H(y)`,
pulled back along $`e`. -/
theorem exists_toMatrix₂_eq_chartFormMatrix {x₀ y : X} (hy : y ∈ (chartAt E x₀).source) :
    ∃ e : E ≃ₗ[ℂ] E, (∀ v, e v = tangentCoordChange 𝓘(ℂ, E) x₀ y y v) ∧
      ∀ (H : X → E → E → ℂ) (s : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ), (∀ u v, s u v = H y u v) →
        LinearMap.toMatrix₂ (Module.finBasis ℂ E) (Module.finBasis ℂ E)
          ((s.comp (e : E →ₗ[ℂ] E)).compl₂ (e : E →ₗ[ℂ] E)) = chartFormMatrix x₀ H y := by
  obtain ⟨e, he⟩ : ∃ e : E ≃ₗ[ℂ] E, ∀ v, e v = tangentCoordChange 𝓘(ℂ, E) x₀ y y v :=
    ⟨_, fun v ↦ congrArg (fun L : E →L[ℂ] E ↦ L v)
      ((tangentBundleCore 𝓘(ℂ, E) X).trivializationAt_coordChangeL ⟨hy, mem_chart_source E y⟩)⟩
  refine ⟨e, he, fun H s hs ↦ ?_⟩
  ext i j
  simp [LinearMap.toMatrix₂_apply, he, hs]

/-- The coordinate matrix of $`H_{\alpha + i \partial\partial\operatorname{bar}(u)}` is Hermitian
where $`\alpha` has type (1,1) and $`u` is $`C^2`. -/
theorem isHermitian_chartFormMatrix_ddbarHermitianForm {x₀ y : X}
    (hχ : ∀ u v : E, χ y ![I • u, I • v] = χ y ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ y) :
    (chartFormMatrix x₀ (ddbarHermitianForm E χ φ) y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, chartFormMatrix_apply, ← ddbarSesqForm_apply hχ]
  exact LinearMap.isSymm_def.mp (isSymm_ddbarSesqForm hχ hφ) _ _

open scoped ComplexOrder in
/-- The coordinate matrix of a Hermitian metric is positive definite on the chart source. -/
theorem posDef_chartFormMatrix_twoFormHermitianForm
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) {x₀ y : X}
    (hy : y ∈ (chartAt E x₀).source) :
    (chartFormMatrix x₀ (twoFormHermitianForm E κ.val) y).PosDef := by
  obtain ⟨e, -, he⟩ := exists_toMatrix₂_eq_chartFormMatrix hy
  rw [← he _ (twoFormSesqForm E κ.val y (hκ.invariant.apply_I_smul_I_smul y)) fun _ _ ↦ by simp]
  refine (Module.finBasis ℂ E).posDef_toMatrix₂ (LinearMap.isSymm_def.mpr fun u v ↦ ?_)
    fun v hv ↦ ?_
  · exact LinearMap.isSymm_def.mp (hκ.invariant.isSymm_twoFormSesqForm y) _ _
  · exact hκ.re_twoFormSesqForm_apply_self_pos y (e.map_ne_zero_iff.mpr hv)

local notation "Hermitian" =>
  selfAdjoint.submodule ℝ (Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ)

/-- The coordinate matrix of $`H_{\alpha + i \partial\partial\operatorname{bar}(u)}` in the chart at
{lean}`x₀`, as a Hermitian matrix. -/
noncomputable def ddbarChartHermitian
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) (x₀ y : X) : Hermitian :=
  ⟨chartFormMatrix x₀ (ddbarHermitianForm E χ φ) y,
    (isHermitian_chartFormMatrix_ddbarHermitianForm (hχ y) hφ.contMDiffAt).isSelfAdjoint⟩

/-- The underlying matrix of {name}`TauCeti.ddbarChartHermitian` is the coordinate matrix of
$`H_{\alpha + i \partial\partial\operatorname{bar}(u)}`. -/
@[simp]
theorem coe_ddbarChartHermitian
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) (x₀ y : X) :
    (ddbarChartHermitian hχ hφ x₀ y : Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ) =
      chartFormMatrix x₀ (ddbarHermitianForm E χ φ) y := by
  rw [ddbarChartHermitian]

/-- On the source of the chart at {lean}`x₀`, the eigenvalue function is the sorted spectrum of the
coordinate matrix of $`H_{\alpha + i \partial\partial\operatorname{bar}(u)}` normalized by the
coordinate matrix of the metric. -/
theorem relEigenvalueFunction_eq_chartFormMatrix
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) {x₀ y : X} (hy : y ∈ (chartAt E x₀).source) :
    relEigenvalueFunction E κ χ φ y =
      (Matrix.relativeHermitianMatrix (chartFormMatrix x₀ (twoFormHermitianForm E κ.val) y)
        (ddbarChartHermitian hχ hφ x₀ y)).property.isHermitian.eigenvalues₀ ∘
        Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E)) := by
  obtain ⟨e, he, hmat⟩ := exists_toMatrix₂_eq_chartFormMatrix hy
  let s := ((twoFormSesqForm E κ.val y (hκ.invariant.apply_I_smul_I_smul y)).comp
    (e : E →ₗ[ℂ] E)).compl₂ (e : E →ₗ[ℂ] E)
  let a := ((ddbarSesqForm E φ (hχ y)).comp (e : E →ₗ[ℂ] E)).compl₂ (e : E →ₗ[ℂ] E)
  have hs : LinearMap.toMatrix₂ (Module.finBasis ℂ E) (Module.finBasis ℂ E) s =
      chartFormMatrix x₀ (twoFormHermitianForm E κ.val) y :=
    hmat _ _ fun _ _ ↦ by simp
  have ha : LinearMap.toMatrix₂ (Module.finBasis ℂ E) (Module.finBasis ℂ E) a =
      chartFormMatrix x₀ (ddbarHermitianForm E χ φ) y :=
    hmat _ _ fun _ _ ↦ by simp
  have hasymm : a.IsSymm := LinearMap.isSymm_def.mpr fun u v ↦
    LinearMap.isSymm_def.mp (isSymm_ddbarSesqForm (hχ y) hφ.contMDiffAt) _ _
  have h := (Module.finBasis ℂ E).relEigenvalueVector_eq_relativeHermitianMatrix s a
    (hs ▸ posDef_chartFormMatrix_twoFormHermitianForm hκ hy) hasymm
  have hA : (⟨LinearMap.toMatrix₂ (Module.finBasis ℂ E) (Module.finBasis ℂ E) a,
      ((LinearMap.isSymm_iff_isHermitian_toMatrix _).mp hasymm).isSelfAdjoint⟩ :
        Hermitian) = ddbarChartHermitian hχ hφ x₀ y :=
    Subtype.ext ha
  dsimp only at h
  rw [hA, hs] at h
  rw [relEigenvalueFunction_def, ← relEigenvalueVector_comp_linearEquiv e, ← h]
  congr 1 <;> ext u v <;> simp [s, a, he]

/-- The coordinate matrix of a continuous two-form is continuous on the chart source. -/
theorem continuousOn_chartFormMatrix_twoFormHermitianForm {α : RoughForm 𝓘(ℝ, E) X ℝ 2}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (x₀ : X) :
    ContinuousOn (chartFormMatrix x₀ (twoFormHermitianForm E α)) (chartAt E x₀).source :=
  continuousOn_pi.2 fun _ ↦ continuousOn_pi.2 fun _ ↦
    hα.continuousOn_twoFormHermitianForm_tangentCoordChange x₀ _ _

/-- The coordinate matrix of $`H_{\alpha + i \partial\partial\operatorname{bar}(u)}` is continuous
on the chart source for a continuous two-form $`\alpha` and a $`C^2` function $`u`. -/
theorem continuousOn_chartFormMatrix_ddbarHermitianForm (hχc : IsSmoothForm 𝓘(ℝ, E) 0 χ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) (x₀ : X) :
    ContinuousOn (chartFormMatrix x₀ (ddbarHermitianForm E χ φ)) (chartAt E x₀).source := by
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  simp only [chartFormMatrix_apply, ddbarHermitianForm_def]
  exact (hχc.continuousOn_twoFormHermitianForm_tangentCoordChange x₀ _ _).add
    (continuousOn_const.mul
      (continuousOn_manifoldLeviForm_tangentCoordChange hφ.contMDiffOn _ _))

/-- On the chart source, the difference of the coordinate matrices of
$`H_{\alpha + i \partial\partial\operatorname{bar}(\psi)}` and
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}` is twice the coordinate Levi matrix of
$`\psi - \varphi` in the chart at {lean}`x₀`. -/
theorem chartFormMatrix_ddbarHermitianForm_sub {x₀ y : X} (hy : y ∈ (chartAt E x₀).source)
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ y) (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ y) :
    chartFormMatrix x₀ (ddbarHermitianForm E χ ψ) y -
        chartFormMatrix x₀ (ddbarHermitianForm E χ φ) y =
      (2 : ℂ) • Matrix.of fun i j ↦ leviForm ((ψ - φ) ∘ (chartAt E x₀).symm) (chartAt E x₀ y)
        (Module.finBasis ℂ E i) (Module.finBasis ℂ E j) := by
  ext i j
  have hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (ψ - φ) y := hψ.sub hφ
  have hL : manifoldLeviForm E (ψ - φ) y = manifoldLeviForm E ψ y - manifoldLeviForm E φ y := by
    rw [sub_eq_add_neg ψ φ, manifoldLeviForm_add (g := -φ) hψ hφ.neg, manifoldLeviForm_neg,
      ← sub_eq_add_neg]
  have h := manifoldLeviForm_tangentCoordChange hy hw (Module.finBasis ℂ E i)
    (Module.finBasis ℂ E j)
  rw [hL] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, chartFormMatrix_apply,
    ddbarHermitianForm_def, smul_eq_mul, ← h, LinearMap.sub_apply]
  ring

end TauCeti
