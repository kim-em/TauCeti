/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` pairing of Sobolev $`(0,1)`-forms

Let $`M` be a complex curve without boundary and $`V \to M` a complex vector bundle with
finite-dimensional model fibre $`F`, with a finite bundle atlas $`A`, continuous metrics on $`TM`
and $`V`, and a positive continuous density measure $`\nu` on $`M`. For a continuous $`V`-valued
one-form $`\eta`, the Hilbert–Schmidt covector field $`\langle \eta(x), \cdot \rangle` is continuous
in the trivializations of the bundle of one-forms
({name}`Bundle.Trivialization.continuousOn_hilbertSchmidtInnerL_comp_symmL`), so integration against
it is a continuous linear functional on the Sobolev $`(0,1)`-forms
$`W^{k,p}(M, \Lambda^{0,1} \otimes V)`, $`w \mapsto \int \langle \eta, w \rangle \, d\nu`
({forward}`TauCeti.zeroOneHilbertSchmidtL`). This is the $`L^2` pairing of McDuff–Salamon's duality
(C.1.3).

## Main definitions

* {forward}`TauCeti.zeroOneHilbertSchmidtL`: the $`L^2` pairing
  $`w \mapsto \int \langle \eta, w \rangle \, d\nu`.

## Main results

* {forward}`TauCeti.zeroOneHilbertSchmidtL_apply_eq_integralL`: the pairing is
  {name}`TauCeti.SobolevSection.integralL` of the covector field $`\langle \eta(x), \cdot \rangle`.
* {forward}`TauCeti.zeroOneHilbertSchmidtL_apply`: its value
  $`\int \langle \eta(x), \theta(x) \rangle \, d\nu`, for any one-form $`\theta` with the chart data
  of $`w`.
* {forward}`TauCeti.zeroOneHilbertSchmidtL_ofContMDiffSection`: its value
  $`\int \langle \eta(x), \sigma(x) \rangle \, d\nu` on a continuous $`(0,1)`-form $`\sigma`.
* {forward}`TauCeti.zeroOneHilbertSchmidtL_add`, {forward}`TauCeti.zeroOneHilbertSchmidtL_smul`: the
  pairing is linear in $`\eta`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1, the duality (C.1.3).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealZeroOnePairing : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [RiemannianBundle V] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 0 F V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 0 ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  (A : FiniteBundleAtlas ℂ M F V) (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ) {ν : Measure M}

/-- *The $`L^2` pairing of $`(0,1)`-forms.* For a positive continuous density measure {lean}`ν`,
metrics on $`TM` and {lean}`V` and a continuous {lean}`V`-valued one-form {lean}`η`, the continuous
linear functional $`w \mapsto \int \langle \eta(x), \theta(x) \rangle \, d\nu` on the Sobolev
$`(0,1)`-forms $`W^{k,p}(M, \Lambda^{0,1} \otimes V)`, where $`\theta` is any one-form with the
chart data of $`w` and $`\langle \cdot, \cdot \rangle` is the Hilbert–Schmidt inner product
({forward}`TauCeti.zeroOneHilbertSchmidtL_apply`). It is {name}`TauCeti.SobolevSection.integralL`
for the covector field $`\langle \eta(x), \cdot \rangle`, restricted to the $`(0,1)`-forms. -/
def zeroOneHilbertSchmidtL (hν : IsPositiveDensityMeasure 𝓘(ℝ, ℂ) ν)
    (η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x)) :
    zeroOneSobolevSections A μ p k →L[ℝ] ℝ :=
  ContinuousLinearMap.comp
    (SobolevSection.integralL A.tangentHom μ p k hν (L := fun x ↦ (η x).hilbertSchmidtInnerL)
      (fun x₀ ↦ Bundle.Trivialization.continuousOn_hilbertSchmidtInnerL_comp_symmL _
        (trivializationAt _ _ x₀).open_baseSet subset_rfl hη.continuousOn))
    (zeroOneSobolevSections A μ p k).subtypeL

variable {A μ p k}

/-- The pairing {name}`TauCeti.zeroOneHilbertSchmidtL` is the integral
{name}`TauCeti.SobolevSection.integralL` of the Hilbert–Schmidt covector field
$`\langle \eta(x), \cdot \rangle` against the underlying Sobolev one-form. -/
theorem zeroOneHilbertSchmidtL_apply_eq_integralL (hν : IsPositiveDensityMeasure 𝓘(ℝ, ℂ) ν)
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x))
    (w : zeroOneSobolevSections A μ p k) :
    zeroOneHilbertSchmidtL A μ p k hν η hη w =
      SobolevSection.integralL A.tangentHom μ p k hν (L := fun x ↦ (η x).hilbertSchmidtInnerL)
        (fun x₀ ↦ Bundle.Trivialization.continuousOn_hilbertSchmidtInnerL_comp_symmL _
          (trivializationAt _ _ x₀).open_baseSet subset_rfl hη.continuousOn)
        (w : SobolevSection A.tangentHom μ p k) := by
  rw [zeroOneHilbertSchmidtL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- *The value of the pairing.* For every one-form {lean}`θ` with the chart data of the
$`(0,1)`-form {lean}`w`, {name}`TauCeti.zeroOneHilbertSchmidtL` takes the value
$`\int \langle \eta(x), \theta(x) \rangle \, d\nu` at {lean}`w`. -/
theorem zeroOneHilbertSchmidtL_apply (hν : IsPositiveDensityMeasure 𝓘(ℝ, ℂ) ν)
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x))
    {w : zeroOneSobolevSections A μ p k} {θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hθ : ∀ i, A.tangentHom.sectionChartData.chartValueL μ p k i
      ((w : SobolevSection A.tangentHom μ p k) : A.tangentHom.sectionChartData.SobolevData μ p k)
        =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i θ) :
    zeroOneHilbertSchmidtL A μ p k hν η hη w = ∫ x, (η x).hilbertSchmidtInner (θ x) ∂ν := by
  rw [zeroOneHilbertSchmidtL_apply_eq_integralL,
    SobolevSection.integralL_apply (A := A.tangentHom) hν _ fun i ↦
      (ae_image_tangentHom_iff A μ i).2 (hθ i)]
  simp only [ContinuousLinearMap.hilbertSchmidtInnerL_apply]

/-- For a continuous one-form {lean}`η` and a one-form {lean}`θ` with the chart data of an element
of $`W^{k,p}` of one-forms, $`x \mapsto \langle \eta(x), \theta(x) \rangle` is {lean}`ν`-integrable.
-/
theorem integrable_hilbertSchmidtInner_of_ae_eq_coord (hν : IsPositiveDensityMeasure 𝓘(ℝ, ℂ) ν)
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x))
    {w : SobolevSection A.tangentHom μ p k} {θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hθ : ∀ i, A.tangentHom.sectionChartData.chartValueL μ p k i w
        =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i θ) :
    Integrable (fun x ↦ (η x).hilbertSchmidtInner (θ x)) ν := by
  simpa only [ContinuousLinearMap.hilbertSchmidtInnerL_apply] using
    SobolevSection.integrable_apply (A := A.tangentHom) (L := fun x ↦ (η x).hilbertSchmidtInnerL) hν
      (fun x₀ ↦ Bundle.Trivialization.continuousOn_hilbertSchmidtInnerL_comp_symmL _
        (trivializationAt _ _ x₀).open_baseSet subset_rfl hη.continuousOn)
      fun i ↦ (ae_image_tangentHom_iff A μ i).2 (hθ i)

/-- The pairing {name}`TauCeti.zeroOneHilbertSchmidtL` is additive in the form {lean}`η`. -/
theorem zeroOneHilbertSchmidtL_add (hν : IsPositiveDensityMeasure 𝓘(ℝ, ℂ) ν)
    {η η' : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x))
    (hη' : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η' x))
    (hηη' : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x ((η + η') x)) :
    zeroOneHilbertSchmidtL A μ p k hν (η + η') hηη' =
      zeroOneHilbertSchmidtL A μ p k hν η hη + zeroOneHilbertSchmidtL A μ p k hν η' hη' := by
  ext w
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom μ p k)
  have hθ' (i : Fin A.n) := (ae_image_tangentHom_iff A μ i).1 (hθ i)
  simp only [_root_.add_apply, zeroOneHilbertSchmidtL_apply hν _ hθ', Pi.add_apply,
    ContinuousLinearMap.hilbertSchmidtInner_add_left]
  exact integral_add (integrable_hilbertSchmidtInner_of_ae_eq_coord hν hη hθ')
    (integrable_hilbertSchmidtInner_of_ae_eq_coord hν hη' hθ')

/-- The pairing {name}`TauCeti.zeroOneHilbertSchmidtL` is homogeneous in the form {lean}`η`. -/
theorem zeroOneHilbertSchmidtL_smul (hν : IsPositiveDensityMeasure 𝓘(ℝ, ℂ) ν) (c : ℝ)
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x))
    (hcη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x ((c • η) x)) :
    zeroOneHilbertSchmidtL A μ p k hν (c • η) hcη = c • zeroOneHilbertSchmidtL A μ p k hν η hη := by
  ext w
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom μ p k)
  have hθ' (i : Fin A.n) := (ae_image_tangentHom_iff A μ i).1 (hθ i)
  simp only [_root_.smul_apply, zeroOneHilbertSchmidtL_apply hν _ hθ', Pi.smul_apply,
    ContinuousLinearMap.hilbertSchmidtInner_smul_left, smul_eq_mul]
  exact integral_const_mul c _

/-- On the Sobolev form of a continuous $`(0,1)`-form {lean}`σ`, the pairing
{name}`TauCeti.zeroOneHilbertSchmidtL` is $`\int \langle \eta(x), \sigma(x) \rangle \, d\nu`. -/
theorem zeroOneHilbertSchmidtL_ofContMDiffSection
    [ContMDiffVectorBundle k (ℂ →L[ℝ] F) (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) 𝓘(ℝ, ℂ)]
    (hν : IsPositiveDensityMeasure 𝓘(ℝ, ℂ) ν)
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x))
    {σ : Cₛ^k⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    (hσ : SobolevSection.ofContMDiffSection A.tangentHom μ p k σ ∈
      zeroOneSobolevSections A μ p k) :
    zeroOneHilbertSchmidtL A μ p k hν η hη ⟨_, hσ⟩ = ∫ x, (η x).hilbertSchmidtInner (σ x) ∂ν :=
  zeroOneHilbertSchmidtL_apply hν hη fun i ↦ (ae_image_tangentHom_iff A μ i).1
    (SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom μ p k σ i)

end TauCeti
