/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Annihilator
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Data.ENNReal.Holder
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of the kernel and cokernel of smooth real Cauchy–Riemann operators

Let $`M` be a complex curve without boundary and $`V \to M` a complex vector bundle with
finite-dimensional model fibre $`F`, smooth as a real vector bundle, with a finite bundle atlas $`A`
(so $`M` is compact). Let $`D` be a smooth real Cauchy–Riemann operator on $`V`. In chart $`i` it
reads $`\partial\operatorname{bar}(u_i) + Z_i(u_i)`, where $`Z_i` is the smooth zeroth-order term
{name}`TauCeti.FiniteBundleAtlas.chartZeroOrder`
({name}`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`). A $`(0,1)`-form is complex
antilinear, so it is determined by its value on $`1`, and the equation
$`\partial\operatorname{bar}(u) + Z(u) = 0` is the real Cauchy–Riemann equation
$`\partial_s u + i \partial_t u + 2 Z(u)(1) = 0` of the planar theory.

* *Kernel.* For $`1 < p \le \infty`, an element $`w` of $`W^{1,p}(\Sigma, V)` with $`D(w) = 0`
  ({name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL`) is a smooth section $`s` with $`D(s) = 0`
  ({forward}`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero`). This is the
  case of the zero form in the smooth range regularity of
  {module}`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothRange`
  ({name}`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection`):
  in chart $`i`, the chart data $`u` of $`w` and their weak derivative solve
  $`\partial_s u + i \partial_t u + 2 Z_i(u)(1) = 0` almost everywhere, so $`u` agrees almost
  everywhere with a smooth function. The planar theorem behind this works by duality and needs no
  exponent above $`2`. The smooth chart functions glue to a smooth section
  ({name}`TauCeti.SobolevSection.exists_contMDiffSection_of_ae_eq_chartValueL`).
* *Independence of the exponent.* Conversely, the Sobolev section of a $`C^1` section $`s` with
  $`D(s) = 0` is in the kernel at every exponent
  ({forward}`TauCeti.IsRealCauchyRiemannOperator.ofContMDiffSection_mem_ker_sobolevL_iff`). So for
  $`1 < p, p' \le \infty` the kernels at $`p` and $`p'` are linearly equivalent through the smooth
  sections they consist of ({forward}`TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEquiv`), and
  have the same dimension.
* *The adjoint equation, in a chart.* A locally $`L^q` covector field $`\eta_i`, a function from
  $`\mathbb{C}` to the continuous $`\mathbb{R}`-linear maps from $`F` to $`\mathbb{R}`,, $`q > 1`,
  that annihilates the value on $`1` of $`\partial\operatorname{bar}(\varphi) + Z_i(\varphi)` for
  every test function $`\varphi` on an open subset of the image of chart $`i` agrees almost
  everywhere there with a smooth field
  ({forward}`TauCeti.IsRealCauchyRiemannOperator.exists_contDiffOn_ae_eq_of_forall_integral_eq_zero`).
  This is the planar statement
  {name}`TauCeti.exists_contDiffOn_ae_eq_of_forall_integral_apply_cauchyRiemann_eq_zero` for
  $`J = i` and $`S = 2 Z_i(\cdot)(1)`. The fields representing an annihilator of the range of the
  realization of $`D` in a chart solve this equation
  ({name}`TauCeti.exists_memLp_forall_integral_eq_zero_of_annihilator`).

## Main results

* {forward}`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero`: a kernel
  element of the $`W^{1,p} \to L^p` realization, $`p > 1`, is the Sobolev section of a smooth
  section in the kernel of $`D`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.ofContMDiffSection_mem_ker_sobolevL_iff`: the
  Sobolev section of a $`C^1` section $`s` is in the kernel exactly when $`D(s) = 0`.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEquivComap`: the kernel, for $`p > 1`, is
  linearly equivalent to the space of $`C^1` sections whose Sobolev sections lie in it.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEquiv`,
  {forward}`TauCeti.IsRealCauchyRiemannOperator.finrank_ker_sobolevL_eq`: the kernels at two
  exponents $`p, p' > 1` are linearly equivalent, so they have the same dimension.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.exists_contDiffOn_ae_eq_of_forall_integral_eq_zero`:
  a weak solution of the adjoint equation of $`D` in a chart is smooth.
* {forward}`TauCeti.IsRealCauchyRiemannOperator.exists_contDiffOn_forall_eq_setIntegral_of_annihilator`:
  a smooth covector field represents each annihilator locally for every $`1 \le p < \infty`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem C.1.10 (i) and its proof, Theorem C.2.3, and Appendix B.4.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace Complex
open ContinuousLinearMap
  (complexAntilinearPartL complexAntilinearPartL_apply_one lsmul lsmul_I_mul_lsmul_I)
open scoped Manifold ENNReal NNReal ContDiff TauCeti.ComplexManifold Distributions

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannRegularity : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace IsRealCauchyRiemannOperator

/-! ### The kernel -/

include hD hDs in
/-- *Smooth kernel elements.* A $`C^1` section {lean}`s` with {lean}`D s = 0` has its Sobolev
section in the kernel of the realization
$`W^{1,p}(\Sigma, V) \to L^p(\Sigma, \Lambda^{0,1} \otimes V)`, for every $`1 \le p \le \infty`. -/
theorem sobolevL_ofContMDiffSection_eq_zero {s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯} (hs : ∀ x, D s x = 0) :
    hD.sobolevL A hDs volume p (SobolevSection.ofContMDiffSection A volume p 1 s) = 0 := by
  refine Subtype.ext ((coe_sobolevL_ofContMDiffSection A hD hDs volume p (η := 0)
    fun x ↦ by simp [hs x]).trans ?_)
  rw [map_zero, ZeroMemClass.coe_zero]

include hD hDs in
/-- *The kernel equation for smooth sections.* If the Sobolev section of a $`C^1` section {lean}`s`
that is smooth is in the kernel of the realization of {lean}`D`, then {lean}`D s = 0` everywhere:
{lean}`D s` is continuous and its chart readings vanish almost everywhere. -/
theorem apply_eq_zero_of_sobolevL_ofContMDiffSection_eq_zero {s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% (⇑s)))
    (h : hD.sobolevL A hDs volume p (SobolevSection.ofContMDiffSection A volume p 1 s) = 0)
    (x : M) : D s x = 0 := by
  have h₀ := apply_eq_of_sobolevL_ofContMDiffSection_eq A hD hDs
    (η := (0 : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯)) hs
    (by
      rw [h, ZeroMemClass.coe_zero,
        ← ContMDiffSection.ofLE_eq_mk (by simp : ((0 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω)), map_zero, map_zero])
  simpa using congrFun h₀ x

include hD hDs in
/-- *Kernel regularity on closed surfaces* (McDuff–Salamon, Theorem C.1.10 (i), proved as Theorem
C.2.3, for smooth operators). For $`1 < p \le \infty`, an element {lean}`w` of the kernel of the
realization $`W^{1,p}(\Sigma, V) \to L^p(\Sigma, \Lambda^{0,1} \otimes V)` of a smooth real
Cauchy–Riemann operator {lean}`D` is the Sobolev section of a smooth section $`s` with $`D(s) = 0`.
-/
theorem exists_contMDiff_of_sobolevL_eq_zero (hp : 1 < p) {w : SobolevSection A volume p 1}
    (hw : hD.sobolevL A hDs volume p w = 0) :
    ∃ (s : Π x : M, V x) (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% s)),
      w = SobolevSection.ofContMDiffSection A volume p 1 ⟨s, hs.of_le (by simp)⟩ ∧
        ∀ x, D s x = 0 := by
  -- The kernel is the Sobolev preimage of the zero form.
  have hw₀ : (hD.sobolevL A hDs volume p w : SobolevSection A.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p 0
        ⟨(0 : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯),
          (0 : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
            fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯).contMDiff.of_le (by simp)⟩ := by
    rw [hw, ZeroMemClass.coe_zero,
      ← ContMDiffSection.ofLE_eq_mk (by simp : ((0 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω)), map_zero, map_zero]
  obtain ⟨s, hws, hDs₀⟩ :=
    exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection A hD hDs hp hw₀
  exact ⟨s, s.contMDiff, hws, fun x ↦ by simpa using congrFun hDs₀ x⟩

/-! ### Independence of the exponent -/

include hD hDs in
/-- *The kernel is the space of $`C^1` solutions.* For $`1 < p \le \infty`, the Sobolev section of a
$`C^1` section {lean}`s` is in the kernel of the realization
$`W^{1,p}(\Sigma, V) \to L^p(\Sigma, \Lambda^{0,1} \otimes V)` exactly when {lean}`D s = 0`. The
condition does not involve {lean}`p`. -/
theorem ofContMDiffSection_mem_ker_sobolevL_iff (hp : 1 < p)
    (s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯) :
    SobolevSection.ofContMDiffSection A volume p 1 s ∈ (hD.sobolevL A hDs volume p).ker ↔
      ∀ x, D s x = 0 := by
  refine ⟨fun h ↦ ?_, sobolevL_ofContMDiffSection_eq_zero A hD hDs⟩
  obtain ⟨t, ht, hst, hDt⟩ := exists_contMDiff_of_sobolevL_eq_zero A hD hDs hp h
  rw [SobolevSection.ofContMDiffSection_injective A volume p 1 hst]
  exact hDt

include hD hDs in
/-- For $`1 < p \le \infty`, every element of the kernel of the realization of {lean}`D` at exponent
{lean}`p` is the Sobolev section of a $`C^1` section whose Sobolev section is in that kernel. -/
private theorem map_comap_ker_sobolevL (hp : 1 < p) :
    (((hD.sobolevL A hDs volume p).ker).comap
        (SobolevSection.ofContMDiffSection A volume p 1)).map
      (SobolevSection.ofContMDiffSection A volume p 1) =
      (hD.sobolevL A hDs volume p).ker := by
  refine le_antisymm (Submodule.map_comap_le _ _) fun w hw ↦ ?_
  obtain ⟨s, hs, rfl, -⟩ := exists_contMDiff_of_sobolevL_eq_zero A hD hDs hp hw
  exact ⟨_, hw, rfl⟩

/-- The kernel of the realization of {lean}`D` at exponent {lean}`p`, as the space of $`C^1`
sections whose Sobolev sections lie in it: every kernel element is the Sobolev section of exactly
one such section. -/
def kerSobolevLEquivComap (hp : 1 < p) :
    ((hD.sobolevL A hDs volume p).ker).comap
        (SobolevSection.ofContMDiffSection A volume p 1) ≃ₗ[ℝ]
      (hD.sobolevL A hDs volume p).ker :=
  (Submodule.equivMapOfInjective _ (SobolevSection.ofContMDiffSection_injective A volume p 1)
    _).trans (LinearEquiv.ofEq _ _ (map_comap_ker_sobolevL A hD hDs hp))

/-- {name}`kerSobolevLEquivComap` sends a $`C^1` section to its Sobolev section. -/
@[simp]
theorem coe_kerSobolevLEquivComap_apply (hp : 1 < p)
    (t : (hD.sobolevL A hDs volume p).ker.comap (SobolevSection.ofContMDiffSection A volume p 1)) :
    (kerSobolevLEquivComap A hD hDs hp t : SobolevSection A volume p 1) =
      SobolevSection.ofContMDiffSection A volume p 1 t := by
  simp [kerSobolevLEquivComap, Submodule.coe_equivMapOfInjective_apply, LinearEquiv.coe_ofEq_apply]

/-- The inverse of {name}`kerSobolevLEquivComap` sends the Sobolev section of a $`C^1` section
{lean}`s` in the kernel back to {lean}`s`. -/
@[simp]
theorem kerSobolevLEquivComap_symm_ofContMDiffSection (hp : 1 < p)
    {s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯}
    (hs : SobolevSection.ofContMDiffSection A volume p 1 s ∈
      (hD.sobolevL A hDs volume p).ker) :
    (kerSobolevLEquivComap A hD hDs hp).symm ⟨_, hs⟩ = ⟨s, hs⟩ :=
  (kerSobolevLEquivComap A hD hDs hp).symm_apply_eq.2
    (Subtype.ext (coe_kerSobolevLEquivComap_apply A hD hDs hp ⟨s, hs⟩).symm)

variable {p' : ℝ≥0∞} [Fact (1 ≤ p')]

/-- *The kernel does not depend on the exponent* (McDuff–Salamon, Theorem C.1.10 (i), proved as
Theorem C.2.3, for smooth operators). For $`1 < p, p' \le \infty`, the kernels of the realizations
$`W^{1,p}(\Sigma, V) \to L^p(\Sigma, \Lambda^{0,1} \otimes V)` and
$`W^{1,p'}(\Sigma, V) \to L^{p'}(\Sigma, \Lambda^{0,1} \otimes V)` of a smooth real Cauchy–Riemann
operator are linearly equivalent: both consist of the Sobolev sections of the smooth sections $`s`
with $`D(s) = 0`, and the equivalence keeps $`s`
({forward}`TauCeti.IsRealCauchyRiemannOperator.kerSobolevLEquiv_apply_ofContMDiffSection`). -/
def kerSobolevLEquiv (hp : 1 < p) (hp' : 1 < p') :
    (hD.sobolevL A hDs volume p).ker ≃ₗ[ℝ]
      (hD.sobolevL A hDs volume p').ker :=
  (kerSobolevLEquivComap A hD hDs hp).symm.trans <|
    (LinearEquiv.ofEq _ _ (Submodule.ext fun s ↦
      (ofContMDiffSection_mem_ker_sobolevL_iff A hD hDs hp s).trans
        (ofContMDiffSection_mem_ker_sobolevL_iff A hD hDs hp' s).symm)).trans
      (kerSobolevLEquivComap A hD hDs hp')

/-- The equivalence of kernels at two exponents sends the Sobolev section of a $`C^1` solution
{lean}`s` of {lean}`D s = 0` at one exponent to its Sobolev section at the other. -/
@[simp]
theorem kerSobolevLEquiv_apply_ofContMDiffSection (hp : 1 < p) (hp' : 1 < p')
    {s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯}
    (hs : SobolevSection.ofContMDiffSection A volume p 1 s ∈
      (hD.sobolevL A hDs volume p).ker) :
    (kerSobolevLEquiv A hD hDs hp hp' ⟨_, hs⟩ : SobolevSection A volume p' 1) =
      SobolevSection.ofContMDiffSection A volume p' 1 s := by
  simp [kerSobolevLEquiv]

/-- *The dimension of the kernel does not depend on the exponent.* -/
theorem finrank_ker_sobolevL_eq (hp : 1 < p) (hp' : 1 < p') :
    finrank ℝ ((hD.sobolevL A hDs volume p).ker) =
      finrank ℝ ((hD.sobolevL A hDs volume p').ker) :=
  (kerSobolevLEquiv A hD hDs hp hp').finrank_eq

/-! ### The cokernel, in a chart -/

include hD hDs in
/-- *Weak solutions of the adjoint equation are smooth in a chart.* Let {lean}`Ω` be an open subset
of the image of chart {lean}`i` and {lean}`η` a locally $`L^q` covector field on {lean}`Ω`,
$`q > 1`, such that $`\int \eta(\partial\operatorname{bar}(\varphi) + Z_i(\varphi))(1) = 0` for
every test function $`\varphi` on {lean}`Ω`, where $`Z_i` is the zeroth-order term of {lean}`D` in
chart {lean}`i`. Then {lean}`η` agrees almost everywhere on {lean}`Ω` with a smooth covector field.
The fields representing an annihilator of the range of the realization of {lean}`D` satisfy this
equation ({name}`TauCeti.exists_memLp_forall_integral_eq_zero_of_annihilator`). -/
theorem exists_contDiffOn_ae_eq_of_forall_integral_eq_zero {i : Fin A.n} {Ω : Opens ℂ}
    (hΩ : (Ω : Set ℂ) ⊆ A.image i) {η : ℂ → F →L[ℝ] ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    (hη : MemLpLoc q Ω η)
    (h : ∀ φ : 𝓓(Ω, F), ∫ z, η z ((complexAntilinearPartL (fderiv ℝ (φ : ℂ → F) z) +
      A.chartZeroOrder D i z ((φ : ℂ → F) z)) 1) = 0) :
    ∃ g : ℂ → F →L[ℝ] ℝ, ContDiffOn ℝ ∞ g Ω ∧ η =ᵐ[volume.restrict Ω] g := by
  have hZ := (A.contDiffOn_chartZeroOrder_image hD hDs i).mono hΩ
  -- The planar form of the equation: `J = i` and `S = 2 Zᵢ(·)(1)`.
  refine exists_contDiffOn_ae_eq_of_forall_integral_apply_cauchyRiemann_eq_zero
    (J := fun _ ↦ lsmul ℝ ℂ Complex.I) (S := fun z ↦ (2 : ℝ) •
      (ContinuousLinearMap.apply ℝ F (1 : ℂ)).comp (A.chartZeroOrder D i z))
    contDiffOn_const ((contDiffOn_const.clm_comp hZ).const_smul _)
    (fun _ _ ↦ lsmul_I_mul_lsmul_I) hq hη fun φ ↦
      integral_apply_cauchyRiemann_eq_zero_of_integral_eq_zero (h φ)

/-- *Smooth chart representatives of annihilators.* For $`1 \le p < \infty`, let {lean}`Λ` vanish on
the range of the Sobolev realization of {lean}`D`. On any open set {lean}`Q` with closure in the
image of chart {lean}`i`, a smooth covector field $`g` represents {lean}`Λ` by integration against
the value at $`1` of the chart reading of each form supported there up to a null set. -/
theorem exists_contDiffOn_forall_eq_setIntegral_of_annihilator (hp_top : p ≠ ⊤)
    (Λ : zeroOneSobolevSections A volume p 0 →L[ℝ] ℝ)
    (hΛ : ∀ w, Λ (hD.sobolevL A hDs volume p w) = 0) {i : Fin A.n} {Q : Opens ℂ}
    (hQi : closure (Q : Set ℂ) ⊆ A.image i) :
    ∃ g : ℂ → F →L[ℝ] ℝ, ContDiffOn ℝ ∞ g Q ∧
      ∀ w : zeroOneSobolevSections A volume p 0,
        (w : SobolevSection A.tangentHom volume p 0) ∈
            SobolevSection.aeZeroOff A.tangentHom volume p 0 ((A.chart i).symm '' Q) →
          Λ w = ∫ z in Q, g z (A.tangentHom.sectionChartData.chartValueL volume p 0 i
            ((w : SobolevSection A.tangentHom volume p 0) :
              A.tangentHom.sectionChartData.SobolevData volume p 0) z 1) := by
  -- At `p = 1` the conjugate exponent is `∞`, still in the range of local regularity.
  have hq := ENNReal.one_lt_conjExponent hp_top
  have : Fact (1 ≤ p.conjExponent) := ⟨hq.le⟩
  obtain ⟨θ, hθ, hrep, hweak⟩ :=
    exists_memLp_forall_integral_eq_zero_of_annihilator (q := p.conjExponent) A hD hDs hp_top Λ hΛ
      i hQi
  obtain ⟨g, hg, hθg⟩ := exists_contDiffOn_ae_eq_of_forall_integral_eq_zero A hD hDs
    (subset_closure.trans hQi) hq hθ.memLpLoc hweak
  refine ⟨g, hg, fun w hw ↦ (hrep w hw).trans (integral_congr_ae ?_)⟩
  filter_upwards [hθg] with z hz
  rw [hz]

end IsRealCauchyRiemannOperator

end TauCeti
