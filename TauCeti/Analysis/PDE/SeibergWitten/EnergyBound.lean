/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ChernIdentity
public import TauCeti.Analysis.PDE.SeibergWitten.L2Bounds
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Measure
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.MeasureTheory.Integral.ContinuousMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's scaled $`L^2` energy bound at large parameter

On a closed symplectic four-manifold $`X` Taubes perturbs the Seiberg–Witten equations by a large
multiple $`r` of the symplectic form. A solution has normalized spinor $`\chi = \alpha u_0 + \beta`
and connection $`A = A_0 + 2 a`, and, writing the curvature of $`a` through the real two-form
$`F = i F_a`, the curvature equation reads
$`F + \star F = \frac{r}{4} \omega - q(\sqrt{r}\,\chi) - \eta`
({module -checked}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameterCurvature`). The basic integral
estimate of the large-parameter analysis is the *scaled energy bound*

$`r^{-1} \|F_a\|_2^2 + \|\nabla_a \alpha\|_2^2 + \|\nabla\beta\|_2^2 + r \|1 - |\alpha|^2 - |\beta|^2\|_2^2 \le C`,

with $`C` independent of $`r` and of the solution. It says that the curvature has $`L^2` norm
$`O(\sqrt{r})` and the vacuum defect $`1 - |\chi|^2` has $`L^2` norm $`O(r^{-1/2})`: the sizes these
quantities have when curvature of order $`r` and a defect of order one concentrate in a tube of
radius $`r^{-1/2}` about a surface. Since
$`\nabla\chi = (\nabla_a \alpha) u_0 + \alpha \nabla u_0 + \nabla\beta` with $`u_0` a fixed unit
spinor, it also bounds $`\|\nabla\chi\|_2^2`.

This file derives the bound
({forward}`TauCeti.SeibergWitten.inv_mul_integral_add_integral_add_integral_add_mul_integral_le`) on
a compact boundaryless oriented Riemannian four-manifold from the following inputs, each of which is
stated and used elsewhere in this directory.

* The $`\omega`-component of the curvature equation,
  $`\langle\omega, F\rangle / 2 = \frac{r}{8} (1 - |\alpha|^2 + |\beta|^2) - \langle\omega, \eta\rangle / 4`
  ({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature")}`TauCeti.SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq`),
  which through the Chern identity gives the $`L^1` defect bound
  $`r \int |1 - |\alpha|^2 - |\beta|^2| \le C`
  ({name}`TauCeti.SeibergWitten.mul_integralTopForm_abs_one_sub_sub_le`). Its form against the
  Riemannian measure, which {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds` takes
  as a hypothesis, is {name}`TauCeti.SeibergWitten.mul_integral_abs_one_sub_sub_le`.
* The self-dual part of the curvature equation,
  $`|F + \star F + \eta|^2 \le \frac{r^2}{8} \left((1 - |\alpha|^2 + |\beta|^2)^2 + 4 |\alpha|^2 |\beta|^2\right)`
  ({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature")}`TauCeti.SeibergWitten.norm_add_hodgeStar_add_sq_le`),
  where $`F + \star F = 2 F^+`.
* The pointwise bound $`|\alpha|^2 + |\beta|^2 \le 1 + K / r`.
* The projected Weitzenböck inequalities for $`|\alpha|^2`, in the form used by
  {name (scope := "TauCeti.Analysis.PDE.SeibergWitten.GradientBound")}`TauCeti.SeibergWitten.norm_sq_le_mul_max_one_sub_add`,
  and for $`|\beta|^2`, in the form used by
  {name}`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_laplaceBeltrami`.

Integrating the $`\alpha` inequality, the Laplacian drops out and
$`\int |\nabla_a \alpha|^2 \le K_1 \operatorname{Vol}(X) + \frac{r}{4} \int (1 - |\alpha|^2) |\alpha|^2`
({name}`TauCeti.SeibergWitten.integral_norm_sq_le_mul_add_mul_integral_of_laplaceBeltrami`). The
last integral is controlled by the $`L^1` defect and by $`r \int |\beta|^2`, which the integrated
$`\beta` inequality bounds by $`\int |\nabla_a \alpha|^2` again; for $`r \ge 256 c^2` the two
estimates close. The defect is at most one in absolute value, so
$`r \int (1 - |\alpha|^2 - |\beta|^2)^2` is at most the $`L^1` defect. Since
$`(1 - |\alpha|^2 + |\beta|^2)^2 + 4 |\alpha|^2 |\beta|^2 = (1 - |\alpha|^2 - |\beta|^2)^2 + 4 |\beta|^2`,
the self-dual part of the curvature equation bounds $`|2 F^+ + \eta|^2` by
$`\frac{r^2}{8} (1 - |\alpha|^2 - |\beta|^2)^2 + \frac{r^2}{2} |\beta|^2`. Finally the curvature
equation prescribes only $`F^+`, and the anti-self-dual part is recovered by Chern–Weil:
$`\int |F|^2 = 2 \int |F^+|^2 - \int F \wedge F`, where $`\int F \wedge F` is the topological number
$`\langle[F], [F]\rangle = 4\pi^2 c_1(E)^2`
({name}`TauCeti.SmoothForm.integral_inner_self_eq_two_mul_sub`).

All integrals are taken against the Riemannian volume measure; integrals of top forms produced by
the Chern identity and by Chern–Weil are converted by
{name}`TauCeti.integralTopForm_smul_riemannianVolumeForm`. The right side of the conclusion is
explicit: it depends on $`K`, $`K_1`, the volume, the perturbation $`\eta`, the pairing
$`\langle[F], [\omega]\rangle` and the characteristic number $`\int F \wedge F`, and not on the
solution. It depends on $`r` only through the term
$`\left(\int |\eta|^2 - \int F \wedge F\right) / r`, which is at most
$`\left|\int |\eta|^2 - \int F \wedge F\right|` because $`r \ge 1`; so the right side is bounded by
a constant $`C` independent of $`r`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti.Manifold
open scoped Manifold

namespace TauCeti.SeibergWitten

/-- If $`s, t \ge 0`, $`s + t \le 1 + K / r` and $`K \le r`, then the defect $`|1 - s - t|` is at
most one. -/
private theorem abs_one_sub_sub_le_one {s t r K : ℝ} (hr : 0 < r) (hKr : K ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t ≤ 1 + K / r) : |1 - s - t| ≤ 1 := by
  have : K / r ≤ 1 := (div_le_one hr).2 hKr
  rw [abs_le]
  constructor <;> linarith

/-- The term {lean}`(1 - s) * s` of the $`\alpha` Weitzenböck inequality is controlled by the defect
$`|1 - s - t|` and by {lean}`t`, for $`0 \le s \le 2` and $`0 \le t`. -/
private theorem one_sub_mul_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs₂ : s ≤ 2) :
    (1 - s) * s ≤ 2 * |1 - s - t| + 2 * t := by
  have h₁ : (1 - s - t) * s ≤ |1 - s - t| * 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hs).trans
      (mul_le_mul_of_nonneg_left hs₂ (abs_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hs₂ ht]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
  {A B F₁ F₂ : M → Type*} [∀ x, SeminormedAddCommGroup (A x)] [∀ x, SeminormedAddCommGroup (B x)]
  [∀ x, SeminormedAddCommGroup (F₁ x)] [∀ x, SeminormedAddCommGroup (F₂ x)] {r : ℝ}

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- $`C^{\top + 1}` charts, needed by {name}`TauCeti.IsSmoothForm.contMDiff_alternatingFormInner`
for the continuity of the pointwise inner product of two smooth forms. -/
local instance : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
  simpa using (inferInstance : IsManifold I (⊤ : ℕ∞) M)

omit [I.Boundaryless] [T2Space M] in
/-- Integrated, the term $`(1 - |\alpha|^2) |\alpha|^2` of the {lean}`α` Weitzenböck inequality is
controlled by the $`L^1` defect and by $`\int |\beta|^2`: if $`|\alpha|^2 + |\beta|^2 \le 2`, then
$`\int (1 - |\alpha|^2) |\alpha|^2 \le 2 \int |1 - |\alpha|^2 - |\beta|^2| + 2 \int |\beta|^2`. -/
private theorem integral_one_sub_mul_le {α : (x : M) → A x} {β : (x : M) → B x}
    (hs : Continuous fun x ↦ ‖α x‖ ^ 2) (ht : Continuous fun x ↦ ‖β x‖ ^ 2)
    (hst : ∀ x, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 2) :
    ∫ x, (1 - ‖α x‖ ^ 2) * ‖α x‖ ^ 2 ∂riemannianVolume I M ≤
      2 * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂riemannianVolume I M +
        2 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M := by
  have h := integral_mono (μ := riemannianVolume I M)
    (Continuous.integrable_of_compactSpace (f := fun x ↦ (1 - ‖α x‖ ^ 2) * ‖α x‖ ^ 2)
      (by fun_prop))
    (Continuous.integrable_of_compactSpace
      (f := fun x ↦ 2 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| + 2 * ‖β x‖ ^ 2) (by fun_prop))
    fun x ↦ one_sub_mul_le (by positivity) (by positivity) (by nlinarith [hst x, sq_nonneg ‖β x‖])
  rwa [integral_add
    (Continuous.integrable_of_compactSpace (f := fun x ↦ 2 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|)
      (by fun_prop))
    (Continuous.integrable_of_compactSpace (by fun_prop)), integral_const_mul,
    integral_const_mul] at h

omit [I.Boundaryless] [T2Space M] in
/-- *The curvature energy from the self-dual part of the curvature equation.* If
$`|2 F^+ + \eta|^2 \le \frac{r^2}{8} \left((1 - |\alpha|^2 + |\beta|^2)^2 + 4 |\alpha|^2 |\beta|^2\right)`,
then
$`r^{-1} \int |F|^2 \le \frac{r}{8} \int (1 - |\alpha|^2 - |\beta|^2)^2 + \frac{r}{2} \int |\beta|^2 + \left(\int |\eta|^2 - \int F \wedge F\right) / r`.
The anti-self-dual part of {lean}`F` enters through Chern–Weil,
$`\int |F|^2 = 2 \int |F^+|^2 - \int F \wedge F`. -/
private theorem inv_mul_integral_inner_self_le (o : Manifold.Orientation I M (Fin (2 + 2)))
    {F η : SmoothForm I M ℝ 2} {α : (x : M) → A x} {β : (x : M) → B x} (hr : 0 < r)
    (hs : Continuous fun x ↦ ‖α x‖ ^ 2) (ht : Continuous fun x ↦ ‖β x‖ ^ 2)
    (hFη : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((2 : ℝ) • (SmoothForm.selfDualPart o F).val x + η.val x)
        ((2 : ℝ) • (SmoothForm.selfDualPart o F).val x + η.val x) ≤
      r ^ 2 / 8 * ((1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ^ 2 + 4 * ‖α x‖ ^ 2 * ‖β x‖ ^ 2)) :
    r⁻¹ * ∫ x, alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x) ∂riemannianVolume I M ≤
      r / 8 * ∫ x, (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2 ∂riemannianVolume I M +
        r / 2 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M +
        (∫ x, alternatingFormInner (TangentSpace I x) 2 (η.val x) (η.val x) ∂riemannianVolume I M -
          integralTopForm o (RoughForm.wedge F.val F.val)) / r := by
  set Fp := SmoothForm.selfDualPart o F
  -- The continuity of `|η|²`, for `fun_prop` below.
  have hη := (η.isSmoothForm.contMDiff_alternatingFormInner η.isSmoothForm).continuous
  -- Pointwise, `|F⁺|² ≤ (|2 F⁺ + η|² + |η|²) / 2 ≤ (r² / 16) d² + (r² / 4) |β|² + |η|² / 2`,
  -- with `d = 1 - |α|² - |β|²`, since `(1 - |α|² + |β|²)² + 4 |α|² |β|² = d² + 4 |β|²`.
  have hpt (x : M) : alternatingFormInner (TangentSpace I x) 2 (Fp.val x) (Fp.val x) ≤
      r ^ 2 / 16 * (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2 + r ^ 2 / 4 * ‖β x‖ ^ 2 +
        1 / 2 * alternatingFormInner (TangentSpace I x) 2 (η.val x) (η.val x) := by
    have h₀ := alternatingFormInner_self_nonneg (Fp.val x + η.val x)
    have hb := hFη x
    rw [show (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ^ 2 + 4 * ‖α x‖ ^ 2 * ‖β x‖ ^ 2 =
      (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2 + 4 * ‖β x‖ ^ 2 by ring] at hb
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      at h₀ hb
    linarith
  have hle := integral_mono (μ := riemannianVolume I M)
    (Continuous.integrable_of_compactSpace
      (Fp.isSmoothForm.contMDiff_alternatingFormInner Fp.isSmoothForm).continuous)
    (Continuous.integrable_of_compactSpace (by fun_prop)) hpt
  rw [integral_add (Continuous.integrable_of_compactSpace (f := fun x ↦
      r ^ 2 / 16 * (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2 + r ^ 2 / 4 * ‖β x‖ ^ 2) (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop)),
    integral_add (Continuous.integrable_of_compactSpace (f := fun x ↦
      r ^ 2 / 16 * (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2) (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  -- Multiply `∫ |F|² = 2 ∫ |F⁺|² - ∫ F ∧ F` by `r⁻¹`.
  have hF2 : ∫ x, alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x)
      ∂riemannianVolume I M ≤ r ^ 2 / 8 * ∫ x, (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2
        ∂riemannianVolume I M + r ^ 2 / 2 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M +
      ∫ x, alternatingFormInner (TangentSpace I x) 2 (η.val x) (η.val x) ∂riemannianVolume I M -
        integralTopForm o (RoughForm.wedge F.val F.val) := by
    have hFc : F ∈ compactlySupportedForms I M 2 := by
      rw [compactlySupportedForms_eq_top]
      exact Submodule.mem_top
    linarith [SmoothForm.integral_inner_self_eq_two_mul_sub o hFc]
  calc r⁻¹ * ∫ x, alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x)
        ∂riemannianVolume I M
      ≤ r⁻¹ * (r ^ 2 / 8 * ∫ x, (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2 ∂riemannianVolume I M +
          r ^ 2 / 2 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M +
          ∫ x, alternatingFormInner (TangentSpace I x) 2 (η.val x) (η.val x)
            ∂riemannianVolume I M -
          integralTopForm o (RoughForm.wedge F.val F.val)) :=
        mul_le_mul_of_nonneg_left hF2 (inv_nonneg.2 hr.le)
    _ = _ := by field_simp; ring

/-- *Taubes's scaled $`L^2` energy bound.* On a compact boundaryless Riemannian four-manifold
{lean}`M` with orientation {lean}`o`, let {lean}`ω` be a closed self-dual two-form, {lean}`F` a
closed two-form and {lean}`η` a two-form. Let {lean}`α`, {lean}`β`, {lean}`Dα`, {lean}`Dβ` be
sections of families of seminormed groups, standing for the components {lean}`α`, {lean}`β` of the
normalized spinor and for $`\nabla_a \alpha`, $`\nabla\beta`, with $`|\alpha|^2` and $`|\beta|^2` of
class $`C^2` and $`|\nabla_a \alpha|^2` continuous. Suppose that $`1 \le r`, $`0 \le K \le r` and
$`256 c^2 \le r`, and that at every point

* $`|\alpha|^2 + |\beta|^2 \le 1 + K / r`;
* $`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 - \frac{r}{4} (1 - |\alpha|^2) |\alpha|^2 \le K_1`;
* $`-\Delta|\beta|^2 / 2 + |\nabla\beta|^2 + \frac{r}{4} (|\alpha|^2 + |\beta|^2 + 1) |\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`;
* $`\langle\omega, F\rangle / 2 = \frac{r}{8} (1 - |\alpha|^2 + |\beta|^2) - \langle\omega, \eta\rangle / 4`;
* $`|2 F^+ + \eta|^2 \le \frac{r^2}{8} \left((1 - |\alpha|^2 + |\beta|^2)^2 + 4 |\alpha|^2 |\beta|^2\right)`,
  where $`F^+ = (F + \star F) / 2`.

The last two are consequences of the curvature equation
$`F + \star F = \frac{r}{4} \omega - q(\sqrt{r}\,\chi) - \eta` for $`F = i F_a`. Then, with all
integrals against the Riemannian volume,

$`r^{-1} \int |F|^2 + \int |\nabla_a \alpha|^2 + \int |\nabla\beta|^2 + r \int (1 - |\alpha|^2 - |\beta|^2)^2 \le`
$`2 \left(4 \langle[F], [\omega]\rangle + 2 \int \langle\omega, \eta\rangle + 2 K \operatorname{Vol}(M)\right) + \frac{5}{3} K_1 \operatorname{Vol}(M) + 2 \operatorname{Vol}(M) +`
$`\left(\int |\eta|^2 - \int F \wedge F\right) / r`.

The right side does not depend on the solution: $`\langle[F], [\omega]\rangle` and
$`\int F \wedge F` depend only on the de Rham class of {lean}`F`, which is $`2\pi c_1(E)` for the
curvature of a connection on the line {lean}`E`. -/
theorem inv_mul_integral_add_integral_add_integral_add_mul_integral_le
    (o : Manifold.Orientation I M (Fin (2 + 2))) {ω F η : SmoothForm I M ℝ 2}
    {α : (x : M) → A x} {β : (x : M) → B x} {Dα : (x : M) → F₁ x} {Dβ : (x : M) → F₂ x}
    {K K₁ c : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K) (hKr : K ≤ r) (hcr : 256 * c ^ 2 ≤ r)
    (hα : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖α x‖ ^ 2) (hβ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2)
    (hDα : Continuous fun x ↦ ‖Dα x‖ ^ 2) (hαβ : ∀ x, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + K / r)
    (hWα : ∀ x, -(laplaceBeltrami I (fun y ↦ ‖α y‖ ^ 2) x / 2) + ‖Dα x‖ ^ 2 -
      r / 4 * (1 - ‖α x‖ ^ 2) * ‖α x‖ ^ 2 ≤ K₁)
    (hWβ : ∀ x, -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + ‖Dβ x‖ ^ 2 +
        r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
      c * ‖β x‖ * (‖Dα x‖ + ‖α x‖ + ‖β x‖))
    (hω : ω ∈ compactlySupportedClosedForms I M 2) (hω' : ω ∈ SmoothForm.selfDualForms o)
    (hF : F ∈ closedForms I M 2)
    (hFω : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) -
        alternatingFormInner (TangentSpace I x) 2 (ω.val x) (η.val x) / 4)
    (hFη : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((2 : ℝ) • (SmoothForm.selfDualPart o F).val x + η.val x)
        ((2 : ℝ) • (SmoothForm.selfDualPart o F).val x + η.val x) ≤
      r ^ 2 / 8 * ((1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ^ 2 + 4 * ‖α x‖ ^ 2 * ‖β x‖ ^ 2)) :
    r⁻¹ * ∫ x, alternatingFormInner (TangentSpace I x) 2 (F.val x) (F.val x) ∂riemannianVolume I M +
        ∫ x, ‖Dα x‖ ^ 2 ∂riemannianVolume I M + ∫ x, ‖Dβ x‖ ^ 2 ∂riemannianVolume I M +
        r * ∫ x, (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤
      2 * (4 * poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
            (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) +
          2 * ∫ x, alternatingFormInner (TangentSpace I x) 2 (ω.val x) (η.val x)
            ∂riemannianVolume I M +
          2 * K * riemannianTotalVolume I M) +
        5 / 3 * K₁ * riemannianTotalVolume I M + 2 * riemannianTotalVolume I M +
        (∫ x, alternatingFormInner (TangentSpace I x) 2 (η.val x) (η.val x) ∂riemannianVolume I M -
          integralTopForm o (RoughForm.wedge F.val F.val)) / r := by
  have hr0 : 0 < r := by linarith
  have hKr' : K / r ≤ 1 := (div_le_one hr0).2 hKr
  have hs : Continuous fun x ↦ ‖α x‖ ^ 2 := hα.continuous
  have ht : Continuous fun x ↦ ‖β x‖ ^ 2 := hβ.continuous
  have hst (x : M) : ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 2 := by linarith [hαβ x]
  have hc8 : 8 * c ≤ r :=
    (abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg hr0.le (by linarith : (0 : ℝ) ≤ r - 1)])
      hr0.le).2
  -- The `L¹` defect bound and the `α` and `β` Weitzenböck inequalities.
  have hL := mul_integral_abs_one_sub_sub_le o hr0 hK hs ht hαβ hω hω' hF hFω
  have hA := integral_norm_sq_le_mul_add_mul_integral_of_laplaceBeltrami hα hDα hWα
  have hB := integral_norm_sq_add_mul_integral_norm_sq_le_of_laplaceBeltrami hr0 hc8 hs hβ hDα hWβ
  have hQ := inv_mul_integral_inner_self_le o hr0 hs ht hFη
  -- `∫ (1 - |α|²) |α|² ≤ 2 ∫ |1 - |α|² - |β|²| + 2 ∫ |β|²`.
  have hss := integral_one_sub_mul_le (I := I) hs ht hst
  -- `∫ (1 - |α|² - |β|²)² ≤ ∫ |1 - |α|² - |β|²|`, since the defect is at most one.
  have hD := integral_mono (μ := riemannianVolume I M)
    (Continuous.integrable_of_compactSpace (f := fun x ↦ (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ^ 2)
      (by fun_prop))
    (Continuous.integrable_of_compactSpace (f := fun x ↦ |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|)
      (by fun_prop))
    fun x ↦ by
      have h := abs_one_sub_sub_le_one hr0 hKr (by positivity) (by positivity) (hαβ x)
      rw [← sq_abs]
      nlinarith [abs_nonneg (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2)]
  -- `∫ |α|² ≤ 2 Vol(M)`.
  have hα₂ (x : M) : ‖α x‖ ^ 2 ≤ 2 := by nlinarith [hst x, sq_nonneg ‖β x‖]
  have hS := integral_mono (μ := riemannianVolume I M) hs.integrable_of_compactSpace
    (integrable_const (2 : ℝ)) hα₂
  rw [integral_const_riemannianVolume] at hS
  have hc32 : 8 * c ^ 2 / r ≤ 1 / 32 := by
    rw [div_le_iff₀ hr0]
    linarith
  have hAS : 0 ≤ ∫ x, ‖Dα x‖ ^ 2 ∂riemannianVolume I M + ∫ x, ‖α x‖ ^ 2 ∂riemannianVolume I M :=
    add_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hP₀ : 0 ≤ ∫ x, ‖Dβ x‖ ^ 2 ∂riemannianVolume I M := integral_nonneg fun _ ↦ by positivity
  have hS₀ : 0 ≤ ∫ x, ‖α x‖ ^ 2 ∂riemannianVolume I M := integral_nonneg fun _ ↦ by positivity
  have hL₀ : 0 ≤ r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂riemannianVolume I M :=
    mul_nonneg hr0.le (integral_nonneg fun _ ↦ abs_nonneg _)
  -- The two Weitzenböck estimates close because `8 c² / r ≤ 1 / 32`.
  linarith [hB.trans (mul_le_mul_of_nonneg_right hc32 hAS),
    mul_le_mul_of_nonneg_left hss (by positivity : (0 : ℝ) ≤ r / 4),
    mul_le_mul_of_nonneg_left hD hr0.le]

end TauCeti.SeibergWitten
