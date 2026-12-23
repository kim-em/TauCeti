/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.PDE.Vortex.EllipticRegularity
public import TauCeti.Analysis.PDE.Vortex.FieldSpace
public import TauCeti.Analysis.PDE.Vortex.Sobolev.Realization
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.PDE.Vortex.DerivativeDecay
import TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Fredholm property of the gauge-fixed vortex operator on $`H^1`

For a bounded measurable field $`x = (b_1, b_2, p, q)` with $`L^\infty` class $`a`, the gauge-fixed
linearized vortex operator $`L_x = d_0^* \oplus d_1` is realized as the bounded linear operator

{name}`TauCeti.Vortex.sobolevGaugeFixedOperator`
$`a : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)`

constructed in {module}`TauCeti.Analysis.PDE.Vortex.Sobolev.Realization`. At a $`C^1` vortex with
$`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity, its kernel is finite dimensional and its
range is closed ({name}`TauCeti.Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator`,
{name}`TauCeti.Vortex.isClosed_range_sobolevGaugeFixedOperator`). This file establishes the weak
formulation, surjectivity, and Fredholm property of this Sobolev realization.

* *Weak and strong solutions.* By density of compactly supported test fields in $`H^1(\mathbb{C})^4`
  and classical integration by parts ({name}`TauCeti.Vortex.integral_inner_gaugeFixedOperator`), for
  a continuous field $`x` with $`L^\infty` class $`a` the pairing
  $`\int \langle L_a y, \eta \rangle` equals $`\int \langle y, L_x^* \eta \rangle` for every
  $`y \in H^1(\mathbb{C})^4` and compactly supported $`C^1` field $`\eta`
  ({forward}`TauCeti.Vortex.integral_inner_sobolevGaugeFixedOperator`), so the values of every
  $`e \in H^1(\mathbb{C})^4` solve $`L_x y = L_a e` weakly
  ({forward}`TauCeti.Vortex.integral_inner_sobolevFieldValues_gaugeFixedAdjoint`). By the
  fundamental lemma of the calculus of variations, $`L_a y = f` holds in $`L^2` precisely when
  {forward_lean (ns := TauCeti.Vortex)}`sobolevFieldValues y` is a weak solution of $`L_x y = f`
  ({forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq`,
  {forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_eq_iff_isGaugeFixedWeakSolution`,
  {forward}`TauCeti.Vortex.mem_ker_sobolevGaugeFixedOperator_iff`). Combining $`H^1` elliptic
  regularity ({name}`TauCeti.Vortex.mem_sobolevFields_one_of_integral_inner_gaugeFixedAdjoint_eq`)
  with Calderón's identification
  ({name}`TemperedDistribution.exists_w1p_value_ae_eq_of_mem_realSobolevFunctions`), every weak
  $`L^2` solution is the value of a strong solution in $`H^1(\mathbb{C})^4`
  ({forward}`TauCeti.Vortex.exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq`).
* *Surjectivity and vanishing cokernel.* At a $`C^1` plane vortex with $`|\alpha| \to 1` at infinity
  and $`L^\infty` class $`a`, the weak right inverse of
  {module}`TauCeti.Analysis.PDE.Vortex.RightInverse` solves $`L_x y = f` weakly for every
  $`f \in L^2`
  ({name}`TauCeti.Vortex.exists_mem_sobolevFields_one_integral_inner_gaugeFixedAdjoint_eq`), so the
  realization is surjective ({forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_surjective`) and its
  cokernel vanishes.
* *Fredholm property.* Combining vanishing cokernel with the finite-dimensional kernel from
  {module}`TauCeti.Analysis.PDE.Vortex.Sobolev.Realization` via
  {name}`ContinuousLinearMap.IsFredholm.of_surjective` yields
  {forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator` (for $`C^1` vortices with
  $`\nabla_1 \alpha \to 0`),
  {forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator_of_contDiff` (for $`C^2` vortices,
  where {name}`TauCeti.Vortex.tendsto_covariantDerivative_cocompact` discharges
  $`\nabla_1 \alpha \to 0` automatically), and
  {forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator_of_mem_framedFieldSpace` (on
  $`A_m^s` for $`s > 3`).

The kernel identification with $`\operatorname{weakGaugeFixedKernel}(x)` and
{forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernel x`, the exact kernel dimension and real
Fredholm index $`2 |D|` and $`2 m`, and degree-zero bijectivity are proved in
{module -checked}`TauCeti.Analysis.PDE.Vortex.Index`.

## Main declarations

* {forward}`TauCeti.Vortex.integral_inner_sobolevGaugeFixedOperator`,
  {forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq`,
  {forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_eq_iff_isGaugeFixedWeakSolution`,
  {forward}`TauCeti.Vortex.mem_ker_sobolevGaugeFixedOperator_iff`, and
  {forward}`TauCeti.Vortex.exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq`:
  integration by parts, weak characterization, and weak-to-strong lifting for
  {forward_lean (ns := TauCeti.Vortex)}`sobolevGaugeFixedOperator a`.
* {forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_surjective`: surjectivity (vanishing cokernel)
  of {forward_lean (ns := TauCeti.Vortex)}`sobolevGaugeFixedOperator a`.
* {forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator`,
  {forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator_of_contDiff`, and
  {forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator_of_mem_framedFieldSpace`: the
  Fredholm property of {forward_lean (ns := TauCeti.Vortex)}`sobolevGaugeFixedOperator a`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace Module
open scoped ENNReal Topology RealInnerProductSpace ContDiff Distributions

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)} {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- The pairing of the values of $`y \in H^1(\mathbb{C})^4` with a field {lean}`f` whose coordinates
are square integrable, as a sum of $`L^2` inner products of coordinates. -/
private theorem integral_inner_value_eq_sum {f : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hf : ∀ j, MemLp (fun z ↦ f z j) 2 volume) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∫ z, ⟪(WithLp.toLp 2 fun j ↦ W1p.value (y j) z : EuclideanSpace ℝ (Fin 4)), f z⟫ =
      ∑ j, ⟪W1p.value (y j),
        ((hf j).mono_measure (Measure.restrict_coe_opens_top _).le).toLp _⟫ := by
  have hint (j : Fin 4) : Integrable (fun z ↦ f z j * W1p.value (y j) z) :=
    (hf j).integrable_mul (W1p.memLp_value (y j))
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [L2.inner_toLp, Measure.restrict_coe_opens_top,
    RCLike.inner_apply, conj_trivial]

/-! ### Weak and strong solutions -/

/-- *Integration by parts for the $`H^1` realization of $`L_x`.* Let {lean}`x` be a continuous field
with $`L^\infty` class {lean}`a`. For every $`y \in H^1(\mathbb{C})^4` and every compactly supported
$`C^1` field {lean}`η`, $`\int \langle L_x y, \eta \rangle = \int \langle y, L_x^* \eta \rangle`. -/
theorem integral_inner_sobolevGaugeFixedOperator (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) {η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∫ z, ⟪sobolevGaugeFixedOperator a y z, η z⟫ =
      ∫ z, ⟪(WithLp.toLp 2 fun j ↦ W1p.value (y j) z : EuclideanSpace ℝ (Fin 4)),
        gaugeFixedAdjoint x η z⟫ := by
  have hL := continuous_gaugeFixedAdjoint hx hη
  have hLc := hasCompactSupport_gaugeFixedAdjoint (x := x) hηc
  have hLj (j : Fin 4) : MemLp (fun z ↦ gaugeFixedAdjoint x η z j) 2 volume :=
    ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hL)).memLp_of_hasCompactSupport
      (hLc.comp_left (g := fun v : EuclideanSpace ℝ (Fin 4) ↦ v j) rfl)
  have hη2 : MemLp η 2 μ⊤ := (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure
    (Measure.restrict_coe_opens_top _).le
  have hpair (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) : ∫ z, ⟪g z, η z⟫ = ⟪g, hη2.toLp η⟫ := by
    simp only [L2.inner_toLp g hη2, Measure.restrict_coe_opens_top]
  rw [hpair, integral_inner_value_eq_sum hLj]
  -- Both sides are continuous in `y`, and agree on the dense subspace of test fields.
  refine (DenseRange.piMap fun _ : Fin 4 ↦
    W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) (by norm_num)).induction_on
      (p := fun y ↦ ⟪sobolevGaugeFixedOperator a y, hη2.toLp η⟫ =
        ∑ j, ⟪W1p.value (y j),
          ((hLj j).mono_measure (Measure.restrict_coe_opens_top _).le).toLp _⟫)
      y ?_ fun φ ↦ ?_
  · exact isClosed_eq ((sobolevGaugeFixedOperator a).continuous.inner continuous_const)
      (continuous_finsetSum _ fun j _ ↦
        ((W1p.value.continuous.comp (continuous_apply j)).inner continuous_const))
  · set Y := testField φ
    have hY : ContDiff ℝ 1 Y := (contDiff_testField φ).of_le (by simp)
    have hYc : HasCompactSupport Y := hasCompactSupport_testField φ
    have hT := (sobolevGaugeFixedOperator_ae_eq_gaugeFixedOperator hax
      (y := Pi.map (fun _ ↦ W1p.ofTestFunctionₗ volume ⊤ 2) φ) hY
      (value_ofTestFunctionₗ_ae_eq_testField φ)).filter_mono
        (ae_mono (Measure.restrict_coe_opens_top _).ge)
    rw [← hpair, ← integral_inner_value_eq_sum hLj,
      integral_congr_ae (hT.mono fun z hz ↦ by rw [hz]),
      integral_inner_gaugeFixedOperator hY hη (.inl hYc)]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j ↦ ae_mono (Measure.restrict_coe_opens_top _).ge
      (value_ofTestFunctionₗ_ae_eq_testField φ j)] with z hz
    simp only [Pi.map_apply, hz, Y, testField_apply]

/-- *The weak equation of the realization.* At a continuous field {lean}`x` with $`L^\infty` class
{lean}`a`, the values of every $`e \in H^1(\mathbb{C})^4` are a weak solution of $`L_x y = L_a e`:
tested against compactly supported $`C^2` fields,
$`\int \langle e, L_x^* \eta \rangle = \int \langle L_a e, \eta \rangle`. -/
theorem integral_inner_sobolevFieldValues_gaugeFixedAdjoint (hx : Continuous x)
    (hax : a =ᵐ[μ⊤] x) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    ∫ z, ⟪sobolevFieldValues e z, gaugeFixedAdjoint x η z⟫ =
      ∫ z, ⟪sobolevGaugeFixedOperator a e z, η z⟫ := by
  rw [integral_inner_sobolevGaugeFixedOperator hx hax e (hη.of_le (by simp)) hηc]
  refine integral_congr_ae ?_
  filter_upwards [(sobolevFieldValues_ae_eq e).filter_mono
    (ae_mono (Measure.restrict_coe_opens_top _).ge)] with z hz
  rw [hz]

/-- *Weak solutions in $`H^1` are strong.* Let {lean}`x` be a continuous field with $`L^\infty`
class {lean}`a`, and let $`y \in H^1(\mathbb{C})^4` be such that its values solve $`L_x y = f`
weakly, for $`f \in L^2(\mathbb{C}; \mathbb{R}^4)`:
$`\int \langle y, L_x^* \eta \rangle = \int \langle f, \eta \rangle` for every smooth compactly
supported test field $`\eta`. Then the realization maps {lean}`y` to {lean}`f`. -/
theorem sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq (hx : Continuous x)
    (hax : a =ᵐ[μ⊤] x) {y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    {f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪(WithLp.toLp 2 fun j ↦ W1p.value (y j) z : EuclideanSpace ℝ (Fin 4)),
        gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) :
    sobolevGaugeFixedOperator a y = f := by
  have hloc (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
      LocallyIntegrableOn (g : ℂ → EuclideanSpace ℝ (Fin 4)) (⊤ : Opens ℂ) volume :=
    (((Lp.memLp g).mono_measure (Measure.restrict_coe_opens_top _).ge).locallyIntegrable
      (by norm_num)).locallyIntegrableOn _
  refine Lp.ext (ae_eq_of_forall_integral_inner_eq (hloc _) (hloc f) fun φ ↦ ?_)
  have hcomm (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
      ∫ z, ⟪(φ : ℂ → EuclideanSpace ℝ (Fin 4)) z, g z⟫ = ∫ z, ⟪g z, φ z⟫ :=
    integral_congr_ae (ae_of_all _ fun z ↦ real_inner_comm _ _)
  rw [hcomm, hcomm, integral_inner_sobolevGaugeFixedOperator hx hax y
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
  exact hweak φ φ.contDiff φ.hasCompactSupport

/-- *Weak characterization of {lean}`sobolevGaugeFixedOperator a`.* At a continuous field {lean}`x`
with $`L^\infty` class {lean}`a`, an element $`y \in H^1(\mathbb{C})^4` satisfies
{lean}`sobolevGaugeFixedOperator a y = f` in $`L^2` if and only if {lean}`sobolevFieldValues y` is a
weak solution of $`L_x y = f` in the sense of {name}`TauCeti.Vortex.IsGaugeFixedWeakSolution`. -/
theorem sobolevGaugeFixedOperator_eq_iff_isGaugeFixedWeakSolution
    (hx : Continuous x) (hax : a =ᵐ[μ⊤] x) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    sobolevGaugeFixedOperator a y = f ↔
      IsGaugeFixedWeakSolution μ⊤ x f (sobolevFieldValues y) := by
  refine ⟨fun h ↦ isGaugeFixedWeakSolution_iff.2 fun η hη hηc ↦ ?_, fun h ↦
    sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq hx hax fun η hη hηc ↦ ?_⟩
  · have hEq : ∫ z, ⟪sobolevFieldValues y z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ =
        ∫ z, ⟪(WithLp.toLp 2 fun j ↦ W1p.value (y j) z : EuclideanSpace ℝ (Fin 4)),
          gaugeFixedAdjoint x η z⟫ := by
      rw [integral_restrict_coe_opens_top]
      exact integral_congr_ae (((sobolevFieldValues_ae_eq y).filter_mono
        (ae_mono (Measure.restrict_coe_opens_top _).ge)).mono fun z hz ↦ by simp only [hz])
    rw [hEq, ← integral_inner_sobolevGaugeFixedOperator hx hax y (hη.of_le one_le_two) hηc, h,
      integral_restrict_coe_opens_top]
  · have hEq : ∫ z, ⟪(WithLp.toLp 2 fun j ↦ W1p.value (y j) z : EuclideanSpace ℝ (Fin 4)),
          gaugeFixedAdjoint x η z⟫ =
        ∫ z, ⟪sobolevFieldValues y z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ := by
      rw [integral_restrict_coe_opens_top]
      exact (integral_congr_ae (((sobolevFieldValues_ae_eq y).filter_mono
        (ae_mono (Measure.restrict_coe_opens_top _).ge)).mono fun z hz ↦ by simp only [hz])).symm
    rw [hEq, h.integral_inner_eq (hη.of_le (by simp)) hηc, integral_restrict_coe_opens_top]

/-- *The kernel of the $`H^1` realization is the weak kernel.* At a continuous field {lean}`x` with
$`L^\infty` class {lean}`a`, an element $`y \in H^1(\mathbb{C})^4` lies in the kernel of the
realization exactly when its values solve $`L_x y = 0` weakly:
$`\int \langle y, L_x^* \eta \rangle = 0` for every smooth compactly supported test field $`\eta`.
-/
theorem mem_ker_sobolevGaugeFixedOperator_iff (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    {y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} :
    y ∈ (sobolevGaugeFixedOperator a).ker ↔
      ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ z, ⟪(WithLp.toLp 2 fun j ↦ W1p.value (y j) z : EuclideanSpace ℝ (Fin 4)),
          gaugeFixedAdjoint x η z⟫ = 0 := by
  have h0 (η : ℂ → EuclideanSpace ℝ (Fin 4)) :
      ∫ z, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) z, η z⟫ = 0 := by
    calc ∫ z, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) z, η z⟫
        = ∫ z, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) z, η z⟫ ∂μ⊤ := by
          rw [Measure.restrict_coe_opens_top]
      _ = 0 := Lp.integral_inner_coeFn_zero_left η
  refine ⟨fun hy η hη hηc ↦ ?_, fun h ↦ ?_⟩
  · have hy' : sobolevGaugeFixedOperator a y = 0 := by simpa using hy
    rw [← integral_inner_sobolevGaugeFixedOperator hx hax y (hη.of_le (by simp)) hηc, hy', h0]
  · exact LinearMap.mem_ker.2 (sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq
      hx hax fun η hη hηc ↦ by rw [h η hη hηc, h0])

/-- *Weak $`L^2` solutions are values of strong $`H^1` solutions.* Let {lean}`x` be a bounded
continuous field with $`L^\infty` class {lean}`a`, and let {lean}`y` be a square-integrable weak
solution of $`L_x y = f` with $`f \in L^2(\mathbb{C}; \mathbb{R}^4)`:
$`\int \langle y, L_x^* \eta \rangle = \int \langle f, \eta \rangle` for every smooth compactly
supported test field $`\eta`. Then {lean}`y` is almost everywhere the value of some
$`w \in H^1(\mathbb{C})^4` with $`L_x w = f`. With $`f = 0`, the weak $`L^2` kernel of $`L_x`
consists of values of the kernel of the realization. -/
theorem exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq
    (hx : Continuous x) (hax : a =ᵐ[μ⊤] x) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : MemLp y 2 volume) {f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) :
    ∃ w : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      (∀ j, W1p.value (w j) =ᵐ[volume] fun z ↦ y z j) ∧ sobolevGaugeFixedOperator a w = f := by
  have hM (z : ℂ) : ‖x z‖ ≤ ‖a‖ :=
    Lp.norm_le_norm_top_of_ae_eq_of_continuousAt hax hx.continuousAt
  have hH := mem_sobolevFields_one_of_integral_inner_gaugeFixedAdjoint_eq
    hx.aestronglyMeasurable (ae_of_all _ hM) hy
    ((Lp.memLp f).mono_measure (Measure.restrict_coe_opens_top _).ge) hweak
  choose w hw using fun j ↦ TemperedDistribution.exists_w1p_value_ae_eq_of_mem_realSobolevFunctions
    (p := 2) (by norm_num) (by norm_num) le_rfl (mem_sobolevFields.1 hH j)
  refine ⟨w, hw, sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq hx hax
    fun η hη hηc ↦ ?_⟩
  rw [← hweak η hη hηc]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hw] with z hz
  congr 1
  ext j
  exact hz j

/-! ### Surjectivity and vanishing cokernel -/

/-- *The realization of $`L_x` on $`H^1` is onto* at a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` at infinity and with $`L^\infty` class {lean}`a`: its cokernel vanishes. -/
theorem sobolevGaugeFixedOperator_surjective (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hax : a =ᵐ[μ⊤] x) :
    Function.Surjective (sobolevGaugeFixedOperator a) := by
  intro f
  have hM (z : ℂ) : ‖x z‖ ≤ ‖a‖ :=
    Lp.norm_le_norm_top_of_ae_eq_of_continuousAt hax hx.continuous.continuousAt
  obtain ⟨y, hy, hweak⟩ := exists_mem_sobolevFields_one_integral_inner_gaugeFixedAdjoint_eq hx hM
    hsol hlim ((Lp.memLp f).mono_measure (Measure.restrict_coe_opens_top _).ge)
  obtain ⟨w, -, hw⟩ := exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq
    hx.continuous hax (memLp_of_mem_sobolevFields hy)
      fun η hη hηc ↦ hweak η (hη.of_le (by simp)) hηc
  exact ⟨w, hw⟩

/-! ### Fredholm property -/

/-- *The realization of $`L_x` on $`H^1` is Fredholm* at a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity and with $`L^\infty` class {lean}`a`. It
is onto, so its index is the real dimension of its kernel ({name}`LinearMap.index_of_surjective`).
-/
theorem isFredholm_sobolevGaugeFixedOperator (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hcov : Tendsto (fun z ↦ covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
    (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).IsFredholm := by
  have := finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  exact .of_surjective (sobolevGaugeFixedOperator_surjective hx hsol hlim hax)

/-- *Fredholm property of $`L_x : H^1 \to L^2` at a $`C^2` vortex.* At a $`C^2` plane vortex
{lean}`x` with $`|\alpha| \to 1` at infinity and with $`L^\infty` class {lean}`a`, the exponential
decay of $`d_a \alpha` gives $`\nabla_1 \alpha \to 0` at infinity automatically, so
{lean}`sobolevGaugeFixedOperator a` is a Fredholm operator. -/
theorem isFredholm_sobolevGaugeFixedOperator_of_contDiff (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hax : a =ᵐ[μ⊤] x) :
    ContinuousLinearMap.IsFredholm (sobolevGaugeFixedOperator a) :=
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := contDiff_euclidean.1 hx i
  isFredholm_sobolevGaugeFixedOperator (hx.of_le one_le_two) hsol hlim
    (tendsto_covariantDerivative_cocompact (hxi 0).continuous (hxi 2) (hxi 3) hsol hlim 1) hax

/-! ### Specialization to the framed affine field space $`A_m^s` -/

section FramedFieldSpace

variable {ρ : ContDiffBump (0 : ℝ)} {m : ℕ}

/-- *Fredholm property on the framed affine field space $`A_m^s` ($`s > 3`).* At a continuous vortex
{lean}`x ∈ framedFieldSpace ρ m s` with $`3 < s` and $`L^\infty` class {lean}`a`, the Sobolev
embedding $`H^s(\mathbb{C}) \hookrightarrow C^2(\mathbb{C})` gives {lean}`ContDiff ℝ 2 x` and
$`|\alpha|^2 \to 1`, so {lean}`sobolevGaugeFixedOperator a` is Fredholm. -/
theorem isFredholm_sobolevGaugeFixedOperator_of_mem_framedFieldSpace {s : ℝ} (hs : 3 < s)
    (hx : Continuous x) (hmem : x ∈ framedFieldSpace ρ m s) (hsol : ∀ z, equation x z = 0)
    (hax : a =ᵐ[μ⊤] x) :
    ContinuousLinearMap.IsFredholm (sobolevGaugeFixedOperator a) :=
  isFredholm_sobolevGaugeFixedOperator_of_contDiff
    (contDiff_of_mem_framedFieldSpace (n := 2) (by push_cast; linarith) hx hmem) hsol
    (tendsto_normSq_of_mem_framedFieldSpace (by linarith) hmem hx) hax

end FramedFieldSpace

end TauCeti.Vortex
