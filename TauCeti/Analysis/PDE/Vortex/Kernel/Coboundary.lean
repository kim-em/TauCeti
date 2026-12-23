/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Cohomology
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the vortex operator is orthogonal to the gauge directions

At a field $`x`, the gauge-fixed operator $`L_x = d_0^* \oplus d_1`
({name}`TauCeti.Vortex.gaugeFixedOperator`) has the gauge-fixing row $`d_0^*`, the formal $`L^2`
adjoint of the infinitesimal gauge action $`d_0(u) = \operatorname{gaugeDirection}(x, u)`. An
element $`y` of the kernel of $`L_x` satisfies $`d_0^* y = 0`
({name}`TauCeti.Vortex.gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel`), so for phases $`u` in
$`H^1(\mathbb{C})` of class $`C^1`, which need not be compactly supported, it is $`L^2`-orthogonal
to $`d_0 u` and, since $`J` is skew-adjoint and preserves the kernel, to $`J d_0 u`
({name}`TauCeti.Vortex.integral_inner_gaugeDirection_eq_zero_of_gaugeAdjoint_eq_zero`,
{name (full := TauCeti.Vortex.integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel)}`integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel`).
This file adds the integrability of these pairings and their consequence for the $`L^2`-orthogonal
projection $`\Pi` onto the weak kernel {forward_lean}`TauCeti.Vortex.weakGaugeFixedKernel x`:

$`\Pi(y + d_0 u_1 + J d_0 u_2) = y`  for $`y` in the kernel.

This is how the slow part of a family of fields is read off: a variation known only up to the gauge
directions $`d_0 u_1 + J d_0 u_2`, such as the base coupling $`\partial_s \Phi + J \partial_t \Phi`
of a moving family of plane vortices, has a well-defined projection onto the kernel.

*Integrability.* Pointwise,
$`\langle d_0 u, y \rangle = u\, d_0^* y - \partial_1(u y_0) - \partial_2(u y_1)`
({name}`TauCeti.Vortex.mul_gaugeAdjoint_eq`). The first term vanishes when $`d_0^* y = 0`, and when
$`y` is a $`C^1` field in $`H^1(\mathbb{C})^4` the currents $`u y_0`, $`u y_1` and their derivatives
are products of square-integrable functions. So $`\langle d_0 u, y \rangle` is integrable
({forward}`TauCeti.Vortex.integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero`), at any field
$`x`. At an essentially bounded field, $`d_0 u` itself is square integrable
({forward}`TauCeti.Vortex.memLp_gaugeDirection`). At a smooth field with bounded derivatives, such
as a smooth framed vortex lying in every $`A_m^s`, every kernel element lies in every
$`H^s(\mathbb{C})^4`
({name}`TauCeti.Vortex.contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel`), so the Sobolev
hypothesis on $`y` holds automatically there.

## Main results

* {forward}`TauCeti.Vortex.memLp_gaugeDirection`,
  {forward}`TauCeti.Vortex.memLp_add_gaugeDirection_add`: at an essentially bounded field, $`d_0 u`
  and $`y + d_0 u_1 + J d_0 u_2` are square integrable.
* {forward}`TauCeti.Vortex.integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero` and
  {forward (full := TauCeti.Vortex.integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel)}`integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel`:
  the pairings of $`d_0 u` with the Coulomb slice and of $`J d_0 u` with the kernel are integrable.
* {forward}`TauCeti.Vortex.starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add`: the
  $`L^2`-orthogonal projection onto the weak kernel sends $`y + d_0 u_1 + J d_0 u_2` to $`y`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory TemperedDistribution
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace TauCeti.Vortex

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {u : ℂ → ℝ}

/-! ### Orthogonality to the gauge directions -/

section Orthogonal

/-- *Gauge directions are square integrable.* At an essentially bounded field {lean}`x`, the
infinitesimal gauge transformation $`d_0 u` of a $`C^1` phase $`u \in H^1(\mathbb{C})` is square
integrable: its coordinates are $`-\partial_1 u`, $`-\partial_2 u`, $`-u x_3` and $`u x_2`. -/
theorem memLp_gaugeDirection (hx : MemLp x ⊤) (hu : u ∈ realSobolevFunctions ℂ 1 2)
    (hu₁ : ContDiff ℝ 1 u) : MemLp (gaugeDirection x u) 2 := by
  have huL : MemLp u 2 := memLp_of_mem_realSobolevFunctions hu
  have hxi (i : Fin 4) : MemLp (fun z ↦ x z i) ⊤ := memLp_piLp_iff.1 hx i
  have hd (v : ℂ) : MemLp (fun z ↦ fderiv ℝ u z v) 2 :=
    memLp_fderiv_apply_of_mem_realSobolevFunctions (by norm_num) (by norm_num) le_rfl hu₁ hu v
  refine memLp_piLp_iff.2 fun i ↦ ?_
  fin_cases i
  · simpa [Pi.neg_def] using (hd 1).neg
  · simpa [Pi.neg_def] using (hd I).neg
  · simpa [Pi.neg_def, Pi.mul_def] using (huL.mul (hxi 3)).neg
  · simpa [Pi.neg_def, Pi.mul_def] using huL.mul (hxi 2)

/-- At an essentially bounded field {lean}`x`, the variation $`y + d_0 u_1 + J d_0 u_2` is square
integrable for a square-integrable {lean}`y` and two $`C^1` phases $`u_1, u_2 \in H^1(\mathbb{C})`.
-/
theorem memLp_add_gaugeDirection_add (hx : MemLp x ⊤) (hy : MemLp y 2) {u₁ u₂ : ℂ → ℝ}
    (hu₁ : u₁ ∈ realSobolevFunctions ℂ 1 2) (hu₁c : ContDiff ℝ 1 u₁)
    (hu₂ : u₂ ∈ realSobolevFunctions ℂ 1 2) (hu₂c : ContDiff ℝ 1 u₂) :
    MemLp (fun z ↦ y z + gaugeDirection x u₁ z +
      variationComplexStructure (gaugeDirection x u₂ z)) 2 :=
  (hy.add (memLp_gaugeDirection hx hu₁ hu₁c)).add
    (variationComplexStructure.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (memLp_gaugeDirection hx hu₂ hu₂c))

/-- The currents $`u y_i` of a $`C^1` phase $`u \in H^1(\mathbb{C})` and a $`C^1` field
$`y \in H^1(\mathbb{C})^4`, and their directional derivatives, are integrable. -/
private theorem integrable_mul_and_integrable_fderiv_mul (hyS : y ∈ sobolevFields 1)
    (hy₁ : ContDiff ℝ 1 y) (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u)
    (i : Fin 4) (v : ℂ) :
    Integrable (fun z ↦ u z * y z i) ∧
      Integrable (fun z ↦ fderiv ℝ (fun w ↦ u w * y w i) z v) := by
  have hyi : ContDiff ℝ 1 fun w ↦ y w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy₁ :)
  have hyS' : (fun w ↦ y w i) ∈ realSobolevFunctions ℂ 1 2 := mem_sobolevFields.1 hyS i
  have hyL : MemLp (fun w ↦ y w i) 2 := memLp_of_mem_realSobolevFunctions hyS'
  have huL : MemLp u 2 := memLp_of_mem_realSobolevFunctions hu
  have hyL' :=
    memLp_fderiv_apply_of_mem_realSobolevFunctions (by norm_num) (by norm_num) le_rfl hyi hyS' v
  have huL' :=
    memLp_fderiv_apply_of_mem_realSobolevFunctions (by norm_num) (by norm_num) le_rfl hu₁ hu v
  refine ⟨huL.integrable_mul hyL, ?_⟩
  have h : (fun z ↦ fderiv ℝ (fun w ↦ u w * y w i) z v) =
      fun z ↦ u z * fderiv ℝ (fun w ↦ y w i) z v + fderiv ℝ u z v * y z i := by
    funext z
    rw [fderiv_fun_mul (hu₁.differentiable one_ne_zero z) (hyi.differentiable one_ne_zero z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact (huL.integrable_mul hyL').add (huL'.integrable_mul hyL)

/-- Pointwise, the pairing of a gauge direction with a $`C^1` field {lean}`y` satisfying the
gauge-fixing condition $`d_0^* y = 0` is the divergence $`-\partial_1(u y_0) - \partial_2(u y_1)`.
-/
private theorem inner_gaugeDirection_eq_neg_fderiv_sub (hy₁ : ContDiff ℝ 1 y)
    (hyc : ∀ z, gaugeAdjoint x y z = 0) (hu₁ : ContDiff ℝ 1 u) (z : ℂ) :
    ⟪gaugeDirection x u z, y z⟫ =
      -fderiv ℝ (fun w ↦ u w * y w 0) z 1 - fderiv ℝ (fun w ↦ u w * y w 1) z I := by
  have h := mul_gaugeAdjoint_eq (x := x) (hy₁.differentiable one_ne_zero z)
    (hu₁.differentiable one_ne_zero z)
  rw [hyc z, mul_zero] at h
  linarith

/-- *The pairing of a gauge direction with the Coulomb condition is integrable.* For a $`C^1` field
$`y \in H^1(\mathbb{C})^4` satisfying the gauge-fixing condition $`d_0^* y = 0` and a $`C^1` phase
$`u \in H^1(\mathbb{C})`, the pointwise pairing $`\langle d_0 u, y \rangle` is integrable over the
plane. -/
theorem integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero (hy₁ : ContDiff ℝ 1 y)
    (hyc : ∀ z, gaugeAdjoint x y z = 0) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    Integrable (fun z ↦ ⟪gaugeDirection x u z, y z⟫) := by
  simp_rw [inner_gaugeDirection_eq_neg_fderiv_sub hy₁ hyc hu₁]
  exact (integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁ 0 1).2.neg.sub
    (integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁ 1 I).2

/-- The pairing of the rotation $`J d_0 u` of a gauge direction with the kernel is integrable. -/
theorem integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel
    (hy : y ∈ gaugeFixedKernel x) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    Integrable (fun z ↦ ⟪variationComplexStructure (gaugeDirection x u z), y z⟫) := by
  have hJ := variationComplexStructure_comp_mem_gaugeFixedKernel hy
  simp_rw [inner_variationComplexStructure_left]
  exact (integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero
    ((mem_gaugeFixedKernel.1 hJ).1.of_le one_le_two)
    (gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel hJ)
    (variationComplexStructure_comp_mem_sobolevFields hyS) hu hu₁).neg

end Orthogonal

/-! ### The projection onto the kernel -/

/-- {forward}`starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add`, for a given proof
that the variation is square integrable. -/
private theorem starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add_of_memLp
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hy : y ∈ gaugeFixedKernel x) {u₁ u₂ : ℂ → ℝ} (hu₁ : u₁ ∈ realSobolevFunctions ℂ 1 2)
    (hu₁c : ContDiff ℝ 1 u₁) (hu₂ : u₂ ∈ realSobolevFunctions ℂ 1 2) (hu₂c : ContDiff ℝ 1 u₂)
    (hP : MemLp (fun z ↦ y z + gaugeDirection x u₁ z +
      variationComplexStructure (gaugeDirection x u₂ z)) 2) :
    (weakGaugeFixedKernel x).starProjection (hP.toLp _) = gaugeFixedKernelToLp x ⟨y, hy⟩ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (gaugeFixedKernelToLp_mem_weakGaugeFixedKernel hx.continuous _) fun g hg ↦ ?_
  -- An element of the weak kernel is a smooth kernel element lying in every `H^s(ℂ)⁴`.
  obtain ⟨κ, -, hκS, hκ, hgκ⟩ :=
    exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel hx hbound hg
  rw [L2.inner_def]
  have hae : (fun z ↦ ⟪(hP.toLp _ - gaugeFixedKernelToLp x ⟨y, hy⟩ :
      Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) z, g z⟫) =ᵐ[volume]
      fun z ↦ ⟪gaugeDirection x u₁ z, κ z⟫ +
        ⟪variationComplexStructure (gaugeDirection x u₂ z), κ z⟫ := by
    filter_upwards [Lp.coeFn_sub (hP.toLp _) (gaugeFixedKernelToLp x ⟨y, hy⟩), hP.coeFn_toLp,
      coeFn_gaugeFixedKernelToLp (x := x) ⟨y, hy⟩, hgκ] with z h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, ← inner_add_left]
    congr 1
    abel
  have hκ₁ : ContDiff ℝ 1 κ := (mem_gaugeFixedKernel.1 hκ).1.of_le one_le_two
  have hκc := gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel hκ
  rw [integral_congr_ae hae, integral_add
      (integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero hκ₁ hκc (hκS 1) hu₁ hu₁c)
      (integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel hκ
        (hκS 1) hu₂ hu₂c),
    integral_inner_gaugeDirection_eq_zero_of_gaugeAdjoint_eq_zero hu₁ hu₁c (hκS 1) hκ₁ hκc,
    integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel hu₂
      hu₂c hκ (hκS 1), add_zero]

/-- *The projection onto the kernel removes the gauge directions.* Let {lean}`x` be a smooth field
whose coordinates have bounded derivatives of every order, {lean}`y` an element of the kernel of
$`L_x`, and {lean}`u₁`, {lean}`u₂` two $`C^1` phases in $`H^1(\mathbb{C})`. The $`L^2`-orthogonal
projection onto the weak kernel of $`L_x` sends the class of $`y + d_0 u_1 + J d_0 u_2` to the class
of {lean}`y`. -/
theorem starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hy : y ∈ gaugeFixedKernel x) {u₁ u₂ : ℂ → ℝ} (hu₁ : u₁ ∈ realSobolevFunctions ℂ 1 2)
    (hu₁c : ContDiff ℝ 1 u₁) (hu₂ : u₂ ∈ realSobolevFunctions ℂ 1 2) (hu₂c : ContDiff ℝ 1 u₂) :
    (weakGaugeFixedKernel x).starProjection
        ((memLp_add_gaugeDirection_add
          (memLp_top_of_exists_ae_norm_apply_le hx.continuous.aestronglyMeasurable fun i ↦
            (hbound i 0).imp fun _ hC ↦
              .of_forall fun z ↦ (hC z).trans_eq' norm_iteratedFDeriv_zero)
          (memLp_of_mem_gaugeFixedKernel hy) hu₁ hu₁c hu₂ hu₂c).toLp _) =
      gaugeFixedKernelToLp x ⟨y, hy⟩ :=
  starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add_of_memLp hx hbound hy hu₁ hu₁c
    hu₂ hu₂c _

end TauCeti.Vortex
