/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution
public import TauCeti.Analysis.PDE.Incompressible.Vorticity.ThreeDim
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Helicity of the Euler equations in three dimensions

In $`\mathbb{R}^3` the vorticity tensor $`\Omega = \nabla u - (\nabla u)^\dagger` of a velocity
field $`u` is the cross product with the _vorticity vector_ $`\omega = \operatorname{curl}(u)`:
$`\Omega v = \omega \times v`. As in Cauchy's vorticity formula
({name (scope := "TauCeti.Analysis.PDE.Incompressible.CauchyFormula")}`TauCeti.IsFlowOn.eq_fderiv_apply_of_vorticity_eq`),
the vorticity vector is given by this identity rather than by a separate definition; it is
$`\omega = \sum_j e_j \times \partial_j u` in the standard basis
({name}`TauCeti.eq_sum_euclideanCrossProduct_of_vorticity_eq`).

The _helicity_ of $`u` is $`\int \langle u, \omega \rangle`. This file proves that the helicity of
an $`H^s` solution of the Euler equations on $`\mathbb{R}^3` ({name}`TauCeti.IsEulerHsSolution`,
$`s > 5 / 2`) is conserved ({forward}`TauCeti.IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`).

Two facts about the curl underlie the proof: it is symmetric for the $`L^2` pairing,
$`\int \langle U, \operatorname{curl}(V) \rangle = \int \langle \operatorname{curl}(U), V \rangle`
({name}`TauCeti.integral_inner_eq_integral_inner_of_vorticity_eq`), and it is weakly divergence-free
({name}`TauCeti.isSolenoidalOn_of_vorticity_eq`).

For an $`H^s` solution the velocity $`t \mapsto u t` is differentiable in $`L^2` and the vorticity
$`t \mapsto \omega t` is continuous in $`L^2`. By the symmetry of the curl, the difference quotient
of the helicity between $`t` and $`\tau` is
$`\langle (u(\tau) - u(t)) / (\tau - t), \omega(\tau) + \omega(t) \rangle`, so the helicity has
derivative $`2 \int \langle \partial_t u, \omega \rangle`. With
$`\partial_t u = -((u\cdot\nabla)u + \nabla p)` and
$`(u\cdot\nabla)u = \omega \times u + \nabla(\|u\|^2 / 2)`, the integrand is
$`-\langle \nabla(p + \|u\|^2 / 2), \omega \rangle`, since $`\omega \times u` is orthogonal to
$`\omega`. The field $`\nabla(p + \|u\|^2 / 2)` is a square integrable gradient and $`\omega` is
solenoidal and square integrable, so the integral vanishes
({name}`TauCeti.IsSolenoidalOn.integral_inner_eq_zero_of_hasWeakFDerivOn`). The divergence-free
condition on $`u` is not used.

## Main results

* {forward}`TauCeti.IsEulerHsSolution.memLp_two_of_vorticity_eq`: the vorticity of an $`H^s`
  solution is square integrable, so its helicity density is integrable
  ({forward}`TauCeti.IsEulerHsSolution.integrable_inner_of_vorticity_eq`).
* {forward}`TauCeti.IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`: *conservation of
  helicity*.

## References

* H. K. Moffatt, _The degree of knottedness of tangled vortex lines_, J. Fluid Mech. 35 (1969),
  117–129 (helicity and its conservation).
* A. J. Majda, A. L. Bertozzi, _Vorticity and Incompressible Flow_, Cambridge University Press,
  2002, Chapter 1 (vorticity, the identity
  $`(u\cdot\nabla)u = \omega \times u + \nabla(\|u\|^2 / 2)` and conserved quantities).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module Set Filter Topology WithLp
open scoped BesselPotentialSpace Gradient InnerProductSpace

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Velocity and vorticity of an element of $`H^s` as $`L^2` functions -/

section Hs

open BesselPotentialSpace

local notation "ℂ³" => WithLp 2 (Complexification ℝ³)

/-- The real part of the $`L^2` function of an element of $`H^r`, $`r \ge 0`. -/
private def reLp {r : ℝ} (hr : 0 ≤ r) : H^{r}(ℝ³, ℂ³) →L[ℝ] Lp ℝ³ 2 (volume : Measure ℝ³) :=
  (complexificationReCLM ℝ³).compLpL 2 volume ∘L (inclusionLp (p := 2) hr).restrictScalars ℝ

variable {s : ℝ}

/-- $`H^{s-1} \subseteq L^2` for $`s > 5 / 2`. -/
private theorem sub_one_nonneg (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) : 0 ≤ s - 1 :=
  nonneg_of_finrank_lt_two_mul (E := ℝ³) (by linarith)

/-- The real part of the directional derivative $`\partial_v : H^s \to H^{s-1}`, as an $`L^2`
function. -/
private def lineDerivLp (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) (v : ℝ³) :
    H^{s}(ℝ³, ℂ³) →L[ℝ] Lp ℝ³ 2 (volume : Measure ℝ³) :=
  reLp (sub_one_nonneg hs) ∘L
    ((lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v).restrictScalars ℝ ∘L
      (BesselPotentialSpace.inclusion (sub_add_cancel s 1).le).restrictScalars ℝ)

/-- The curl $`\sum_j e_j \times \partial_j`, from $`H^s` to $`L^2`. -/
private def curlLp (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) :
    H^{s}(ℝ³, ℂ³) →L[ℝ] Lp ℝ³ 2 (volume : Measure ℝ³) :=
  ∑ j, (LinearMap.toContinuousLinearMap
    (euclideanCrossProduct (EuclideanSpace.single j 1))).compLpL 2 volume ∘L
      lineDerivLp hs (EuclideanSpace.single j 1)

private theorem reLp_inclusion {r : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (w : H^{s}(ℝ³, ℂ³)) :
    reLp hr (BesselPotentialSpace.inclusion h w) = reLp (hr.trans h) w := by
  simp [reLp, inclusionLp_inclusion]

variable {w : H^{s}(ℝ³, ℂ³)} {U ω : ℝ³ → ℝ³}

/-- The real field {lean}`U` represented by {lean}`w` is the $`L^2` function
{lean}`reLp (nonneg_of_finrank_lt_two_mul hs) w`. -/
private theorem reLp_ae_eq (hs : (finrank ℝ ℝ³ : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ ℝ³ (U x)) :
    reLp (nonneg_of_finrank_lt_two_mul hs) w =ᵐ[volume] U := by
  filter_upwards [(complexificationReCLM ℝ³).coeFn_compLpL (μ := volume) (p := 2)
    (inclusionLp (nonneg_of_finrank_lt_two_mul hs) w),
    coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw] with x h₁ h₂
  simp only [reLp, ContinuousLinearMap.comp_apply, coe_restrictScalars']
  rw [h₁, h₂, complexificationReCLM_complexificationOfRealₗᵢ]

/-- The directional derivative of the real $`C^1` field {lean}`U` represented by $`w \in H^s`,
$`s > 5 / 2`, is the $`L^2` function {lean}`lineDerivLp hs v w`. -/
private theorem lineDerivLp_ae_eq (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x)) (v : ℝ³) :
    lineDerivLp hs v w =ᵐ[volume] fun x ↦ fderiv ℝ U x v := by
  filter_upwards [(complexificationReCLM ℝ³).coeFn_compLpL (μ := volume) (p := 2)
    (inclusionLp (sub_one_nonneg hs)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v
        (BesselPotentialSpace.inclusion (sub_add_cancel s 1).le w))),
    coeFn_inclusionLp_lineDerivCLM_ae_eq_of_toZeroAtInfty_eq_complexificationOfReal
      (by linarith) (by linarith) hw v] with x h₁ h₂
  simp only [lineDerivLp, reLp, ContinuousLinearMap.comp_apply, coe_restrictScalars']
  rw [h₁, h₂, complexificationReCLM_complexificationOfRealₗᵢ]

/-- The vorticity vector {lean}`ω` of the real field {lean}`U` represented by $`w \in H^s`,
$`s > 5 / 2`, is the $`L^2` function {lean}`curlLp hs w`. -/
private theorem curlLp_ae_eq (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x))
    (hω : ∀ x v, vorticity U x v = euclideanCrossProduct (ω x) v) :
    curlLp hs w =ᵐ[volume] ω := by
  set e : Fin 3 → ℝ³ := fun j ↦ EuclideanSpace.single j 1
  set C : Fin 3 → ℝ³ →L[ℝ] ℝ³ := fun j ↦
    LinearMap.toContinuousLinearMap (euclideanCrossProduct (e j))
  have hterm : ∀ᵐ x ∂volume, ∀ j, (C j).compLpL 2 volume (lineDerivLp hs (e j) w) x =
      euclideanCrossProduct (e j) (fderiv ℝ U x (e j)) := by
    refine ae_all_iff.2 fun j ↦ ?_
    filter_upwards [(C j).coeFn_compLpL (lineDerivLp hs (e j) w),
      lineDerivLp_ae_eq hs hw (e j)] with x h₁ h₂
    rw [h₁, h₂]
    simp only [C, LinearMap.coe_toContinuousLinearMap']
  have hsum : curlLp hs w = ∑ j, (C j).compLpL 2 volume (lineDerivLp hs (e j) w) := by
    simp [curlLp, C, e]
  filter_upwards [hterm, hsum ▸ Lp.coeFn_finsetSum Finset.univ
    fun j ↦ (C j).compLpL 2 volume (lineDerivLp hs (e j) w)] with x h₁ h₂
  rw [h₂, Finset.sum_apply, eq_sum_euclideanCrossProduct_of_vorticity_eq (hω x)]
  exact Finset.sum_congr rfl fun j _ ↦ h₁ j

/-- The $`L^2` pairing of the real field {lean}`U'` represented by $`w' \in H^r`, $`r > 3 / 2`, with
the vorticity vector {lean}`ω` of the real field represented by $`w \in H^s`, $`s > 5 / 2`, is
$`\int \langle U', \omega \rangle`. -/
private theorem inner_reLp_curlLp_eq_integral (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) {r : ℝ}
    (hr : (finrank ℝ ℝ³ : ℝ) < 2 * r) {w' : H^{r}(ℝ³, ℂ³)} {U' : ℝ³ → ℝ³}
    (hw' : ∀ x, toZeroAtInfty hr w' x = complexificationOfRealₗᵢ ℝ³ (U' x))
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x))
    (hω : ∀ x v, vorticity U x v = euclideanCrossProduct (ω x) v) :
    ⟪reLp (nonneg_of_finrank_lt_two_mul hr) w', curlLp hs w⟫_ℝ = ∫ x, ⟪U' x, ω x⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [reLp_ae_eq hr hw', curlLp_ae_eq hs hw hω] with x h₁ h₂
  rw [h₁, h₂]

/-- *The curl is symmetric on $`H^s`.* For real fields {lean}`U₁` and {lean}`U₂` represented by
elements {lean}`w₁` and {lean}`w₂` of $`H^s`, $`s > 5 / 2`,
$`\langle U_1, \operatorname{curl}(U_2) \rangle = \langle \operatorname{curl}(U_1), U_2 \rangle` in
$`L^2`. -/
private theorem inner_reLp_curlLp_comm (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    {w₁ w₂ : H^{s}(ℝ³, ℂ³)} {U₁ U₂ ω₁ ω₂ : ℝ³ → ℝ³}
    (hw₁ : ∀ x, toZeroAtInfty (by linarith) w₁ x = complexificationOfRealₗᵢ ℝ³ (U₁ x))
    (hw₂ : ∀ x, toZeroAtInfty (by linarith) w₂ x = complexificationOfRealₗᵢ ℝ³ (U₂ x))
    (hω₁ : ∀ x v, vorticity U₁ x v = euclideanCrossProduct (ω₁ x) v)
    (hω₂ : ∀ x v, vorticity U₂ x v = euclideanCrossProduct (ω₂ x) v) :
    ⟪reLp (by linarith [sub_one_nonneg hs]) w₁, curlLp hs w₂⟫_ℝ =
      ⟪curlLp hs w₁, reLp (by linarith [sub_one_nonneg hs]) w₂⟫_ℝ := by
  have hs₀ : (finrank ℝ ℝ³ : ℝ) < 2 * s := by linarith
  have hU (U : ℝ³ → ℝ³) {w : H^{s}(ℝ³, ℂ³)}
      (hw : ∀ x, toZeroAtInfty hs₀ w x = complexificationOfRealₗᵢ ℝ³ (U x)) :
      Differentiable ℝ U ∧ MemLp U 2 volume ∧ MemLp (fun x ↦ ‖fderiv ℝ U x‖) 2 volume :=
    ⟨(contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (k := 1) (by push_cast; linarith)
      hw).differentiable one_ne_zero, memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw,
      (memLp_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by linarith) hw).norm⟩
  obtain ⟨hd₁, h₁, h₁'⟩ := hU U₁ hw₁
  obtain ⟨hd₂, h₂, h₂'⟩ := hU U₂ hw₂
  rw [real_inner_comm _ (curlLp hs w₁), inner_reLp_curlLp_eq_integral hs hs₀ hw₁ hw₂ hω₂,
    inner_reLp_curlLp_eq_integral hs hs₀ hw₂ hw₁ hω₁]
  simp_rw [real_inner_comm (ω₁ _)]
  exact integral_inner_eq_integral_inner_of_vorticity_eq hd₁ hd₂ hω₁ hω₂
    (h₁.norm.integrable_mul h₂.norm) (h₁.norm.integrable_mul h₂') (h₁'.integrable_mul h₂.norm)

/-- *The helicity flux of the Euler nonlinearity vanishes.* Let {lean}`U` be a bounded $`C^1` field
on $`\mathbb{R}^3` with square integrable vorticity vector {lean}`ω`, and let {lean}`q` be
differentiable with $`A = (U\cdot\nabla)U + \nabla q` continuous and square integrable. Then
$`\int \langle A, \omega \rangle = 0`: since
$`(U\cdot\nabla)U = \omega \times U + \nabla(\|U\|^2 / 2)`, the field $`A - \omega \times U` is the
square integrable gradient of $`q + \|U\|^2 / 2`, which is orthogonal to the solenoidal field
{lean}`ω`, and $`\omega \times U` is orthogonal to {lean}`ω` pointwise. -/
private theorem integral_inner_fderiv_apply_add_gradient_eq_zero {U ω : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    {M : ℝ} (hU1 : ContDiff ℝ 1 U) (hUM : ∀ x, ‖U x‖ ≤ M)
    (hω : ∀ x v, vorticity U x v = euclideanCrossProduct (ω x) v) (hω2 : MemLp ω 2 volume)
    (hq : Differentiable ℝ q) (hAc : Continuous fun x ↦ fderiv ℝ U x (U x) + ∇ q x)
    (hA2 : MemLp (fun x ↦ fderiv ℝ U x (U x) + ∇ q x) 2 volume) :
    ∫ x, ⟪fderiv ℝ U x (U x) + ∇ q x, ω x⟫_ℝ = 0 := by
  -- `ω × U` is continuous and square integrable.
  have hcross : Continuous fun x ↦ euclideanCrossProduct (ω x) (U x) :=
    (continuous_of_vorticity_eq hU1 hω).euclideanCrossProduct hU1.continuous
  -- `G = A - ω × U` is the gradient of `q + ‖U‖² / 2`.
  set G : ℝ³ → ℝ³ := fun x ↦ fderiv ℝ U x (U x) + ∇ q x - euclideanCrossProduct (ω x) (U x)
  have hG2 : MemLp G 2 volume := hA2.sub (hω2.of_le_mul hcross.aestronglyMeasurable
    (.of_forall fun x ↦ (norm_euclideanCrossProduct_le _ _).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hUM x) (norm_nonneg _))))
  have hQ (x : ℝ³) : HasFDerivAt (fun y ↦ q y + 2⁻¹ * ‖U y‖ ^ 2) (innerSL ℝ (G x)) x := by
    have h := (hq x).hasFDerivAt.add
      ((hU1.differentiable one_ne_zero x).hasFDerivAt.norm_sq.const_mul 2⁻¹)
    convert h using 1
    ext v
    have hωU := hω x (U x)
    rw [vorticity_eq_fderiv_sub_adjoint, sub_apply] at hωU
    simp only [G, ← hωU, innerSL_apply_apply, add_apply, ← inner_gradient_left]
    simp [inner_add_left, adjoint_inner_left]
  have hfd : fderiv ℝ (fun y ↦ q y + 2⁻¹ * ‖U y‖ ^ 2) = fun x ↦ innerSL ℝ (G x) :=
    funext fun x ↦ (hQ x).fderiv
  have hQ1 : ContDiff ℝ 1 fun y ↦ q y + 2⁻¹ * ‖U y‖ ^ 2 := contDiff_one_iff_fderiv.2
    ⟨fun x ↦ (hQ x).differentiableAt, hfd ▸ (innerSL ℝ).continuous.comp (hAc.sub hcross)⟩
  -- A square integrable gradient is orthogonal to the solenoidal field `ω`.
  have horth : ∫ x, ⟪ω x, G x⟫_ℝ = 0 :=
    (isSolenoidalOn_of_vorticity_eq hU1 hω).integral_inner_eq_zero_of_hasWeakFDerivOn
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hω2
      (hfd ▸ hQ1.contDiffOn.hasWeakFDerivOn_fderiv) hG2
  rw [← horth]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [G, inner_sub_right, inner_self_euclideanCrossProduct, sub_zero, real_inner_comm]

/-- *The helicity flux vanishes at one time.* Let $`w \in H^s`, $`s > 5 / 2`, represent the real
field {lean}`U`, with vorticity vector {lean}`ω`, and let $`w' \in H^{s-1}` represent
$`-((U\cdot\nabla)U + \nabla q)`. Then $`\langle w', \operatorname{curl}(U) \rangle = 0` in $`L^2`.
-/
private theorem inner_reLp_curlLp_eq_zero (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    {w' : H^{s - 1}(ℝ³, ℂ³)} {q : ℝ³ → ℝ}
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x))
    (hw' : ∀ x, toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ ℝ³ (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hq : Differentiable ℝ q) (hω : ∀ x v, vorticity U x v = euclideanCrossProduct (ω x) v) :
    ⟪reLp (sub_one_nonneg hs) w', curlLp hs w⟫_ℝ = 0 := by
  have hs₀ : (finrank ℝ ℝ³ : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ ℝ³ : ℝ) < 2 * (s - 1) := by linarith
  -- `-A = -((U·∇)U + ∇q)` is the real part of the continuous representative of `w'`.
  have hA (x : ℝ³) : fderiv ℝ U x (U x) + ∇ q x =
      -complexificationReCLM ℝ³ (toZeroAtInfty hs₁ w' x) := by
    rw [hw', complexificationReCLM_complexificationOfRealₗᵢ, neg_neg]
  have hAc : Continuous fun x ↦ fderiv ℝ U x (U x) + ∇ q x := by
    simp_rw [hA]
    exact ((complexificationReCLM ℝ³).continuous.comp (toZeroAtInfty hs₁ w').continuous).neg
  have hA2 : MemLp (fun x ↦ fderiv ℝ U x (U x) + ∇ q x) 2 volume :=
    (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₁ hw').neg.congr_norm
      hAc.aestronglyMeasurable (.of_forall fun _ ↦ by simp)
  have hUM (x : ℝ³) : ‖U x‖ ≤ ‖toZeroAtInfty hs₀ w‖ := by
    simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm (toZeroAtInfty hs₀ w) x
  have h := integral_inner_fderiv_apply_add_gradient_eq_zero (q := q)
    (contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw)
    hUM hω ((Lp.memLp _).ae_eq (curlLp_ae_eq hs hw hω)) hq hAc hA2
  rw [inner_reLp_curlLp_eq_integral hs hs₁ hw' hw hω]
  simp only [inner_neg_left, integral_neg, h, neg_zero]

end Hs

/-! ### Conservation of helicity -/

namespace IsEulerHsSolution

variable {s : ℝ} {hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s} {a b t : ℝ} {u : ℝ → ℝ³ → ℝ³}
  {p : ℝ → ℝ³ → ℝ}

/-- The vorticity vector of an $`H^s` solution of the Euler equations on $`\mathbb{R}^3` is square
integrable at every time. -/
theorem memLp_two_of_vorticity_eq (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    {ω : ℝ³ → ℝ³} (hω : ∀ x v, vorticity (u t) x v = euclideanCrossProduct (ω x) v) :
    MemLp ω 2 volume := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact (Lp.memLp _).ae_eq (curlLp_ae_eq hs (hu t ht) hω)

/-- The helicity density $`\langle u, \omega \rangle` of an $`H^s` solution of the Euler equations
on $`\mathbb{R}^3` is integrable at every time. -/
theorem integrable_inner_of_vorticity_eq (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    {ω : ℝ³ → ℝ³} (hω : ∀ x v, vorticity (u t) x v = euclideanCrossProduct (ω x) v) :
    Integrable (fun x ↦ ⟪u t x, ω x⟫_ℝ) volume :=
  (h.memLp_two ht).integrable_inner (h.memLp_two_of_vorticity_eq ht hω)

/-- *Conservation of helicity.* The helicity $`\int \langle u, \omega \rangle` of an $`H^s` solution
of the Euler equations on $`\mathbb{R}^3`, with vorticity vector
$`\omega(t) = \operatorname{curl}(u(t))`, is constant in time:
$`\int \langle u(t), \omega(t) \rangle = \int \langle u(a), \omega(a) \rangle` for $`t \in [a, b]`.
-/
theorem integral_inner_eq_of_vorticity_eq (h : IsEulerHsSolution hs a b u p)
    {ω : ℝ → ℝ³ → ℝ³}
    (hω : ∀ t ∈ Icc a b, ∀ x v, vorticity (u t) x v = euclideanCrossProduct (ω t x) v)
    (ht : t ∈ Icc a b) : ∫ x, ⟪u t x, ω t x⟫_ℝ = ∫ x, ⟪u a x, ω a x⟫_ℝ := by
  obtain ⟨w, w', hw, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have h0 : (0 : ℝ) ≤ s := by linarith [sub_one_nonneg hs]
  -- The velocity and the vorticity as paths in `L²`, and the helicity as their pairing.
  set P : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³) := fun τ ↦ reLp h0 (w τ)
  set W : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³) := fun τ ↦ curlLp hs (w τ)
  set H : ℝ → ℝ := fun τ ↦ ⟪P τ, W τ⟫_ℝ
  have hH (τ : ℝ) (hτ : τ ∈ Icc a b) : ∫ x, ⟪u τ x, ω τ x⟫_ℝ = H τ := by
    exact (inner_reLp_curlLp_eq_integral hs _ (hu τ hτ) (hu τ hτ) (hω τ hτ)).symm
  -- By the symmetry of the curl, the slope of `H` is `⟪slope P, W σ + W τ⟫`, which tends to
  -- `2 ⟪∂ₜu, ω⟫ = 0`.
  have hderiv (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivWithinAt H 0 (Icc a b) τ := by
    have hP : HasDerivWithinAt P (reLp (sub_one_nonneg hs) (w' τ)) (Icc a b) τ := by
      simpa [Function.comp_def, reLp_inclusion, P] using
        (reLp (sub_one_nonneg hs)).hasFDerivAt.comp_hasDerivWithinAt τ (hd τ hτ)
    have hW : Tendsto W (𝓝[Icc a b \ {τ}] τ) (𝓝 (W τ)) :=
      (((curlLp hs).continuous.tendsto _).comp (hw τ hτ)).mono_left
        (nhdsWithin_mono _ sdiff_subset)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hP ⊢
    have key : Tendsto (fun σ ↦ ⟪slope P τ σ, W σ + W τ⟫_ℝ) (𝓝[Icc a b \ {τ}] τ)
        (𝓝 ⟪reLp (sub_one_nonneg hs) (w' τ), W τ + W τ⟫_ℝ) :=
      hP.inner (hW.add tendsto_const_nhds)
    rw [inner_add_right, inner_reLp_curlLp_eq_zero hs (hu τ hτ) (heq τ hτ)
      (h.differentiable τ hτ) (hω τ hτ), add_zero] at key
    refine key.congr' (eventually_nhdsWithin_of_forall fun σ hσ ↦ ?_)
    rw [slope_def_module, slope_def_module, smul_eq_mul, real_inner_smul_left, inner_sub_left,
      inner_add_right, inner_add_right, inner_reLp_curlLp_comm hs (hu σ hσ.1) (hu τ hτ)
        (hω σ hσ.1) (hω τ hτ), real_inner_comm (W σ) (P τ)]
    ring
  have hconst := constant_of_has_deriv_right_zero (fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) t ht
  rw [hH t ht, hH a (left_mem_Icc.2 (ht.1.trans ht.2)), hconst]

end IsEulerHsSolution

end TauCeti
