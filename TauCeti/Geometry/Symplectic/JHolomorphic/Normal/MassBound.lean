/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.CouplingForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Mass control by the coupling form for the normal dilations

Let $`C` be a pseudoholomorphic curve in an almost complex four-manifold, read in coordinates
$`(z, w) \in E \times \mathbb{C}` in which $`C` is the zero section, let $`J` be the almost complex
structure in these coordinates, and let $`\omega` be a two-form on the base taming the complex
structure of the curve. For a connection form $`A` on the normal line, the coupling form
$`\Omega_K = K \pi^* \omega + d\lambda` ({name}`TauCeti.normalCouplingForm` applied to $`K \omega`
and $`A`) tames the normal linearization $`J_N` of $`J` along $`C` on every disk bundle over a
compact set of base points, for all large $`K`
({name}`TauCeti.exists_forall_div_two_mul_norm_sq_le_normalCouplingForm`). When
$`\omega` is closed and $`A` is $`C^2`, it is closed
({name}`TauCeti.extDeriv_normalCouplingForm_eq_zero`), so its pairing with a closed current of
compact support in the disk bundle is topological: $`K m \operatorname{area}(C)` for a current of
transverse flux $`m`. The theorems of this file do not assume closedness.

The estimates of {module}`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect` compare the
cone defects for the normal dilations $`\delta_a^* J` and for $`J_N`, and bound the mass of a field
of two-vectors on a space $`V`, identified with the tangent spaces of the chart by a continuous
$`\mathbb{R}`-linear equivalence $`e` from $`V` to $`E \times \mathbb{C}`, by its pairing with a
field of two-vectors $`\Omega x` taming $`J_N` and by its cone defect. This file supplies that
taming field from the coupling form: for a field of points $`\varphi x` in the disk bundle of radius
$`R` over a compact set $`B`, the two-vector $`\Omega x \in \bigwedge^2 V` representing the
pulled-back form $`e^* \Omega_K(\varphi x)`, so that
$`\langle \Omega x, v \wedge v' \rangle = \Omega_K(\varphi x)(e v, e v')`, tames $`J_N x` with a
positive constant and is bounded uniformly in $`x`
({forward}`TauCeti.exists_forall_mul_norm_sq_le_inner_normalCouplingForm`). The constant is that of
the coupling form, divided by $`(\|e^{-1}\| + 1)^2` to pass from the norm of $`E \times \mathbb{C}`
to that of $`V`, and the bound comes from the continuity of the coupling form on the compact disk
bundle ({name}`TauCeti.continuousOn_normalCouplingForm`).

With it, the mass is bounded by the pairing with the coupling form and the cone defect for
$`\delta_a^* J`:

$`(c_0 / 2) \int \|\xi\| \le K_1 \int \langle \Omega, \xi \rangle + C \int \operatorname{dist}(\xi, \operatorname{cone}(\delta_a^* J))`

for all small $`a \ne 0` and every field $`\xi` of two-vectors, with constants independent of $`a`
and $`\xi` (TauCeti.
{forward (full := TauCeti.exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_normalCouplingForm)}`exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_normalCouplingForm`).
When $`\Omega` is closed, the pairing with it of the dilated curvature currents of a Seiberg–Witten
solution near $`C` is the topological quantity above, so their mass is bounded by it once their cone
defect is small.

## Main results

* {forward}`TauCeti.exists_forall_mul_norm_sq_le_inner_normalCouplingForm`: the coupling form, read
  as a field of two-vectors through $`e`, tames the normal linearization with a positive constant
  and is bounded.
* {forward}`TauCeti.exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_normalCouplingForm`:
  mass control by the pairing with the coupling form and the cone defect for the normal dilations.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Topology exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : E × ℂ → E × ℂ →L[ℝ] E × ℂ} {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {A : E → E [⋀^Fin 1]→L[ℝ] ℝ}
  {B : Set E} {m R : ℝ} {e : V ≃L[ℝ] E × ℂ} {φ : X → E × ℂ} {J_N : X → AlmostComplexStructure V}

/-- *The coupling form tames the normal linearization as a field of two-vectors.* Let {lean}`B` be a
compact set of base points, along which $`z \mapsto J(z, 0)` and $`z \mapsto dJ(z, 0)` are
continuous, $`J(z, 0)` acts by multiplication by $`i` on the normal fibre, {lean}`ω` is continuous
and tames the structure of the zero section, $`\omega(v, j(z) v) \ge m |v|^2` with $`m > 0`, and
{lean}`A` is $`C^1`. Let the points $`\varphi x` lie in the disk bundle of radius {lean}`R` over
{lean}`B`, and let $`J_N x` be the normal linearization at $`\varphi x` read through
{lean}`e : V ≃L[ℝ] E × ℂ`. Then for every large $`K` the two-vectors representing the pulled-back
coupling forms $`e^* (K \pi^* \omega + d\lambda)(\varphi x)` tame the structures $`J_N x` with a
positive constant $`c_0` and are bounded by a constant $`M \ge 0`, both independent of $`x`. -/
theorem exists_forall_mul_norm_sq_le_inner_normalCouplingForm (hB : IsCompact B)
    (hJ : ContinuousOn (fun z ↦ J (z, 0)) B) (hdJ : ContinuousOn (fun z ↦ fderiv ℝ J (z, 0)) B)
    (hω : ContinuousOn ω B) (hA : ∀ z ∈ B, ContDiffAt ℝ 1 A z) (hm : 0 < m)
    (hωm : ∀ z ∈ B, ∀ v, m * ‖v‖ ^ 2 ≤ ω z ![v, (J (z, 0) (v, 0)).1])
    (hJI : ∀ z ∈ B, ∀ n, (J (z, 0) (0, n)).2 = I * n)
    (hφ : ∀ x, φ x ∈ B ×ˢ closedBall (0 : ℂ) R)
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∃ c₀ M, 0 < c₀ ∧ 0 ≤ M ∧ ∀ x,
      (∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪(alternatingFormEquiv V 2).symm
        ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ)),
          ιMulti ℝ 2 ![v, J_N x v]⟫) ∧
      ‖(alternatingFormEquiv V 2).symm
        ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ))‖ ≤
          M := by
  obtain ⟨K₀, hK₀⟩ := exists_forall_div_two_mul_norm_sq_le_normalCouplingForm (A := A) (R := R)
    hB hJ hdJ hA hm hωm hJI
  refine ⟨K₀, fun K hK ↦ ?_⟩
  -- The coupling form of `K ω` is continuous, hence bounded, on the compact disk bundle.
  obtain ⟨S, hS⟩ := (hB.prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn
    (continuousOn_normalCouplingForm (hω.const_smul K) hA _)
  set T := ((alternatingFormEquiv V 2).symm.toContinuousLinearEquiv :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^2 V)
  set Ce := ‖(e.symm : E × ℂ →L[ℝ] V)‖ + 1
  refine ⟨min m 1 / 2 / Ce ^ 2, ‖T‖ * (max S 0 * ‖(e : V →L[ℝ] E × ℂ)‖ ^ 2),
    div_pos (by positivity) (by positivity), by positivity, fun x ↦ ⟨fun v ↦ ?_, ?_⟩⟩
  · obtain ⟨hz, hw⟩ := hφ x
    have h := hK₀ K hK (φ x).1 hz (φ x).2 (mem_closedBall_zero_iff.1 hw) (e v)
    rw [Prod.mk.eta] at h
    -- Passing from the norm of `E × ℂ` to that of `V` costs `Ce = ‖e⁻¹‖ + 1`.
    have hv : ‖v‖ ≤ Ce * ‖e v‖ := by
      calc ‖v‖ = ‖(e.symm : E × ℂ →L[ℝ] V) (e v)‖ := by simp
        _ ≤ ‖(e.symm : E × ℂ →L[ℝ] V)‖ * ‖e v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Ce * ‖e v‖ := by gcongr; exact le_add_of_nonneg_right zero_le_one
    have hvec : e ∘ ![v, J_N x v] = ![e v, normalLinearization J (φ x) (e v)] := by
      ext i : 1
      fin_cases i <;> simp [hJ_N]
    rw [inner_alternatingFormEquiv_symm_ιMulti,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe, hvec]
    refine le_trans ?_ h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hv2 : ‖v‖ ^ 2 ≤ Ce ^ 2 * ‖e v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg v) hv 2
    have hm' : 0 ≤ min m 1 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hv2 hm']
  · have hβ : ‖(normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap
        (e : V →L[ℝ] E × ℂ)‖ ≤ max S 0 * ‖(e : V →L[ℝ] E × ℂ)‖ ^ 2 := by
      refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Fintype.card_fin]
      gcongr
      exact (hS _ (hφ x)).trans (le_max_left _ _)
    calc _ = ‖T ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap
          (e : V →L[ℝ] E × ℂ))‖ := by simp [T]
      _ ≤ ‖T‖ * ‖(normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap
          (e : V →L[ℝ] E × ℂ)‖ := T.le_opNorm _
      _ ≤ _ := by gcongr

variable {U : Set (E × ℂ)} {Jₐ : ℝ → X → AlmostComplexStructure V} [MeasurableSpace X]
  {μ : Measure X}

/-- Along a compact set {lean}`B` of base points with $`(z, 0) \in U`, a structure {lean}`J` that is
$`C^2` on an open set {lean}`U` has $`z \mapsto J(z, 0)` and $`z \mapsto dJ(z, 0)` continuous. -/
private theorem continuousOn_apply_zero_and_fderiv_apply_zero (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (hBU : ∀ z ∈ B, (z, 0) ∈ U) :
    ContinuousOn (fun z ↦ J (z, 0)) B ∧ ContinuousOn (fun z ↦ fderiv ℝ J (z, 0)) B :=
  ⟨hJ.continuousOn.comp (by fun_prop) hBU,
    (hJ.continuousOn_fderiv_of_isOpen hU one_le_two).comp (by fun_prop) hBU⟩

/-- *Mass control by the coupling form and the cone defect for the normal dilations.* Let {lean}`J`
be $`C^2` on an open set {lean}`U` with the zero section {lean}`J`-holomorphic where it meets
{lean}`U`, and let {lean}`B` be a compact set of base points with $`(z, 0) \in U`, along which
$`J(z, 0)` acts by $`i` on the normal fibre, a continuous two-form {lean}`ω` tames the structure of
the zero section, $`\omega(v, j(z) v) \ge m |v|^2` with $`m > 0`, and a connection form {lean}`A` is
$`C^1`. Let the points $`\varphi x` lie in the disk bundle of radius {lean}`R` over {lean}`B`, and
let $`J_a a x` and $`J_N x` be $`\delta_a^* J(\varphi x)` and $`J_N(\varphi x)` read through
{lean}`e : V ≃L[ℝ] E × ℂ`. For every large $`K` let $`\Omega x` be the two-vector representing the
coupling form $`K \pi^* \omega + d\lambda` at $`\varphi x`, read through {lean}`e`. Then there are
constants $`c_0 > 0`, $`K_1 \ge 0` and $`C` such that for all small $`a \ne 0` and every field
$`\xi` of two-vectors,

$`(c_0 / 2) \int \|\xi\| \le K_1 \int \langle \Omega, \xi \rangle + C \int \operatorname{dist}(\xi, \operatorname{cone}(J_a a))`.
-/
theorem exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_normalCouplingForm
    (hU : IsOpen U) (hJ : ContDiffOn ℝ 2 J U)
    (hJ₀ : ∀ z, (z, 0) ∈ U → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hB : IsCompact B)
    (hBU : ∀ z ∈ B, (z, 0) ∈ U) (hω : ContinuousOn ω B) (hA : ∀ z ∈ B, ContDiffAt ℝ 1 A z)
    (hm : 0 < m) (hωm : ∀ z ∈ B, ∀ v, m * ‖v‖ ^ 2 ≤ ω z ![v, (J (z, 0) (v, 0)).1])
    (hJI : ∀ z ∈ B, ∀ n, (J (z, 0) (0, n)).2 = I * n)
    (hφ : ∀ x, φ x ∈ B ×ˢ closedBall (0 : ℂ) R)
    (hJₐ : ∀ᶠ a in 𝓝[≠] 0, ∀ x v, e (Jₐ a x v) = normalDilation J a (φ x) (e v))
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∃ c₀ K₁ C, 0 < c₀ ∧ 0 ≤ K₁ ∧ ∀ᶠ a in 𝓝[≠] 0,
      ∀ ξ : X → ⋀[ℝ]^2 V,
      Integrable (fun x ↦ ‖ξ x‖) μ →
      Integrable (fun x ↦ ⟪(alternatingFormEquiv V 2).symm
        ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ)),
          ξ x⟫) μ →
      Integrable (fun x ↦ infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ infDist (ξ x) ((J_N x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      c₀ / 2 * ∫ x, ‖ξ x‖ ∂μ ≤ K₁ * ∫ x, ⟪(alternatingFormEquiv V 2).symm
          ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ)),
            ξ x⟫ ∂μ +
        C * ∫ x, infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  obtain ⟨hJc, hdJ⟩ := continuousOn_apply_zero_and_fderiv_apply_zero hU hJ hBU
  obtain ⟨K₀, hK₀⟩ := exists_forall_mul_norm_sq_le_inner_normalCouplingForm (A := A) hB hJc hdJ
    hω hA hm hωm hJI hφ hJ_N
  refine ⟨K₀, fun K hK ↦ ?_⟩
  obtain ⟨c₀, M, hc₀, hM, hΩ⟩ := hK₀ K hK
  obtain ⟨K₁, C, hK₁, h⟩ :=
    exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
      (μ := μ) hU hJ hJ₀ (hB.prod (isCompact_closedBall (0 : ℂ) R)) (fun p hp ↦ hBU p.1 hp.1) hφ
      hJₐ hJ_N hc₀ hM (fun x ↦ (hΩ x).1) fun x ↦ (hΩ x).2
  exact ⟨c₀, K₁, C, hc₀, hK₁, h⟩

end TauCeti
