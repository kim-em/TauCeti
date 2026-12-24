/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization.Prod
public import TauCeti.Analysis.Pseudodifferential.Symbol.ConicLift
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Normed.Lp.ProdLp.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Chart operators of one factor in a product chart

Let $`\operatorname{Op}(a)` be a chart operator on a factor $`\mathbb{R}^n` of a product chart
$`\mathbb{R}^n \times \mathbb{R}^{n'}`, localized as $`\varphi \operatorname{Op}(a) \psi` by smooth
compactly supported cutoffs, for instance a chart term of an operator $`P` on the first factor of a
product of manifolds. A product chart reads the product in one Euclidean space $`\mathbb{R}^N`
through a linear isometry
$`e : \mathbb{R}^N \simeq \operatorname{WithLp}(2, \mathbb{R}^n \times \mathbb{R}^{n'})`, and the
two factors are the coordinates $`P_1 = \operatorname{fst} \circ e` and
$`P_2 = \operatorname{snd} \circ e`. In this chart the amplified operator $`P \otimes 1`, localized
by a cutoff $`\theta` in the second factor, acts by

$`u \mapsto (z \mapsto \varphi(x) \theta(y) \operatorname{Op}(a) (\psi v(\cdot, y)) (x))`, where
$`(x, y) = e(z)` and $`v = u \circ e^{-1}`,

that is, by $`\varphi \operatorname{Op}(a) \psi` in the first variable with the second as a
parameter. This file writes it as a quantization on $`\mathbb{R}^N` and compares it with the
quantization of the lift of $`a` cut off near the axis $`P_1 \zeta = 0`
({name}`TauCeti.Symbol.conicLift`), which, unlike the uncut lift $`a(P_1 z, P_1 \zeta)`, is a symbol
on $`\mathbb{R}^N`.

* *The chart decomposition is exact.* Let $`\theta'` be a second cutoff in the second factor, equal
  to $`1` on the support of $`\theta`, and $`\rho(z) = \psi(x) \theta'(y)` the input cutoff in both
  variables. Then
  $`\operatorname{Op}(a \circ (P_1 \times P_1)) (\rho u) (z) = \theta'(y) \operatorname{Op}(a) (\psi v(\cdot, y)) (x)`
  ({forward (full := TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul)}`Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul`),
  so the amplified operator is
  $`(\varphi \otimes \theta) \operatorname{Op}(a \circ (P_1 \times P_1)) \rho` exactly: since
  $`\theta \theta' = \theta`, the complementary cutoff $`1 - \rho` does not contribute.
* *The cut-off lift is $`O(\varepsilon^m)` close.* Hence the error of replacing the amplified
  operator by $`(\varphi \otimes \theta) \operatorname{Op}(c a) \rho`, where $`c a` is the cut-off
  lift, is
  $`(\varphi \otimes \theta) (\operatorname{Op}(a \circ (P_1 \times P_1)) - \operatorname{Op}(c a)) \rho`.
  For fixed spatial cutoffs $`\varphi`, $`\psi`, $`\theta`, $`\theta'` it is bounded from $`H^s` to
  $`H^{s - m}` by $`C \varepsilon^m`, uniformly in the conic cutoff, the frequency cutoff,
  $`\varepsilon > 0` and $`R \ge \max 1 \varepsilon^{-1}`
  ({forward (full := TauCeti.Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_fstL_le)}`Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_fstL_le`),
  by the position estimates of the cutoff error and the boundedness of multiplication by $`\rho` on
  $`H^s`, combined in
  {name (full := TauCeti.Symbol.exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_smulLeftCLM_le)}`Symbol.exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_smulLeftCLM_le`.
  For operators of order $`m = 1` and $`s = 1` this is the bound $`C \varepsilon` from $`H^1` to
  $`L^2`.

The same holds for chart operators of the second factor, amplified to $`1 \otimes Q`
({forward}`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv_smulLeftCLM_mul`,
{forward}`TauCeti.Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_sndL_le`).
These are the chart-by-chart comparisons of the external product of two elliptic operators with
classical operators on the product, each of whose entries is a lift $`P \otimes 1` or
$`1 \otimes Q`.

In any such coordinates $`e` the uncut lift of a symbol along either factor acts on the slices of
its input ({name}`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv`,
{name}`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv`). For
$`\mathbb{R}^N = \mathbb{R}^{n + n'}` the product charts
{name (scope := "TauCeti.Geometry.Manifold.Instances.EuclideanProd")}`TauCeti.prodEuclideanChartedSpace`
use {name}`EuclideanSpace.finAddEquivProd`, which is {name}`WithLp.ofLp` after the linear isometry
{name (scope := "TauCeti.Analysis.InnerProductSpace.Euclidean.Prod")}`EuclideanSpace.finAddLinearIsometryEquivProd`,
a choice of $`e`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators $`P \otimes 1` and $`1 \otimes Q` on a product).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open MeasureTheory WithLp FourierTransform
open scoped SchwartzMap ContDiff

namespace TauCeti

namespace Symbol

variable {N n n' : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}
  (e : CoordinateSpace N ≃ₗᵢ[ℝ] WithLp 2 (CoordinateSpace n × CoordinateSpace n'))

/-- A product $`g(x) h(y)` of smooth compactly supported functions of the two factors, read in the
coordinates {lean}`e`, is smooth with compact support. -/
private theorem contDiff_and_hasCompactSupport_mul {g : CoordinateSpace n → ℝ}
    {h : CoordinateSpace n' → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    ContDiff ℝ ∞ (fun z : CoordinateSpace N ↦ g (e z).fst * h (e z).snd) ∧
      HasCompactSupport fun z : CoordinateSpace N ↦ g (e z).fst * h (e z).snd :=
  ⟨(contDiff_mul_fst_snd hg hh).comp e.contDiff,
    (WithLp.hasCompactSupport_fst_mul_snd hgc hhc).comp_homeomorph e.toHomeomorph⟩

/-! ### Chart operators of the first factor -/

/-- *The amplified chart operator of the first factor is a quantization on the product.* Let
$`e : \mathbb{R}^N \simeq \operatorname{WithLp}(2, \mathbb{R}^n \times \mathbb{R}^{n'})` be a linear
isometry and $`P_1 = \operatorname{fst} \circ e`, let {lean}`a` be a symbol on $`\mathbb{R}^n`, and
let {lean}`ψ` on $`\mathbb{R}^n` and {lean}`θ'` on $`\mathbb{R}^{n'}` be smooth with compact
support. For the input cutoff $`\rho(z) = \psi(x) \theta'(y)`, where $`(x, y) = e(z)`,

$`\operatorname{Op}(a \circ (P_1 \times P_1)) (\rho u) (z) = \theta'(y) \operatorname{Op}(a) (\psi v(\cdot, y)) (x)`,
with $`v = u \circ e^{-1}`.

So the quantization of the uncut lift, after the input cutoff $`\rho`, is
$`\operatorname{Op}(a) \psi \otimes \theta'`. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul
    (a : Symbol n V W m)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {θ' : CoordinateSpace n' → ℝ} (hθ' : ContDiff ℝ ∞ θ') (hθ'c : HasCompactSupport θ')
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (a.coefficient ∘
        ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap))
        (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u) z =
      (θ' (e z).snd : ℂ) • quantizeSchwartzValue a.coefficient (SchwartzMap.smulLeftCLM V ψ
        (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
        (e z).fst := by
  have hχ : (fun z ↦ ψ (e z).fst * θ' (e z).snd).HasTemperateGrowth :=
    (contDiff_and_hasCompactSupport_mul e hψ hψc hθ' hθ'c).2.hasTemperateGrowth
      (contDiff_and_hasCompactSupport_mul e hψ hψc hθ' hθ'c).1
  rw [quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv e a]
  -- The slice of `ρ u` at `y` is `θ'(y) ψ v(·, y)`.
  have hslice : SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
        (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u)) =
      (θ' (e z).snd : ℂ) • SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)) := by
    ext x
    simp [SchwartzMap.withLpSliceLeftCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hχ,
      SchwartzMap.smulLeftCLM_apply_apply (hψc.hasTemperateGrowth hψ), mul_comm (ψ x),
      mul_smul, Complex.coe_smul]
  rw [hslice, quantizeSchwartzValue_smul_right]

/-- *The cut-off lift approximates the amplified chart operator of the first factor.* Let
$`e : \mathbb{R}^N \simeq \operatorname{WithLp}(2, \mathbb{R}^n \times \mathbb{R}^{n'})` be a linear
isometry and $`P_1 = \operatorname{fst} \circ e`, let {lean}`a` be a symbol of order $`m \ge 0` on
$`\mathbb{R}^n`, let {lean}`φ`, {lean}`ψ` on $`\mathbb{R}^n` and {lean}`θ`, {lean}`θ'` on
$`\mathbb{R}^{n'}` be smooth with compact support, with $`\theta' = 1` on the support of {lean}`θ`,
and write $`\rho(z) = \psi(x) \theta'(y)` with $`(x, y) = e(z)`. For every real {lean}`s` there is a
constant $`C` such that the amplified chart operator

$`T u (z) = \varphi(x) \theta(y) \operatorname{Op}(a) (\psi v(\cdot, y)) (x)`,
$`v = u \circ e^{-1}`,

and the localized quantization $`(\varphi \otimes \theta) \operatorname{Op}(c a) \rho` of the
cut-off lift $`c a` ({name}`TauCeti.Symbol.conicLift` along $`P_1`) satisfy

$`\|T u - (\varphi \otimes \theta) \operatorname{Op}(c a) (\rho u)\|_{H^{s - m}} \le C \varepsilon^m \|u\|_{H^s}`

for every Schwartz function $`u` on $`\mathbb{R}^N`, every conic cutoff, every frequency cutoff, and
all $`\varepsilon > 0` and $`R \ge \max 1 \varepsilon^{-1}`. The Sobolev norms are the weighted
$`L^2` norms of the Fourier transforms. For $`m = 1` and $`s = 1` this is the bound $`C \varepsilon`
from $`H^1` to $`L^2`. -/
theorem exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_fstL_le
    (hm : 0 ≤ m) (a : Symbol n V W m) {φ ψ : CoordinateSpace n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    {θ θ' : CoordinateSpace n' → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ' : ContDiff ℝ ∞ θ') (hθ'c : HasCompactSupport θ')
    (hθθ' : Set.EqOn θ' 1 (Function.support θ)) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace N)) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R → ∀ u : 𝓢(CoordinateSpace N, V),
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
            𝓕 (fun z ↦ (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue a.coefficient
                (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
                  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
                    u))) (e z).fst -
              (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue
                (a.conicLift ((fstL 2 ℝ _ _).comp
                  e.toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne'
                  hR₁).coefficient
                (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u) z) ξ)
            2 volume ≤
          ENNReal.ofReal (C * ε ^ m) *
            eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
  set P₁ := (fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hout, houtc⟩ := contDiff_and_hasCompactSupport_mul e hφ hφc hθ hθc
  obtain ⟨hin, hinc⟩ := contDiff_and_hasCompactSupport_mul e hψ hψc hθ' hθ'c
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_smulLeftCLM_le
      P₁ hm a hout houtc hin hinc s
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR u ↦ ?_⟩
  -- Since `θ θ' = θ`, the amplified chart operator is `(φ ⊗ θ) Op(a ∘ (P₁ × P₁)) ρ`.
  have hT (z : CoordinateSpace N) :
      (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue a.coefficient
          (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
          (e z).fst =
        (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue (a.coefficient ∘ P₁.prodMap P₁)
          (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u) z := by
    rw [quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul e a hψ hψc
        hθ' hθ'c,
      Complex.coe_smul, smul_smul]
    by_cases h : θ (e z).snd = 0
    · simp [h]
    · rw [hθθ' h, Pi.one_apply, mul_one]
  simp_rw [hT, ← smul_sub]
  exact hest χ f hε hR₁ hR u

/-! ### Chart operators of the second factor -/

/-- *The amplified chart operator of the second factor is a quantization on the product.* Let
$`e : \mathbb{R}^N \simeq \operatorname{WithLp}(2, \mathbb{R}^n \times \mathbb{R}^{n'})` be a linear
isometry and $`P_2 = \operatorname{snd} \circ e`, let {lean}`b` be a symbol on $`\mathbb{R}^{n'}`,
and let {lean}`θ'` on $`\mathbb{R}^n` and {lean}`ψ` on $`\mathbb{R}^{n'}` be smooth with compact
support. For the input cutoff $`\rho(z) = \theta'(x) \psi(y)`, where $`(x, y) = e(z)`,

$`\operatorname{Op}(b \circ (P_2 \times P_2)) (\rho u) (z) = \theta'(x) \operatorname{Op}(b) (\psi v(x, \cdot)) (y)`,
with $`v = u \circ e^{-1}`.

So the quantization of the uncut lift, after the input cutoff $`\rho`, is
$`\theta' \otimes \operatorname{Op}(b) \psi`. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv_smulLeftCLM_mul
    (b : Symbol n' V W m)
    {θ' : CoordinateSpace n → ℝ} (hθ' : ContDiff ℝ ∞ θ') (hθ'c : HasCompactSupport θ')
    {ψ : CoordinateSpace n' → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (b.coefficient ∘
        ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap))
        (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u) z =
      (θ' (e z).fst : ℂ) • quantizeSchwartzValue b.coefficient (SchwartzMap.smulLeftCLM V ψ
        (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
        (e z).snd := by
  have hχ : (fun z ↦ θ' (e z).fst * ψ (e z).snd).HasTemperateGrowth :=
    (contDiff_and_hasCompactSupport_mul e hθ' hθ'c hψ hψc).2.hasTemperateGrowth
      (contDiff_and_hasCompactSupport_mul e hθ' hθ'c hψ hψc).1
  rw [quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv e b]
  -- The slice of `ρ u` at `x` is `θ'(x) ψ v(x, ·)`.
  have hslice : SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
        (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u)) =
      (θ' (e z).fst : ℂ) • SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)) := by
    ext y
    simp [SchwartzMap.withLpSliceRightCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hχ,
      SchwartzMap.smulLeftCLM_apply_apply (hψc.hasTemperateGrowth hψ), mul_smul,
      Complex.coe_smul]
  rw [hslice, quantizeSchwartzValue_smul_right]

/-- *The cut-off lift approximates the amplified chart operator of the second factor.* Let
$`e : \mathbb{R}^N \simeq \operatorname{WithLp}(2, \mathbb{R}^n \times \mathbb{R}^{n'})` be a linear
isometry and $`P_2 = \operatorname{snd} \circ e`, let {lean}`b` be a symbol of order $`m \ge 0` on
$`\mathbb{R}^{n'}`, let {lean}`θ`, {lean}`θ'` on $`\mathbb{R}^n` and {lean}`φ`, {lean}`ψ` on
$`\mathbb{R}^{n'}` be smooth with compact support, with $`\theta' = 1` on the support of {lean}`θ`,
and write $`\rho(z) = \theta'(x) \psi(y)` with $`(x, y) = e(z)`. For every real {lean}`s` there is a
constant $`C` such that the amplified chart operator

$`T u (z) = \theta(x) \varphi(y) \operatorname{Op}(b) (\psi v(x, \cdot)) (y)`,
$`v = u \circ e^{-1}`,

and the localized quantization $`(\theta \otimes \varphi) \operatorname{Op}(c b) \rho` of the
cut-off lift $`c b` ({name}`TauCeti.Symbol.conicLift` along $`P_2`) satisfy

$`\|T u - (\theta \otimes \varphi) \operatorname{Op}(c b) (\rho u)\|_{H^{s - m}} \le C \varepsilon^m \|u\|_{H^s}`

for every Schwartz function $`u` on $`\mathbb{R}^N`, every conic cutoff, every frequency cutoff, and
all $`\varepsilon > 0` and $`R \ge \max 1 \varepsilon^{-1}`. -/
theorem exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_sndL_le
    (hm : 0 ≤ m) (b : Symbol n' V W m) {θ θ' : CoordinateSpace n → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ' : ContDiff ℝ ∞ θ')
    (hθ'c : HasCompactSupport θ') (hθθ' : Set.EqOn θ' 1 (Function.support θ))
    {φ ψ : CoordinateSpace n' → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace N)) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R → ∀ u : 𝓢(CoordinateSpace N, V),
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
            𝓕 (fun z ↦ (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue b.coefficient
                (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
                  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
                    u))) (e z).snd -
              (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue
                (b.conicLift ((sndL 2 ℝ _ _).comp
                  e.toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne'
                  hR₁).coefficient
                (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u) z) ξ)
            2 volume ≤
          ENNReal.ofReal (C * ε ^ m) *
            eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
  set P₂ := (sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hout, houtc⟩ := contDiff_and_hasCompactSupport_mul e hθ hθc hφ hφc
  obtain ⟨hin, hinc⟩ := contDiff_and_hasCompactSupport_mul e hθ' hθ'c hψ hψc
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_smulLeftCLM_le
      P₂ hm b hout houtc hin hinc s
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR u ↦ ?_⟩
  -- Since `θ θ' = θ`, the amplified chart operator is `(θ ⊗ φ) Op(b ∘ (P₂ × P₂)) ρ`.
  have hT (z : CoordinateSpace N) :
      (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue b.coefficient
          (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
          (e z).snd =
        (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue (b.coefficient ∘ P₂.prodMap P₂)
          (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u) z := by
    rw [quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv_smulLeftCLM_mul e b hθ'
        hθ'c hψ hψc,
      Complex.coe_smul, smul_smul]
    by_cases h : θ (e z).fst = 0
    · simp [h]
    · rw [mul_right_comm, hθθ' h, Pi.one_apply, mul_one]
  simp_rw [hT, ← smul_sub]
  exact hest χ f hε hR₁ hR u

end Symbol

end TauCeti
