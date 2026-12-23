/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.RadialGauge.Connection
public import TauCeti.Analysis.PDE.SeibergWitten.Rescaling
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness modulo gauge of blown-up large-parameter Seiberg–Witten fields

On a symplectic four-manifold, Taubes's large-parameter Seiberg–Witten equations read, in a flat
chart $`V` with the connection on the line $`E` written $`a = i b` and the normalized spinor
$`\chi = \sum_j \alpha_j w_j` in a constant frame $`(w_j)` of the positive half-spinors,

$`D_b \chi = 0`,  $`F + \star F = (r / 4) \omega - q(\sqrt{r} \chi) - \eta`,  $`F = i F_a = -db`.

Blowing a solution up by $`h = (2 r)^{-1/2}` about a point $`x_0`, that is pulling it back along
$`z \mapsto x_0 + h \cdot z`, gives the fields $`z \mapsto h \cdot b (x_0 + h \cdot z)` and
$`z \mapsto \alpha_j (x_0 + h \cdot z)`, which solve the flat limiting equations $`D_b \chi = 0`,
$`F + \star F = \omega / 8 - q(\chi) / 2 - h^2 \eta`
({module}`TauCeti.Analysis.PDE.SeibergWitten.Rescaling`). Taubes's estimates bound the blown-up
fields uniformly in $`r`, but only up to gauge: the connection form itself can be large in a bad
gauge. This file proves the resulting compactness theorem. Given, on every ball about the origin,
uniform bounds on finitely many derivatives of the blown-up curvatures and on finitely many iterated
covariant derivatives of the blown-up spinor coefficients, a subsequence of the blown-up fields
converges, after the radial gauge transformation centred at the origin
({module}`TauCeti.Analysis.PDE.SeibergWitten.RadialGauge.Connection`), the connections in
$`C^k_{\mathrm{loc}}` and the spinor coefficients in $`C^l_{\mathrm{loc}}` on the whole of $`V`, and
its limit solves the unforced flat limiting equations
({forward}`TauCeti.SeibergWitten.exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale`).
This is how the solutions of the flat limiting equations, among them the pulled-back plane vortices,
arise from sequences of Seiberg–Witten solutions with $`r \to \infty`.

When the blown-up fields are smooth and bounded in every order, one subsequence converges in every
order, and the limit is smooth
({forward}`TauCeti.SeibergWitten.exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale`).
This rests on the compactness modulo gauge in every order, a diagonal extraction from the
compactness in each finite order
({name (full := TauCeti.SeibergWitten.exists_strictMono_contDiff_tendstoLocallyUniformly_iteratedFDeriv_radialGauge_mul)}`exists_strictMono_contDiff_tendstoLocallyUniformly_iteratedFDeriv_radialGauge_mul`,
in the namespace TauCeti.SeibergWitten). Smoothness of the limit is what the classification of flat
limits through their holomorphic gauge requires.

The identification of the limit rests on the gauge invariance of the flat limiting equations and
their passage to limits of $`1`-jets, proved in
{module}`TauCeti.Analysis.PDE.SeibergWitten.Rescaling`: a limit of gauge transforms of blown-up
solutions, converging with first derivatives at a point, solves the unforced flat limiting equations
there
({name (full := TauCeti.SeibergWitten.sum_sum_covariantDeriv_smul_eq_zero_and_add_hodgeStar_eq_of_tendsto_rescale_sub_phaseForm)}`sum_sum_covariantDeriv_smul_eq_zero_and_add_hodgeStar_eq_of_tendsto_rescale_sub_phaseForm`,
in the namespace TauCeti.SeibergWitten).

The bounds on the blown-up fields are hypotheses here: for actual solutions they are the
rescaled derivative estimates that come from the equations by elliptic regularity. The fields are
assumed to be defined and regular on all of $`V`, but the equations are only used, at each point of
the blown-up picture, for all large indices. For solutions on balls whose blown-up radii tend to
infinity, the version with fields regular only on those balls, and bounds asked only for all large
indices, is {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.Rescaling.BallCompactness`.

## Main results

* {forward}`TauCeti.SeibergWitten.exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale`:
  Taubes's compactness modulo gauge for blown-up large-parameter solutions.
* {forward}`TauCeti.SeibergWitten.exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale`:
  the same in every order, with a smooth limit.
* {forward (full := TauCeti.SeibergWitten.tendsto_norm_and_apply_one_eq_zero_and_norm_apply_zero_le_one_of_tendstoLocallyUniformly)}`tendsto_norm_and_apply_one_eq_zero_and_norm_apply_zero_le_one_of_tendstoLocallyUniformly`:
  Taubes's coarse bounds put a limit of blown-up coefficients on the canonical line, with modulus at
  most one.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.2).
* K. K. Uhlenbeck, _Removable singularities in Yang–Mills fields_, Comm. Math. Phys. 83 (1982),
  11–29 (the exponential gauge).
-/

public section

open CliffordAlgebra Filter Metric Module Set
open scoped Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} (hkl : 2 + 2 = finrank ℝ V)
  {ν κ : Type*} [Fintype ν] [Fintype κ]

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalRealRescalingCompactness : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The step of {forward}`exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale` at one
point: if the blown-up fields in radial gauge centred at the origin converge in $`C^1` at {lean}`y`
and the original fields solve the large-parameter equations at $`x n + h n \cdot y` for all large
$`n`, the limit solves the unforced flat limiting equations at {lean}`y`. -/
private theorem flat_of_tendstoContDiffAt_radialGauge_rescale (e : ν → V)
    (w : κ → positiveHalfSpinors o ρ) (ω : ⋀[ℝ]^2 V) {h r : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → κ → V → ℂ} {η : ℕ → ⋀[ℝ]^2 V}
    {b₀ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α₀ : V → κ → ℂ} {y : V} (hr : ∀ n, h n ^ 2 * r n = 1 / 2)
    (hb : ∀ n, ContDiff ℝ 2 (b n)) (hα : ∀ n j, ContDiff ℝ 1 (α n j))
    (hα₀ : DifferentiableAt ℝ α₀ y)
    (hTb : TendstoContDiffAt ℝ 1
      (fun n ↦ radialConnection 0 fun z ↦ h n • b n (x n + h n • z)) b₀ atTop y)
    (hTα : TendstoContDiffAt ℝ 1 (fun n z j ↦
      radialGauge 0 (fun z ↦ h n • b n (x n + h n • z)) z * α n j (x n + h n • z)) α₀ atTop y)
    (hη : Tendsto (fun n ↦ h n ^ 2 • η n) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) - η n) :
    ∑ i, ∑ j, covariantDeriv b₀ (fun z ↦ α₀ z j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0 ∧
      (alternatingFormEquiv V 2).symm (-extDeriv b₀ y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b₀ y)) =
        (8⁻¹ : ℝ) • ω -
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α₀ y j • w j) : ⋀[ℝ]^2 V) := by
  have hdil (n : ℕ) : ContDiff ℝ 2 fun z : V ↦ x n + h n • z :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  have hB (n : ℕ) : ContDiff ℝ 2 fun z ↦ h n • b n (x n + h n • z) :=
    ((hb n).fun_comp (hdil n)).const_smul (h n)
  -- The radial connection is the gauge transform of the blown-up connection by the radial gauge.
  have hrad (n : ℕ) : radialConnection 0 (fun z ↦ h n • b n (x n + h n • z)) =
      (fun z ↦ h n • b n (x n + h n • z)) -
        phaseForm (radialGauge 0 fun z ↦ h n • b n (x n + h n • z)) :=
    (sub_phaseForm_radialGauge 0 ((hB n).of_le one_le_two)).symm
  have hy : Tendsto (fun n : ℕ ↦ (n, y)) atTop (atTop ×ˢ 𝓝 y) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine sum_sum_covariantDeriv_smul_eq_zero_and_add_hodgeStar_eq_of_tendsto_rescale_sub_phaseForm
    hkl e w ω (u := fun n ↦ radialGauge 0 fun z ↦ h n • b n (x n + h n • z))
    (α₀ := fun j z ↦ α₀ z j) hr (fun n ↦ (hb n).differentiable two_ne_zero _)
    (fun n j ↦ (hα n j).differentiable one_ne_zero _)
    (fun n ↦ .of_forall (norm_radialGauge 0 _))
    (fun n ↦ (contDiff_radialGauge (r := 2) 0 (hB n)).contDiffAt) ?_ ?_ (fun j ↦ ?_) (fun j ↦ ?_)
    hη hD hF
  · simpa only [Function.comp_def, hrad] using hTb.tendsto.comp hy
  · simpa only [Function.comp_def, hrad] using (hTb.tendsto_fderiv le_rfl).comp hy
  · exact ((continuous_apply j).tendsto _).comp (hTα.tendsto.comp hy)
  · -- The derivative of a component is the component of the derivative.
    have hU (n : ℕ) : DifferentiableAt ℝ (fun z j ↦
        radialGauge 0 (fun z ↦ h n • b n (x n + h n • z)) z * α n j (x n + h n • z)) y :=
      differentiableAt_pi.2 fun j ↦ (((contDiff_radialGauge 0 ((hB n).of_le one_le_two)).mul
        ((hα n j).fun_comp ((hdil n).of_le one_le_two))).differentiable one_ne_zero) y
    have hcomp := ((ContinuousLinearMap.compL ℝ V (κ → ℂ) ℂ
      (ContinuousLinearMap.proj j)).continuous.tendsto _).comp
        ((hTα.tendsto_fderiv le_rfl).comp hy)
    simp only [Function.comp_def, ← fderiv_apply (hU _) j, ← fderiv_apply hα₀ j,
      ContinuousLinearMap.compL_apply] at hcomp
    simpa only [Pi.mul_def] using hcomp

/-- The identification of the limit in
{forward}`exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale` and its smooth version: if,
along a subsequence {lean}`φ`, the blown-up fields in radial gauge centred at the origin converge
with their first derivatives locally uniformly on {lean}`V`, and the original fields solve the
large-parameter equations along the blown-up points with vanishing blown-up forcing, then the limit
solves the unforced flat limiting equations everywhere. -/
private theorem flat_of_tendstoLocallyUniformly_radialGauge_rescale (e : ν → V)
    (w : κ → positiveHalfSpinors o ρ) (ω : ⋀[ℝ]^2 V) {h r : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → κ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V}
    {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α' : V → κ → ℂ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hr : ∀ n, h n ^ 2 * r n = 1 / 2) (hb : ∀ n, ContDiff ℝ 2 (b n))
    (hα : ∀ n j, ContDiff ℝ 1 (α n j)) (hb' : ContDiff ℝ 1 b') (hα' : ContDiff ℝ 1 α')
    (hconv : ∀ m ≤ 1, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
      (radialConnection 0 fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)))
        (iteratedFDeriv ℝ m b') atTop)
    (hconvα : ∀ m ≤ 1, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
      (fun z j ↦ radialGauge 0 (fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)) z *
        α (φ n) j (x (φ n) + h (φ n) • z)))
        (iteratedFDeriv ℝ m α') atTop)
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0)) (y : V) :
    ∑ i, ∑ j, covariantDeriv b' (fun z ↦ α' z j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0 ∧
      (alternatingFormEquiv V 2).symm (-extDeriv b' y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b' y)) =
        (8⁻¹ : ℝ) • ω -
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α' y j • w j) : ⋀[ℝ]^2 V) := by
  have h₁ (m : ℕ) (hm : (m : ℕ∞) ≤ 1) : m ≤ 1 := by exact_mod_cast hm
  -- The fields in radial gauge converge in `C¹` at `y`.
  exact flat_of_tendstoContDiffAt_radialGauge_rescale hkl e w ω (fun n ↦ hr (φ n))
    (fun n ↦ hb (φ n)) (fun n j ↦ hα (φ n) j) (hα'.differentiable one_ne_zero y)
    ((tendstoContDiffAt_iff_tendstoLocallyUniformlyOn isOpen_univ fun m hm ↦
      (hb'.continuous_iteratedFDeriv (by exact_mod_cast h₁ m hm)).continuousOn).2
      (fun m hm ↦ tendstoLocallyUniformlyOn_univ.2 (hconv m (h₁ m hm))) y (mem_univ y))
    ((tendstoContDiffAt_iff_tendstoLocallyUniformlyOn isOpen_univ fun m hm ↦
      (hα'.continuous_iteratedFDeriv (by exact_mod_cast h₁ m hm)).continuousOn).2
      (fun m hm ↦ tendstoLocallyUniformlyOn_univ.2 (hconvα m (h₁ m hm))) y (mem_univ y))
    ((hη y).comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually (hD y))
    (hφ.tendsto_atTop.eventually (hF y))

/-- *Taubes's compactness modulo gauge for blown-up large-parameter solutions.* Let
$`(b(n), \sum_j \alpha_{nj} w_j)` be fields on {lean}`V`, the connection forms of class $`C^{k+2}`
and the spinor coefficients of class $`C^{l+1}`, with $`1 \le k` and $`1 \le l \le k + 1`, and let
$`h(n)^2 \cdot r(n) = 1 / 2`. Blow them up by $`h(n)` about $`x(n)`:
$`B_n(z) = h(n) \cdot b(n)(x(n) + h(n) \cdot z)`, $`A_{nj}(z) = \alpha_{nj}(x(n) + h(n) \cdot z)`.
Suppose that

* at each point $`y`, for all large $`n`, the fields solve the large-parameter equations
  $`\sum_k \sum_j (\nabla_{b(n)} \alpha_{nj})(e_k)\, c(e_k)\, w_j = 0`,
  $`F + \star F = (r(n) / 4)\, \omega - q(\sqrt{r(n)} \sum_j \alpha_{nj} w_j) - \eta(n)` at
  $`x n + h n \cdot y`, with blown-up forcing $`h(n)^2 \cdot \eta(n)(x(n) + h(n) \cdot y) \to 0`;
* on every ball about the origin, the derivatives of order at most $`k + 1` of the blown-up
  curvatures $`dB_n` and the iterated covariant derivatives $`\nabla^j_{B_n} A_{nj}` of order at
  most $`l + 1` are bounded uniformly in $`n` and $`j`.

Then along a subsequence the blown-up fields in radial gauge centred at the origin converge on all
of {lean}`V`: the radial connections $`K(dB_n)` with their derivatives of order at most {lean}`k`,
and the transformed sections $`(u_n A_{nj})_j`, $`u_n = \exp(i(K, B_n))`, with their derivatives of
order at most {lean}`l`, locally uniformly. The limit $`(b', \alpha')` is of class $`C^k \times C^l`
and solves the unforced flat limiting equations
$`\sum_k \sum_j (\nabla_{b'} \alpha'_j)(e_k)\, c(e_k)\, w_j = 0`,
$`F + \star F = \omega / 8 - q(\sum_j \alpha'_j w_j) / 2` everywhere. -/
theorem exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale (e : ν → V)
    (w : κ → positiveHalfSpinors o ρ) (ω : ⋀[ℝ]^2 V) {h r : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → κ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V} {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ k + 1) (hr : ∀ n, h n ^ 2 * r n = 1 / 2)
    (hb : ∀ n, ContDiff ℝ (k + 2) (b n)) (hα : ∀ n j, ContDiff ℝ (l + 1) (α n j))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ R, ∃ A, ∀ n, ∀ m ≤ k + 1, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ R, ∃ C, ∀ n j, ∀ m ≤ l + 1, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (α' : V → κ → ℂ),
      ContDiff ℝ k b' ∧ ContDiff ℝ l α' ∧
      (∀ m ≤ k, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (radialConnection 0 fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m b') atTop) ∧
      (∀ m ≤ l, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (fun z j ↦ radialGauge 0 (fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)) z *
          α (φ n) j (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m α') atTop) ∧
      ∀ y, ∑ i, ∑ j, covariantDeriv b' (fun z ↦ α' z j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0 ∧
        (alternatingFormEquiv V 2).symm (-extDeriv b' y) +
            o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b' y)) =
          (8⁻¹ : ℝ) • ω -
            (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α' y j • w j) : ⋀[ℝ]^2 V) := by
  -- The blown-up fields have the regularity of the original ones.
  set B : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ := fun n z ↦ h n • b n (x n + h n • z)
  set A : ℕ → κ → V → ℂ := fun n j z ↦ α n j (x n + h n • z)
  have hdil (n : ℕ) : ContDiff ℝ ⊤ fun z : V ↦ x n + h n • z :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  have hB (n : ℕ) : ContDiff ℝ (k + 2) (B n) :=
    ((hb n).fun_comp ((hdil n).of_le le_top)).const_smul (h n)
  have hA (n : ℕ) (j : κ) : ContDiff ℝ (l + 1) (A n j) :=
    (hα n j).fun_comp ((hdil n).of_le le_top)
  obtain ⟨φ, hφ, b', α', hb', hα', hconv, hconvα⟩ :=
    exists_strictMono_tendstoLocallyUniformly_iteratedFDeriv_radialGauge_mul (0 : V) k l hlk hB hA
      hFb hcov
  exact ⟨φ, hφ, b', α', hb', hα', hconv, hconvα,
    flat_of_tendstoLocallyUniformly_radialGauge_rescale hkl e w ω hφ hr
      (fun n ↦ (hb n).of_le (by norm_cast; omega)) (fun n j ↦ (hα n j).of_le (by norm_cast; omega))
      (hb'.of_le (by exact_mod_cast hk)) (hα'.of_le (by exact_mod_cast hl))
      (fun m hm ↦ hconv m (by omega)) (fun m hm ↦ hconvα m (by omega)) hD hF hη⟩

/-- *Smooth compactness modulo gauge for blown-up large-parameter solutions.* Let
$`(b(n), \sum_j \alpha_{nj} w_j)` be smooth fields on {lean}`V` with $`h(n)^2 \cdot r(n) = 1 / 2`,
blown up by $`h(n)` about $`x(n)`: $`B_n(z) = h(n) \cdot b(n)(x(n) + h(n) \cdot z)`,
$`A_{nj}(z) = \alpha_{nj}(x(n) + h(n) \cdot z)`. Suppose that

* at each point $`y`, for all large $`n`, the fields solve the large-parameter equations
  $`\sum_k \sum_j (\nabla_{b(n)} \alpha_{nj})(e_k)\, c(e_k)\, w_j = 0`,
  $`F + \star F = (r(n) / 4)\, \omega - q(\sqrt{r(n)} \sum_j \alpha_{nj} w_j) - \eta(n)` at
  $`x n + h n \cdot y`, with blown-up forcing $`h(n)^2 \cdot \eta(n)(x(n) + h(n) \cdot y) \to 0`;
* for every order $`m` and on every ball about the origin, the derivatives of order $`m` of the
  blown-up curvatures $`dB_n` and the iterated covariant derivatives $`\nabla^m_{B_n} A_{nj}` are
  bounded uniformly in $`n` and $`j`.

Then along one subsequence the blown-up fields in radial gauge centred at the origin converge on all
of {lean}`V` in every order: the radial connections $`K(dB_n)` and the transformed sections
$`(u_n A_{nj})_j`, $`u_n = \exp(i(K, B_n))`, with their derivatives of every order, locally
uniformly. The limit $`(b', \alpha')` is smooth and solves the unforced flat limiting equations
$`\sum_k \sum_j (\nabla_{b'} \alpha'_j)(e_k)\, c(e_k)\, w_j = 0`,
$`F + \star F = \omega / 8 - q(\sum_j \alpha'_j w_j) / 2` everywhere. -/
theorem exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale (e : ν → V)
    (w : κ → positiveHalfSpinors o ρ) (ω : ⋀[ℝ]^2 V) {h r : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → κ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V}
    (hr : ∀ n, h n ^ 2 * r n = 1 / 2)
    (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) (hα : ∀ n j, ContDiff ℝ (⊤ : ℕ∞) (α n j))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ m R, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ n j, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (α' : V → κ → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) b' ∧ ContDiff ℝ (⊤ : ℕ∞) α' ∧
      (∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (radialConnection 0 fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m b') atTop) ∧
      (∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (fun z j ↦ radialGauge 0 (fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)) z *
          α (φ n) j (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m α') atTop) ∧
      ∀ y, ∑ i, ∑ j, covariantDeriv b' (fun z ↦ α' z j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0 ∧
        (alternatingFormEquiv V 2).symm (-extDeriv b' y) +
            o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b' y)) =
          (8⁻¹ : ℝ) • ω -
            (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α' y j • w j) : ⋀[ℝ]^2 V) := by
  -- The blown-up fields are smooth.
  have hdil (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) fun z : V ↦ x n + h n • z :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  obtain ⟨φ, hφ, b', α', hb'', hα'', hconv, hconvα⟩ :=
    exists_strictMono_contDiff_tendstoLocallyUniformly_iteratedFDeriv_radialGauge_mul (0 : V)
      (fun n ↦ ((hb n).comp (hdil n)).const_smul (h n)) (fun n j ↦ (hα n j).comp (hdil n)) hFb
      hcov
  exact ⟨φ, hφ, b', α', hb'', hα'', hconv, hconvα,
    flat_of_tendstoLocallyUniformly_radialGauge_rescale hkl e w ω hφ hr
      (fun n ↦ contDiff_infty.1 (hb n) 2) (fun n j ↦ contDiff_infty.1 (hα n j) 1)
      (contDiff_infty.1 hb'' 1) (contDiff_infty.1 hα'' 1) (fun m _ ↦ hconv m)
      (fun m _ ↦ hconvα m) hD hF hη⟩

omit [Fact (finrank ℝ V = 4)] in
/-- *Taubes's coarse bounds in a limit of blown-up coefficients.* Let unit gauges $`u(n)` times the
coefficients $`(\alpha(\varphi(n)), \beta(\varphi(n)))`, blown up by $`h(\varphi(n))` about
$`x(\varphi(n))`, converge locally uniformly to {lean}`α'` along indices $`\varphi n \to \infty`.
Then the moduli of the blown-up coefficients converge to those of {lean}`α'`. If moreover the coarse
bounds $`|\alpha(n)|^2 \le 1 + K / r(n)` and $`|\beta(n)|^2 \le K / r(n)` hold at the blown-up
points for all large $`n`, with $`r n \to \infty`, then the second component of {lean}`α'` vanishes
and $`|\alpha' 0| \le 1`. -/
theorem tendsto_norm_and_apply_one_eq_zero_and_norm_apply_zero_le_one_of_tendstoLocallyUniformly
    {h r : ℕ → ℝ} {x : ℕ → V} {α β u : ℕ → V → ℂ} {φ : ℕ → ℕ} {α' : V → Fin 2 → ℂ} {K : ℝ}
    (hr : Tendsto r atTop atTop) (hφ : Tendsto φ atTop atTop) (hu : ∀ n z, ‖u n z‖ = 1)
    (hconv : TendstoLocallyUniformly
      (fun n z j ↦ u n z * ![α (φ n), β (φ n)] j (x (φ n) + h (φ n) • z)) α' atTop)
    (hα₁ : ∀ y, ∀ᶠ n in atTop, ‖α n (x n + h n • y)‖ ^ 2 ≤ 1 + K / r n)
    (hβ₁ : ∀ y, ∀ᶠ n in atTop, ‖β n (x n + h n • y)‖ ^ 2 ≤ K / r n) :
    (∀ j z, Tendsto (fun n ↦ ‖![α (φ n), β (φ n)] j (x (φ n) + h (φ n) • z)‖) atTop
        (𝓝 ‖α' z j‖)) ∧ (∀ z, α' z 1 = 0) ∧ ∀ z, ‖α' z 0‖ ≤ 1 := by
  -- The gauges are unitary, so the moduli of the blown-up components converge.
  have hnorm (j : Fin 2) (z : V) : Tendsto (fun n ↦
      ‖![α (φ n), β (φ n)] j (x (φ n) + h (φ n) • z)‖) atTop (𝓝 ‖α' z j‖) := by
    have := (((continuous_apply j).tendsto _).comp (hconv.tendsto_at z)).norm
    simpa [norm_mul, hu] using this
  -- The coarse bounds make the second component of the limit vanish and give `|α' 0| ≤ 1`.
  have hKr : Tendsto (fun n ↦ K / r (φ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hr.comp hφ)
  refine ⟨hnorm, fun z ↦ ?_, fun z ↦ ?_⟩
  · have := le_of_tendsto_of_tendsto ((hnorm 1 z).pow 2) hKr
      ((hφ.eventually (hβ₁ z)).mono fun n hn ↦ by simpa using hn)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  · exact (sq_le_one_iff₀ (norm_nonneg _)).1 <|
      le_of_tendsto_of_tendsto ((hnorm 0 z).pow 2) (by simpa using tendsto_const_nhds.add hKr)
        ((hφ.eventually (hα₁ z)).mono fun n hn ↦ by simpa using hn)

end TauCeti.SeibergWitten
