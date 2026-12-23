/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CurvatureComparison
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Limit
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.FlatChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Wedge
import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of large-parameter solutions losing the mass of their cutoff currents

Consider solutions of the large-parameter Seiberg–Witten equations at parameters $`r_k \to \infty`,
written in a flat chart $`E` of dimension four with an orthogonal complex structure $`J`, a
positively oriented unitary frame $`e` and Kähler form $`\omega`. The normalized spinor is
$`\alpha_k u_0 + \beta_k` with $`u_0` a unit canonical spinor, the connection is $`a_k = i b_k`, and
the real curvature $`i F_{a_k} = -d b_k` satisfies

$`i F_a + \star i F_a = (r / 4) \omega - q(\sqrt{r} (\alpha u_0 + \beta)) - \eta`.

The cutoff currents $`\Theta_k = i F_{a_k} + d(\chi(|\alpha_k|^2) \tau_k)`
({name}`TauCeti.SeibergWitten.cutoffCurrent`) converge to the current of the limiting curve. This
file shows that when their mass $`\int_K |\Theta_k|` tends to $`0` on every compact set $`K`, the
zero sets of the $`\alpha_k` have no limit points.

* *The defect energy is controlled by the curvature.* The curvature equation bounds the defect
  density $`\delta = (r / 4) |1 - |\alpha|^2 - |\beta|^2|` by the Kähler component of $`i F_a`,
  $`\delta \le \langle \omega, i F_a \rangle + K / 2 + \sqrt{2} \|\eta\| / 2`
  ({name}`TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_inner_add`), and
  $`\langle \omega, i F_a \rangle \operatorname{vol} = i F_a \wedge \omega`. So for a test function
  $`\psi \ge 0`,
  $`\int \psi \delta \le \int i F_a \wedge \psi \omega + (K / 2 + \sqrt{2} N / 2) \int \psi`
  ({forward}`TauCeti.SeibergWitten.integral_defectMeasure_le_integral_wedge_add`).
* *Loss of mass bounds the limit defect measure.* The curvature current $`i F_a` and the cutoff
  current $`\Theta` have the same limits against test forms
  ({name}`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_wedge_iff`), and
  $`\int \Theta_k \wedge \psi \omega \to 0` when the mass of $`\Theta_k` tends to $`0`. Hence every
  vague limit $`\nu` of the defect measures satisfies
  $`\int \psi \, d\nu \le (K / 2 + \sqrt{2} N / 2) \int \psi \, d\mu`
  ({forward}`TauCeti.SeibergWitten.integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent`),
  and testing with bump functions gives the quartic upper density $`\nu (B_s(y)) \le M s^4`
  ({forward}`TauCeti.SeibergWitten.exists_forall_measure_closedBall_le_ofReal_mul_pow_four`).
* *The limit of the zero sets is empty.* Taubes's monotonicity inequality gives the limit defect
  measure quadratic lower density $`\nu (B_s(y)) \ge c s^2` at the points $`y` of the Kuratowski
  limit $`Z_0` of the zero sets (in the namespace TauCeti.SeibergWitten,
  {name (full := TauCeti.SeibergWitten.exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall)}`exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`).
  For small $`s` this contradicts the quartic upper bound, so $`Z_0 = \emptyset`
  ({forward}`TauCeti.SeibergWitten.eq_empty_of_isKuratowskiLimit_of_tendsto_setIntegral_norm_cutoffCurrent`).

This reaches the conclusion of
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Limit")}`TauCeti.SeibergWitten.eq_empty_of_tendsto_setIntegral_norm`
without its hypothesis that the limit zero charges are positive on pseudoholomorphic discs; the
inputs are instead the curvature equation and Taubes's coarse bounds and monotonicity inequality. On
a closed symplectic four-manifold the mass of the cutoff current exceeds its area
$`2\pi \langle c_1(E) \cup [\omega], [X]\rangle` by $`O(r^{-1/2})`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.CutoffArea")}`TauCeti.SeibergWitten.integral_norm_le_integral_inner_kahlerForm_add_div`),
so the mass tends to $`0` for a label of area zero, such as a torsion label.

## Main results

* {forward}`TauCeti.SeibergWitten.integral_defectMeasure_le_integral_wedge_add`: the defect energy
  against a test function is bounded by the pairing of the curvature with $`\psi \omega`.
* {forward}`TauCeti.SeibergWitten.integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent`:
  a limit of defect measures is bounded by a multiple of Lebesgue measure when the cutoff currents
  lose their mass.
* {forward}`TauCeti.SeibergWitten.exists_forall_measure_closedBall_le_ofReal_mul_pow_four`: such a
  limit has quartic upper density.
* {forward}`TauCeti.SeibergWitten.eq_empty_of_isKuratowskiLimit_of_tendsto_setIntegral_norm_cutoffCurrent`:
  the limit of the zero sets is then empty.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 3 and 5.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra ContinuousAlternatingMap Filter Module Metric MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal Topology CompactlySupported

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 4)]
  [MeasurableSpace E] [BorelSpace E]
  {Q : QuadraticForm ℝ E} {o : Orientation ℝ E (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ E} {J : AlmostComplexStructure E}
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ E) (he : e.toBasis.orientation = o)

attribute [local instance] finiteDimensional_of_finrank_four

omit [MeasurableSpace E] [BorelSpace E] in
include h₀ h₂₃ hQ he in
/-- Pointwise form of {forward}`integral_defectMeasure_le_integral_wedge_add`. -/
private theorem mul_div_mul_abs_le_wedge_add {G : E [⋀^Fin 2]→L[ℝ] ℝ}
    {u₀ β : positiveHalfSpinors o ρ} {a : ℂ} {η : ⋀[ℝ]^2 E} {r K N s : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    (hu₀1 : ‖u₀‖ = 1) (hβ : cliffordProjection o ρ J.kahlerForm β = 0)
    (hφβ : ‖a‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r) (hη : ‖η‖ ≤ N)
    (hG : (alternatingFormEquiv E 2).symm G + o.hodgeStar hkl ((alternatingFormEquiv E 2).symm G) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (a • u₀ + β)) : ⋀[ℝ]^2 E) - η) :
    r / 4 * |1 - ‖a‖ ^ 2 - ‖β‖ ^ 2| * s ≤
      wedge G (s • alternatingFormEquiv E 2 J.kahlerForm) e.toBasis +
        (K / 2 + √2 * N / 2) * s := by
  have hnorm : ‖a • u₀‖ = ‖a‖ := by rw [norm_smul, hu₀1, mul_one]
  have h := div_mul_abs_one_sub_sub_le_apply_add_apply_add h₀ h₂₃ hQ hkl he hr hK
    (by rw [map_smul, hu₀]) hβ (by rwa [hnorm]) hG
  rw [hnorm] at h
  -- `G ∧ s ω = s ⟪ω, G⟫ vol`, and `⟪ω, G⟫ = G(e₀, e₁) + G(e₂, e₃)`. The index cast along
  -- `2 + 2 = 4` is the identity.
  have hv : (⇑e.toBasis ∘ Fin.cast (Nat.add_comm 2 2)) = ⇑e ∘ finCongr (hkl.trans Fact.out) := by
    funext i
    simp [OrthonormalBasis.coe_toBasis]
  rw [wedge_smul_right, smul_apply, wedge_comm, hv,
    AlmostComplexStructure.wedge_alternatingFormEquiv_kahlerForm_apply h₀ h₂₃ hkl,
    AlmostComplexStructure.inner_kahlerForm_alternatingFormEquiv_symm h₀ h₂₃,
    show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul, smul_eq_mul]
  have : √2 * ‖η‖ / 2 ≤ √2 * N / 2 := by gcongr
  nlinarith

include h₀ h₂₃ hQ he in
/-- *The defect energy against a test function is bounded by the Kähler component of the curvature.*
Let $`\psi \ge 0` be a continuous, compactly supported function, {lean}`u₀` a unit canonical spinor,
and let {lean}`G` be a continuous two-form field such that on the support of {lean}`ψ` the curvature
equation $`G + \star G = (r / 4) \omega - q(\sqrt{r} (\alpha u_0 + \beta)) - \eta` holds, with
{lean}`β` in the complement of the canonical line, $`|\alpha|^2 + |\beta|^2 \le 1 + K / r` and
$`\|\eta\| \le N`, where $`r > 0` and $`K \ge 0`. Then for every measure {lean}`μ` that is finite on
compact sets, the defect measure $`(r / 4) |1 - |\alpha|^2 - |\beta|^2| \mu` satisfies

$`\int \psi \, d((r / 4) |1 - |\alpha|^2 - |\beta|^2| \mu) \le \int G \wedge \psi \omega \, d\mu + (K / 2 + \sqrt{2} N / 2) \int \psi \, d\mu`,

with the four-form $`G \land \psi \omega` evaluated on the frame {lean}`e`. -/
theorem integral_defectMeasure_le_integral_wedge_add {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {ψ : E → ℝ} {G : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    {u₀ : positiveHalfSpinors o ρ} {α : E → ℂ} {β : E → positiveHalfSpinors o ρ}
    {η : E → ⋀[ℝ]^2 E} {r K N : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : 0 ≤ ψ) (hα : Continuous α) (hβc : Continuous β)
    (hGc : Continuous G) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hβ : ∀ x ∈ tsupport ψ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hφβ : ∀ x ∈ tsupport ψ, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + K / r)
    (hη : ∀ x ∈ tsupport ψ, ‖η x‖ ≤ N)
    (hG : ∀ x ∈ tsupport ψ, (alternatingFormEquiv E 2).symm (G x) +
      o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (G x)) = (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α x • u₀ + β x)) : ⋀[ℝ]^2 E) - η x) :
    ∫ x, ψ x ∂defectMeasure μ r α β ≤
      ∫ x, wedge (G x) (ψ x • alternatingFormEquiv E 2 J.kahlerForm) e.toBasis ∂μ +
        (K / 2 + √2 * N / 2) * ∫ x, ψ x ∂μ := by
  rw [defectMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hδ (x : E) : (ENNReal.ofReal (r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|)).toReal =
      r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| := ENNReal.toReal_ofReal (by positivity)
  have hδc : Continuous fun x ↦ r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| := by fun_prop
  simp_rw [hδ, smul_eq_mul]
  have hw : Integrable (fun x ↦
      wedge (G x) (ψ x • alternatingFormEquiv E 2 J.kahlerForm) e.toBasis) μ :=
    integrable_wedge_apply _ hGc (hψ.smul continuous_const) hψc.smul_right
  have hcψ : Integrable (fun x ↦ (K / 2 + √2 * N / 2) * ψ x) μ :=
    (continuous_const.mul hψ).integrable_of_hasCompactSupport hψc.mul_left
  rw [← integral_const_mul, ← integral_add hw hcψ]
  refine integral_mono ((hδc.mul hψ).integrable_of_hasCompactSupport hψc.mul_left)
    (hw.add hcψ) fun x ↦ ?_
  by_cases hx : x ∈ tsupport ψ
  · exact mul_div_mul_abs_le_wedge_add h₀ h₂₃ hQ hkl he hr hK (hψ0 x) hu₀ hu₀1 (hβ x hx)
      (hφβ x hx) (hη x hx) (hG x hx)
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul, wedge_zero_right, zero_apply,
      mul_zero, add_zero, le_refl]

include h₀ h₂₃ hQ he in
/-- *A limit of defect measures is bounded by Lebesgue measure when the cutoff currents lose their
mass.* Let $`(a_i, \alpha_i, \beta_i)`, $`a_i = i b_i`, be fields along a nontrivial filter
{lean}`l` at parameters $`r_i \to \infty` with a fixed unit canonical spinor {lean}`u₀`, and let
{lean}`S` be a compact set on which eventually

* the curvature equation
  $`i F_{a_i} + \star i F_{a_i} = (r_i / 4) \omega - q(\sqrt{r_i} (\alpha_i u_0 + \beta_i)) - \eta_i`
  holds, with $`i F_{a_i} = -d b_i`, $`\beta_i` in the complement of the canonical line and
  $`\|\eta_i\| \le N`;
* $`|\alpha_i|^2 + |\beta_i|^2 \le 1 + K / r_i`, and the coarse bounds of
  {name}`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero` hold
  with a constant {lean}`C`.

Suppose the mass $`\int_S |\Theta_i|` of the cutoff currents tends to $`0`. If $`\psi \ge 0` is a
$`C^2` function supported in {lean}`S` along which the defect measures
$`(r_i / 4) |1 - |\alpha_i|^2 - |\beta_i|^2| \mu` converge to $`\int \psi \, d\nu`, then

$`\int \psi \, d\nu \le (K / 2 + \sqrt{2} N / 2) \int \psi \, d\mu`,

where $`\mu` is the Lebesgue measure of the frame {lean}`e`. -/
theorem integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent {ι : Type*}
    {l : Filter ι} [l.NeBot] {χ : ℝ → ℝ} {c C K N : ℝ} {S : Set E} {ψ : E → ℝ}
    {ν : Measure E} {u₀ : positiveHalfSpinors o ρ} {α : ι → E → ℂ}
    {β : ι → E → positiveHalfSpinors o ρ} {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {η : ι → E → ⋀[ℝ]^2 E} {r : ι → ℝ} (hr : Tendsto r l atTop) (hK : 0 ≤ K) (hc : 0 < c)
    (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (hχ : ContDiff ℝ 1 χ) (hS : IsCompact S)
    (hψ : ContDiff ℝ 2 ψ) (hψS : tsupport ψ ⊆ S) (hψ0 : 0 ≤ ψ)
    (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hα : ∀ᶠ i in l, ContDiff ℝ 2 (α i)) (hb : ∀ᶠ i in l, ContDiff ℝ 1 (b i))
    (hβc : ∀ᶠ i in l, Continuous (β i))
    (hβ : ∀ᶠ i in l, ∀ x ∈ S, cliffordProjection o ρ J.kahlerForm (β i x) = 0)
    (hF : ∀ᶠ i in l, ∀ x ∈ S, (alternatingFormEquiv E 2).symm (-extDeriv (b i) x) +
      o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (-extDeriv (b i) x)) =
        (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r i) : ℝ) : ℂ) • (α i x • u₀ + β i x)) : ⋀[ℝ]^2 E) - η i x)
    (hη : ∀ᶠ i in l, ∀ x ∈ S, ‖η i x‖ ≤ N)
    (hφβ : ∀ᶠ i in l, ∀ x ∈ S, ‖α i x‖ ^ 2 + ‖β i x‖ ^ 2 ≤ 1 + K / r i)
    (hL1 : ∀ᶠ i in l,
      r i * ∫ x in S, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.toBasis.addHaar ≤ C)
    (hβK : ∀ᶠ i in l, ∀ x ∈ S,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ S,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l,
      √(∫ x in S, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) ≤
        C / √(r i) * (√(∫ x in S, ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) + 1))
    (hΘ : Tendsto (fun i ↦ ∫ x in S, ‖cutoffCurrent χ (b i) (α i) x‖ ∂e.toBasis.addHaar) l
      (𝓝 0))
    (hν : Tendsto (fun i ↦ ∫ x, ψ x ∂defectMeasure e.toBasis.addHaar (r i) (α i) (β i)) l
      (𝓝 (∫ x, ψ x ∂ν))) :
    ∫ x, ψ x ∂ν ≤ (K / 2 + √2 * N / 2) * ∫ x, ψ x ∂e.toBasis.addHaar := by
  set μ := e.toBasis.addHaar
  set ζ : E → E [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ ψ x • alternatingFormEquiv E 2 J.kahlerForm
  have hζ : ContDiff ℝ 2 ζ := hψ.smul contDiff_const
  have hζS : tsupport ζ ⊆ S := (tsupport_smul_subset_left _ _).trans hψS
  have hψc : HasCompactSupport ψ := hS.of_isClosed_subset (isClosed_tsupport ψ) hψS
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := eventually_of_mem (Iio_mem_nhds hc) hχc
  -- `Θ` pairs with `ζ` to `o(1)` since its mass on `S` tends to `0`.
  have hmass := tendsto_integral_wedge_apply_nhds_zero e.toBasis hS hζ.continuous.continuousOn
    (fun x hx ↦ by simp [ζ, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψS h)])
    (by
      filter_upwards [hα, hb] with i hαi hbi
      exact (contDiff_cutoffCurrent (m := 0) (n := 1) hαi hbi hχ hχ₀
        (by norm_num)).continuous.continuousOn.integrableOn_compact hS) hΘ
  -- Hence so does the curvature `i F_a = -d b`, by the comparison of the two currents.
  have hF0 := (tendsto_integral_cutoffCurrent_wedge_iff J e.toBasis (T := 0) hc hχc hχ₁ hχ hα hb
    hζ hS hζS hr (by
      filter_upwards [hα, hβc] with i hαi hβi
      exact (by fun_prop : Continuous fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2).continuousOn
        |>.integrableOn_compact hS) hL1 hβK hgrad hDbar).1 hmass
  have hfin : ∀ᶠ i in l, ∫ x, ψ x ∂defectMeasure μ (r i) (α i) (β i) ≤
      ∫ x, wedge (-extDeriv (b i) x) (ζ x) e.toBasis ∂μ + (K / 2 + √2 * N / 2) * ∫ x, ψ x ∂μ := by
    filter_upwards [hα, hb, hβc, hβ, hF, hη, hφβ, hr.eventually_gt_atTop 0]
      with i hαi hbi hβci hβi hFi hηi hφβi hri
    exact integral_defectMeasure_le_integral_wedge_add (μ := μ)
      (G := fun x ↦ -extDeriv (b i) x) h₀ h₂₃ hQ hkl he hri hK hψ.continuous hψc hψ0
      hαi.continuous hβci (contDiff_extDeriv (r := 0) hbi (by norm_num)).continuous.neg hu₀ hu₀1
      (fun x hx ↦ hβi x (hψS hx)) (fun x hx ↦ hφβi x (hψS hx)) (fun x hx ↦ hηi x (hψS hx))
      (fun x hx ↦ hFi x (hψS hx))
  exact le_of_tendsto_of_tendsto hν
    (by simpa using hF0.add_const ((K / 2 + √2 * N / 2) * ∫ x, ψ x ∂μ)) hfin

include h₀ h₂₃ hQ he in
/-- *Limits of defect measures losing the mass of their cutoff currents have quartic upper density.*
Let $`(a_i, \alpha_i, \beta_i)`, $`a_i = i b_i`, be fields along a nontrivial filter {lean}`l` at
parameters $`r_i \to \infty` with a fixed unit canonical spinor {lean}`u₀`. Suppose that, locally
uniformly, eventually

* near every point the curvature equation
  $`i F_{a_i} + \star i F_{a_i} = (r_i / 4) \omega - q(\sqrt{r_i} (\alpha_i u_0 + \beta_i)) - \eta_i`,
  $`i F_{a_i} = -d b_i`, holds, with $`\beta_i` in the complement of the canonical line;
* the forcing $`\eta_i` is bounded, the $`L^1` defect bound
  $`r_i \int_K |1 - |\alpha_i|^2 - |\beta_i|^2| \le C` and the $`L^2` bound on
  $`\bar{\partial}_{a_i} \alpha_i` of
  {name}`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero` hold on
  every compact set $`K`, and
* near every point Taubes's coarse bounds $`|\alpha|^2 \le 1 + C / r`,
  $`|\beta|^2 \le (C / r) w_+ + C / r^2` and $`|\nabla_a \alpha|^2 \le C r w_+ + C` hold, with
  $`w_+ = \max(1 - |\alpha|^2, 0)`.

If the mass $`\int_K |\Theta_i|` of the cutoff currents tends to $`0` on every compact set $`K`,
then every vague limit {lean}`ν` of the defect measures
$`(r_i / 4) |1 - |\alpha_i|^2 - |\beta_i|^2| \mu` satisfies $`\nu (B_s(y)) \le M s^4` for all small
radii $`s`, with $`M` depending on {lean}`y`. -/
theorem exists_forall_measure_closedBall_le_ofReal_mul_pow_four {ι : Type*} {l : Filter ι}
    [l.NeBot] {χ : ℝ → ℝ} {c : ℝ} {ν : Measure E} [IsLocallyFiniteMeasure ν]
    {u₀ : positiveHalfSpinors o ρ} {α : ι → E → ℂ} {β : ι → E → positiveHalfSpinors o ρ}
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {η : ι → E → ⋀[ℝ]^2 E} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (hc : 0 < c) (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hχ : ContDiff ℝ 1 χ) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hα : ∀ᶠ i in l, ContDiff ℝ 2 (α i)) (hb : ∀ᶠ i in l, ContDiff ℝ 1 (b i))
    (hβc : ∀ᶠ i in l, Continuous (β i))
    (hF : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U,
      cliffordProjection o ρ J.kahlerForm (β i y) = 0 ∧
      (alternatingFormEquiv E 2).symm (-extDeriv (b i) y) +
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (-extDeriv (b i) y)) =
          (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
            (((√(r i) : ℝ) : ℂ) • (α i y • u₀ + β i y)) : ⋀[ℝ]^2 E) - η i y)
    (hη : ∀ K, IsCompact K → ∃ N, ∀ᶠ i in l, ∀ x ∈ K, ‖η i x‖ ≤ N)
    (hL1 : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in l,
      r i * ∫ x in K, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.toBasis.addHaar ≤ C)
    (hcoarse : ∀ x, ∃ U ∈ 𝓝 x, ∃ C, ∀ᶠ i in l, ∀ y ∈ U, ‖α i y‖ ^ 2 ≤ 1 + C / r i ∧
      ‖β i y‖ ^ 2 ≤ C / r i * max (1 - ‖α i y‖ ^ 2) 0 + C / r i ^ 2 ∧
      ‖covariantDeriv (b i) (α i) y‖ ^ 2 ≤ C * r i * max (1 - ‖α i y‖ ^ 2) 0 + C)
    (hDbar : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in l,
      √(∫ x in K, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) ≤
        C / √(r i) * (√(∫ x in K, ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) + 1))
    (hΘ : ∀ K, IsCompact K →
      Tendsto (fun i ↦ ∫ x in K, ‖cutoffCurrent χ (b i) (α i) x‖ ∂e.toBasis.addHaar) l (𝓝 0))
    (hν : ∀ f : C_c(E, ℝ), Tendsto
      (fun i ↦ ∫ x, f x ∂defectMeasure e.toBasis.addHaar (r i) (α i) (β i)) l
        (𝓝 (∫ x, f x ∂ν))) (y : E) :
    ∃ M, ∃ s₁ > 0, ∀ s, 0 < s → s ≤ s₁ → ν (closedBall y s) ≤ ENNReal.ofReal (M * s ^ 4) := by
  set μ := e.toBasis.addHaar
  obtain ⟨U, hU, C, hev⟩ := hcoarse y
  obtain ⟨V, hV, hevF⟩ := hF y
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hV)
  set S := closedBall y (ε / 2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSUV : S ⊆ U ∩ V := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hSU : S ⊆ U := hSUV.trans inter_subset_left
  obtain ⟨N, hN⟩ := hη S hS
  obtain ⟨C₁, hC₁⟩ := hL1 S hS
  obtain ⟨C₂, hC₂⟩ := hDbar S hS
  set C' := max (max (max C C₁) C₂) 0
  have hCC : C ≤ C' := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hC₁C : C₁ ≤ C' := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hC₂C : C₂ ≤ C' := le_max_of_le_left (le_max_right _ _)
  have hC' : 0 ≤ C' := le_max_right _ _
  set M₀ := 3 * C' / 2 + √2 * max N 0 / 2
  have hM₀ : 0 ≤ M₀ := by positivity
  refine ⟨M₀ * 2 ^ 4 * μ.real (closedBall 0 1), ε / 4, by positivity, fun s hs hsε ↦ ?_⟩
  let f : ContDiffBump y := ⟨s, 2 * s, hs, by linarith⟩
  have hfS : tsupport f ⊆ S := by
    rw [f.tsupport_eq]
    exact closedBall_subset_closedBall (by simp only [f]; linarith)
  have hf := integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent h₀ h₂₃ hQ hkl he
    (ν := ν) (K := 3 * C') (N := max N 0) (C := C') hr (by positivity) hc hχc hχ₁ hχ hS
    f.contDiff hfS (fun x ↦ f.nonneg) hu₀ hu₀1 hα hb hβc
    (hevF.mono fun i hi x hx ↦ (hi x (hSUV hx).2).1)
    (hevF.mono fun i hi x hx ↦ (hi x (hSUV hx).2).2)
    (hN.mono fun i hi x hx ↦ (hi x hx).trans (le_max_left _ _))
    (by
      filter_upwards [hev, hr.eventually_ge_atTop 1] with i hi hri x hx
      exact add_le_one_add_three_mul_div (sq_nonneg _) hri hCC hC' (hi x (hSU hx)).1
        (hi x (hSU hx)).2.1)
    (hC₁.mono fun i hi ↦ hi.trans hC₁C)
    (by
      filter_upwards [hev, hr.eventually_gt_atTop 0] with i hi hri x hx
      exact (hi x (hSU hx)).2.1.trans (by gcongr))
    (by
      filter_upwards [hev, hr.eventually_gt_atTop 0] with i hi hri x hx
      exact (hi x (hSU hx)).2.2.trans (by gcongr))
    (by
      filter_upwards [hC₂] with i hi
      exact hi.trans (by gcongr))
    (hΘ S hS) (hν ⟨⟨f, f.continuous⟩, f.hasCompactSupport⟩)
  refine (f.measure_closedBall_le_ofReal_of_integral_le hM₀ hf).trans_eq ?_
  rw [Fact.out (p := finrank ℝ E = 4)]
  congr 1
  simp only [f]
  ring

include h₀ h₂₃ hQ he in
/-- *A limit of large-parameter solutions losing the mass of its cutoff currents has no zeros.* Let
$`(a_k, \alpha_k, \beta_k)`, $`a_k = i b_k`, be fields in a flat chart {lean}`E` of dimension four
at parameters $`r_k \to \infty`, with a fixed unit canonical spinor {lean}`u₀`, satisfying near
every point, eventually, the curvature equation
$`i F_{a_k} + \star i F_{a_k} = (r_k / 4) \omega - q(\sqrt{r_k} (\alpha_k u_0 + \beta_k)) - \eta_k`,
$`i F_{a_k} = -d b_k`, with $`\beta_k` in the complement of the canonical line, and let the zero
sets of the $`\alpha_k` converge to {lean}`Z₀` in the sense of Kuratowski. Suppose that

* the hypotheses of
  {name}`TauCeti.SeibergWitten.exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`
  hold: the defect measures of compact sets are bounded, and near every point Taubes's coarse bounds
  and his monotonicity inequality at the zeros of $`\alpha_k` hold eventually;
* on every compact set the forcing $`\eta_k` is eventually bounded and the $`L^2` bound
  $`\|\bar{\partial}_{a_k} \alpha_k\|_2 \le C r_k^{-1/2} (\|\nabla_{a_k} \alpha_k\|_2 + 1)` holds
  eventually.

If the mass $`\int_K |\Theta_k|` of the cutoff currents tends to $`0` on every compact set $`K`,
then {lean}`Z₀` is empty. Indeed, a vague limit $`\nu` of a subsequence of the defect measures has
quadratic lower density $`\nu (B_s(y)) \ge c s^2` at the points $`y` of {lean}`Z₀` (in the namespace
TauCeti.SeibergWitten,
{name}`exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`), while the loss
of mass gives the quartic upper bound $`\nu (B_s(y)) \le M s^4`
({name}`TauCeti.SeibergWitten.exists_forall_measure_closedBall_le_ofReal_mul_pow_four`). Unlike
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Limit")}`TauCeti.SeibergWitten.eq_empty_of_tendsto_setIntegral_norm`,
no positivity of the limit zero charges of pseudoholomorphic discs is assumed. -/
theorem eq_empty_of_isKuratowskiLimit_of_tendsto_setIntegral_norm_cutoffCurrent {χ : ℝ → ℝ}
    {c : ℝ} {u₀ : positiveHalfSpinors o ρ} {α : ℕ → E → ℂ} {β : ℕ → E → positiveHalfSpinors o ρ}
    {b : ℕ → E → E [⋀^Fin 1]→L[ℝ] ℝ} {η : ℕ → E → ⋀[ℝ]^2 E} {r : ℕ → ℝ} {Z₀ : Set E}
    (hr : Tendsto r atTop atTop) (hc : 0 < c) (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hχ : ContDiff ℝ 1 χ) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hα : ∀ᶠ k in atTop, ContDiff ℝ 2 (α k)) (hb : ∀ᶠ k in atTop, ContDiff ℝ 1 (b k))
    (hβc : ∀ᶠ k in atTop, Continuous (β k))
    (hF : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ U,
      cliffordProjection o ρ J.kahlerForm (β k y) = 0 ∧
      (alternatingFormEquiv E 2).symm (-extDeriv (b k) y) +
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (-extDeriv (b k) y)) =
          (r k / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
            (((√(r k) : ℝ) : ℂ) • (α k y • u₀ + β k y)) : ⋀[ℝ]^2 E) - η k y)
    (hη : ∀ K, IsCompact K → ∃ N, ∀ᶠ k in atTop, ∀ x ∈ K, ‖η k x‖ ≤ N)
    (hZ : IsKuratowskiLimit atTop (fun k ↦ α k ⁻¹' {0}) Z₀)
    (hmass : ∀ K, IsCompact K →
      ⨆ k, defectMeasure e.toBasis.addHaar (r k) (α k) (β k) K ≠ ∞)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∃ C C' C₁ K c₀ σ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 ≤ C₁ ∧ 0 ≤ K ∧
      0 < c₀ ∧ 0 < σ₀ ∧ ∀ᶠ k in atTop,
        (∀ y ∈ U, ‖α k y‖ ^ 2 ≤ 1 + C / r k ∧
          ‖β k y‖ ^ 2 ≤ C / r k * max (1 - ‖α k y‖ ^ 2) 0 + C / r k ^ 2 ∧
          ‖covariantDeriv (b k) (α k) y‖ ^ 2 ≤ C * r k * max (1 - ‖α k y‖ ^ 2) 0 + C) ∧
        ∀ y ∈ α k ⁻¹' {0} ∩ U, ∀ᵐ σ, σ ∈ Ioo (c₀ / √(r k)) σ₀ →
          (defectMeasure e.toBasis.addHaar (r k) (α k) (β k) (closedBall y σ)).toReal ≤
            σ / 2 * (1 + C' * σ) * (1 + C₁ / √(r k)) * deriv (fun σ ↦
              (defectMeasure e.toBasis.addHaar (r k) (α k) (β k) (closedBall y σ)).toReal) σ +
                K * σ ^ 4)
    (hDbar : ∀ K, IsCompact K → ∃ C, ∀ᶠ k in atTop,
      √(∫ x in K, ‖covariantDBar J (b k) (α k) x‖ ^ 2 ∂e.toBasis.addHaar) ≤
        C / √(r k) * (√(∫ x in K, ‖covariantDeriv (b k) (α k) x‖ ^ 2 ∂e.toBasis.addHaar) + 1))
    (hΘ : ∀ K, IsCompact K →
      Tendsto (fun k ↦ ∫ x in K, ‖cutoffCurrent χ (b k) (α k) x‖ ∂e.toBasis.addHaar) atTop
        (𝓝 0)) :
    Z₀ = ∅ := by
  obtain ⟨φ, hφ, ν, hν, hlim, hlow, -⟩ :=
    exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall
      (Fact.out (p := finrank ℝ E = 4)) (b := b) hr hZ hmass fun x ↦ by
        obtain ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀, hev⟩ := hlocal x
        exact ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀, (hev.and hα).mono
          fun k hk ↦ ⟨fun y hy ↦ ⟨(hk.2.differentiable (by norm_num)).differentiableAt,
            hk.1.1 y hy⟩, hk.1.2⟩⟩
  have hφt := hφ.tendsto_atTop
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  -- The quartic upper bound along the subsequence, from the loss of mass.
  obtain ⟨M, s₁, hs₁, hup⟩ := exists_forall_measure_closedBall_le_ofReal_mul_pow_four h₀ h₂₃ hQ hkl
    he (l := atTop) (ν := ν) (α := fun k ↦ α (φ k)) (β := fun k ↦ β (φ k))
    (b := fun k ↦ b (φ k)) (η := fun k ↦ η (φ k)) (r := fun k ↦ r (φ k)) (hr.comp hφt) hc hχc
    hχ₁ hχ hu₀ hu₀1 (hφt.eventually hα) (hφt.eventually hb) (hφt.eventually hβc)
    (fun x ↦ (hF x).imp fun _ ⟨hU, hev⟩ ↦ ⟨hU, hφt.eventually hev⟩)
    (fun K hK ↦ (hη K hK).imp fun _ hN ↦ hφt.eventually hN)
    (fun K hK ↦ ⟨_, hφt.eventually <| (hr.eventually_ge_atTop 0).and (hα.and hβc) |>.mono
      fun k hk ↦ mul_setIntegral_abs_le_four_mul_toReal hk.1 (hmass K hK) (le_iSup (fun k ↦
        defectMeasure e.toBasis.addHaar (r k) (α k) (β k) K) k)
        (Continuous.aestronglyMeasurable (by
          have := hk.2.1.continuous
          have := hk.2.2
          fun_prop))⟩)
    (fun x ↦ by
      obtain ⟨U, hU, C, _, _, _, _, _, _, _, _, _, _, _, hev⟩ := hlocal x
      exact ⟨U, hU, C, hφt.eventually (hev.mono fun _ hk ↦ hk.1)⟩)
    (fun K hK ↦ (hDbar K hK).imp fun _ hC ↦ hφt.eventually hC) (fun K hK ↦ (hΘ K hK).comp hφt)
    hlim y
  -- The quadratic lower bound at `y ∈ Z₀`, from Taubes's monotonicity.
  obtain ⟨V, hV, c₁, hc₁, s₀, hs₀, hlowy⟩ := hlow y
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), M * s ^ 2 < c₁ := by
    have h : Tendsto (fun s : ℝ ↦ M * s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).const_mul M).tendsto 0
    exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc₁)
  obtain ⟨s, hs, hsI⟩ := (hsmall.and (Ioo_mem_nhdsGT (lt_min hs₀ hs₁))).exists
  have h := (hlowy y ⟨hy, mem_of_mem_nhds hV⟩ s hsI.1 (hsI.2.le.trans (min_le_left _ _))).trans
    (hup s hsI.1 (hsI.2.le.trans (min_le_right _ _)))
  rcases (ENNReal.ofReal_le_ofReal_iff' ).1 h with h | h <;> nlinarith [pow_pos hsI.1 2]

end TauCeti.SeibergWitten
