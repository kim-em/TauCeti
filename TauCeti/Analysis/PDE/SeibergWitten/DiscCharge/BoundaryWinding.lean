/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CurvatureComparison
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.TransverseFlux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Support.Prod
import TauCeti.Topology.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary winding of fields whose currents converge to a multiple of a curve

Let $`(a_i, \alpha_i)`, $`a_i = i b_i`, be abelian Higgs pairs on a flat tube $`E \times \mathbb{C}`
around the curve $`E \times \{0\}`, with $`E` two-dimensional, and suppose that outside a fixed tube
$`\{\|w\| \le R\}` every $`\alpha_i` lies in the vacuum region $`|\alpha_i|^2 > c` in which the
cutoff $`\chi` equals one. By
{name}`TauCeti.SeibergWitten.exists_int_forall_sliceMoment_cutoffCurrent_eq`, each cutoff current
$`\Theta_i = i F_{a_i} + d(\chi(|\alpha_i|^2) \tau_i)` then has a constant integer transverse flux
$`2\pi n_i`, where $`n_i` is the winding number of $`\alpha_i` around every normal circle
$`\{z\} \times \{\|w\| = \rho\}` with $`\rho > R`, a boundary enclosing all the zeros of $`\alpha_i`
over $`z`.

In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic curves, the currents
$`\Theta_i / 2\pi` converge to an integral cycle $`m [C]`. This file shows that the multiplicity
$`m` of the limit is the boundary winding: if the pairings of $`\Theta_i` with the smooth test forms
supported in a product $`U \times \{\|w\| \le \rho\}`, for a neighbourhood $`U` of a base point and
some $`\rho > R`, converge to $`2\pi m` times their integrals over $`E \times \{0\}`, then
eventually $`n_i = m`: $`\alpha_i` winds exactly $`m` times around every normal circle outside the
tube
({forward}`TauCeti.SeibergWitten.eventually_windingNumber_eq_of_tendsto_integral_cutoffCurrent_wedge`),
and the flux of $`\Theta_i` through every normal fibre is $`2\pi m`
({name}`TauCeti.SeibergWitten.sliceMoment_cutoffCurrent_eq_of_windingNumber_eq`). Only one test form
is used: a smooth bump $`g` on the base times a cutoff equal to one on the tube, times a constant
two-form of the base. Its pairing with $`\Theta_i` is $`2\pi n_i \int g` (namespace
TauCeti.SeibergWitten:
{name (full := TauCeti.SeibergWitten.exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst)}`exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst`),
and its integral over the curve is $`\int g > 0`, so the integers $`n_i` converge to $`m`.

The same holds for the curvature currents $`i F_{a_i} / 2\pi = -d b_i / 2\pi`, which is how the
limit cycle is first obtained, when the fields satisfy Taubes's coarse bounds at parameters
$`r_i \to \infty` on a compact set containing the product: the curvature and cutoff currents then
have the same limits ({name}`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_wedge_iff`), so
{forward}`TauCeti.SeibergWitten.eventually_windingNumber_eq_of_tendsto_integral_neg_extDeriv_wedge`
gives the same conclusion.

Everything here is in the flat model: a product chart $`E \times \mathbb{C}` with the vacuum
condition over the whole base. It identifies the multiplicity of the limit with the winding number,
which is what allows $`m` to serve as the transverse charge of the fields near the curve.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Set MeasureTheory
open scoped Topology Real ContDiff

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {χ : ℝ → ℝ} {c R : ℝ}

open ContinuousLinearMap in
/-- The test form of the boundary winding theorems: for a neighbourhood {lean}`U` of a base point
and $`\rho > R`, $`\rho > 0`, there are a smooth compactly supported base two-form $`\beta`
supported in {lean}`U` with $`\int \beta > 0` and a function $`\varphi` equal to one on the closed
disc of radius {lean}`R` and at $`0`, such that $`\varphi(w) \pi^*\beta` is smooth and supported in
$`U \times \{\|w\| \le \rho\}`. -/
private theorem exists_cutoff_test_form (e : Module.Basis (Fin 2) ℝ E) {U : Set E} {z₀ : E}
    (hU : U ∈ 𝓝 z₀) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : R < ρ) :
    ∃ (β : E → E [⋀^Fin 2]→L[ℝ] ℝ) (φ : ℂ → ℝ), Continuous β ∧ HasCompactSupport β ∧
      0 < ∫ z, β z e ∂e.addHaar ∧ EqOn φ 1 (Metric.closedBall 0 R) ∧ φ 0 = 1 ∧
      ContDiff ℝ ∞ (fun x : E × ℂ ↦ φ x.2 • (β x.1).compContinuousLinearMap (fst ℝ E ℂ)) ∧
      tsupport (fun x : E × ℂ ↦ φ x.2 • (β x.1).compContinuousLinearMap (fst ℝ E ℂ)) ⊆
        U ×ˢ Metric.closedBall 0 ρ := by
  have := e.finiteDimensional_of_finite
  obtain ⟨g, hgU, hgc, hg, hg01, hgz₀⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  -- The constant base form `ω₀` with `ω₀ e = 1`, and a bump `φ` equal to one on the tube.
  set ω₀ : E [⋀^Fin 2]→L[ℝ] ℝ := AlternatingMap.toContinuousAlternatingMap e.det
  have hω₀ : ω₀ e = 1 := by simp [ω₀, e.det_self]
  set r₀ := max R 0
  have hr₀ : r₀ < ρ := max_lt hρ hρ₀
  let φ : ContDiffBump (0 : ℂ) :=
    { rIn := (r₀ + ρ) / 2
      rOut := ρ
      rIn_pos := by linarith [le_max_right R 0]
      rIn_lt_rOut := by linarith }
  have hφR : EqOn φ 1 (Metric.closedBall 0 R) := fun w hw ↦
    φ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
      (by simp only [φ]; linarith [le_max_left R 0]) hw)
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have hζ : (fun x : E × ℂ ↦ φ x.2 • ((g x.1 • ω₀)).compContinuousLinearMap (fst ℝ E ℂ)) =
      fun x ↦ (g x.1 * φ x.2) • ω₀.compContinuousLinearMap (fst ℝ E ℂ) := by
    ext x v
    simp only [smul_apply, compContinuousLinearMap_apply, smul_eq_mul]
    ring
  refine ⟨fun z ↦ g z • ω₀, φ, hg.continuous.smul continuous_const, hgc.smul_right, ?_, hφR,
    hφ0, ?_, ?_⟩
  · simp only [smul_apply, hω₀, smul_eq_mul, mul_one]
    exact hg.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgc
      (fun z ↦ (hg01 (mem_range_self z)).1) (x := z₀) (by simp [hgz₀])
  · rw [hζ]
    exact ((hg.comp contDiff_fst).mul (φ.contDiff.comp contDiff_snd)).smul contDiff_const
  · rw [hζ]
    refine ((tsupport_smul_subset_left _ _).trans (tsupport_fst_mul_snd_subset g φ)).trans ?_
    rw [φ.tsupport_eq]
    exact prod_mono hgU subset_rfl

open ContinuousLinearMap in
/-- *The multiplicity of the limit is the boundary winding.* Let the base {lean}`E` be
two-dimensional with basis {lean}`e`, and let $`(b_i, \alpha_i)` be pairs on $`E \times \mathbb{C}`,
indexed along a filter {lean}`l`, with $`\alpha_i` eventually $`C^3` and $`b_i` eventually $`C^2`.
Let the cutoff {lean}`χ` be $`C^2`, vanish near $`0` and equal $`1` on $`(c, \infty)`, and let
eventually $`|\alpha_i(z, w)|^2 > c` whenever $`\|w\| > R`. Suppose that, for a neighbourhood
{lean}`U` of a base point and some $`\rho > R`, $`\rho > 0`, the cutoff currents converge to
$`2\pi m` times the current of integration over $`E \times \{0\}` against the smooth test forms
supported in $`U \times \{\|w\| \le \rho\}`:

$`\int \Theta_i \wedge \zeta \to 2\pi m \int_{E \times \{0\}} \zeta`.

Then eventually $`\alpha_i` has winding number {lean}`m` around every normal circle
$`\{z\} \times \{\|w\| = \rho'\}` with $`\rho' > R`, so that the flux of $`\Theta_i` through every
normal fibre is $`2\pi m`
({name}`TauCeti.SeibergWitten.sliceMoment_cutoffCurrent_eq_of_windingNumber_eq`). Top-degree
coefficients are taken on the product frame $`(e_0, 0), (e_1, 0), (0, 1), (0, i)`, and
$`E \times \{0\}` is oriented by {lean}`e`. -/
theorem eventually_windingNumber_eq_of_tendsto_integral_cutoffCurrent_wedge
    (e : Module.Basis (Fin 2) ℝ E) {ι : Type*} {l : Filter ι}
    {b : ι → E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E × ℂ → ℂ} {m : ℤ}
    (hα : ∀ᶠ i in l, ContDiff ℝ 3 (α i)) (hb : ∀ᶠ i in l, ContDiff ℝ 2 (b i))
    (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : EqOn χ 1 (Ioi c))
    (hR : ∀ᶠ i in l, ∀ z w, R < ‖w‖ → c < normSq (α i (z, w))) {U : Set E} {z₀ : E}
    (hU : U ∈ 𝓝 z₀) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : R < ρ)
    (hlim : ∀ ζ : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ ζ →
      tsupport ζ ⊆ U ×ˢ Metric.closedBall 0 ρ →
      Tendsto (fun i ↦ ∫ x, (cutoffCurrent χ (b i) (α i) x).wedge (ζ x)
          ((e.prod Complex.basisOneI).reindex finSumFinEquiv)
          ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) l
        (𝓝 (2 * π * m * ∫ z, (ζ (z, 0)).compContinuousLinearMap (inl ℝ E ℂ) e ∂e.addHaar))) :
    ∀ᶠ i in l, ∀ z ρ', 0 ≤ ρ' → R < ρ' →
        Contour.windingNumber (fun θ ↦ α i (z, circleMap 0 ρ' θ)) (-π) π 0 = m := by
  obtain ⟨β, φ, hβ, hβc, hβpos, hφ, hφ0, hζ, hζU⟩ := exists_cutoff_test_form e hU hρ₀ hρ
  have hlim' := hlim _ hζ hζU
  -- The integral of the test form over the curve `E × {0}` is `∫ β`.
  have hcurve : ∫ z, ((φ (z, (0 : ℂ)).2 • (β (z, (0 : ℂ)).1).compContinuousLinearMap
      (fst ℝ E ℂ))).compContinuousLinearMap (inl ℝ E ℂ) e ∂e.addHaar = ∫ z, β z e ∂e.addHaar := by
    congr 1 with z
    simp [hφ0]
  rw [hcurve] at hlim'
  -- Its pairing with `Θ_i` is `2π n_i ∫ β`, with `n_i` the boundary winding.
  rw [mul_right_comm] at hlim'
  refine hlim'.eventually_of_exists_eq_mul_intCast (P := fun i n ↦ ∀ z ρ, 0 ≤ ρ → R < ρ →
    Contour.windingNumber (fun θ ↦ α i (z, circleMap 0 ρ θ)) (-π) π 0 = n) (by positivity) ?_
  filter_upwards [hα, hb, hR] with i hαi hbi hRi
  obtain ⟨n, hwind, hint⟩ :=
    exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst e hαi hbi hχ hχ₀ hχc
      hRi hβ hβc hφ
  exact ⟨n, hwind, hint.trans (mul_right_comm _ _ _)⟩

open ContinuousLinearMap in
/-- *The multiplicity of the limit of the curvature currents is the boundary winding.* Let the base
{lean}`E` be two-dimensional with basis {lean}`e`, let {lean}`J` be an almost complex structure on
$`E \times \mathbb{C}`, and let $`(b_i, \alpha_i, \beta_i)`, with $`a_i = i b_i`, be fields on
$`E \times \mathbb{C}` indexed along a filter {lean}`l`, with $`\alpha_i` eventually $`C^3` and
$`b_i` eventually $`C^2`. Let the cutoff {lean}`χ` be $`C^2`, with $`|\chi| \le 1`, vanishing below
$`c_0 > 0` and equal to $`1` on $`(c, \infty)`, and let eventually $`|\alpha_i(z, w)|^2 > c`
whenever $`\|w\| > R`. Let {lean}`U` be a neighbourhood of a base point and $`\rho > R`,
$`\rho > 0`, and suppose that the fields eventually satisfy on a compact set
$`K \supseteq U \times \{\|w\| \le \rho\}` Taubes's coarse bounds at parameters $`r_i \to \infty`
with a fixed constant {lean}`C`, as in
{name}`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_wedge_iff`. If the curvature currents
converge to $`2\pi m` times the current of integration over $`E \times \{0\}` against the smooth
test forms supported in $`U \times \{\|w\| \le \rho\}`,

$`\int i F_{a_i} \wedge \zeta = \int (-d b_i) \wedge \zeta \to 2\pi m \int_{E \times \{0\}} \zeta`,

then eventually $`\alpha_i` has winding number {lean}`m` around every normal circle
$`\{z\} \times \{\|w\| = \rho'\}` with $`\rho' > R`, so that the flux of the cutoff current
$`\Theta_i` through every normal fibre is $`2\pi m`. -/
theorem eventually_windingNumber_eq_of_tendsto_integral_neg_extDeriv_wedge
    [FiniteDimensional ℝ E] (J : AlmostComplexStructure (E × ℂ)) (e : Module.Basis (Fin 2) ℝ E)
    {ι : Type*} {l : Filter ι} {B : Type*} [NormedAddCommGroup B]
    {b : ι → E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E × ℂ → ℂ} {β : ι → E × ℂ → B}
    {r : ι → ℝ} {K : Set (E × ℂ)} {c₀ C : ℝ} {m : ℤ} (hc₀ : 0 < c₀)
    (hχc₀ : ∀ t < c₀, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hχc : EqOn χ 1 (Ioi c)) (hα : ∀ᶠ i in l, ContDiff ℝ 3 (α i))
    (hb : ∀ᶠ i in l, ContDiff ℝ 2 (b i))
    (hR : ∀ᶠ i in l, ∀ z w, R < ‖w‖ → c < normSq (α i (z, w))) {U : Set E} {z₀ : E}
    (hU : U ∈ 𝓝 z₀) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : R < ρ) (hK : IsCompact K)
    (hUK : U ×ˢ Metric.closedBall 0 ρ ⊆ K) (hr : Tendsto r l atTop)
    (hδ : ∀ᶠ i in l, IntegrableOn (fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2) K
      ((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar)
    (hL1 : ∀ᶠ i in l, r i * ∫ x in K, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2|
      ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar ≤ C)
    (hβ : ∀ᶠ i in l, ∀ x ∈ K,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ K,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l, √(∫ x in K, ‖covariantDBar J (b i) (α i) x‖ ^ 2
        ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) ≤
      C / √(r i) * (√(∫ x in K, ‖covariantDeriv (b i) (α i) x‖ ^ 2
        ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) + 1))
    (hlim : ∀ ζ : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ ζ →
      tsupport ζ ⊆ U ×ˢ Metric.closedBall 0 ρ →
      Tendsto (fun i ↦ ∫ x, wedge (-extDeriv (b i) x) (ζ x)
          ((e.prod Complex.basisOneI).reindex finSumFinEquiv)
          ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) l
        (𝓝 (2 * π * m * ∫ z, (ζ (z, 0)).compContinuousLinearMap (inl ℝ E ℂ) e ∂e.addHaar))) :
    ∀ᶠ i in l, ∀ z ρ', 0 ≤ ρ' → R < ρ' →
        Contour.windingNumber (fun θ ↦ α i (z, circleMap 0 ρ' θ)) (-π) π 0 = m := by
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := (eventually_lt_nhds hc₀).mono hχc₀
  -- The cutoff currents have the limits of the curvature currents.
  refine eventually_windingNumber_eq_of_tendsto_integral_cutoffCurrent_wedge e hα hb hχ hχ₀ hχc hR
    hU hρ₀ hρ fun ζ hζ hζU ↦ ?_
  exact (tendsto_integral_cutoffCurrent_wedge_iff J _ hc₀ hχc₀ hχ₁ (hχ.of_le (by norm_num))
    (hα.mono fun _ h ↦ h.of_le (by norm_num)) (hb.mono fun _ h ↦ h.of_le (by norm_num))
    (hζ.of_le (by norm_num)) hK (hζU.trans hUK) hr hδ hL1 hβ hgrad hDbar).2 (hlim ζ hζ hζU)

end TauCeti.SeibergWitten
