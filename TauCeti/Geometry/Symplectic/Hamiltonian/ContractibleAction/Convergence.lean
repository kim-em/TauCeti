/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Actions of loops converging to a constant loop

Let $`\omega` be a continuous weakly exact two-form on a boundaryless manifold $`M`, and $`\varphi`
the preferred extended chart at a point $`x`. A $`C^2` loop $`\gamma` that stays in a ball of the
chart around $`\varphi x` is capped by the segments joining $`\varphi(\gamma(t))` to $`\varphi x` in
the chart. The area of this cap is at most $`\pi / 2 \cdot B \cdot \delta \cdot K`, where $`B`
bounds the coordinate expression of $`\omega` on the ball, $`\delta` bounds the distance from
$`\varphi(\gamma(t))` to $`\varphi x` and $`K` the speed of $`\varphi \circ \gamma`
({forward}`TauCeti.IsWeaklyExact.norm_capArea_le`). So the cap area of loops converging uniformly to
the constant loop at $`x`, with bounded speed in the chart at $`x`, tends to $`0`
({forward}`TauCeti.IsWeaklyExact.tendsto_capArea_nhds_zero`), and their actions converge to the
action $`-\int_0^1 H(t, x)\,dt` of the constant loop
({forward}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction`). For constant loops along a curve
converging to $`x` no regularity is needed, and for an autonomous Hamiltonian $`H_0` their actions
converge to $`-H_0 x` ({forward}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_const`).

Consequently, a limit of actions of such loops lies in the contractible action spectrum of the limit
Hamiltonian as soon as the constant loop at $`x` is one of its $`1`-periodic orbits
({forward}`TauCeti.SmoothTwoForm.mem_contractibleActionSpectrum_of_tendsto`). This is the
action-convergence step, in the case where the limit orbit is constant, of the limiting argument
proving spectrality of Floer-theoretic spectral invariants for degenerate Hamiltonians: approximate
a degenerate Hamiltonian by nondegenerate ones, whose spectral invariants are actions of periodic
orbits, and pass to the limit. For an autonomous Hamiltonian $`s F` without fast contractible
periodic orbits, the limit orbits are constant loops at critical points of $`F`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractiblePeriodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints)}`contractiblePeriodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints`
in {name}`TauCeti.SmoothTwoForm.IsNondegenerate`), which is the situation of Irie's argument
bounding the $`\pi_1`-sensitive Hofer–Zehnder capacity by a spectral invariant.

## Main results

* {forward}`TauCeti.IsWeaklyExact.norm_capArea_le`: the cap area of a loop inside a chart ball is
  bounded by the size of the form, the distance to the centre and the speed.
* {forward}`TauCeti.IsWeaklyExact.tendsto_capArea_nhds_zero`: loops converging uniformly to a
  constant loop with bounded speed have cap areas tending to $`0`.
* {forward}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction`: the actions of such loops
  converge to the action of the constant loop.
* {forward}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_const`: for an autonomous
  Hamiltonian, the actions of the constant loops along a curve converge to the action of the
  constant loop at its limit.
* {forward}`TauCeti.SmoothTwoForm.mem_contractibleActionSpectrum_of_tendsto`: the limit of their
  actions lies in the spectrum of the limit Hamiltonian when the constant loop is a periodic orbit.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5.1.1 (Proposition 5.8, spectrality)
  and §5.1.2 (Step 2 of the proof of Lemma 5.7).
* K. Irie, _Hofer–Zehnder capacity of unit disk cotangent bundles and the loop product_, J. Eur.
  Math. Soc. 16 (2014), 2477–2497.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped Manifold Interval Topology Real

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The cap of a loop near a point -/

section CapArea

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [I.Boundaryless] [IsManifold I 2 M]
  {ω : RoughForm I M F 2}

/-- The profile $`s \mapsto (1 + \cos(\pi s)) / 2` of the chart cap: it is $`1` at $`s = 0`, $`0` at
$`s = 1`, takes values in $`[0, 1]` and has speed at most $`\pi / 2`. -/
private def capProfile (s : ℝ) : ℝ := (1 + Real.cos (π * s)) / 2

private theorem capProfile_mem_Icc (s : ℝ) : capProfile s ∈ Icc (0 : ℝ) 1 := by
  have := Real.neg_one_le_cos (π * s)
  have := Real.cos_le_one (π * s)
  constructor <;> unfold capProfile <;> linarith

private theorem hasDerivAt_capProfile (s : ℝ) :
    HasDerivAt capProfile (-(Real.sin (π * s) * π) / 2) s := by
  have h := (((hasDerivAt_id s).const_mul π).cos).const_add 1
  simp only [mul_one, id] at h
  exact (h.div_const 2).congr_deriv (by ring)

private theorem abs_deriv_capProfile_le (s : ℝ) : |(-(Real.sin (π * s) * π) / 2)| ≤ π / 2 := by
  rw [abs_div, abs_neg, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  gcongr
  exact (mul_le_iff_le_one_left Real.pi_pos).2 (Real.abs_sin_le_one _)

variable (I) in
/-- The chart cap of a loop {lean}`γ` at {lean}`x`, in the coordinates of the preferred extended
chart $`\varphi` at {lean}`x`: at time $`s` it is the point
$`\varphi(x) + \operatorname{capProfile}(s) \cdot (\varphi(\gamma(t)) - \varphi(x))` of the segment
from $`\varphi(\gamma(t))` to $`\varphi x`. -/
private def chartCapCoord (x : M) (γ : ℝ → M) (z : ℝ × ℝ) : E :=
  extChartAt I x x + capProfile z.1 • (extChartAt I x (γ z.2) - extChartAt I x x)

variable (I) in
omit [I.Boundaryless] [IsManifold I 2 M] in
private theorem chartCapCoord_mem_ball {x : M} {γ : ℝ → M} {r δ : ℝ}
    (hδ : ∀ t, ‖extChartAt I x (γ t) - extChartAt I x x‖ ≤ δ) (hδr : δ < r) (z : ℝ × ℝ) :
    chartCapCoord I x γ z ∈ ball (extChartAt I x x) r := by
  simp only [mem_ball, dist_eq_norm, chartCapCoord, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (capProfile_mem_Icc _).1]
  calc _ ≤ 1 * δ := mul_le_mul (capProfile_mem_Icc _).2 (hδ _) (norm_nonneg _) zero_le_one
    _ < r := by rwa [one_mul]

variable (I) in
omit [I.Boundaryless] in
private theorem contDiff_chartCapCoord {x : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ)
    (hsrc : ∀ t, γ t ∈ (extChartAt I x).source) :
    ContDiff ℝ 2 (extChartAt I x ∘ γ) ∧ ContDiff ℝ 2 (chartCapCoord I x γ) := by
  have hφγ : ContDiff ℝ 2 (extChartAt I x ∘ γ) := contMDiff_iff_contDiff.1
    ((contMDiffOn_extChartAt (x := x)).comp_contMDiff hγ fun t ↦ by
      simpa [extChartAt_source] using hsrc t)
  have hprof : ContDiff ℝ 2 capProfile :=
    (contDiff_const.add ((contDiff_const.mul contDiff_id).cos)).div_const 2
  exact ⟨hφγ, contDiff_const.add ((hprof.comp contDiff_fst).smul
    ((hφγ.sub contDiff_const).comp contDiff_snd))⟩

variable (I) in
omit [I.Boundaryless] in
/-- The chart cap is a cap of {lean}`γ`, centred at {lean}`x`. -/
private theorem isLoopCylinder_chartCap {x : M} {γ : ℝ → M} {r δ : ℝ}
    (hr : ball (extChartAt I x x) r ⊆ (extChartAt I x).target) (hγ : ContMDiff 𝓘(ℝ) I 2 γ)
    (hper : Periodic γ 1) (hsrc : ∀ t, γ t ∈ (extChartAt I x).source)
    (hδ : ∀ t, ‖extChartAt I x (γ t) - extChartAt I x x‖ ≤ δ) (hδr : δ < r) :
    IsLoopCylinder I ((extChartAt I x).symm ∘ chartCapCoord I x γ) γ fun _ ↦ x where
  contMDiff := (contMDiffOn_extChartAt_symm x).comp_contMDiff
    (contMDiff_iff_contDiff.2 (contDiff_chartCapCoord I hγ hsrc).2)
    fun z ↦ hr (chartCapCoord_mem_ball I hδ hδr z)
  apply_add_one z := by simp [chartCapCoord, hper z.2]
  apply_zero t := by simpa [chartCapCoord, capProfile] using (extChartAt I x).left_inv (hsrc t)
  apply_one t := by simp [chartCapCoord, capProfile]

variable (I) in
omit [I.Boundaryless] in
/-- The partial derivatives of the chart cap: in {lean}`s` it moves along the segment from
$`\varphi(\gamma(t))` to $`\varphi x` with the derivative of {name}`capProfile` at {lean}`s` as its
rate, and in {lean}`t` it moves with {lean}`capProfile s` times the velocity of
$`\varphi \circ \gamma`. -/
private theorem fderiv_chartCapCoord {x : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ)
    (hsrc : ∀ t, γ t ∈ (extChartAt I x).source) (s t : ℝ) :
    fderiv ℝ (chartCapCoord I x γ) (s, t) (1, 0) =
        (-(Real.sin (π * s) * π) / 2) • (extChartAt I x (γ t) - extChartAt I x x) ∧
      fderiv ℝ (chartCapCoord I x γ) (s, t) (0, 1) =
        capProfile s • deriv (extChartAt I x ∘ γ) t := by
  have hdg : HasDerivAt (fun t ↦ extChartAt I x (γ t) - extChartAt I x x)
      (deriv (extChartAt I x ∘ γ) t) t :=
    ((contDiff_chartCapCoord I hγ hsrc).1.differentiable two_ne_zero t).hasDerivAt.sub_const _
  have hdc : HasFDerivAt (chartCapCoord I x γ) _ (s, t) :=
    (((hasDerivAt_capProfile s).hasFDerivAt.comp (s, t) (f := Prod.fst) hasFDerivAt_fst).smul
      (hdg.hasFDerivAt.comp (s, t) (f := Prod.snd) hasFDerivAt_snd)).const_add _
  rw [hdc.fderiv]
  constructor <;> simp

variable (I) in
/-- The $`t`-integral of the area integrand of the chart cap is at most
$`B \cdot (\pi / 2 \cdot \delta \cdot K)`: the form is bounded by {lean}`B` on the ball, and the two
partial derivatives of the cap by $`\pi / 2 \cdot \delta` and {lean}`K`. -/
private theorem norm_integral_chartCap_le {x : M} {γ : ℝ → M} {r B δ K : ℝ}
    (hr : ball (extChartAt I x x) r ⊆ (extChartAt I x).target)
    (hB : ∀ z ∈ ball (extChartAt I x x) r, ‖ω.inChartAt x z‖ ≤ B)
    (hγ : ContMDiff 𝓘(ℝ) I 2 γ) (hsrc : ∀ t, γ t ∈ (extChartAt I x).source)
    (hδ : ∀ t, ‖extChartAt I x (γ t) - extChartAt I x x‖ ≤ δ) (hδr : δ < r)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (extChartAt I x ∘ γ) t‖ ≤ K) (s : ℝ) :
    ‖∫ t in (0 : ℝ)..1, ω (((extChartAt I x).symm ∘ chartCapCoord I x γ) (s, t))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((extChartAt I x).symm ∘ chartCapCoord I x γ) (s, t) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ((extChartAt I x).symm ∘ chartCapCoord I x γ) (s, t) (0, 1)]‖ ≤
      B * (π / 2 * δ * K) := by
  set φ := extChartAt I x
  set c := chartCapCoord I x γ
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  have hKt := hK t (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht))
  have hcball := chartCapCoord_mem_ball I hδ hδr (s, t)
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (c (s, t)) :=
    ((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hr hcball))).mdifferentiableAt two_ne_zero
  have heq : ω ((φ.symm ∘ c) (s, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (φ.symm ∘ c) (s, t) (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (φ.symm ∘ c) (s, t) (0, 1)] =
      ω.inChartAt x (c (s, t)) ![fderiv ℝ c (s, t) (1, 0), fderiv ℝ c (s, t) (0, 1)] := by
    rw [RoughForm.inChartAt_apply, I.range_eq_univ, mfderivWithin_univ,
      mfderiv_comp (s, t) hsymm
        ((contMDiff_iff_contDiff.2 (contDiff_chartCapCoord I hγ hsrc).2).mdifferentiable
          two_ne_zero _),
      mfderiv_eq_fderiv]
    congr 1
    funext i
    -- The tangent spaces of `ℝ × ℝ` and `E` are these spaces themselves, and the identifications
    -- `NormedSpace.fromTangentSpace` are identities, so applying the composite of derivatives to
    -- each basis vector is the chain-rule expression on the right by definition (this is also how
    -- `TauCeti.rectangleIntegral_eq` is proved).
    fin_cases i <;> rfl
  obtain ⟨hd₁, hd₂⟩ := fderiv_chartCapCoord I hγ hsrc s t
  rw [heq]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
  refine (ContinuousAlternatingMap.le_opNorm_mul_prod_of_le _
    (b := ![π / 2 * δ, K]) fun i ↦ ?_).trans ?_
  · fin_cases i
    · simpa only [Fin.zero_eta, Matrix.cons_val, c, hd₁, norm_smul, Real.norm_eq_abs] using
        mul_le_mul (abs_deriv_capProfile_le s) (hδ t) (norm_nonneg _) (by positivity)
    · simpa only [Fin.mk_one, Matrix.cons_val, c, hd₂, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (capProfile_mem_Icc s).1, one_mul] using
        mul_le_mul (capProfile_mem_Icc s).2 hKt (norm_nonneg _) zero_le_one
  · simp only [Fin.prod_univ_two, Matrix.cons_val]
    exact mul_le_mul_of_nonneg_right (hB _ hcball)
      (mul_nonneg (mul_nonneg (by positivity) hδ0) ((norm_nonneg _).trans hKt))

/-- *The cap area of a loop near a point.* Let {lean}`ω` be a continuous weakly exact two-form on a
boundaryless manifold, $`\varphi` the preferred extended chart at {lean}`x`, and suppose that the
coordinate expression of {lean}`ω` in $`\varphi` has norm at most {lean}`B` on a ball of radius
{lean}`r` around $`\varphi x` inside the chart target. If a loop {lean}`γ` stays in the chart
source, at distance at most $`\delta < r` from $`\varphi x` in the chart, and
$`\varphi \circ \gamma` has speed at most {lean}`K`, then its cap area is at most
$`\pi / 2 \cdot B \cdot \delta \cdot K`. A loop without a cap has cap area $`0`, so no regularity or
periodicity of {lean}`γ` is assumed. -/
theorem IsWeaklyExact.norm_capArea_le (hω : IsSmoothForm I 0 ω) (hw : IsWeaklyExact ω) {x : M}
    {γ : ℝ → M} {r B δ K : ℝ}
    (hr : ball (extChartAt I x x) r ⊆ (extChartAt I x).target)
    (hB : ∀ z ∈ ball (extChartAt I x x) r, ‖ω.inChartAt x z‖ ≤ B)
    (hsrc : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt I x).source)
    (hδ : ∀ t ∈ Icc (0 : ℝ) 1, ‖extChartAt I x (γ t) - extChartAt I x x‖ ≤ δ) (hδr : δ < r)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (extChartAt I x ∘ γ) t‖ ≤ K) :
    ‖capArea ω γ‖ ≤ π / 2 * B * δ * K := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 ⟨le_rfl, zero_le_one⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (mem_ball_self (hδ0.trans_lt hδr)))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  by_cases hcap : ∃ u, IsCap I u γ
  swap
  · rw [capArea_of_not_exists_isCap hcap, norm_zero]
    positivity
  -- A loop with a cap is `C²` and periodic, so it stays in the chart at every time.
  obtain ⟨u₀, hu₀⟩ := hcap
  obtain ⟨y, hu₀⟩ := isCap_iff.1 hu₀
  have hper := hu₀.periodic_left
  have hall : ∀ t, γ t ∈ (extChartAt I x).source ∧
      ‖extChartAt I x (γ t) - extChartAt I x x‖ ≤ δ := fun t ↦ by
    obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [he]
    exact ⟨hsrc t' (Ico_subset_Icc_self ht'), hδ t' (Ico_subset_Icc_self ht')⟩
  rw [hw.capArea_eq hω (isLoopCylinder_chartCap I hr hu₀.contMDiff_left hper
    (fun t ↦ (hall t).1) (fun t ↦ (hall t).2) hδr).isCap, rectangleIntegral_eq]
  calc _ ≤ B * (π / 2 * δ * K) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
          norm_integral_chartCap_le I hr hB hu₀.contMDiff_left (fun t ↦ (hall t).1)
            (fun t ↦ (hall t).2) hδr hK s
    _ = π / 2 * B * δ * K := by rw [sub_zero, abs_one, mul_one]; ring

/-- *Cap areas of loops converging to a constant loop.* Let {lean}`ω` be a continuous weakly exact
two-form on a boundaryless manifold. If loops $`\gamma i` converge uniformly on $`[0, 1]` to the
constant loop at {lean}`x`, and their speeds in the preferred chart at {lean}`x` are eventually
bounded on $`[0, 1]`, then their cap areas tend to $`0`. -/
theorem IsWeaklyExact.tendsto_capArea_nhds_zero (hω : IsSmoothForm I 0 ω) (hw : IsWeaklyExact ω)
    {ι : Type*} {l : Filter ι} {γ : ι → ℝ → M} {x : M}
    (hx : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ U)
    (hK : ∃ K, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (extChartAt I x ∘ γ i) t‖ ≤ K) :
    Tendsto (fun i ↦ capArea ω (γ i)) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := hK
  set φ := extChartAt I x
  obtain ⟨r, hr, B, hB0, hball, hB⟩ := hω.exists_ball_norm_inChartAt_le x
  set K' := max K 0
  set C := π / 2 * B * K'
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) hB0) (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min (r / 2) (ε / (C + 1))
  have hδ : 0 < δ := lt_min (half_pos hr) (div_pos hε (by positivity))
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hCδ : C * δ < ε := by
    calc C * δ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  have hU : φ.source ∩ φ ⁻¹' ball (φ x) δ ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hδ))
  filter_upwards [hx _ hU, hK] with i hxi hKi
  rw [dist_zero_right]
  calc ‖capArea ω (γ i)‖ ≤ π / 2 * B * δ * K' :=
        hw.norm_capArea_le hω hball hB (fun t ht ↦ (hxi t ht).1)
          (fun t ht ↦ by
            have h := (hxi t ht).2
            rw [mem_preimage, mem_ball, dist_eq_norm] at h
            exact h.le) hδr
          fun t ht ↦ (hKi t ht).trans (le_max_left _ _)
    _ = C * δ := by ring
    _ < ε := hCδ

end CapArea

/-! ### Actions -/

section Action

variable [I.Boundaryless] [IsManifold I 2 M] {ω : RoughForm I M ℝ 2}

/-- *Actions of loops converging to a constant loop.* Let {lean}`ω` be a continuous weakly exact
two-form on a boundaryless manifold. If loops $`\gamma i` converge uniformly on $`[0, 1]` to the
constant loop at {lean}`x` with eventually bounded speeds in the preferred chart at {lean}`x`, and
the Hamiltonian terms $`\int_0^1 \operatorname{Ham}_i(t, \gamma_i(t))\,dt` converge to
$`\int_0^1 \operatorname{Ham}_0(t, x)\,dt` (as they do under
{name (scope := "TauCeti.MeasureTheory.Integral.DominatedConvergence")}`TauCeti.tendsto_intervalIntegral_comp_of_tendstoUniformlyOn`),
then the actions $`A_{\operatorname{Ham}_i}(\gamma_i)` converge to the action
$`-\int_0^1 \operatorname{Ham}_0(t, x)\,dt` of the constant loop at {lean}`x`. -/
theorem IsWeaklyExact.tendsto_contractibleLoopAction (hω : IsSmoothForm I 0 ω)
    (hw : IsWeaklyExact ω) {ι : Type*} {l : Filter ι} {γ : ι → ℝ → M} {x : M}
    {Ham : ι → ℝ → M → ℝ} {Ham₀ : ℝ → M → ℝ}
    (hx : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ U)
    (hK : ∃ K, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (extChartAt I x ∘ γ i) t‖ ≤ K)
    (hHam : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, Ham i t (γ i t)) l
      (𝓝 (∫ t in (0 : ℝ)..1, Ham₀ t x))) :
    Tendsto (fun i ↦ contractibleLoopAction ω (Ham i) (γ i)) l
      (𝓝 (contractibleLoopAction ω Ham₀ fun _ ↦ x)) := by
  rw [hw.contractibleLoopAction_const, ← zero_sub]
  exact ((hw.tendsto_capArea_nhds_zero hω hx hK).sub hHam).congr fun i ↦
    (contractibleLoopAction_def _ _ _).symm

end Action

/-! ### Constant loops along a convergent curve -/

section ConstantLoop

variable {ω : RoughForm I M ℝ 2} {Ham₀ : M → ℝ}

/-- *Actions of constant loops along a convergent curve.* For a weakly exact form and an autonomous
Hamiltonian {lean}`Ham₀` continuous at {lean}`x`, if {lean}`γ` tends to {lean}`x` along a filter
{lean}`l`, the actions of the constant loops at the points $`\gamma i` tend to the action
{lean}`-Ham₀ x` of the constant loop at {lean}`x`. Unlike
{name}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction`, no regularity of {lean}`ω` is needed:
the constant loops have constant caps. -/
theorem IsWeaklyExact.tendsto_contractibleLoopAction_const {ι : Type*} {l : Filter ι}
    {γ : ι → M} {x : M} (hw : IsWeaklyExact ω) (hHam₀ : ContinuousAt Ham₀ x)
    (hγ : Tendsto γ l (𝓝 x)) :
    Tendsto (fun i ↦ contractibleLoopAction ω (fun _ ↦ Ham₀) fun _ ↦ γ i) l (𝓝 (-Ham₀ x)) := by
  simp only [hw.contractibleLoopAction_const_autonomous]
  exact (hHam₀.tendsto.comp hγ).neg

end ConstantLoop

namespace SmoothTwoForm

open scoped ContDiff

variable [I.Boundaryless] [IsManifold I ∞ M] {σ : SmoothTwoForm I M}

/-- *Limits of actions at a constant periodic orbit lie in the spectrum.* Let {lean}`σ` be a weakly
exact two-form on a boundaryless manifold, and suppose that the constant loop at {lean}`x` is a
contractible $`1`-periodic orbit of the Hamiltonian {lean}`Ham₀`. If loops $`\gamma i` converge
uniformly on $`[0, 1]` to it with eventually bounded speeds in the preferred chart at {lean}`x`, the
Hamiltonian terms $`\int_0^1 \operatorname{Ham}_i(t, \gamma_i(t))\,dt` converge to
$`\int_0^1 \operatorname{Ham}_0(t, x)\,dt`, and the actions $`A_{\operatorname{Ham}_i}(\gamma_i)`
converge to {lean}`a`, then {lean}`a` lies in the contractible action spectrum of {lean}`Ham₀`. -/
theorem mem_contractibleActionSpectrum_of_tendsto (hw : IsWeaklyExact σ.val) {ι : Type*}
    {l : Filter ι} [l.NeBot] {γ : ι → ℝ → M} {x : M} {Ham : ι → ℝ → M → ℝ}
    {Ham₀ : ℝ → M → ℝ} {a : ℝ}
    (horbit : (fun _ ↦ x) ∈
      contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Ham₀ t)) 1)
    (hx : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ U)
    (hK : ∃ K, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (extChartAt I x ∘ γ i) t‖ ≤ K)
    (hHam : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, Ham i t (γ i t)) l
      (𝓝 (∫ t in (0 : ℝ)..1, Ham₀ t x)))
    (ha : Tendsto (fun i ↦ contractibleLoopAction σ.val (Ham i) (γ i)) l (𝓝 a)) :
    a ∈ σ.contractibleActionSpectrum Ham₀ := by
  have hω : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  rw [tendsto_nhds_unique ha (hw.tendsto_contractibleLoopAction hω hx hK hHam)]
  exact hw.contractibleLoopAction_mem_contractibleActionSpectrum horbit
    (isLoopCylinder_const x).isCap

end SmoothTwoForm

end TauCeti
