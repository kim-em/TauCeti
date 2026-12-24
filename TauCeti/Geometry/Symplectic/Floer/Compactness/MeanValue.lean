/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import scripts.DocRoles

set_option doc.verso true

/-!
# The mean-value inequality for Floer solutions in a chart

Gromov–Floer compactness for Floer solutions in a closed manifold $`M` uses an a priori bound on
small discs of small energy, the mean-value inequality. For solutions of the coordinate Floer
equation $`\partial_t u - X(z, u)(0, 1) = J(z, u)(\partial_s u - X(z, u)(1, 0))` in a
finite-dimensional normed space $`F`, on balls of $`\mathbb{R} \times \mathbb{R}`, which are squares
for its sup norm, there are $`\delta > 0` and $`C` such that a solution on $`B_r(z_0)` with
$`r^2 + \int_{B_r(z_0)} \|\partial_s u\|^2 < \delta` satisfies
$`r^2 \|\partial_s u(z_0)\|^2 \le C (r^2 + \int_{B_r(z_0)} \|\partial_s u\|^2)`
({name}`TauCeti.Floer.exists_pos_forall_sq_mul_norm_fderiv_sq_le_of_small_energy_of_finiteDimensional`).
This file states it for solutions in a chart of a manifold.

For a solution $`u : \mathbb{R} \times \mathbb{R} \to M` of $`(du - X_K)^{0,1} = 0` with values in a
chart, the same inequality holds for the intrinsic Floer energy density
$`e(u) = \omega(\partial_s u - X_{K_s}, \partial_t u - X_{K_t})`: if
$`r^2 + \int_{B_r(z_0)} e(u) < \delta`, then $`r^2 e(u)(z_0) \le C (r^2 + \int_{B_r(z_0)} e(u))` (in
the namespace {name}`TauCeti.SmoothTwoForm`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy)}`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy`).
On a compact window of the chart, $`e(u)` and $`\|\partial_s v\|^2` for the coordinate expression
$`v` of $`u` bound each other up to constants
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_fderiv_extChartAt_comp_sq_le)}`IsNondegenerate.exists_forall_norm_fderiv_extChartAt_comp_sq_le`
and
{name (full := TauCeti.SmoothTwoForm.exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq)}`exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq`),
and the square $`B_r(z_0)` has area $`4 r^2` ({name}`Real.volume_real_ball_prod`), so a pointwise
bound between the densities integrates over it
({name}`TauCeti.setIntegral_le_mul_measureReal_add_setIntegral_of_le`).

The threshold and the constant are uniform over a compact window of parameters $`p` in a
finite-dimensional normed space, for families $`J_p`, $`K_p` read in the chart that are jointly
$`C^2` in the parameter
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric)}`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric`):
both comparisons of densities hold with constants uniform over the window, and so does the
coordinate inequality (in the namespace TauCeti.Floer,
{name (full := TauCeti.Floer.exists_pos_forall_sq_mul_norm_fderiv_sq_le_of_small_energy_of_finiteDimensional_parametric)}`exists_pos_forall_sq_mul_norm_fderiv_sq_le_of_small_energy_of_finiteDimensional_parametric`).
The inequality for a single datum is the case of a one-point window.

So a disc of radius $`r` and small energy has energy density at most $`C (1 + \int e(u) / r^2)` at
its centre. Contrapositively, a disc on which $`r^2 e(u)` is large at the centre carries at least a
fixed amount of energy: this is the lower bound for the energy concentrating at a point where the
energy densities of a sequence of solutions blow up, once the discs about the centres chosen by
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold")}`TauCeti.SmoothTwoForm.exists_rescale_isComplexLinearMap_perturbedMFDeriv`
are known to lie in a chart. That localization of small discs into charts, and the resulting energy
concentration and compactness off finitely many bubbling points, are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.3
  (the mean-value inequality) and Section 8.1 (inhomogeneous equations).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology

open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The arithmetic closing the mean-value inequality in a chart: the energy density {lean}`f₀` at
the centre is at most $`A' g_0 + B'` for the coordinate density {lean}`g₀`, which the coordinate
mean-value inequality bounds by the coordinate energy {lean}`G`, in turn at most {lean}`κ` times the
Floer energy {name}`I`. -/
private theorem sq_mul_le_of_le_mul_add {f₀ g₀ r A' B' C κ G I : ℝ} (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (hC : 0 ≤ C) (hI : 0 ≤ I) (hf₀ : f₀ ≤ A' * g₀ + B') (hmv : r ^ 2 * g₀ ≤ C * (r ^ 2 + G))
    (hG : r ^ 2 + G ≤ κ * (r ^ 2 + I)) :
    r ^ 2 * f₀ ≤ (A' * C * κ + B') * (r ^ 2 + I) := by
  calc r ^ 2 * f₀ ≤ A' * (r ^ 2 * g₀) + B' * r ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hf₀ (sq_nonneg r)]
    _ ≤ A' * (C * (κ * (r ^ 2 + I))) + B' * (r ^ 2 + I) :=
        add_le_add (mul_le_mul_of_nonneg_left (hmv.trans (by gcongr)) hA')
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hI) hB')
    _ = (A' * C * κ + B') * (r ^ 2 + I) := by ring

/-- *The mean-value inequality for Floer solutions in a chart of a manifold, over a compact
parameter window.* Let {lean}`ω` be a nondegenerate two-form on {lean}`M` and {lean}`α` a point of
{lean}`M`. Let the structures $`J_p(z, x)` and the Hamiltonian vector fields of $`K_{s,p}` and
$`K_{t,p}`, read in the chart at {lean}`α`, depend on a parameter $`p` of a finite-dimensional
normed space {lean}`P` and be jointly $`C^2` on an open set
$`W \subseteq (P \times (\mathbb{R} \times \mathbb{R})) \times E` containing
$`(C \times D) \times K`, for compact $`C \subseteq P`, $`D \subseteq \mathbb{R} \times \mathbb{R}`
and a compact set {lean}`K` of chart coordinates, and let $`J_p(z, x)` be tamed by {lean}`ω` there.
There are a threshold $`\delta > 0` and a constant $`C'`, the same for every parameter $`p \in C`,
with the following property. Let $`u` solve the Floer equation $`(du - X_{K_p})^{0,1} = 0` for
$`J_p(z, u)` on a ball $`B_r(z_0) \subseteq D` of $`\mathbb{R} \times \mathbb{R}`, with values in
the chart source and chart coordinates in {lean}`K`, let $`u` be $`C^3` on the ball, and let
$`\partial_s` of its coordinate expression $`\operatorname{extChartAt}(I, \alpha) \circ u` be
continuous on the closed ball. If the Floer energy density
$`e(u) = \omega(\partial_s u - X_{K_{s,p}}, \partial_t u - X_{K_{t,p}})` is integrable on the ball
and $`r^2 + \int_{B_r(z_0)} e(u) < \delta`, then

$`r^2 e(u)(z_0) \le C' (r^2 + \int_{B_r(z_0)} e(u))`.

Balls of $`\mathbb{R} \times \mathbb{R}` are squares for its sup norm. -/
theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} (hω : ω.IsNondegenerate) (α : M)
    {W : Set ((P × (ℝ × ℝ)) × E)} {C : Set P} {D : Set (ℝ × ℝ)} {K : Set E} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (Function.uncurry J)) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry Ks)) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry Kt)) W)
    (hC : IsCompact C) (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hCDKW : (C ×ˢ D) ×ˢ K ⊆ W)
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ y ∈ K, (hω.symplecticFormAt ((extChartAt I α).symm y)).Tames
      (J p z ((extChartAt I α).symm y))) :
    ∃ δ > 0, ∃ C' ≥ 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, p ∈ C → 0 ≤ r →
      ball z₀ r ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r) →
      ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
        (closedBall z₀ r) →
      (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      MapsTo u (ball z₀ r) ((extChartAt I α).source ∩ extChartAt I α ⁻¹' K) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r) →
      r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
        C' * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  set e := extChartAt I α
  -- The energy density and `‖∂ₛv‖²` control each other on `(C × D) × K`, for `v = e ∘ u`.
  obtain ⟨A, hA0, B, hB0, hpt⟩ := hω.exists_forall_norm_fderiv_extChartAt_comp_sq_le (Kt := Kt) α
    hC hD hK hKα (hJ.continuousOn.mono hCDKW) (hXs.continuousOn.mono hCDKW) hJt
  obtain ⟨A', hA'0, B', hB'0, hrev⟩ :=
    ω.exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq (Kt := Kt) α hC hD hK
      hKα (hJ.continuousOn.mono hCDKW) (hXs.continuousOn.mono hCDKW)
  -- The mean-value inequality for the coordinate expressions.
  obtain ⟨δ, hδ, C, hC0, hmean⟩ :=
    Floer.exists_pos_forall_sq_mul_norm_fderiv_sq_le_of_small_energy_of_finiteDimensional_parametric
      hW hJ (contDiffOn_hamiltonianOneFormInChartAt hXs hXt) hC hD hK hCDKW
      fun p _ z _ y hy v ↦ by
        rw [Floer.almostComplexInChartAt_uncurry, Floer.almostComplexInChartAt_apply_apply (hKα hy)]
  set κ := 1 + 4 * (A + B + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨δ / κ, div_pos hδ hκ0, A' * C * κ + B', by positivity,
    fun p u z₀ r hp hr hrD hu hu' hfl huK hint hE ↦ ?_⟩
  set f := ω.floerEnergyDensity (Ks p) (Kt p) u
  set g : ℝ × ℝ → ℝ := fun y ↦ ‖fderiv ℝ (e ∘ u) y stdComplexLineReal‖ ^ 2
  have hus {y : ℝ × ℝ} (hy : y ∈ ball z₀ r) : u y ∈ e.source := (huK hy).1
  have hdiff {y : ℝ × ℝ} (hy : y ∈ ball z₀ r) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u y :=
    (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (isOpen_ball.mem_nhds hy)
  obtain ⟨hcd, hcfl⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub isOpen_ball
    hu (by norm_num) (fun _ hy ↦ hus hy) hfl
  have hf0 : ∀ y ∈ ball z₀ r, 0 ≤ f y := fun y hy ↦
    hω.floerEnergyDensity_nonneg_of_tames_inChartAt (hJt p hp) (hrD hy) (hus hy) (huK hy).2
      (hfl y hy)
  have hgf : ∀ y ∈ ball z₀ r, g y ≤ A * f y + B := fun y hy ↦
    hpt hp (hrD hy) (hus hy) (huK hy).2 (hdiff hy) (hfl y hy)
  have hIf0 : 0 ≤ ∫ y in ball z₀ r, f y := setIntegral_nonneg measurableSet_ball hf0
  -- The coordinate energy is controlled by the Floer energy and the area `4 r²` of the square.
  have hIg := setIntegral_le_mul_measureReal_add_setIntegral_of_le measurableSet_ball
    measure_ball_lt_top.ne hA0 hB0 ((hu'.norm.pow 2).integrableOn_compact
      (isCompact_closedBall z₀ r) |>.mono_set ball_subset_closedBall) hint hf0 hgf
  rw [Real.volume_real_ball_prod z₀ hr] at hIg
  have hIgκ : r ^ 2 + ∫ y in ball z₀ r, g y ≤ κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
    rw [hκ]
    linear_combination hIg + 4 * hIf0 + 3 * mul_nonneg hA0 hIf0 + 3 * mul_nonneg hB0 hIf0
  have hmv := hmean hp hr hrD hcd hu'
    (fun y hy ↦ by simpa using hcfl y hy)
    (fun y hy ↦ (huK hy).2) (hIgκ.trans_lt <| by
      calc κ * (r ^ 2 + ∫ y in ball z₀ r, f y) < κ * (δ / κ) := by gcongr
        _ = δ := mul_div_cancel₀ _ hκ0.ne')
  -- At the centre, the energy density is controlled by `‖∂ₛv‖²`.
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr0
  exact sq_mul_le_of_le_mul_add hA'0 hB'0 hC0 hIf0 (hrev hp (hrD hz₀) (hus hz₀) (huK hz₀).2
    (hdiff hz₀) (hfl z₀ hz₀)) hmv hIgκ

/-- *The mean-value inequality for Floer solutions in a chart of a manifold.* Let {lean}`ω` be a
nondegenerate two-form on {lean}`M` and {lean}`α` a point of {lean}`M`. Let the structures
$`J(z, x)` and the Hamiltonian vector fields of $`K_s` and $`K_t`, read in the chart at {lean}`α`,
be $`C^2` on an open set $`W \subseteq (\mathbb{R} \times \mathbb{R}) \times E` containing
$`D \times K`, for compact $`D \subseteq \mathbb{R} \times \mathbb{R}` and a compact set {lean}`K`
of chart coordinates, and let $`J(z, x)` be tamed by {lean}`ω` on $`D \times K`. There are a
threshold $`\delta > 0` and a constant $`C` with the following property. Let $`u` solve the Floer
equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on a ball $`B_r(z_0) \subseteq D` of
$`\mathbb{R} \times \mathbb{R}`, with values in the chart source and chart coordinates in {lean}`K`,
let $`u` be $`C^3` on the ball, and let $`\partial_s` of its coordinate expression
$`\operatorname{extChartAt}(I, \alpha) \circ u` be continuous on the closed ball. If the Floer
energy density $`e(u) = \omega(\partial_s u - X_{K_s}, \partial_t u - X_{K_t})` is integrable on the
ball and $`r^2 + \int_{B_r(z_0)} e(u) < \delta`, then

$`r^2 e(u)(z_0) \le C (r^2 + \int_{B_r(z_0)} e(u))`.

So a small disc of small energy has energy density at its centre at most $`C / r^2` times the energy
plus $`C`. Balls of $`\mathbb{R} \times \mathbb{R}` are squares for its sup norm. This is the case
of a one-point parameter window of
{name}`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric` in
the namespace {name}`TauCeti.SmoothTwoForm`. -/
theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy
    (hω : ω.IsNondegenerate) (α : M) {W : Set ((ℝ × ℝ) × E)} {D : Set (ℝ × ℝ)} {K : Set E}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) W)
    (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hDKW : D ×ˢ K ⊆ W)
    (hJt : ∀ z ∈ D, ∀ y ∈ K, (hω.symplecticFormAt ((extChartAt I α).symm y)).Tames
      (J z ((extChartAt I α).symm y))) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 ≤ r → ball z₀ r ⊆ D →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r) →
      ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
        (closedBall z₀ r) →
      (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      MapsTo u (ball z₀ r) ((extChartAt I α).source ∩ extChartAt I α ⁻¹' K) →
      IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ r) →
      r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity Ks Kt u y < δ →
      r ^ 2 * ω.floerEnergyDensity Ks Kt u z₀ ≤
        C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity Ks Kt u y) := by
  -- The constant family over the one-point parameter space `Unit`.
  set pr := fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2)
  have hπ : MapsTo pr (pr ⁻¹' W) W := mapsTo_preimage _ _
  obtain ⟨δ, hδ, C, hC, h⟩ :=
    hω.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric
      (J := fun _ ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (C := univ) α
      (hW.preimage (by fun_prop)) (Floer.contDiffOn_almostComplexInChartAt_uncurry_const hJ hπ)
      (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const hXs hπ)
      (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const hXt hπ) isCompact_univ hD hK hKα
      (fun q hq ↦ hDKW ⟨hq.1.2, hq.2⟩) fun _ _ ↦ hJt
  exact ⟨δ, hδ, C, hC, fun u z₀ r hr hrD hu hu' hfl huK hint hE ↦
    h (mem_univ ()) hr hrD hu hu' hfl huK hint hE⟩

end TauCeti.SmoothTwoForm
