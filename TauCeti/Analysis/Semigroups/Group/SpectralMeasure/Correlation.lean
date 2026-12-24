/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Atoms
public import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.Analysis.SpecificLimits.Cesaro.Integral
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import scripts.DocRoles

set_option doc.verso true

/-!
# Time averages of correlations of a unitary group

Let $`U` be a unitary C₀-group on a complete complex Hilbert space $`H` and $`v \in H`. The Cesàro
averages of the squared correlations $`|\langle v, U_t v\rangle|^2` converge to the sum of the
fourth powers of the norms of the eigenprojections of $`v`:

$`T^{-1} \int_0^T |\langle v, U_t v\rangle|^2 \, dt \to \sum_{\omega} \|P_{\omega} v\|^4`

({forward}`TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.tendsto_average_norm_inner_sq`),
where $`P_{\omega}` is the orthogonal projection onto the common eigenspace
$`\{u : U_t u = e^{i\omega t} u\}`. Hence the averages tend to $`0` exactly when $`v` is orthogonal
to every eigenspace
({forward}`TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.tendsto_average_norm_inner_sq_zero_iff`).
This is the Hilbert-space half of the eigenfunction criterion for weak mixing.

The squared limit is proved as follows: Bochner's theorem gives the spectral measure $`\sigma_v`
with $`\operatorname{charFun}(\sigma_v, t) = \langle v, U_t v\rangle`
({name (full := TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.existsUnique_spectralMeasure)}`IsUnitary.existsUnique_spectralMeasure`),
Wiener's lemma ({name}`TauCeti.tendsto_average_norm_charFun_sq`) gives the limit
$`\sum_{\xi} \sigma_v(\{\xi\})^2`, and the atomic-mass identity
({name (full := TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.norm_starProjection_eigenspace_sq_eq_measureReal_singleton)}`IsUnitary.norm_starProjection_eigenspace_sq_eq_measureReal_singleton`)
gives $`\sigma_v(\{\omega\}) = \|P_{\omega} v\|^2`.

For vectors $`f`, $`g` orthogonal to every common eigenspace the Cesàro averages of the mixed
correlations vanish too: $`T^{-1} \int_0^T |\langle g, U_t f\rangle| \, dt \to 0`
({forward (full := TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.tendsto_average_norm_inner_of_forall_mem_orthogonal)}`IsUnitary.tendsto_average_norm_inner_of_forall_mem_orthogonal`).
The diagonal case follows from the squared one since $`x \le x^2 / \varepsilon + \varepsilon` for
$`x \ge 0` and $`\varepsilon > 0`, and polarization ({name}`LinearMap.norm_inner_le_add`) bounds
$`|\langle g, U_t f\rangle|` by a quarter of the sum of the four diagonal correlations of $`f \pm g`
and $`f \pm i g`. If $`U` fixes a unit vector $`e` and every eigenvector is a multiple of $`e`, the
centered correlations $`\langle g, U_t f\rangle - \langle e, f\rangle \langle g, e\rangle` therefore
vanish in Cesàro mean for all $`f`, $`g`
({forward (full := TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.tendsto_average_norm_inner_sub_of_forall_mem_eigenspace)}`IsUnitary.tendsto_average_norm_inner_sub_of_forall_mem_eigenspace`).

## References

* M. Hochman, _Notes on ergodic theory_ (2012), Section 6.6.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace TauCeti.Semigroups.StronglyContinuousGroup

namespace IsUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : StronglyContinuousGroup H}

/-- *Averaged squared correlations.* For a unitary C₀-group {lean}`U` on a complete complex Hilbert
space and $`v \in H`,
$`T^{-1} \int_0^T \|\langle v, U_t v\rangle\|^2 \, dt \to \sum_{\omega} \|P_{\omega} v\|^4`, where
$`P_{\omega}` is the orthogonal projection onto the common eigenspace at angular frequency
$`\omega`. -/
theorem tendsto_average_norm_inner_sq (hU : U.IsUnitary) (v : H) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪v, U t v⟫_ℂ‖ ^ 2) atTop
      (𝓝 (∑' ω : ℝ, ‖(U.eigenspace hU.isComplexLinear ω).starProjection v‖ ^ 4)) := by
  obtain ⟨σ, ⟨hσf, hσ⟩, -⟩ := hU.existsUnique_spectralMeasure v
  have hmass (ω : ℝ) : ‖(U.eigenspace hU.isComplexLinear ω).starProjection v‖ ^ 4 =
      σ.real {ω} ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      hU.norm_starProjection_eigenspace_sq_eq_measureReal_singleton ω v hσ]
  simp_rw [hmass, hσ]
  exact tendsto_average_norm_charFun_sq σ

/-- *Vanishing averaged correlations.* For a unitary C₀-group {lean}`U` on a complete complex
Hilbert space and $`v \in H`, $`T^{-1} \int_0^T \|\langle v, U_t v\rangle\|^2 \, dt \to 0` iff
{lean}`v` is orthogonal to every common eigenspace of {lean}`U`. -/
theorem tendsto_average_norm_inner_sq_zero_iff (hU : U.IsUnitary) (v : H) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪v, U t v⟫_ℂ‖ ^ 2) atTop (𝓝 0) ↔
      ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ := by
  obtain ⟨σ, ⟨hσf, hσ⟩, -⟩ := hU.existsUnique_spectralMeasure v
  simp_rw [hσ, tendsto_average_norm_charFun_sq_zero_iff σ,
    ← Submodule.starProjection_apply_eq_zero_iff]
  refine forall_congr' fun ω => ?_
  rw [← norm_eq_zero, ← measureReal_eq_zero_iff (measure_ne_top σ {ω}),
    ← hU.norm_starProjection_eigenspace_sq_eq_measureReal_singleton ω v hσ]
  exact pow_eq_zero_iff two_ne_zero

/-- *Vanishing averaged correlations.* For a unitary C₀-group {lean}`U` on a complete complex
Hilbert space and $`v \in H` orthogonal to every common eigenspace of {lean}`U`,
$`T^{-1} \int_0^T \|\langle v, U_t v\rangle\| \, dt \to 0`. -/
theorem tendsto_average_norm_inner_self_of_forall_mem_orthogonal (hU : U.IsUnitary) {v : H}
    (hv : ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪v, U t v⟫_ℂ‖) atTop (𝓝 0) := by
  have hsq := (hU.tendsto_average_norm_inner_sq_zero_iff v).2 hv
  have hc : Continuous fun t ↦ ‖⟪v, U t v⟫_ℂ‖ :=
    (continuous_const.inner (U.continuous_orbit v)).norm
  refine TauCeti.tendsto_average_of_forall_le (fun T ↦ hc.intervalIntegrable 0 T)
    (fun _ ↦ norm_nonneg _) fun ε hε ↦ ⟨fun t ↦ ε⁻¹ * ‖⟪v, U t v⟫_ℂ‖ ^ 2,
      fun T ↦ (continuous_const.mul (hc.pow 2)).intervalIntegrable 0 T, ?_, fun t ↦ ?_⟩
  · simpa [intervalIntegral.integral_const_mul, mul_left_comm _ ε⁻¹] using hsq.const_mul ε⁻¹
  · have hx := norm_nonneg ⟪v, U t v⟫_ℂ
    dsimp only
    rw [← div_eq_inv_mul, div_add' _ _ _ hε.ne', le_div_iff₀ hε]
    nlinarith [sq_nonneg (‖⟪v, U t v⟫_ℂ‖ - ε), mul_nonneg hx hε.le]

/-- *Vanishing averaged mixed correlations.* For a unitary C₀-group {lean}`U` on a complete complex
Hilbert space and $`f g \in H` orthogonal to every common eigenspace of {lean}`U`,
$`T^{-1} \int_0^T \|\langle g, U_t f\rangle\| \, dt \to 0`. -/
theorem tendsto_average_norm_inner_of_forall_mem_orthogonal (hU : U.IsUnitary) {f g : H}
    (hf : ∀ ω : ℝ, f ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ)
    (hg : ∀ ω : ℝ, g ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪g, U t f⟫_ℂ‖) atTop (𝓝 0) := by
  have hc (v : H) : Continuous fun t ↦ ‖⟪v, U t v⟫_ℂ‖ :=
    (continuous_const.inner (U.continuous_orbit v)).norm
  have h₁ := hU.tendsto_average_norm_inner_self_of_forall_mem_orthogonal
    fun ω ↦ Submodule.add_mem _ (hf ω) (hg ω)
  have h₂ := hU.tendsto_average_norm_inner_self_of_forall_mem_orthogonal
    fun ω ↦ Submodule.sub_mem _ (hf ω) (hg ω)
  have h₃ := hU.tendsto_average_norm_inner_self_of_forall_mem_orthogonal
    fun ω ↦ Submodule.add_mem _ (hf ω) (Submodule.smul_mem _ Complex.I (hg ω))
  have h₄ := hU.tendsto_average_norm_inner_self_of_forall_mem_orthogonal
    fun ω ↦ Submodule.sub_mem _ (hf ω) (Submodule.smul_mem _ Complex.I (hg ω))
  have hsum := TauCeti.tendsto_average_add
    (fun T ↦ (((hc _).add (hc _)).add (hc _)).intervalIntegrable 0 T)
    (fun T ↦ (hc _).intervalIntegrable 0 T)
    (TauCeti.tendsto_average_add (fun T ↦ ((hc _).add (hc _)).intervalIntegrable 0 T)
      (fun T ↦ (hc _).intervalIntegrable 0 T)
      (TauCeti.tendsto_average_add (fun T ↦ (hc _).intervalIntegrable 0 T)
        (fun T ↦ (hc _).intervalIntegrable 0 T) h₁ h₂) h₃) h₄
  simp only [add_zero] at hsum
  refine TauCeti.tendsto_average_of_forall_le
    (fun T ↦ (continuous_const.inner (U.continuous_orbit f)).norm.intervalIntegrable 0 T)
    (fun _ ↦ norm_nonneg _) fun ε hε ↦ ⟨_,
      fun T ↦ ((((hc _).add (hc _)).add (hc _)).add (hc _)).intervalIntegrable 0 T, hsum,
      fun t ↦ ?_⟩
  have hpol := (U.complexLinearOperator hU.isComplexLinear t : H →ₗ[ℂ] H).norm_inner_le_add g f
  simp only [ContinuousLinearMap.coe_coe, complexLinearOperator_apply] at hpol
  simp only [Pi.add_apply]
  linarith [norm_nonneg ⟪f + g, U t (f + g)⟫_ℂ, norm_nonneg ⟪f - g, U t (f - g)⟫_ℂ,
    norm_nonneg ⟪f + Complex.I • g, U t (f + Complex.I • g)⟫_ℂ,
    norm_nonneg ⟪f - Complex.I • g, U t (f - Complex.I • g)⟫_ℂ]

/-- *Vanishing averaged centered correlations.* Let {lean}`U` be a unitary C₀-group on a complete
complex Hilbert space, fixing a unit vector {lean}`e`, whose eigenvectors at every frequency are
multiples of {lean}`e`. Then for all $`f g \in H`,
$`T^{-1} \int_0^T \|\langle g, U_t f\rangle - \langle e, f\rangle \langle g, e\rangle\| \, dt \to 0`.
-/
theorem tendsto_average_norm_inner_sub_of_forall_mem_eigenspace (hU : U.IsUnitary) {e : H}
    (he : ⟪e, e⟫_ℂ = 1) (hUe : ∀ t, U t e = e)
    (heig : ∀ (ω : ℝ) (u : H), u ∈ U.eigenspace hU.isComplexLinear ω → ∃ c : ℂ, u = c • e)
    (f g : H) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪g, U t f⟫_ℂ - ⟪e, f⟫_ℂ * ⟪g, e⟫_ℂ‖) atTop
      (𝓝 0) := by
  -- the centered correlation is the correlation of `f - ⟪e, f⟫ e` and `g - ⟪e, g⟫ e`, which
  -- are orthogonal to every common eigenspace
  have horth (v : H) (ω : ℝ) : v - ⟪e, v⟫_ℂ • e ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_
    obtain ⟨c, rfl⟩ := heig ω u hu
    simp only [inner_smul_left, inner_sub_right, inner_smul_right, he, mul_one]
    ring
  have hcorr (t : ℝ) : ⟪g, U t f⟫_ℂ - ⟪e, f⟫_ℂ * ⟪g, e⟫_ℂ =
      ⟪g - ⟪e, g⟫_ℂ • e, U t (f - ⟪e, f⟫_ℂ • e)⟫_ℂ := by
    have hinv : ⟪e, U t f⟫_ℂ = ⟪e, f⟫_ℂ := by
      rw [← hU.inner_map_map t e f, hUe]
    simp only [map_sub, hU.map_smul, hUe, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hinv, he, inner_conj_symm]
    ring
  simpa only [hcorr] using
    hU.tendsto_average_norm_inner_of_forall_mem_orthogonal (horth f) (horth g)

end IsUnitary

end TauCeti.Semigroups.StronglyContinuousGroup
