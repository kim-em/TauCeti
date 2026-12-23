/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Compactness
public import TauCeti.Analysis.Distribution.Mass.FormCurrent
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Mass bounds for the curvature current at large parameter

In Taubes's passage from Seiberg–Witten solutions on a symplectic four-manifold to pseudoholomorphic
curves, a solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta` and an
$`E`-connection $`a = i b`, whose curvature is $`i F_a = -db`. Its *curvature current* is

$`T_r(\zeta) = (2\pi)^{-1} \int i F_a \wedge \zeta`

({forward}`Orientation.curvatureCurrent`). This file shows that the coarse large-parameter
estimates bound the mass of $`T_r` independently of $`r`, and hence that the curvature currents have
closed weak limits as $`r \to \infty`.

The scaled $`L^2` bound $`r^{-1} \|F_a\|_2^2 \le C` alone only gives $`\|F_a\|_2 = O(\sqrt{r})`. The
mass bound instead combines three inputs, each of which Taubes proves for actual solutions:

* the $`L^1` bound $`r \int |1 - |\alpha|^2 - |\beta|^2| \le L` on the spinor defect;
* the bound $`|\beta|^2 \le (C / r) w_+ + C / r^2` on the off-diagonal component, where
  $`w_+ = \max(1 - |\alpha|^2, 0)` is the vacuum defect;
* the curvature bounds $`|F_a^+| \le (r / (4\sqrt{2})) w_+ + C` and
  $`|F_a^-| \le (r / (4\sqrt{2})) (1 + C r^{-1/2}) w_+ + C`.

Since $`1 - |\alpha|^2 = (1 - |\alpha|^2 - |\beta|^2) + |\beta|^2`, the first two give, once
$`r \ge 2C`, the pointwise bound $`w_+ \le 2 |1 - |\alpha|^2 - |\beta|^2| + 2C / r^2`
({name}`TauCeti.SeibergWitten.max_one_sub_le_two_mul_abs_sub_add`) and so the $`L^1` bound
$`r \int w_+ \le 2L + 2C \operatorname{vol} / r` on the vacuum defect
({name}`TauCeti.SeibergWitten.mul_setIntegral_max_one_sub_le`). Integrating the curvature bound
$`|F_a| \le A r w_+ + B` then bounds $`\int |F_a|` independently of $`r`
({name}`TauCeti.SeibergWitten.setLIntegral_enorm_le_of_norm_le`), and with it the mass of $`T_r`
({forward}`Orientation.exists_mass_curvatureCurrent_le`). Because $`F_a` is exact, $`T_r` has zero
boundary ({forward}`Orientation.curvatureCurrent_comp_extDerivCLM`). The weak compactness of
mass-bounded currents then provides, for any family of solutions with $`r \ge r_0`, a weak cluster
point which is a closed current of bounded mass
({forward}`Orientation.exists_mapClusterPt_curvatureCurrent`).

The setting is a coordinate chart: an oriented finite-dimensional real vector space with an open set
$`\Omega` of finite Haar measure, on which the fields and estimates are given. The pointwise norms
are operator norms of alternating maps, as in {name}`Distribution.mass`; on an inner product space
they differ from the Euclidean norms of forms by dimensional constants only. The estimates
themselves, and the splitting of $`i F_a` into its self-dual and anti-self-dual parts, are inputs
here.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Seiberg–Witten invariants and pseudo-holomorphic subvarieties for self-dual,
  harmonic 2-forms*, Geom. Topol. 3 (1999), 167–210.
-/

public section

open MeasureTheory TopologicalSpace TestFunction Distribution Filter Set Real
open scoped Distributions ENNReal NNReal

namespace Orientation

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {l : ℕ} {n : ℕ∞}

/-- The *curvature current* $`T(\zeta) = (2\pi)^{-1} \int i F_a \wedge \zeta` of the connection
$`a = i b` on the trivial line over {lean}`Ω`, whose curvature is $`i F_a = -db`. It is
$`-(2\pi)^{-1}` times the current of the form $`db` ({name}`Orientation.formCurrent`). -/
noncomputable def curvatureCurrent (o : Orientation ℝ E (Fin (1 + 1 + l))) (Ω : Opens E)
    (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  -(2 * π)⁻¹ • o.formCurrent Ω (extDeriv b)

/-- The curvature current is $`-(2\pi)^{-1}` times the current of $`db`. -/
theorem curvatureCurrent_def (o : Orientation ℝ E (Fin (1 + 1 + l))) (Ω : Opens E)
    (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) :
    (curvatureCurrent o Ω b : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      -(2 * π)⁻¹ • o.formCurrent Ω (extDeriv b) :=
  (rfl)

/-- For a form {lean}`b` that is $`C^1` on {lean}`Ω`, the curvature current is
$`\zeta \mapsto (2\pi)^{-1} \int (-db) \wedge \zeta`, computed in any basis {lean}`e` of the given
orientation with its Haar measure. -/
theorem curvatureCurrent_apply (o : Orientation ℝ E (Fin (1 + 1 + l))) (Ω : Opens E)
    (e : Module.Basis (Fin (1 + 1 + l)) ℝ E) (he : e.orientation = o)
    {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hb : ContDiffOn ℝ 1 b Ω) (ζ : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ)) :
    curvatureCurrent o Ω b ζ =
      (2 * π)⁻¹ * ∫ x, ContinuousAlternatingMap.wedge (-extDeriv b x) (ζ x) e ∂e.addHaar := by
  have hloc : LocallyIntegrableOn (extDeriv b) Ω e.addHaar :=
    (TauCeti.contDiffOn_extDeriv hb Ω.isOpen (r := 0) (by simp)).continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet
  rw [curvatureCurrent_def, smul_apply, o.formCurrent_apply Ω e he hloc, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  congr 1 with x
  rw [← neg_one_smul ℝ (extDeriv b x), ContinuousAlternatingMap.wedge_smul_left,
    smul_apply, smul_eq_mul]
  ring

/-- *The curvature current has zero boundary*: for a form {lean}`b` that is $`C^2` on {lean}`Ω`,
$`T(d\eta) = 0` for every test form $`\eta`, because $`i F_a = -db` is closed on {lean}`Ω`. -/
theorem curvatureCurrent_comp_extDerivCLM {k : ℕ} (o : Orientation ℝ E (Fin (1 + 1 + (k + 1))))
    (Ω : Opens E) {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hb : ContDiffOn ℝ 2 b Ω) :
    curvatureCurrent o Ω b ∘L (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) = 0 := by
  have hb' (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 b x := hb.contDiffAt (Ω.isOpen.mem_nhds hx)
  rw [curvatureCurrent_def, ContinuousLinearMap.smul_comp,
    o.formCurrent_comp_extDerivCLM_of_extDeriv_eq_zero Ω
      (fun x hx ↦ (TauCeti.contDiffAt_extDeriv (hb' x hx) (by norm_num)).contDiffWithinAt)
      (fun x hx ↦ extDeriv_extDeriv_apply (hb' x hx) (by simp)), smul_zero]

variable {H G : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]

/-- *The mass of the curvature current is bounded independently of $`r`.* Fix an open set {lean}`Ω`
of finite Haar measure and constants $`C, A \ge 0`, {lean}`L` and {lean}`B`. There is $`M` such that
the following holds for every $`r \ge \max 1 (2 C)` and all fields: a connection $`a = i b`, a
section $`\alpha` and a component $`\beta`, such that on {lean}`Ω`, with the vacuum defect
$`w_+ = \max(1 - |\alpha|^2, 0)`,

* $`|\beta|^2 \le (C / r) w_+ + C / r^2`,
* the spinor defect $`1 - |\alpha|^2 - |\beta|^2` is integrable with
  $`r \int_\Omega |1 - |\alpha|^2 - |\beta|^2| \le L`,
* $`|db| \le A r w_+ + B`.

Then the curvature current $`T = (2\pi)^{-1} \int i F_a \wedge \cdot` of $`a` has mass at most $`M`.
-/
theorem exists_mass_curvatureCurrent_le (o : Orientation ℝ E (Fin (1 + 1 + l))) (Ω : Opens E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : μ Ω ≠ ∞) {C L A B : ℝ} (hC : 0 ≤ C)
    (hA : 0 ≤ A) :
    ∃ M : ℝ≥0, ∀ ⦃r : ℝ⦄ ⦃b : E → E [⋀^Fin 1]→L[ℝ] ℝ⦄ ⦃α : E → H⦄ ⦃β : E → G⦄,
      max 1 (2 * C) ≤ r →
      (∀ x ∈ Ω, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2) →
      IntegrableOn (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) Ω μ →
      r * ∫ x in Ω, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ L →
      (∀ x ∈ Ω, ‖extDeriv b x‖ ≤ A * r * max (1 - ‖α x‖ ^ 2) 0 + B) →
      mass (curvatureCurrent o Ω b : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) ≤ M := by
  obtain ⟨K, hK⟩ := o.exists_mass_formCurrent_le (n := n) Ω μ
  set N : ℝ := 2 * A * L + (2 * A * C + max B 0) * μ.real Ω
  refine ⟨‖(2 * π)⁻¹‖₊ * K * N.toNNReal, fun r b α β hr hβ hd hL hF ↦ ?_⟩
  have hr₁ : 1 ≤ r := le_of_max_le_left hr
  have hrC : 2 * C ≤ r := le_of_max_le_right hr
  have hint := TauCeti.SeibergWitten.setLIntegral_enorm_le_of_norm_le Ω.isOpen.measurableSet hΩ
    hC hrC hd hβ hL hA hF
  -- `C / r ≤ C` and `B ≤ max B 0` remove the dependence on `r`.
  have hN : 2 * A * L + (2 * A * (C / r) + B) * μ.real Ω ≤ N := by
    have : C / r ≤ C := div_le_self hC hr₁
    have : 0 ≤ μ.real Ω := measureReal_nonneg
    simp only [N]
    gcongr
    exact le_max_left B 0
  rw [curvatureCurrent_def, FunLike.coe_smul, mass_smul, eNorm_neg]
  calc ‖(2 * π)⁻¹‖ₑ * mass (o.formCurrent Ω (extDeriv b) : 𝓓^{n}(Ω, _) →L[ℝ] ℝ)
      ≤ ‖(2 * π)⁻¹‖ₑ * (K * ∫⁻ x in Ω, ‖extDeriv b x‖ₑ ∂μ) := by gcongr; exact hK _
    _ ≤ ‖(2 * π)⁻¹‖ₑ * (K * ENNReal.ofReal N) := by
        gcongr
        exact hint.trans (ENNReal.ofReal_le_ofReal hN)
    _ = ((‖(2 * π)⁻¹‖₊ * K * N.toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal, eNorm_eq_nnNorm]
        push_cast
        ring

/-- *Closed weak limits of the curvature currents.* Fix an open set {lean}`Ω` of finite Haar
measure, a constant $`C \ge 0` and a constant {lean}`L`. There is $`M`, depending only on these data
and the orientation, with the following property. Consider a family, indexed by $`i` along a
nontrivial filter, of parameters $`r_i \ge \max 1 (2 C)` and fields $`(b_i, \alpha_i, \beta_i)` with
$`b_i` of class $`C^2` on {lean}`Ω` satisfying Taubes's coarse estimates there: with
$`w_+ = \max(1 - |\alpha_i|^2, 0)`,

* $`|\beta_i|^2 \le (C / r_i) w_+ + C / r_i^2`,
* $`r_i \int_\Omega |1 - |\alpha_i|^2 - |\beta_i|^2| \le L`, the spinor defect being integrable,
* $`i F_{a_i} = -db_i = F^+ + F^-` with $`|F^+| \le (r_i / (4\sqrt{2})) w_+ + C` and
  $`|F^-| \le (r_i / (4\sqrt{2})) (1 + C r_i^{-1/2}) w_+ + C`.

Then the curvature currents $`T_i = (2\pi)^{-1} \int i F_{a_i} \wedge \cdot` have a cluster point
$`T`, for convergence on each test form, which is a closed current of mass at most $`M`. The forms
$`F^+` and $`F^-` may be any splitting of $`i F_{a_i}`; in Taubes's estimates they are its self-dual
and anti-self-dual parts. -/
theorem exists_mapClusterPt_curvatureCurrent {k : ℕ}
    (o : Orientation ℝ E (Fin (1 + 1 + (k + 1)))) (Ω : Opens E) (μ : Measure E)
    [μ.IsAddHaarMeasure] (hΩ : μ Ω ≠ ∞) {C : ℝ} (L : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ≥0, ∀ {ι : Type u} (f : Filter ι) [f.NeBot] {r : ι → ℝ}
      {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E → H} {β : ι → E → G}
      {Fp Fm : ι → E → E [⋀^Fin (1 + 1)]→L[ℝ] ℝ}, (∀ i, max 1 (2 * C) ≤ r i) →
      (∀ i, ContDiffOn ℝ 2 (b i) Ω) →
      (∀ i, ∀ x ∈ Ω, ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2) →
      (∀ i, IntegrableOn (fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2) Ω μ) →
      (∀ i, r i * ∫ x in Ω, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂μ ≤ L) →
      (∀ i, ∀ x ∈ Ω, -extDeriv (b i) x = Fp i x + Fm i x) →
      (∀ i, ∀ x ∈ Ω, ‖Fp i x‖ ≤ r i / (4 * √2) * max (1 - ‖α i x‖ ^ 2) 0 + C) →
      (∀ i, ∀ x ∈ Ω,
        ‖Fm i x‖ ≤ r i / (4 * √2) * (1 + C / √(r i)) * max (1 - ‖α i x‖ ^ 2) 0 + C) →
      ∃ T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ,
        mass T ≤ M ∧ T ∘L extDerivCLM = 0 ∧
          MapClusterPt (⇑T) f fun i ↦ ⇑(curvatureCurrent o Ω (b i)) := by
  set A : ℝ := (2 + C) / (4 * √2)
  have hA : 0 ≤ A := by positivity
  obtain ⟨M, hM⟩ := exists_mass_curvatureCurrent_le (H := H) (G := G) (n := ⊤) (l := k + 1) o Ω
    μ hΩ (L := L) (B := 2 * C) hC hA
  refine ⟨M, fun f _ r b α β Fp Fm hr hb hβ hd hL hsplit hFp hFm ↦ ?_⟩
  -- The two curvature bounds give `|db| ≤ A r w₊ + 2 C`, using `C / √r ≤ C` for `r ≥ 1`.
  have hF (i) (x : E) (hx : x ∈ Ω) :
      ‖extDeriv (b i) x‖ ≤ A * r i * max (1 - ‖α i x‖ ^ 2) 0 + 2 * C := by
    have hr₁ : 1 ≤ r i := le_of_max_le_left (hr i)
    have hsq : C / √(r i) ≤ C := div_le_self hC (by simpa using Real.sqrt_le_sqrt hr₁)
    calc ‖extDeriv (b i) x‖ = ‖Fp i x + Fm i x‖ := by rw [← hsplit i x hx, norm_neg]
      _ ≤ ‖Fp i x‖ + ‖Fm i x‖ := norm_add_le _ _
      _ ≤ r i / (4 * √2) * max (1 - ‖α i x‖ ^ 2) 0 + C +
          (r i / (4 * √2) * (1 + C / √(r i)) * max (1 - ‖α i x‖ ^ 2) 0 + C) :=
          add_le_add (hFp i x hx) (hFm i x hx)
      _ ≤ r i / (4 * √2) * max (1 - ‖α i x‖ ^ 2) 0 + C +
          (r i / (4 * √2) * (1 + C) * max (1 - ‖α i x‖ ^ 2) 0 + C) := by gcongr
      _ = A * r i * max (1 - ‖α i x‖ ^ 2) 0 + 2 * C := by
          simp only [A]
          ring
  -- The curvature currents are closed currents of mass `≤ M`, so they have a closed weak limit.
  exact exists_mapClusterPt_of_mass_le_of_comp_extDerivCLM_eq_zero (f := f)
    (T := fun i ↦ curvatureCurrent o Ω (b i))
    (Eventually.of_forall fun i ↦ hM (hr i) (hβ i) (hd i) (hL i) (hF i))
    (Eventually.of_forall fun i ↦ curvatureCurrent_comp_extDerivCLM o Ω (hb i))

end Orientation
