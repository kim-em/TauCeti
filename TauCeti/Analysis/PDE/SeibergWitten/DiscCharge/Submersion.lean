/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.DiscMollification.Submersion
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Topology.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilization of the disc charges along a submersive family of discs

Let $`(b_k, \alpha_k)` be a family of abelian Higgs pairs on a finite-dimensional real vector space
$`E`, along a filter $`l`, with cutoff currents
$`\Theta_k = i F_{b_k} + d(\chi(|\alpha_k|^2) \tau_k)`
({name}`TauCeti.SeibergWitten.cutoffCurrent`), and let $`\sigma` be a smooth disc whose boundary
circle lies in the vacuum region $`\{\chi(|\alpha_k|^2) = 1\}`. Its charge
$`\int_D \sigma^* \Theta_k` is $`2\pi` times an integer
({name}`TauCeti.SeibergWitten.exists_int_integral_cutoffCurrent_comp_closedBall`). When the
coefficients of the $`\Theta_k` converge as distributions these integers are eventually constant: in
a chart this follows by averaging over the translated discs $`\sigma + p`
({name}`TauCeti.SeibergWitten.exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq`).

This file proves the stabilization for an arbitrary family of discs $`\sigma_p = F (p, \cdot)`
through $`\sigma`, indexed by parameters $`p` in a finite-dimensional space $`X`, that is smooth and
a submersion on an open set $`\Omega \subseteq X \times \mathbb{C}`: the form in which Taubes moves
a disc of a manifold by the flows of finitely many vector fields spanning the tangent spaces along
it. Outside $`\Omega` the family need not be smooth, so the results apply chart by chart. The
hypotheses are:

* a weight $`\rho` of integral one on parameters and a cutoff $`\psi` on the source plane, equal to
  $`1` on the closed disc $`D` of the charge, with
  $`\operatorname{supp}(\rho) \times \operatorname{supp}(\psi)` inside $`\Omega`;
* a preconnected set $`S` of parameters containing $`\operatorname{supp}(\rho)` and the parameter
  $`p_0` of $`\sigma`, whose discs $`\sigma_p` are $`C^2` and depend continuously on $`p` along the
  boundary circle;
* a *vacuum collar*: eventually along $`l`, for every $`p \in S`, every point of
  $`\operatorname{supp}(\psi)` outside the open disc is mapped by $`\sigma_p` into the vacuum
  region, where $`\chi = 1` near $`|\alpha_k|^2`;
* convergence of the coefficients $`\Theta_k(y)(v, w)` as distributions.

Then the charges of $`\sigma` are eventually $`2\pi n` for one integer $`n` (TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion)}`exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion`),
and they are eventually $`0` when the coefficients tend to $`0` (TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.eventually_integral_cutoffCurrent_comp_closedBall_eq_zero_of_submersion)}`eventually_integral_cutoffCurrent_comp_closedBall_eq_zero_of_submersion`).

The proof combines three facts. The collar puts the boundary circle of every disc $`\sigma_p`,
$`p \in S`, in the vacuum, so by homotopy invariance all these discs carry the charge of $`\sigma`
({name}`TauCeti.SeibergWitten.integral_cutoffCurrent_comp_closedBall_eq_of_continuousOn`). The
cutoff current vanishes on the collar ({name}`TauCeti.SeibergWitten.cutoffCurrent_eq_zero`), so the
smoothed pairing $`\int \psi(z) \, \sigma_p^* \Theta_k` is the charge of $`\sigma_p` on $`D`. And a
pairing common to the discs of a submersive family over the support of $`\rho` is a pairing of
$`\Theta_k` with fixed test functions, the mollified disc
({name}`TauCeti.exists_int_eventually_eq_mul_of_discFamily`).

## Main results

* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion)}`exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion`:
  stabilization of the integer charges along a submersive family.
* {forward}`TauCeti.SeibergWitten.eventually_integral_cutoffCurrent_comp_closedBall_eq_zero_of_submersion`:
  their vanishing when the coefficients tend to $`0`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Set MeasureTheory TopologicalSpace TestFunction
open scoped Topology Real ContDiff Distributions

namespace TauCeti.SeibergWitten

variable {χ : ℝ → ℝ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X × ℂ → E}

/-- *The smoothed pairing of a disc with a vacuum collar is its charge.* Let {lean}`ψ` equal $`1` on
the closed disc $`D` of radius {lean}`r` about {lean}`z₀`, and suppose that $`\sigma = F (p, \cdot)`
maps every point of $`\operatorname{supp}(\psi)` outside the open disc into the vacuum region, where
$`\chi = 1` near $`|\alpha|^2`. Then the pairing
$`\int \psi(z) \, \Theta(\sigma(z))(\partial_s \sigma(z), \partial_t \sigma(z)) \, dz` of the cutoff
current $`\Theta` with $`\sigma` smoothed by {lean}`ψ` is the charge $`\int_D \sigma^* \Theta`. -/
private theorem integral_mul_cutoffCurrent_eq_setIntegral {α : E → ℂ}
    {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {z₀ : ℂ} {r : ℝ} (hα : ContDiff ℝ 2 α) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {ψ : ℂ → ℝ} (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) {p : X}
    (hF : ∀ z ∈ tsupport ψ, DifferentiableAt ℝ F (p, z))
    (hvac : ∀ z ∈ tsupport ψ, r ≤ dist z z₀ → χ =ᶠ[𝓝 (normSq (α (F (p, z))))] 1) :
    ∫ z : ℂ, ψ z * cutoffCurrent χ b α (F (p, z))
        ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)] =
      ∫ z in Metric.closedBall z₀ r,
        (cutoffCurrent χ b α (F (p, z))).compContinuousLinearMap
          (fderiv ℝ (fun z ↦ F (p, z)) z) ![1, I] := by
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ Metric.closedBall z₀ r
  · have hzψ : z ∈ tsupport ψ := subset_tsupport _ (by rw [Function.mem_support, hψ z hz]; simp)
    rw [indicator_of_mem hz, hψ z hz, compContinuousLinearMap_apply_vecCons_two,
      fderiv_slice_right (hF z hzψ)]
    simp
  rw [indicator_of_notMem hz]
  by_cases hzψ : z ∈ tsupport ψ
  · -- On the collar the cutoff current vanishes.
    have hv := hvac z hzψ (by simpa [Metric.mem_closedBall] using hz : r < dist z z₀).le
    rw [cutoffCurrent_eq_zero hα.contDiffAt (ne_zero_of_cutoff_eq_one hχ₀ hv.eq_of_nhds) hv]
    simp
  · rw [image_eq_zero_of_notMem_tsupport hzψ, zero_mul]

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μX : Measure X} [μX.IsAddHaarMeasure] {ν : Measure E}
  [ν.IsAddHaarMeasure] {ι : Type*} {l : Filter ι} {α : ι → E → ℂ}
  {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {Ω : Opens (X × ℂ)} {z₀ : ℂ} {r : ℝ} {U : Opens X}
  {O : Opens ℂ} {S : Set X} {p₀ : X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Eventually along {lean}`l`, all the discs of the family over the support of {lean}`ρ` carry the
charge of $`F (p_0, \cdot)`, as their smoothed pairings, and this charge is $`2\pi` times an
integer. -/
private theorem eventually_forall_integral_mul_cutoffCurrent_eq (hr : 0 ≤ r)
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hF : ContDiffOn ℝ ∞ F Ω) (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω)
    (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ))
    (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) (hS : IsPreconnected S) (hρS : tsupport ρ ⊆ S)
    (hp₀ : p₀ ∈ S) (hσ : ∀ p ∈ S, ContDiff ℝ 2 fun z ↦ F (p, z))
    (hσc : ContinuousOn F (S ×ˢ Metric.sphere z₀ r))
    (hvac : ∀ᶠ k in l, ∀ p ∈ S, ∀ z ∈ tsupport ψ, r ≤ dist z z₀ →
      χ =ᶠ[𝓝 (normSq (α k (F (p, z))))] 1) :
    ∀ᶠ k in l, (∀ p ∈ tsupport ρ, ∫ z : ℂ, ψ z * cutoffCurrent χ (b k) (α k) (F (p, z))
        ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)] =
          ∫ z in Metric.closedBall z₀ r,
            (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
              (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I]) ∧
      ∃ n : ℤ, ∫ z in Metric.closedBall z₀ r,
        (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
          (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I] = 2 * π * n := by
  -- Over `supp ρ × supp ψ ⊆ Ω` the family is differentiable.
  have hF1 {p : X} (hp : p ∈ tsupport ρ) (z : ℂ) (hz : z ∈ tsupport ψ) :
      DifferentiableAt ℝ F (p, z) :=
    (hF.differentiableOn (by simp)).differentiableAt
      (Ω.isOpen.mem_nhds (hUO ⟨ρ.tsupport_subset hp, ψ.tsupport_subset hz⟩))
  -- The boundary circle lies in the support of `ψ`, so in the collar.
  have hcirc (θ : ℝ) : circleMap z₀ r θ ∈ tsupport ψ ∧ r ≤ dist (circleMap z₀ r θ) z₀ := by
    have hmem := circleMap_mem_sphere z₀ hr θ
    refine ⟨subset_tsupport _ ?_, (Metric.mem_sphere.1 hmem).ge⟩
    rw [Function.mem_support, hψ _ (Metric.sphere_subset_closedBall hmem)]
    exact one_ne_zero
  filter_upwards [hvac] with k hk
  have hbd (p : X) (hp : p ∈ S) (θ : ℝ) :
      χ (normSq (α k ((fun p z ↦ F (p, z)) p (circleMap z₀ r θ)))) = 1 :=
    (hk p hp _ (hcirc θ).1 (hcirc θ).2).eq_of_nhds
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [integral_mul_cutoffCurrent_eq_setIntegral (hα k) hχ₀ hψ (hF1 hp) (hk p (hρS hp))]
    exact integral_cutoffCurrent_comp_closedBall_eq_of_continuousOn hS hr (hα k) (hb k) hχ hχ₀
      hσ hσc hbd (hρS hp) hp₀
  · obtain ⟨n, -, hn⟩ := exists_int_integral_cutoffCurrent_comp_closedBall hr (hα k) (hb k) hχ
      hχ₀ (hσ p₀ hp₀) (hbd p₀ hp₀)
    exact ⟨n, hn⟩

/-- *Stabilization of the disc charges along a submersive family.* Let
$`F : X \times \mathbb{C} \to E` be a family of discs through $`\sigma = F (p_0, \cdot)`, smooth and
submersive on an open set $`\Omega \subseteq X \times \mathbb{C}`. Let {lean}`ρ` be a weight of
integral one on an open set {lean}`U` of parameters and {lean}`ψ` a cutoff on an open set
$`O \subseteq \mathbb{C}`, equal to $`1` on the closed disc $`D` of radius {lean}`r` about
{lean}`z₀`, with $`U \times O \subseteq \Omega`, and let {lean}`S` be a preconnected set of
parameters containing {lean}`p₀` and the support of {lean}`ρ`, whose discs $`F (p, \cdot)` are
$`C^2` and with {lean}`F` continuous on $`S \times \partial D`. Suppose that eventually along
{lean}`l` every disc $`F (p, \cdot)`, $`p \in S`, maps the points of $`\operatorname{supp}(\psi)`
outside the open disc into the vacuum region, where $`\chi = 1` near $`|\alpha_k|^2`, and that the
coefficients of the cutoff currents $`\Theta_k` converge as distributions. Then the integer charges
of $`\sigma` are eventually constant: there is an integer $`n` with
$`\int_D \sigma^* \Theta_k = 2\pi n` eventually along {lean}`l`. -/
theorem exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hF : ContDiffOn ℝ ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x))
    (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1)
    (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) (hS : IsPreconnected S) (hρS : tsupport ρ ⊆ S)
    (hp₀ : p₀ ∈ S) (hσ : ∀ p ∈ S, ContDiff ℝ 2 fun z ↦ F (p, z))
    (hσc : ContinuousOn F (S ×ˢ Metric.sphere z₀ r))
    (hvac : ∀ᶠ k in l, ∀ p ∈ S, ∀ z ∈ tsupport ψ, r ≤ dist z z₀ →
      χ =ᶠ[𝓝 (normSq (α k (F (p, z))))] 1)
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      ∃ L, Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂ν) l (𝓝 L)) :
    ∃ n : ℤ, ∀ᶠ k in l, ∫ z in Metric.closedBall z₀ r,
      (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
        (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I] = 2 * π * n := by
  -- A disc of negative radius is empty and carries the charge `0`.
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, Eventually.of_forall fun k ↦ by simp [Metric.closedBall_eq_empty.2 hr]⟩
  have h := eventually_forall_integral_mul_cutoffCurrent_eq hr hα hb hχ hχ₀ hF hUO ρ ψ hψ hS hρS
    hp₀ hσ hσc hvac
  exact exists_int_eventually_eq_mul_of_discFamily (μX := μX) (Ω' := ⊤) hF (fun _ _ ↦ trivial)
    hsurj (fun k ↦ (continuous_cutoffCurrent (hα k) (hb k) hχ hχ₀).continuousOn)
    (fun φ m ↦ hlim φ φ.contDiff φ.hasCompactSupport m) hUO ρ ψ hρ₁ (h.mono fun _ hk ↦ hk.1)
    (h.mono fun _ hk ↦ hk.2)

/-- *Vanishing of the disc charges along a submersive family.* Under the hypotheses of
TauCeti.SeibergWitten.
{name}`exists_int_eventually_integral_cutoffCurrent_comp_closedBall_eq_of_submersion`, suppose that
the coefficients of the cutoff currents $`\Theta_k` tend to $`0` as distributions. Then the integer
charges of $`\sigma = F (p_0, \cdot)` are eventually $`0`. -/
theorem eventually_integral_cutoffCurrent_comp_closedBall_eq_zero_of_submersion
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hF : ContDiffOn ℝ ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x))
    (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1)
    (hψ : ∀ z ∈ Metric.closedBall z₀ r, ψ z = 1) (hS : IsPreconnected S) (hρS : tsupport ρ ⊆ S)
    (hp₀ : p₀ ∈ S) (hσ : ∀ p ∈ S, ContDiff ℝ 2 fun z ↦ F (p, z))
    (hσc : ContinuousOn F (S ×ˢ Metric.sphere z₀ r))
    (hvac : ∀ᶠ k in l, ∀ p ∈ S, ∀ z ∈ tsupport ψ, r ≤ dist z z₀ →
      χ =ᶠ[𝓝 (normSq (α k (F (p, z))))] 1)
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂ν) l (𝓝 0)) :
    ∀ᶠ k in l, ∫ z in Metric.closedBall z₀ r,
      (cutoffCurrent χ (b k) (α k) (F (p₀, z))).compContinuousLinearMap
        (fderiv ℝ (fun z ↦ F (p₀, z)) z) ![1, I] = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · exact Eventually.of_forall fun k ↦ by simp [Metric.closedBall_eq_empty.2 hr]
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have h := eventually_forall_integral_mul_cutoffCurrent_eq hr hα hb hχ hχ₀ hF hUO ρ ψ hψ hS hρS
    hp₀ hσ hσc hvac
  -- The charges are pairings with the mollified disc, so they tend to `0`.
  have hc := tendsto_sum_discFamilyMollification_of_forall_eq (μX := μX) (Ω' := ⊤)
    (hF := hF) (hFΩ := fun _ _ ↦ trivial) (hsurj := hsurj) (Module.finBasis ℝ E)
    (fun k ↦ (continuous_cutoffCurrent (hα k) (hb k) hχ hχ₀).continuousOn) (L := 0)
    (fun φ m ↦ hlim φ φ.contDiff φ.hasCompactSupport m) hUO ρ ψ hρ₁ (h.mono fun _ hk ↦ hk.1)
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hc
  -- Quantized charges tending to `0` are eventually one multiple of `2π`, which must be `0`.
  obtain ⟨n, hn⟩ := Tendsto.exists_eventually_eq_mul_intCast hc (h.mono fun _ hk ↦ hk.2)
  have hn0 : 2 * π * (n : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hn.mono fun k hk ↦ hk.symm)) hc
  filter_upwards [hn] with k hk
  rw [hk, hn0]

end TauCeti.SeibergWitten
