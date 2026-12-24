/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping
import scripts.DocRoles

set_option doc.verso true

/-!
# Core perturbations of the capping families

The unit of the pair-of-pants product is proved with the _capping families_: the negative plane with
Hamiltonian $`H_q` is plumbed into the input end $`q \ne \infty` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H`, along a neck of length $`L`, giving the
datum $`K_L = \operatorname{plumbedPerturbation}(\operatorname{Pi.single}(\infty, H_q), H, q, L)`
({name}`TauCeti.Floer.plumbedPerturbation`). Making the moduli spaces of these families regular
calls for perturbing $`K_L` by Hamiltonian one-forms $`\delta = \delta_s ds + \delta_t dt`
supported in the core of $`S`, where $`K_L` vanishes for
$`L \ge 2` ({name}`TauCeti.Floer.plumbedPerturbation_eq_zero_of_forall_le`), as for the pair of
pants itself ({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore`). This
file shows that such perturbations keep the properties of $`K_L` on which the energy estimates of
the family rest.

* *The ends are untouched.* If $`\delta` vanishes off a set on which the longitudinal coordinate of
  the end $`r` is at most $`1`, then beyond the height $`L` of that end $`K_L + \delta` is still
  $`(\operatorname{update}(H, q, 0))_r(t)\, dt`
  ({forward}`TauCeti.Floer.plumbedPerturbation_single_inf_add_eq_smul_endAngularForm`), and
  $`K_L + \delta` is $`C^n` on $`S \times M` when the Hamiltonians and $`\delta` are
  ({forward}`TauCeti.Floer.contMDiffAt_plumbedPerturbation_single_inf_add`).
* *The curvature splits.* Since $`K_L` vanishes near the support of $`\delta`, the curvature of the
  sum is the sum of the curvatures, with no Poisson-bracket cross term
  ({name (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_plumbedPerturbation_add)}`SmoothTwoForm.hamiltonianCurvature_plumbedPerturbation_add`,
  for every plumbed datum). So it is integrable over $`S` along every map continuous on $`S`, for a
  $`C^1` perturbation of compact support
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf_add)}`SmoothTwoForm.IsNondegenerate.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf_add`),
  and its integrated absolute value is at most that of $`K_L`, bounded by
  $`B_q + B_0 + B_1 + B_{\infty}` when $`|H_r| \le B_r` whatever the neck length $`L > 4`,
  plus that of $`\delta`
  ({forward (full := TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_add_le)}`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_add_le`).
  So when that of $`\delta` is at most $`C`, the integral of the curvature over every region is at
  least $`-(B_q + B_0 + B_1 + B_{\infty} + C)`
  ({forward (full := TauCeti.SmoothTwoForm.neg_add_sum_add_le_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_add)}`SmoothTwoForm.neg_add_sum_add_le_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_add`).
  For a jointly $`C^1` family $`\delta_p` with a common compact support, over a compact parameter
  set,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact)}`SmoothTwoForm.IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`
  bounds the second term uniformly in the parameter, so the allowance is uniform over the family and
  the neck length.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, for
  localized Hamiltonian variations and curvature in the inhomogeneous equation.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
-/

public section

open Function MeasureTheory Set
open scoped Manifold
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {q : Puncture} {L : ℝ}

/-- *A core perturbation leaves the ends of the capping datum untouched.* For $`L > 2`, if
$`\delta = \delta_s ds + \delta_t dt` vanishes off a set {lean}`D` on which the signed longitudinal
coordinate of the end {lean}`r` is at most $`1`, then beyond the height {lean}`L` of the end
{lean}`r` the perturbed capping datum $`K_L + \delta` is still
$`(\operatorname{update}(H, q, 0))_r(t)\, dt`. -/
theorem plumbedPerturbation_single_inf_add_eq_smul_endAngularForm (hq : q ≠ inf) (hL : 2 < L)
    {δs δt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {r : Puncture}
    (hcore : ∀ z ∈ D, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {w : ℂ}
    (hw : L ≤ r.endSign * (r.endCoord w).re) (x : M) :
    plumbedPerturbation (Pi.single inf (H q)) H q L w x +
        (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
          δt (Complex.equivRealProdCLM w) x • Complex.imCLM) =
      update H q 0 r (r.endCoord w).im x • r.endAngularForm w := by
  have hwD : Complex.equivRealProdCLM w ∉ D := fun hwD ↦ by
    have := hcore _ hwD
    rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply] at this
    linarith
  simp only [congrFun (hs _ hwD) x, congrFun (ht _ hwD) x, Pi.zero_apply, zero_smul, add_zero,
    plumbedPerturbation_single_inf_eq_smul_endAngularForm hq hL r hw x]

/-- *A core-perturbed capping datum is smooth.* For a neck length $`L > 4`, period-one Hamiltonians
which are $`C^n` on $`\mathbb{R} \times M` and a perturbation $`\delta = \delta_s ds + \delta_t dt`
whose components are $`C^n` on $`(\mathbb{R} \times \mathbb{R}) \times M`, the perturbed capping
datum $`K_L + \delta`, as a one-form on $`\mathbb{C}`, is $`C^n` on $`S \times M`. -/
theorem contMDiffAt_plumbedPerturbation_single_inf_add {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
    [ChartedSpace G M] {n : ℕ∞} (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H r))) (hL : 4 < L)
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δt))
    (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ plumbedPerturbation (Pi.single inf (H q)) H q L p.1 p.2 +
        (δs (Complex.equivRealProdCLM p.1) p.2 • Complex.reCLM +
          δt (Complex.equivRealProdCLM p.1) p.2 • Complex.imCLM)) ((w : ℂ), x) := by
  have he : ContMDiff (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      (fun p : ℂ × M ↦ (Complex.equivRealProdCLM p.1, p.2)) :=
    (Complex.equivRealProdCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x).add
    (((hδs.comp he).contMDiffAt.smul contMDiffAt_const).add
      ((hδt.comp he).contMDiffAt.smul contMDiffAt_const))

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {q : Puncture} {L : ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}

/-- *The curvature allowance of a core-perturbed capping datum.* Plumb the negative plane with
Hamiltonian $`H_q` into the input end {lean}`q` of the pair of pants with period-one $`C^1`
Hamiltonians {lean}`H`, $`|H_r| \le B_r`, along a neck of length $`L > 4`, and add a perturbation
$`\delta` whose components vanish off a closed set {lean}`D` contained in an open set {lean}`U` on
which the signed longitudinal coordinate of every end is at most $`1`. Then along every map
{lean}`u`, the integral of $`|R_{K_L + \delta}(u)|` is at most $`B_q + B_0 + B_1 + B_{\infty}` plus
the integral of $`|R_{\delta}(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_add_le
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L) (hD : IsClosed D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z)‖ₑ ≤
      ENNReal.ofReal (B q + ∑ r, B r) + ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  have hB₀ (r : Puncture) : 0 ≤ B r := (abs_nonneg _).trans (hB r 0 (u 0))
  -- The capping datum vanishes on `U`, so the curvature of the sum splits.
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (fun z hz ↦ plumbedPerturbation_symm_eq_zero_of_forall_le hq (by linarith) (hcore z hz) 1)
    (fun z hz ↦ plumbedPerturbation_symm_eq_zero_of_forall_le hq (by linarith) (hcore z hz)
      Complex.I) hs ht u,
    ENNReal.ofReal_add (hB₀ q) (Finset.sum_nonneg fun r _ ↦ hB₀ r),
    ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hB₀ r]
  exact add_le_add
    (ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le hq hH hHs hL hB u)
    le_rfl

/-- *The integrated curvature of a core-perturbed capping datum is bounded below.* Under the
hypotheses of
{name}`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_add_le`, if
the integral of $`|R_{\delta}(u)|` is at most $`C \ge 0`, then over every region {lean}`Ω` the
integral of the curvature of $`K_L + \delta` along {lean}`u` is at least
$`-(B_q + B_0 + B_1 + B_{\infty} + C)`. -/
theorem neg_add_sum_add_le_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_add
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L) (hD : IsClosed D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C) (Ω : Set (ℝ × ℝ)) :
    -(B q + ∑ r, B r + C) ≤ ∫ z in Ω, ω.hamiltonianCurvature
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z) := by
  have hBC : 0 ≤ B q + ∑ r, B r := add_nonneg ((abs_nonneg _).trans (hB q 0 (u 0)))
    (Finset.sum_nonneg fun r _ ↦ (abs_nonneg _).trans (hB r 0 (u 0)))
  refine neg_le_of_abs_le ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hBC hC₀), ← Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_add hBC hC₀]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    ((ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_add_le hq hH hHs hB hL
      hD hU hDU hcore hs ht u).trans (add_le_add le_rfl hC)))

variable [FiniteDimensional ℝ E]

/-- *The curvature of a core-perturbed capping datum is integrable.* For a finite-dimensional
manifold target with a nondegenerate two-form, a neck length $`L > 4`, period-one $`C^1`
Hamiltonians and a $`C^1` perturbation $`\delta` whose components vanish off a compact set {lean}`D`
contained in an open set {lean}`U` on which the signed longitudinal coordinate of every end is at
most $`1`, the curvature of $`K_L + \delta` along every map continuous on $`S` is integrable over
$`S`. -/
theorem IsNondegenerate.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt))
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ r : Puncture, (positiveEndCoord r z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x) z (u z))
      thricePuncturedSphereReal := by
  -- `D` lies in `S`, where `u` is continuous.
  have hDS : D ⊆ thricePuncturedSphereReal :=
    (hDU.trans (subset_preimage_truncation_of_isOpen hU hcore)).trans
      (preimage_truncation_subset_thricePuncturedSphereReal 1)
  simp only [ω.hamiltonianCurvature_plumbedPerturbation_add hq (by linarith) hD.isClosed
    hU hDU hcore hs ht]
  exact (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL hu).add
    (hω.integrable_hamiltonianCurvature_of_isCompact hδs hδt hD hs ht (hu.mono hDS)).integrableOn

end TauCeti.SmoothTwoForm
