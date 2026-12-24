/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy identity of the pair of pants capped at $`1` in a manifold

Plumbing the negative PSS plane with Hamiltonian $`H_1` into the input end at $`1` of the pair of
pants $`\mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}`, along a neck
of length $`L`, gives the capping datum $`K` = {name}`TauCeti.Floer.plumbedPerturbation` applied to
{name}`Pi.single` $`\infty` $`H_1`, $`H`, $`1` and $`L` on the capped plane
$`\mathbb{C} \setminus \{0\}`. Pulling $`K` back along the end lift $`\varphi_0` of the end at $`0`
puts it on the standard cylinder $`\mathbb{R} \times \mathbb{R}/\mathbb{Z}`, with components
{forward_lean}`TauCeti.Floer.cappedCylinderComponent H L v`
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`). This file proves the
curvature bound, the energy identity, the capped-action bounds, the integrability criteria and the
energy bound on the capped plane for a manifold target $`M` with a nondegenerate two-form $`\omega`,
such as a closed symplectic manifold. The symplectic vector space counterpart, written in terms of
the uncapped Hamiltonian action, is in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Action`.

For bounds $`|H_r| \le B_r` and neck length $`L > 4`, the integrated curvature $`\int |R_K(u)|` over
one period $`\mathbb{R} \times [t_0, t_0 + 1)` of the cylinder is at most
$`B_1 + (B_0 + B_1 + B_{\infty})` along every map $`u` into $`M`, uniformly in $`L`
({forward}`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_cappedCylinderComponent_le`),
since the curvature allowance does not depend on the chart. For a $`C^1` map $`u` with
$`u(s, 1) = u(s, 0)`, and $`a \le -3`, $`2 \le b`, the Floer energy over $`[a, b] \times [0, 1]` is

$`\int E = \int u^*\omega + \int_0^1 H_0(t, u(b, t))\,dt - \int_0^1 H_{\infty}(t, u(a, t))\,dt - \int R_K(u)`

({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent`).
For a $`C^2` map, $`1`-periodic in $`t`, and a disc $`D` bounding the output loop
$`\gamma_a = u(a, \cdot)`, the disc $`D \star u` transported along the cylinder bounds the input
loop $`\gamma_b = u(b, \cdot)`, and

$`\int E = A_{H_0}(\gamma_b, D \star u) - A_{H_{\infty}}(\gamma_a, D) - \int R_K(u)`

for the capped action $`A_H(\gamma, D) = \int D^*\omega + \int_0^1 H(t, \gamma(t))\,dt`
({name}`TauCeti.cappedLoopAction`)
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_eq_cappedLoopAction_sub)}`IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_eq_cappedLoopAction_sub`).
Hence for a Floer solution with tamed almost complex structures,
$`A_{H_{\infty}}(\gamma_a, D) \le A_{H_0}(\gamma_b, D \star u) + B_1 + (B_0 + B_1 + B_{\infty})`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.cappedLoopAction_le_add_add_sum_of_cappedCylinderComponent)}`IsNondegenerate.cappedLoopAction_le_add_add_sum_of_cappedCylinderComponent`).

Over the whole cylinder, for a $`C^1` map $`u`, $`1`-periodic in $`t`, whose loops $`u(a i, \cdot)`
and $`u(b i, \cdot)` converge pointwise to loops $`x_{\mathrm{inf}}` and $`x_0` along some
$`a i \to -\infty` and $`b i \to \infty`, and whose energy and area densities are integrable over
$`\mathbb{R} \times [0, 1]`,

$`\int E = \int u^*\omega + \int_0^1 H_0(t, x_0(t))\,dt - \int_0^1 H_{\infty}(t, x_{\mathrm{inf}}(t))\,dt - \int R_K(u)`

({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod)}`IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod`),
and for a Floer solution with tamed almost complex structures, whose energy density is then
integrable,
$`\int_0^1 H_{\infty}(t, x_{\mathrm{inf}}(t))\,dt \le \int u^*\omega + \int_0^1 H_0(t, x_0(t))\,dt + B_1 + (B_0 + B_1 + B_{\infty})`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.intervalIntegral_le_add_add_sum_of_cappedCylinderComponent)}`IsNondegenerate.intervalIntegral_le_add_add_sum_of_cappedCylinderComponent`).
Conversely the energy over the strip is at most
$`\int u^*\omega + \int_0^1 H_0(t, x_0(t))\,dt - \int_0^1 H_{\infty}(t, x_{\mathrm{inf}}(t))\,dt + B_1 + (B_0 + B_1 + B_{\infty})`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod_le)}`IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod_le`).
Along a continuous map the curvature is integrable over the strip
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_hamiltonianCurvature_cappedCylinderComponent)}`IsNondegenerate.integrableOn_hamiltonianCurvature_cappedCylinderComponent`),
and a nonnegative energy density, as for a Floer solution, is integrable as soon as the area density
is
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_cappedCylinderComponent)}`IsNondegenerate.integrableOn_floerEnergyDensity_cappedCylinderComponent`).

On the capped plane $`\mathbb{C} \setminus \{0\}` itself, the end chart $`\varphi_0` is holomorphic,
so a solution $`u` gives the solution $`u \circ \varphi_0` on the cylinder
({forward (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_cappedCylinderComponent_comp_endChart)}`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_cappedCylinderComponent_comp_endChart`)
with the same energy over corresponding regions
({forward (full := TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_endChart_zero_plumbedPerturbation)}`SmoothTwoForm.integral_floerEnergyDensity_image_endChart_zero_plumbedPerturbation`):
the energy density of $`u \circ \varphi_0` for the capped datum on the cylinder is the Jacobian
determinant of $`\varphi_0` times that of $`u` for the capping datum
({forward}`TauCeti.SmoothTwoForm.floerEnergyDensity_cappedCylinderComponent_comp_endChart`). For a
Floer solution whose area density in these coordinates is integrable over the strip, so is the
energy density of $`u \circ \varphi_0`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_cappedCylinderComponent_comp_endChart)}`IsNondegenerate.integrableOn_floerEnergyDensity_cappedCylinderComponent_comp_endChart`),
and that of $`u` is integrable on every measurable subset $`\Omega` of the capped plane
({forward}`TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf`),
and for a Floer solution the energy of $`u` over $`\Omega` is at most the bound above for
$`u \circ \varphi_0`, whatever the neck length
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le)}`IsNondegenerate.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le`).
This is the energy bound for compactness of the capping family on a manifold target.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on the
  energy identity of Hamiltonian perturbations.
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the energy of Floer cylinders between capped
  orbits.
-/

public noncomputable section

open Set Real Manifold Topology Function MeasureTheory Filter
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {Hb : Puncture → ℝ → M → ℝ} {L : ℝ} {Bb : Puncture → ℝ}
  {ω : SmoothTwoForm I M} {u : ℝ × ℝ → M} {a b : ℝ}

/-- *The integrated curvature of the capped cylinder is bounded uniformly in the neck length*, for a
manifold target. For period-one $`C^1` Hamiltonians on a manifold {lean}`M` with a two-form
{lean}`ω`, with {lean}`∀ r t x, |Hb r t x| ≤ Bb r`, and neck length $`L > 4`, along every map
{lean}`u` into {lean}`M` the integral of $`|R_K(z, u(z))|` over one period
$`\mathbb{R} \times [t_0, t_0 + 1)` of the cylinder is at most
$`\operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`. -/
theorem lintegral_enorm_hamiltonianCurvature_cappedCylinderComponent_le (ω : SmoothTwoForm I M)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (t₀ : ℝ) (u : ℝ × ℝ → M) :
    ∫⁻ z in univ ×ˢ Ico t₀ (t₀ + 1), ‖ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) z (u z)‖ₑ ≤
      ENNReal.ofReal (Bb one) + ∑ r, ENNReal.ofReal (Bb r) := by
  set s : Set (ℝ × ℝ) := univ ×ˢ Ico t₀ (t₀ + 1)
  have hinj := injOn_endChart_univ_prod_Ico zero t₀
  -- A map on the capped domain which restricts to `u` along the end chart.
  set u' : ℝ × ℝ → M := u ∘ invFunOn (endChart zero) s
  have hu' {w : ℝ × ℝ} (hw : w ∈ s) : u' (endChart zero w) = u w := by
    simp only [u', comp_apply]
    rw [hinj.leftInvOn_invFunOn hw]
  -- The end chart lands in `ℂ ∖ {0}`, where the capped datum is `C¹`.
  have hK (w : ℝ × ℝ) (x : M) := contMDiffAt_plumbedPerturbation_single_inf (n := 1)
    (q := one) (w := Complex.equivRealProdCLM.symm (endChart zero w)) (by simp) hHb hHbs hL
    (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero w))
    x
  -- Differentiability in the domain point.
  have hdom (v : ℂ) (w : ℝ × ℝ) (x : M) : DifferentiableAt ℝ
      (fun z ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (Complex.equivRealProdCLM.symm z) x v) (endChart zero w) := by
    have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℂ).prod I) 1
        (fun z : ℝ × ℝ ↦ (Complex.equivRealProdCLM.symm z, x)) (endChart zero w) :=
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff.prodMk contMDiff_const).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 (((hK w x).comp (endChart zero w) hg).clm_apply
      contMDiffAt_const)).differentiableAt one_ne_zero
  -- Differentiability in the target point.
  have htgt (v : ℂ) (w : ℝ × ℝ) (x : M) : MDifferentiableAt I 𝓘(ℝ)
      (fun x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (Complex.equivRealProdCLM.symm (endChart zero w)) x v) x := by
    have hg : ContMDiffAt I (𝓘(ℝ, ℂ).prod I) 1
        (fun x : M ↦ (Complex.equivRealProdCLM.symm (endChart zero w), x)) x :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact (((hK w x).comp x hg).clm_apply contMDiffAt_const).mdifferentiableAt one_ne_zero
  have h := ω.lintegral_enorm_hamiltonianCurvature_image (u := u')
    (Ks := fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
      (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
      (Complex.equivRealProdCLM.symm z) x Complex.I)
    (MeasurableSet.univ.prod measurableSet_Ico) hinj
    (fun w _ ↦ (contDiff_endChart zero 2).contDiffAt) (fun w _ ↦ hdom 1 w _)
    (fun w _ ↦ hdom Complex.I w _) (fun w _ ↦ htgt 1 w _) (fun w _ ↦ htgt Complex.I w _)
  rw [perturbationPullback_endChart_zero_plumbedPerturbation,
    perturbationPullback_endChart_zero_plumbedPerturbation] at h
  have h₁ : Complex.equivRealProdCLM.symm stdComplexLineReal = 1 := by
    simp [stdComplexLineReal_eq, Complex.equivRealProdCLM_symm_apply]
  have hI : Complex.equivRealProdCLM.symm stdComplexLineImag = Complex.I := by
    simp [stdComplexLineImag_eq, Complex.equivRealProdCLM_symm_apply]
  rw [h₁, hI] at h
  calc ∫⁻ z in s, ‖ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) z (u z)‖ₑ
      = ∫⁻ z in s, ‖ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) z (u' (endChart zero z))‖ₑ :=
        setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ico) fun w hw ↦ by
          rw [hu' hw]
    _ = _ := h.symm
    _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ _ := ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
        (q := one) (by simp) hHb hHbs hL hBb u'

/-- The integrated curvature of the capped cylinder over any subset {lean}`s` of the strip
$`\mathbb{R} \times [0, 1]`, such as a rectangle $`[a, b] \times [0, 1]` or the whole strip, is at
most $`\operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)` in absolute value, whatever the neck
length $`L > 4`. -/
theorem abs_setIntegral_hamiltonianCurvature_cappedCylinderComponent_le (ω : SmoothTwoForm I M)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (u : ℝ × ℝ → M) {s : Set (ℝ × ℝ)}
    (hs : s ⊆ univ ×ˢ Icc 0 1) :
    |∫ z in s, ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) z (u z)| ≤ Bb one + ∑ r, Bb r := by
  have hB0 (r : Puncture) : 0 ≤ Bb r := (abs_nonneg _).trans (hBb r 0 (u 0))
  have hsum : 0 ≤ ∑ r, Bb r := Finset.sum_nonneg fun r _ ↦ hB0 r
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (hB0 one) hsum), ← Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_add (hB0 one) hsum, ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hB0 r]
  have hcurv := ω.lintegral_enorm_hamiltonianCurvature_cappedCylinderComponent_le hHb hHbs hL hBb
    0 u
  -- The strip `ℝ × [0, 1]` is `ℝ × [0, 1)` up to a null set.
  have hsets : ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Icc 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc
  rw [zero_add, setLIntegral_congr hsets] at hcurv
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono_set hs).trans hcurv)

variable [FiniteDimensional ℝ E]

/-- *The energy identity of the capped cylinder*, for a manifold target. Let {lean}`ω` be a
nondegenerate two-form on a finite-dimensional manifold {lean}`M`, {lean}`Hb` period-one $`C^1`
Hamiltonians on {lean}`M` and $`L > 4`, and let {lean}`u` be $`C^1` with $`u(s, 1) = u(s, 0)` for
$`s \in [a, b]`. If $`a \le -3` and $`2 \le b`, then the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` for the capped datum on the cylinder is the symplectic area of {lean}`u`
over the rectangle, plus the Hamiltonian term of the input loop at $`s = b` for
$`\operatorname{Hb}(0)`, minus that of the output loop at $`s = a` for $`\operatorname{Hb}(\infty)`,
minus the integrated curvature:

$`\int E = \int u^*\omega + \int_0^1 \operatorname{Hb}(0)(t, u(b, t))\,dt - \int_0^1 \operatorname{Hb}(\infty)(t, u(a, t))\,dt - \int R_K(u)`.
-/
theorem IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (ha : a ≤ -3) (hb : 2 ≤ b)
    (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z =
      rectangleIntegral ω.val u (a, 0) (b, 1) + (∫ t in 0..1, Hb zero t (u (b, t))) -
        (∫ t in 0..1, Hb inf t (u (a, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) z (u z) := by
  have hab : a ≤ b := by linarith
  have hL₂ : 2 ≤ L := by linarith
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  rw [hω.integral_floerEnergyDensity_Icc_prod (contMDiff_cappedCylinderComponent hHb hHbs hL 1)
    (contMDiff_cappedCylinderComponent hHb hHbs hL Complex.I) (H₀ := Hb inf) (H₁ := Hb zero)
    (fun z hz ↦ funext fun x ↦ by
      simp [cappedCylinderComponent_of_le_neg_three (hHb inf) hL₂ hz])
    (fun z hz ↦ funext fun x ↦ by simp [cappedCylinderComponent_of_two_le (hHb zero) hL₂ hz]) hu
    (fun s hs ↦ by
      rw [hper s hs]
      simpa using congrFun (periodic_cappedCylinderComponent Hb L 1 s 0) (u (s, 0)))
    hab ha hb, ← hω₀.setIntegral_eq_rectangleIntegral hu (Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩),
    ← Icc_prod_Icc]
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- *The energy of the capped cylinder in terms of capped actions*, for a manifold target. Under the
hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent`,
let {lean}`u` be $`C^2` and $`1`-periodic in $`t`, and let {lean}`D` be a disc bounding the output
loop $`\gamma_a = u(a, \cdot)`. Gluing to {lean}`D` the cylinder swept by {lean}`u` from $`\gamma_a`
to the input loop $`\gamma_b = u(b, \cdot)` gives a disc $`D \star u` bounding $`\gamma_b`, and the
Floer energy of {lean}`u` over $`[a, b] \times [0, 1]` is the capped action of the input for
$`\operatorname{Hb}(0)` minus that of the output for $`\operatorname{Hb}(\infty)`, minus the
integrated curvature:

$`\int E = A_{\operatorname{Hb}(0)}(\gamma_b, D \star u) - A_{\operatorname{Hb}(\infty)}(\gamma_a, D) - \int R_K(u)`,

for the capped action $`A_H(\gamma, D) = \int D^*\omega + \int_0^1 H(t, \gamma(t))\,dt`
({name}`TauCeti.cappedLoopAction`).
-/
theorem IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_eq_cappedLoopAction_sub
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (ha : a ≤ -3) (hb : 2 ≤ b) {D : ℝ × ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (a, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z =
      cappedLoopAction ω.val (Hb zero) (fun t ↦ u (b, t))
          (rectangleTrans D (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id)) -
        cappedLoopAction ω.val (Hb inf) (fun t ↦ u (a, t)) D -
        ∫ z in Icc a b ×ˢ Icc 0 1, ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) z (u z) := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  have h := cappedLoopAction_rectangleTrans_sub_cappedLoopAction hω₀ (Hb zero) hD
    (isLoopCylinder_comp_prodMap hu hper a b)
  rw [hω.integral_floerEnergyDensity_cappedCylinderComponent hHb hHbs hL (hu.of_le one_le_two) ha
    hb (fun s _ ↦ by simpa using hper (s, 0)),
    ← rectangleIntegral_comp_prodMap_affine hω₀ (hu.of_le one_le_two) a b 0 1]
  rw [cappedLoopAction_def, cappedLoopAction_def] at h ⊢
  linarith

/-- *The energy bound of the capped cylinder*, for a manifold target. Under the hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_eq_cappedLoopAction_sub`,
if {lean}`∀ r t x, |Hb r t x| ≤ Bb r`, then the Floer energy over $`[a, b] \times [0, 1]` differs
from the change of capped action
$`A_{\operatorname{Hb}(0)}(\gamma_b, D \star u) - A_{\operatorname{Hb}(\infty)}(\gamma_a, D)` by at
most $`\operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`, uniformly in the neck length and in
{lean}`a` and {lean}`b`. -/
theorem IsNondegenerate.abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (ha : a ≤ -3) (hb : 2 ≤ b) {D : ℝ × ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (a, t)) :
    |(∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z) -
      (cappedLoopAction ω.val (Hb zero) (fun t ↦ u (b, t))
          (rectangleTrans D (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id)) -
        cappedLoopAction ω.val (Hb inf) (fun t ↦ u (a, t)) D)| ≤ Bb one + ∑ r, Bb r := by
  have hsub (x y z : ℝ) : x - y - z - (x - y) = -z := by ring
  rw [hω.integral_floerEnergyDensity_cappedCylinderComponent_eq_cappedLoopAction_sub hHb hHbs hL
    hu hper ha hb hD, hsub, abs_neg]
  exact ω.abs_setIntegral_hamiltonianCurvature_cappedCylinderComponent_le hHb hHbs hL hBb u
    (prod_mono (subset_univ _) subset_rfl)

/-- *The action bound of the capped cylinder*, for a manifold target. Under the hypotheses of
{name}`IsNondegenerate.abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le`, if {lean}`u`
solves the Floer equation on the rectangle for almost complex structures $`J(z)` on $`T_{u z} M`
tamed by {lean}`ω`, then the capped action of the output loop $`\gamma_a = u(a, \cdot)` with its
disc {lean}`D` is at most that of the input loop $`\gamma_b = u(b, \cdot)` with the transported disc
$`D \star u`, plus $`\operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`:

$`A_{\operatorname{Hb}(\infty)}(\gamma_a, D) \le A_{\operatorname{Hb}(0)}(\gamma_b, D \star u) + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`.

This is the action filtration shift of the capping family on a manifold target, the same at
every neck length. -/
theorem IsNondegenerate.cappedLoopAction_le_add_add_sum_of_cappedCylinderComponent
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (ha : a ≤ -3) (hb : 2 ≤ b) {D : ℝ × ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (a, t))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z) (ω.perturbedMFDeriv (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z).toLinearMap) :
    cappedLoopAction ω.val (Hb inf) (fun t ↦ u (a, t)) D ≤
      cappedLoopAction ω.val (Hb zero) (fun t ↦ u (b, t))
          (rectangleTrans D (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id)) +
        Bb one + ∑ r, Bb r := by
  have hE₀ := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le hHb hHbs
    hL hBb hu hper ha hb hD)).2
  linarith

/-- *The curvature of the capped cylinder is integrable*, for a manifold target. For a nondegenerate
two-form on a finite-dimensional manifold, period-one $`C^1` Hamiltonians {lean}`Hb` and $`L > 4`,
the curvature of the capped datum along a continuous map {lean}`u` is integrable over the strip
$`\mathbb{R} \times [0, 1]`: it is continuous, and it vanishes for $`s > 2` and for $`s < -3`, where
the datum is $`\operatorname{Hb}(0)(t)\,dt` and $`\operatorname{Hb}(\infty)(t)\,dt`. -/
theorem IsNondegenerate.integrableOn_hamiltonianCurvature_cappedCylinderComponent
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hu : Continuous u) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z (u z)) (univ ×ˢ Icc 0 1) := by
  have hL₂ : 2 ≤ L := by linarith
  have hc := hω.continuousOn_hamiltonianCurvature_comp isOpen_univ
    (fun z _ x ↦ (contMDiff_cappedCylinderComponent hHb hHbs hL 1).contMDiffAt)
    (fun z _ x ↦ (contMDiff_cappedCylinderComponent hHb hHbs hL Complex.I).contMDiffAt)
    hu.continuousOn
  refine ((hc.mono (subset_univ (Icc (-3 : ℝ) 2 ×ˢ Icc 0 1))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Icc) ?_
  rintro ⟨s, t⟩ ⟨⟨-, ht⟩, hst⟩
  -- Near the line through `(s, t)` the datum is `Hb q (t) dt` for an end `q`.
  obtain ⟨q, hq⟩ : ∃ q, ∀ᶠ σ in 𝓝 s, ∀ v τ x,
      cappedCylinderComponent Hb L v (σ, τ) x = v.im * Hb q τ x := by
    by_cases h2 : 2 < s
    · exact ⟨zero, (eventually_gt_nhds h2).mono fun σ hσ v τ x ↦
        cappedCylinderComponent_of_two_le (hHb zero) hL₂ (z := (σ, τ)) hσ.le v x⟩
    · have h3 : s < -3 := by
        by_contra! h
        exact hst ⟨⟨h, not_lt.1 h2⟩, ht⟩
      exact ⟨inf, (eventually_lt_nhds h3).mono fun σ hσ v τ x ↦
        cappedCylinderComponent_of_le_neg_three (hHb inf) hL₂ (z := (σ, τ)) hσ.le v x⟩
  refine ω.hamiltonianCurvature_eq_zero_of_cylindrical ?_ ?_ t (u (s, t)) <;>
    filter_upwards [hq] with σ hσ τ <;> funext x
  · simp [hσ]
  · simp [hσ, hq.self_of_nhds]

/-- *The energy density of the capped cylinder is integrable*, for a manifold target. Let {lean}`ω`
be a nondegenerate two-form on a finite-dimensional manifold, {lean}`Hb` bounded period-one $`C^1`
Hamiltonians and $`L > 4`, and let {lean}`u` be a $`C^1` map with $`u(s, 1) = u(s, 0)` whose
symplectic area density is integrable over the strip $`\mathbb{R} \times [0, 1]` and whose Floer
energy density for the capped datum is nonnegative there, as for a solution of the Floer equation
with almost complex structures tamed by {lean}`ω`. Then the energy density is integrable over the
strip. No convergence of the loops of {lean}`u` is assumed. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_cappedCylinderComponent
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    (he : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, 0 ≤ ω.floerEnergyDensity
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u z)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1)) :
    IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u) (univ ×ˢ Icc 0 1) := by
  have hL₂ : 2 ≤ L := by linarith
  refine hω.integrableOn_floerEnergyDensity_univ_prod (c := 3)
    (contMDiff_cappedCylinderComponent hHb hHbs hL 1)
    (contMDiff_cappedCylinderComponent hHb hHbs hL Complex.I)
    (fun z hz ↦ funext fun x ↦ ?_) (fun z hz ↦ funext fun x ↦ ?_)
    (fun t _ ↦ hBb inf t) (fun t _ ↦ hBb zero t) hu
    (fun s ↦ by
      rw [hper s]
      simpa using congrFun (periodic_cappedCylinderComponent Hb L 1 s 0) (u (s, 0)))
    he hA (hω.integrableOn_hamiltonianCurvature_cappedCylinderComponent hHb hHbs hL hu.continuous)
  · simp [cappedCylinderComponent_of_le_neg_three (hHb inf) hL₂ hz]
  · simp [cappedCylinderComponent_of_two_le (hHb zero) hL₂ (by linarith : 2 ≤ z.1)]

/-- *The energy identity of the capped cylinder over the whole cylinder*, for a manifold target. Let
{lean}`ω` be a nondegenerate two-form on a finite-dimensional manifold, {lean}`Hb` bounded
period-one $`C^1` Hamiltonians and $`L > 4`, and let {lean}`u` be a $`C^1` map with
$`u(s, 1) = u(s, 0)`, whose energy density and symplectic area density for the capped datum are
integrable over the strip $`\mathbb{R} \times [0, 1]`. If along a countably generated filter
$`a i \to -\infty` and $`b i \to \infty`, and the loops $`u(a i, \cdot)` and $`u(b i, \cdot)`
converge pointwise to loops {lean}`x_inf` and {lean}`x₀`, then

$`\int E = \int u^*\omega + \int_0^1 \operatorname{Hb}(0)(t, x_0(t))\,dt - \int_0^1 \operatorname{Hb}(\infty)(t, x_{\mathrm{inf}}(t))\,dt - \int R_K(u)`

over the strip: the input loop {lean}`x₀` is asymptotic to the end at $`0` and the output loop
{lean}`x_inf` to the end at $`\infty`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod
    {ι : Type*} (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hper : ∀ s, u (s, 1) = u (s, 0)) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {x_inf x₀ : ℝ → M}
    (hx_inf : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x_inf t)))
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₀ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1)) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z =
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ t)) - (∫ t in 0..1, Hb inf t (x_inf t)) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) z (u z) := by
  have hL₂ : 2 ≤ L := by linarith
  refine hω.integral_floerEnergyDensity_univ_prod (c := 3)
    (contMDiff_cappedCylinderComponent hHb hHbs hL 1)
    (contMDiff_cappedCylinderComponent hHb hHbs hL Complex.I)
    (fun z hz ↦ funext fun x ↦ ?_) (fun z hz ↦ funext fun x ↦ ?_)
    (fun t _ ↦ hBb inf t) (fun t _ ↦ hBb zero t) hu
    (fun s ↦ by
      rw [hper s]
      simpa using congrFun (periodic_cappedCylinderComponent Hb L 1 s 0) (u (s, 0)))
    ha hb hx_inf hx₀ hE hA
    (hω.integrableOn_hamiltonianCurvature_cappedCylinderComponent hHb hHbs hL hu.continuous)
  · simp [cappedCylinderComponent_of_le_neg_three (hHb inf) hL₂ hz]
  · simp [cappedCylinderComponent_of_two_le (hHb zero) hL₂ (by linarith : 2 ≤ z.1)]

/-- *The action bound of the capped cylinder at its asymptotic loops*, for a manifold target. Under
the hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod`, if {lean}`u`
solves the Floer equation on the strip $`\mathbb{R} \times [0, 1]` for almost complex structures
$`J(z)` on $`T_{u z} M` tamed by {lean}`ω`, then, without assuming that its energy density is
integrable,

$`\int_0^1 \operatorname{Hb}(\infty)(t, x_{\mathrm{inf}}(t))\,dt \le \int u^*\omega + \int_0^1 \operatorname{Hb}(0)(t, x_0(t))\,dt + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`.

For a disc $`D` bounding the output loop {lean}`x_inf`, this bounds the capped action of the output
by that of the input capped by $`D` glued to {lean}`u`, up to the same constant at every neck
length: the action filtration shift of the capping family between asymptotic orbits. -/
theorem IsNondegenerate.intervalIntegral_le_add_add_sum_of_cappedCylinderComponent
    {ι : Type*} (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hper : ∀ s, u (s, 1) = u (s, 0)) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {x_inf x₀ : ℝ → M}
    (hx_inf : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x_inf t)))
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₀ t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z).toLinearMap) :
    ∫ t in 0..1, Hb inf t (x_inf t) ≤
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ t)) + Bb one + ∑ r, Bb r := by
  have hpos := setIntegral_nonneg (μ := volume) (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  rw [hω.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod hHb hHbs hL hBb hu hper ha
    hb hx_inf hx₀ (hω.integrableOn_floerEnergyDensity_cappedCylinderComponent hHb hHbs hL hBb hu
      hper (fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)) hA) hA] at hpos
  linarith [(abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedCylinderComponent_le hHb hHbs
    hL hBb u subset_rfl)).1]

/-- *The energy bound of the capped cylinder over the whole cylinder*, for a manifold target. Under
the hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod`, the Floer
energy of {lean}`u` over the strip $`\mathbb{R} \times [0, 1]` is at most

$`\int u^*\omega + \int_0^1 \operatorname{Hb}(0)(t, x_0(t))\,dt - \int_0^1 \operatorname{Hb}(\infty)(t, x_{\mathrm{inf}}(t))\,dt + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`.

For a disc $`D` bounding the output loop {lean}`x_inf`, the first three terms are the capped action
of the input {lean}`x₀`, capped by $`D` glued to {lean}`u`, minus that of the output capped by $`D`.
So the energy is bounded by the change of capped action, up to the same constant at every neck
length. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod_le
    {ι : Type*} (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hper : ∀ s, u (s, 1) = u (s, 0)) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {x_inf x₀ : ℝ → M}
    (hx_inf : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x_inf t)))
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₀ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1)) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z ≤
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ t)) - (∫ t in 0..1, Hb inf t (x_inf t)) +
        Bb one + ∑ r, Bb r := by
  rw [hω.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod hHb hHbs hL hBb hu hper ha
    hb hx_inf hx₀ hE hA]
  linarith [(abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_cappedCylinderComponent_le hHb hHbs
    hL hBb u subset_rfl)).1]

omit [FiniteDimensional ℝ E] in
/-- *The energy density of the capping family in the coordinates of the end at $`0`*, for a manifold
target. If {lean}`u` is differentiable at $`\varphi_0(\zeta)`, the Floer energy density of
$`u \circ \varphi_0` at {lean}`ζ` for the capped datum on the cylinder is the Jacobian determinant
of $`\varphi_0` at {lean}`ζ` times the energy density of {lean}`u` at $`\varphi_0(\zeta)` for the
datum obtained by plumbing the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the
input end at $`1` of the pair of pants with Hamiltonians {lean}`Hb`. -/
theorem floerEnergyDensity_cappedCylinderComponent_comp_endChart (ω : SmoothTwoForm I M)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {ζ : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart zero ζ)) :
    ω.floerEnergyDensity (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I)
        (u ∘ endChart zero) ζ =
      (fderiv ℝ (endChart zero) ζ).det * ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u (endChart zero ζ) := by
  rw [← perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineReal,
    ← perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineImag]
  exact ω.floerEnergyDensity_perturbationPullback
    ((contDiff_endChart zero 1).differentiable one_ne_zero ζ) hu
    (mdifferentiableAt_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
      (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero ζ)) 1 _)
    (mdifferentiableAt_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
      (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero ζ))
      Complex.I _)

omit [FiniteDimensional ℝ E] in
/-- *The energy of the capping family in the coordinates of the end at $`0`*, for a manifold target.
For period-one $`C^1` Hamiltonians {lean}`Hb` and $`L > 4`, and a map {lean}`u` differentiable at
the points of the image under the end chart of $`0` of a measurable set {lean}`s` in a band
$`\mathbb{R} \times [t_0, t_0 + 1)`, the Floer energy of {lean}`u` over this image for the datum
obtained by plumbing the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the input end
at $`1` of the pair of pants with Hamiltonians {lean}`Hb` is the Floer energy of
$`u \circ \varphi_0` over {lean}`s` for the capped datum on the cylinder. -/
theorem integral_floerEnergyDensity_image_endChart_zero_plumbedPerturbation
    (ω : SmoothTwoForm I M) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ univ ×ˢ Ico t₀ (t₀ + 1))
    (hu : ∀ ζ ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart zero ζ)) :
    ∫ z in endChart zero '' s, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ ζ in s, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) (u ∘ endChart zero) ζ := by
  rw [ω.integral_floerEnergyDensity_image hs ((injOn_endChart_univ_prod_Ico zero t₀).mono hst)
      (fun ζ _ ↦ (contDiff_endChart zero 1).differentiable one_ne_zero ζ)
      (fun ζ _ ↦ det_fderiv_endChart_nonneg zero ζ) hu
      (fun ζ _ ↦ mdifferentiableAt_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
        (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero ζ)) 1 _)
      (fun ζ _ ↦ mdifferentiableAt_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
        (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero ζ))
        Complex.I _),
    perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineReal,
    perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineImag]

omit [FiniteDimensional ℝ E] in
/-- *The capping family on the cylinder*, for a manifold target. For period-one $`C^1` Hamiltonians
{lean}`Hb` and $`L > 4`, if {lean}`u` is differentiable at $`\varphi_0(\zeta)` and solves the Floer
equation there for an almost complex structure {lean}`J` on $`T_{u(\varphi_0 \zeta)} M` and the
datum obtained by plumbing the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the
input end at $`1` of the pair of pants with Hamiltonians {lean}`Hb`, then $`u \circ \varphi_0`
solves the Floer equation at {lean}`ζ` for {lean}`J` and the capped datum on the cylinder: the end
chart $`\varphi_0` of $`0` is holomorphic. -/
theorem isComplexLinearMap_perturbedMFDeriv_cappedCylinderComponent_comp_endChart
    (ω : SmoothTwoForm I M) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {ζ : ℝ × ℝ} {J : AlmostComplexStructure (TangentSpace I (u (endChart zero ζ)))}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart zero ζ))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u (endChart zero ζ)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) (u ∘ endChart zero) ζ).toLinearMap := by
  rw [← perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineReal,
    ← perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineImag]
  exact ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((contDiff_endChart zero 1).differentiable one_ne_zero ζ) hu
    (mdifferentiableAt_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
      (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero ζ)) 1 _)
    (mdifferentiableAt_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
      (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero ζ))
      Complex.I _)
    (isComplexLinearMap_fderiv_endChart zero ζ) hfloer

omit [FiniteDimensional ℝ E] in
/-- *The energy density of the capping family is integrable on the capped plane*, for a manifold
target. Let {lean}`u` be differentiable on a measurable subset {lean}`Ω` of the capped plane
$`\mathbb{C} \setminus \{0\}`, in real coordinates. If the Floer energy density of
$`u \circ \varphi_0` for the capped datum on the cylinder is integrable over the strip
$`\mathbb{R} \times [0, 1]`, then the energy density of {lean}`u` for the datum obtained by plumbing
the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the input end at $`1` of the pair
of pants with Hamiltonians {lean}`Hb` is integrable on {lean}`Ω`. -/
theorem integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf (ω : SmoothTwoForm I M)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (hΩS : ∀ z ∈ Ω, Complex.equivRealProdCLM.symm z ≠ 0)
    (hu : ∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hE : IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) (u ∘ endChart zero)) (univ ×ˢ Icc 0 1)) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u) Ω := by
  -- `Ω` is the image under the end chart of the part of the band `ℝ × [0, 1)` over it.
  set s : Set (ℝ × ℝ) := endChart zero ⁻¹' Ω ∩ univ ×ˢ Ico 0 1
  have hs : MeasurableSet s := (hΩ.preimage (contDiff_endChart zero 0).continuous.measurable).inter
    (MeasurableSet.univ.prod measurableSet_Ico)
  have hinj : InjOn (endChart zero) s :=
    (injOn_endChart_univ_prod_Ico zero 0).mono fun ζ hζ ↦ by simpa using hζ.2
  rw [← image_endChart_preimage_inter_univ_prod_Ico (q := zero) (Ω := Ω) (by simpa using hΩS),
    integrableOn_image_iff_of_eq_abs_det_smul (f := ω.floerEnergyDensity
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I)
      (u ∘ endChart zero)) hs hinj
      (fun ζ _ ↦ (contDiff_endChart zero 1).differentiable one_ne_zero ζ) fun ζ hζ ↦ by
        rw [ω.floerEnergyDensity_cappedCylinderComponent_comp_endChart hHb hHbs hL (hu _ hζ.1),
          abs_of_nonneg (det_fderiv_endChart_nonneg zero ζ), smul_eq_mul]]
  exact hE.mono_set fun ζ hζ ↦ ⟨mem_univ _, Ico_subset_Icc_self hζ.2.2⟩

/-- *The energy density of a solution of the capping family is integrable*, for a manifold target.
Let {lean}`ω` be a nondegenerate two-form on a finite-dimensional manifold {lean}`M`, {lean}`Hb`
bounded period-one $`C^1` Hamiltonians and $`L > 4`. Let {lean}`u` be a $`C^1` map on the capped
plane $`\mathbb{C} \setminus \{0\}`, in real coordinates, solving the Floer equation there for
almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω` and the datum obtained by
plumbing the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the input end at $`1` of
the pair of pants with Hamiltonians {lean}`Hb`, along a neck of length {lean}`L`. If the symplectic
area density of $`u \circ \varphi_0`, its reading in the coordinates $`(s, t)` of the end at $`0`,
is integrable over the strip $`\mathbb{R} \times [0, 1]`, then so is its Floer energy density for
the capped datum on the cylinder. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_cappedCylinderComponent_comp_endChart
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0})
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 → (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u ∘ endChart zero) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1)) :
    IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) (u ∘ endChart zero)) (univ ×ˢ Icc 0 1) := by
  have hS : IsOpen {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0} :=
    isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const
  have hφS (ζ : ℝ × ℝ) := equivRealProdCLM_symm_endChart_zero_ne_zero ζ
  -- In the coordinates of the end at `0`, `u` solves the Floer equation for the capped datum, so
  -- its energy density is nonnegative.
  refine hω.integrableOn_floerEnergyDensity_cappedCylinderComponent hHb hHbs hL hBb
    (hu.comp_contMDiff (contDiff_endChart zero 1).contMDiff hφS)
    (fun σ ↦ by simpa using congrArg u (endChart_add_one zero σ 0)) (fun ζ _ ↦ ?_) hA
  exact floerEnergyDensity_nonneg hω (hJ _ (hφS ζ))
    (ω.isComplexLinearMap_perturbedMFDeriv_cappedCylinderComponent_comp_endChart hHb hHbs hL
      ((hu.contMDiffAt (hS.mem_nhds (hφS ζ))).mdifferentiableAt one_ne_zero) (hfloer _ (hφS ζ)))

/-- *The energy of the capping family on the capped plane*, for a manifold target. Let {lean}`ω` be
a nondegenerate two-form on a finite-dimensional manifold {lean}`M`, {lean}`Hb` bounded period-one
$`C^1` Hamiltonians, {lean}`∀ r t x, |Hb r t x| ≤ Bb r`, and $`L > 4`. Let {lean}`u` be a $`C^1` map
on the capped plane $`\mathbb{C} \setminus \{0\}`, in real coordinates, solving the Floer equation
there for almost complex structures $`J(z)` on $`T_{u z} M` tamed by {lean}`ω` and the datum
obtained by plumbing the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the input end
at $`1` of the pair of pants with Hamiltonians {lean}`Hb`, along a neck of length {lean}`L`. Read
{lean}`u` in the coordinates $`(s, t)` of the end at $`0`, which cover the capped plane, and suppose
that its loops $`t \mapsto u(s, t)` converge pointwise to {lean}`x₀` as $`s \to \infty` and to
{lean}`x_inf` as $`s \to -\infty`, and that its area density in these coordinates is integrable over
the strip $`\mathbb{R} \times [0, 1]`. Then the Floer energy of {lean}`u` over every measurable
subset {lean}`Ω` of the capped plane is at most

$`\int (u \circ \varphi_0)^*\omega + \int_0^1 \operatorname{Hb}(0)(t, x_0(t))\,dt - \int_0^1 \operatorname{Hb}(\infty)(t, x_{\mathrm{inf}}(t))\,dt + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`,

whatever the neck length. For a disc $`D` bounding {lean}`x_inf`, the first three terms are the
capped action of the input {lean}`x₀`, capped by $`D` glued to {lean}`u`, minus the capped action of
the output {lean}`x_inf`, capped by $`D`. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0})
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 → (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {x₀ x_inf : ℝ → M} (hx₀ : ∀ t, Tendsto (fun s ↦ u (endChart zero (s, t))) atTop (𝓝 (x₀ t)))
    (hx_inf : ∀ t, Tendsto (fun s ↦ u (endChart zero (s, t))) atBot (𝓝 (x_inf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u ∘ endChart zero) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hΩS : ∀ z ∈ Ω, Complex.equivRealProdCLM.symm z ≠ 0) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ t)) - (∫ t in 0..1, Hb inf t (x_inf t)) +
        Bb one + ∑ r, Bb r := by
  set S : Set (ℝ × ℝ) := {z | Complex.equivRealProdCLM.symm z ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const
  have hφS (ζ : ℝ × ℝ) : endChart zero ζ ∈ S := equivRealProdCLM_symm_endChart_zero_ne_zero ζ
  have hud (ζ : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (endChart zero ζ) :=
    (hu.contMDiffAt (hS.mem_nhds (hφS ζ))).mdifferentiableAt one_ne_zero
  -- `Ω` is the image under the end chart of the part `s` of the band `ℝ × [0, 1)` over it, so its
  -- energy is the energy of `u ∘ φ_0` over `s`, at most the energy over the strip.
  set s : Set (ℝ × ℝ) := endChart zero ⁻¹' Ω ∩ univ ×ˢ Ico 0 1
  have hs : MeasurableSet s := (hΩ.preimage (contDiff_endChart zero 0).continuous.measurable).inter
    (MeasurableSet.univ.prod measurableSet_Ico)
  have himage := ω.integral_floerEnergyDensity_image_endChart_zero_plumbedPerturbation hHb hHbs hL
    hs (t₀ := 0) (fun ζ hζ ↦ by simpa using hζ.2) fun ζ _ ↦ hud ζ
  rw [image_endChart_preimage_inter_univ_prod_Ico (q := zero) (by simpa using hΩS)] at himage
  rw [himage]
  have hu' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ endChart zero) :=
    hu.comp_contMDiff (contDiff_endChart zero 1).contMDiff hφS
  have hE := hω.integrableOn_floerEnergyDensity_cappedCylinderComponent_comp_endChart hHb hHbs hL
    hBb hu hJ hfloer hA
  refine (setIntegral_mono_set hE ((ae_restrict_mem (MeasurableSet.univ.prod
    measurableSet_Icc)).mono fun ζ _ ↦ floerEnergyDensity_nonneg hω (hJ _ (hφS ζ))
      (ω.isComplexLinearMap_perturbedMFDeriv_cappedCylinderComponent_comp_endChart hHb hHbs hL
        (hud ζ) (hfloer _ (hφS ζ))))
    (Eventually.of_forall fun ζ (hζ : ζ ∈ s) ↦ ⟨mem_univ _, Ico_subset_Icc_self hζ.2.2⟩)).trans ?_
  -- Along `a n = -n` and `b n = n` the loops converge to the asymptotic loops.
  exact hω.integral_floerEnergyDensity_cappedCylinderComponent_univ_prod_le hHb hHbs hL hBb hu'
    (fun σ ↦ by simpa using congrArg u (endChart_add_one zero σ 0)) (l := atTop)
    (a := fun n : ℕ ↦ -(n : ℝ)) (b := fun n : ℕ ↦ (n : ℝ))
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (fun t ↦ (hx_inf t).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    (fun t ↦ (hx₀ t).comp tendsto_natCast_atTop_atTop) hE hA

end TauCeti.SmoothTwoForm
