/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import scripts.DocRoles

set_option doc.verso true

/-!
# The uniform estimate of the formal adjoint along the pre-glued pair of pants

Let $`u` be a Floer pair of pants on $`S = \mathbb{C} \setminus \{0, 1\}`, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, whose end $`q` converges to a one-periodic orbit
$`x`, and let $`v` be a Floer cylinder breaking off that end at $`x`. Gluing the broken
configuration $`(u, v)` starts from the pre-glued pair of pants
$`w_R = \operatorname{preglueEnd}(q, x, u, v, R)` ({name}`TauCeti.Floer.preglueEnd`), which is $`u`
up to the height $`R - 1` of the end $`q` and the translate $`v(s - 2R, t)` beyond $`R + 1`. The
Newton iteration that corrects $`w_R` to a solution needs a right inverse of the linearized operator
along $`w_R` whose norm does not depend on $`R`; for regular $`u` and $`v` it comes from an
injectivity estimate for the formal adjoint $`D^*_{w_R}`
({name}`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a constant independent of $`R`.

This file proves that estimate. Suppose that $`D^*_u` satisfies the injectivity estimate
$`E_u(\eta) \le C_0 \int \rho^{-1} \|D^*_u \eta\|^2` on $`S`, where $`E_u(\eta)` is the energy of
$`\eta` read beyond a height $`T` in a family of end charts which is the positive end chart
$`\varphi'_q` on the end $`q`, such as the positive end charts $`\varphi'_p` themselves
({name}`TauCeti.Floer.covectorPullback`), plus its energy on the truncation $`S_T`, and $`\rho` is
the cylindrical weight ({name}`TauCeti.Floer.cylindricalWeight`); and that $`D^*_v` satisfies the
injectivity estimate $`\|\eta\|^2_{W^{1,2}} \le C_v \|D^*_v \eta\|^2_{L^2}` on the cylinder. If the
end of $`u` and the negative end of $`v` converge exponentially to $`x` in $`C^1`, then for every
large $`R` and every $`C^2` covector field $`\eta` with compact support in $`S`,

$`E_{w_R}(\eta) \le 8 (C_0 + 320 \pi^2 C_v) \int \rho^{-1} \|D^*_{w_R} \eta\|^2`

({forward (full := TauCeti.SymplecticForm.eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates)}`eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`).
The constant does not depend on $`R`.

It combines two estimates along $`w_R`:

* *the far part* of the end $`q`, where $`w_R` is close to the translate of $`v`: covector fields
  supported in $`\pm s > R / 2` satisfy the end estimate against the weight $`|z - c_q|^2` with the
  constant $`64 \pi^2 C_v`
  ({name (full := TauCeti.SymplecticForm.eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd)}`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd`).
  On the part $`\pm s \ge 0` of the end, $`|z - c_q|^2 \le 5 \rho^{-1}`
  ({name}`TauCeti.Floer.norm_sub_endCenter_sq_le_mul_inv_cylindricalWeight`), so the same holds
  against $`\rho^{-1}` with the constant $`320 \pi^2 C_v`;
* *the patching* of this far estimate with the estimate for $`D^*_u` near the rest of $`S`, where
  $`w_R = u`, by a cutoff along a neck of length $`R / 2 - 3`
  ({name (full := TauCeti.SymplecticForm.eventually_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_preglueEnd)}`eventually_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_preglueEnd`
  in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching`).

The target is a symplectic vector space. The Sobolev completion and the right inverse along $`w_R`
are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The uniform estimate of the formal adjoint along the pre-glued pair of pants.* Let $`H_q` be
jointly $`C^2` period-one Hamiltonians, and let $`(J, K_s, K_t)` be Floer data on
$`S = \mathbb{C} \setminus \{0, 1\}`, with {lean}`J` $`C^1` and $`K_s`, $`K_t` $`C^2` on
$`S \times V`, which far out on the end {lean}`q`, beyond the height {lean}`R₁`, are a $`C^2` family
of structures $`J_q(t)` and the pair-of-pants perturbation of {lean}`H`. Let {lean}`x` be a
one-periodic orbit of the positive end Hamiltonian $`H'_q`. Let {lean}`u` be a map that is $`C^1` on
$`S`, $`C^2` and a solution of the Floer equation beyond {lean}`R₁` on the end {lean}`q`, and let
{lean}`v` be a $`C^2` Floer cylinder for $`J_q(t)` and $`H'_q(t) dt`, of period one in $`t`. Suppose
that $`u \circ \varphi'_q` converges to {lean}`x` in $`C^1` at the exponential rate $`\kappa > 0` as
$`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that

* $`D^*_u` satisfies the injectivity estimate $`E_u(\eta) \le C_0 \int \rho^{-1} \|D^*_u \eta\|^2`
  for every $`C^2` covector field $`\eta` with compact support in $`S`, where $`E_u(\eta)` is the
  energy of $`\eta` read in a family {lean}`φ` of $`C^2` end charts beyond the height $`T \ge 0` as
  the $`(0, 1)`-forms $`\eta'_p = \eta(\varphi(p, \cdot)) \circ (a' + b' J)`, plus the energy of
  $`\eta` on the truncation $`S_T`, and $`\rho` is the cylindrical weight; here {lean}`φ q` is the
  positive end chart $`\varphi'_q`, and every chart $`\varphi p` reaches, at $`\zeta` with
  $`\zeta_1 > 0`, at least the height $`\zeta_1` of the end $`p`, as do the positive end charts;
* $`D^*_v` satisfies the injectivity estimate $`\|\eta\|^2_{W^{1,2}} \le C_v \|D^*_v \eta\|^2_{L^2}`
  on $`C^2` covector fields of period one in $`t` vanishing outside a strip.

Then for every large gluing parameter $`R`, the formal adjoint $`D^*_{w_R}` along the pre-glued pair
of pants $`w_R = \operatorname{preglueEnd}(q, x, u, v, R)` satisfies the injectivity estimate

$`E_{w_R}(\eta) \le 8 (C_0 + 320 \pi^2 C_v) \int \rho^{-1} \|D^*_{w_R} \eta\|^2`

for every $`C^2` covector field $`\eta` with compact support in $`S`. The constant does not depend
on $`R`. -/
theorem
  eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (q : Puncture) {φ : Puncture → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ p, ContDiff ℝ 2 (φ p))
    (hφe : ∀ p, ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ζ.1 ≤ (positiveEndCoord p (φ p ζ)).1)
    (hφq : φ q = positiveEndChart q)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu₂ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ))) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      8 * (C₀ + 320 * Real.pi ^ 2 * Cv) * ∫ z, (cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R) η z‖ ^ 2 := by
  -- The orbit `x` is `C¹`, as an integral curve of a `C¹` vector field.
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian (hHs q)).of_le one_le_two) hx
  have hC₁ : 0 ≤ 320 * Real.pi ^ 2 * Cv := by positivity
  -- The far estimate against the weight `|z - c_q|²`, for covector fields beyond `R / 2`.
  have hfar :=
    eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd
    ω hH hHs q hJ hJe hJeq hK hx hxp hu₂ hF hv hvp hvF hκ hux hdux hvx hdvx hCv hestv
  -- The patching of the far estimate with the estimate for `D^*_u`.
  have hpatch :=
    eventually_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_preglueEnd
    ω (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
    (fun z hz y ↦ by simpa only [uncurry_def] using hJ z hz y) hKs hKt q hφ hφe hφq hx₁ hxp hu
    (hv.of_le one_le_two) hvp hT hC₀ hC₁ hest
  filter_upwards [hfar, hpatch, eventually_ge_atTop 1] with R hfarR hpatchR hR
  refine hpatchR fun η hη hηc hηR ↦ ?_
  -- On the support of `η`, beyond the height `R / 2 ≥ 0` of the end `q`, `|z - c_q|² ≤ 5 ρ⁻¹`.
  have hw := contDiffOn_preglueEnd (n := 1) (q := q) hx₁ hxp hu (hv.of_le one_le_two) hvp hR
  have hint := ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_thricePuncturedSphereReal
    (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
    (fun z hz ↦ by simpa only [uncurry_def] using hJ z hz _)
    (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _)
    (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    continuousOn_inv_cylindricalWeight (hη.of_le one_le_two) subset_rfl hηc
    fun z hz ↦ (hηR hz).1
  have hcmp := ω.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le (k := 5)
    (fun z ↦ sq_nonneg ‖Complex.equivRealProdCLM.symm z - q.endCenter‖)
    (fun z hz ↦ norm_sub_endCenter_sq_le_mul_inv_cylindricalWeight q (hηR hz).1
      (by linarith [(hηR hz).2])) hint (64 * Real.pi ^ 2 * Cv)
  rw [max_eq_left (by positivity)] at hcmp
  exact (hfarR hη hηc hηR).trans (hcmp.trans_eq (by ring))

end TauCeti.SymplecticForm
