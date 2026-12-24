/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Duplication
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.AppellHumbert.Deriv
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Division
import scripts.DocRoles

set_option doc.verso true

/-!
# The cubic section $`y \theta^3` for a normalised pointed lattice

Let $`(\Lambda, t, a_1)` be a normalised pointed lattice ({name}`PeriodPair.IsNormalizedPointed`),
and write $`\sigma` = {name}`PeriodPair.reducedSigma` of $`L`,
$`\theta` = {name}`PeriodPair.translatedTheta` of $`L` at $`t`,
$`x (z) = \mathcal{P} (z + t) - \mathcal{P} (t)` and
$`y (z) = (\mathcal{P}' (z + t) - a_1 x (z)) / 2`, so that $`(x(z), y(z))` lies on the curve
$`y^2 + a_1 x y = x^3 + x` for $`z + t \notin \Lambda`.

This file defines the entire degree-three section
$`G (z) = \sigma (z) (\sigma' (z) \theta (z) - \sigma (z) (\theta' (z) + (a_1 / 2) \theta (z)))`
({forward}`PeriodPair.cubicSection`) and proves:

* $`G` is entire ({forward}`PeriodPair.differentiable_cubicSection`) and does not vanish at $`-t`
  ({forward}`PeriodPair.cubicSection_neg_self_ne_zero`);
* $`G = y \theta^3` away from $`z + t \in \Lambda`
  ({forward}`PeriodPair.IsNormalizedPointed.cubicSection_eq_mul_translatedTheta_cube`);
* the homogeneous curve equation $`G^2 + a_1 \sigma^2 \theta G = \sigma^6 + \sigma^2 \theta^4` on
  all of $`\mathbb{C}` ({forward}`PeriodPair.IsNormalizedPointed.cubicSection_sq_add`);
* $`G` lies in the degree-three theta space of $`\theta` as soon as $`2 t \in \Lambda`, as
  $`\sigma' \theta - \sigma \theta'` is the Wronskian of theta functions whose data have the same
  form ({forward}`PeriodPair.cubicSection_mem_thetaSpace`);
* the monomial sections $`\theta^a (\sigma^2)^b G^c` ({forward}`PeriodPair.monomialSection`) are
  entire, nonvanishing at $`-t` when $`a = 0`
  ({forward}`PeriodPair.monomialSection_zero_neg_self_ne_zero`), lie in degree $`a + 2 b + 3 c` when
  $`2 t \in \Lambda` ({forward}`PeriodPair.monomialSection_mem_thetaSpace`), satisfy
  $`\theta^a (\sigma^2)^b G^c = \theta^{a + 2 b + 3 c} x^b y^c` off $`-t + \Lambda`
  ({forward}`PeriodPair.IsNormalizedPointed.monomialSection_eq_mul_translatedTheta_pow`), have
  Taylor series $`\theta^{a + 2 b + 3 c} x^b y^c` at $`0`
  ({forward}`PeriodPair.IsNormalizedPointed.taylorSeries_monomialSection`), and expand
  $`\theta^m y^e P(x)`
  ({forward}`PeriodPair.IsNormalizedPointed.translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum`);
* the theta space of degree $`m` of $`\theta` is spanned by the monomial sections with $`c \le 1`
  and $`a + 2 b + 3 c = m` whenever $`t \notin \Lambda` and $`2 \cdot t \in \Lambda`
  ({forward}`PeriodPair.thetaSpace_eq_span_monomialSection`), by induction on $`m` from the
  constants in degree $`0` and the line $`\mathbb{C} \theta` in degree $`1`
  ({name}`PeriodPair.thetaSpace_eq_span_translatedTheta`): subtract a multiple of the monomial
  without $`\theta`, then divide by $`\theta` and use that multiplication by $`\theta` raises the
  degree ({forward}`PeriodPair.mul_translatedTheta_mem_span_monomialSection`);
* if a continuous $`f` is $`\theta^m (P_0(x) + y P_1(x))` off $`-t + \Lambda`, with every term of
  $`P_0`, $`y P_1` of degree at most $`m`, and the coefficients of $`P_0`, $`P_1` lie in a subring
  $`S` of $`\mathbb{C}`, then $`f` lies in the $`S`-span of these monomial sections
  ({forward}`PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_coeff_mem`); if $`P_1 = 0`,
  then $`f = \sum_i P_i \theta^{m - 2 i} (\sigma^2)^i`
  ({forward}`PeriodPair.IsNormalizedPointed.eq_sum_monomialSection_of_eq_translatedTheta_pow_mul_eval`).

## References

* The statements follow the source's definition translatedYThetaCube, its lemma identifying it with
  translatedY times the cube of theta, its homogeneous curve equation, the source's monomialSection,
  its membership lemma for monomial sections, its evaluation lemma for monomial sections, its
  nonvanishing lemma at $`-t`, its lemma that degree-zero sections are constant, its lemma on
  multiplication by theta, its lemma that sections lie in the span of monomial sections, and its
  lemma on the Taylor series at zero of monomial sections in
  [Lib/CM/Sigma/ThetaSections.lean][ThetaSections], and the source's expansion of theta powers times
  polynomial evaluations,
  [`New.CMLattice.mem_span_monomialSection`][IntegralSections-435] (its subring-span step is
  {forward}`PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_coeff_mem`) and
  [`New.CMLattice.exists_polynomial_of_even`][IntegralSections-471] (its sum expansion is
  {forward}`PeriodPair.IsNormalizedPointed.eq_sum_monomialSection_of_eq_translatedTheta_pow_mul_eval`)
  in [Lib/CM/Integrality/IntegralSections.lean][IntegralSections], of the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache
  2.0, Copyright 2026 Anthropic, PBC).
* The Wronskian proof of {forward}`PeriodPair.cubicSection_mem_thetaSpace`, and the hypothesis
  $`2 t \in \Lambda` of it and of {forward}`PeriodPair.monomialSection_mem_thetaSpace`, are adapted
  from the closed Tau Ceti pull request https://github.com/TauCetiProject/TauCeti/pull/48472.

[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
[IntegralSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean
[IntegralSections-435]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean#L435
[IntegralSections-471]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean#L471
-/

public section

namespace PeriodPair

/-- The entire degree-three section
$`G (z) = \sigma (z) (\sigma' (z) \theta (z) - \sigma (z) (\theta' (z) + (a_1 / 2) \theta (z)))`,
where $`\sigma` = {name}`PeriodPair.reducedSigma` of $`L` and $`\theta` =
{lean}`L.translatedTheta t`. For {lean}`L.IsNormalizedPointed t a₁` it equals
$`((\mathcal{P}' (z + t) - a_1 (\mathcal{P} (z + t) - \mathcal{P} (t))) / 2) \theta (z)^3` for
$`z + t \notin \Lambda`. -/
noncomputable def cubicSection (L : PeriodPair) (t a₁ z : ℂ) : ℂ :=
  L.reducedSigma z *
    (deriv L.reducedSigma z * L.translatedTheta t z -
      L.reducedSigma z * (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z))

/-- Unfolding {name}`PeriodPair.cubicSection`. -/
theorem cubicSection_def (L : PeriodPair) (t a₁ z : ℂ) :
    L.cubicSection t a₁ z = L.reducedSigma z *
      (deriv L.reducedSigma z * L.translatedTheta t z -
        L.reducedSigma z * (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z)) :=
  (rfl)

/-- {name}`PeriodPair.cubicSection` is entire on $`\mathbb{C}`. -/
@[fun_prop]
theorem differentiable_cubicSection (L : PeriodPair) (t a₁ : ℂ) :
    Differentiable ℂ (L.cubicSection t a₁) := by
  unfold cubicSection
  fun_prop

/-- For $`t \notin \Lambda`, {lean}`PeriodPair.cubicSection L t a₁` does not vanish at $`-t`. -/
theorem cubicSection_neg_self_ne_zero (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) (a₁ : ℂ) :
    L.cubicSection t a₁ (-t) ≠ 0 := by
  have hσt : L.reducedSigma t ≠ 0 := mt L.reducedSigma_eq_zero_iff.mp ht
  have hθnt : L.translatedTheta t (-t) = 0 :=
    (L.translatedTheta_eq_zero_iff ht).mpr (by simp)
  rw [cubicSection_def, hθnt, (L.hasDerivAt_translatedTheta_neg_self t).deriv]
  simp [hσt, Complex.exp_ne_zero]

/-- For $`2 t \in \Lambda`, $`G` = {lean}`L.cubicSection t a₁` lies in the degree-three theta space
of $`\theta` = {lean}`L.translatedTheta t`. -/
theorem cubicSection_mem_thetaSpace (L : PeriodPair) {t : ℂ} (h2t : 2 * t ∈ L.lattice) (a₁ : ℂ) :
    L.cubicSection t a₁ ∈
      (3 • (ZLattice.sigmaSignData L.lattice +
        TauCeti.AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  -- The data `D` of `σ = L.reducedSigma` and `Dθ` of `θ` have the same form, so the Wronskian
  -- `σ' θ - σ θ'` is a theta function of `D + Dθ`. Hence `G = σ (σ' θ - σ θ') - (a₁ / 2) σ² θ` is
  -- a theta function of `2 D + Dθ`, which is `3 Dθ` because `2 D = 2 Dθ` when `2 t ∈ Λ`.
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + TauCeti.AppellHumbertData.ofAddChar (D.riemannChar t)
  have hσ : L.reducedSigma ∈ D.thetaSpace := L.reducedSigma_mem_thetaSpace_sigmaSignData
  have hθ : L.translatedTheta t ∈ Dθ.thetaSpace := L.translatedTheta_mem_thetaSpace t
  have hW := TauCeti.AppellHumbertData.deriv_mul_sub_mul_deriv_mem_thetaSpace_add
    (fun l ↦ by rw [TauCeti.AppellHumbertData.form_add_ofAddChar]) hσ hθ
  have h3 : 3 • Dθ = D + (D + Dθ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul,
      L.two_nsmul_sigmaSignData_add_ofAddChar_riemannChar h2t, two_nsmul, add_assoc]
  have hG : L.cubicSection t a₁ =
      L.reducedSigma * (deriv L.reducedSigma * L.translatedTheta t -
        L.reducedSigma * deriv (L.translatedTheta t)) -
        (a₁ / 2) • (L.reducedSigma * (L.reducedSigma * L.translatedTheta t)) := by
    funext z
    simp only [cubicSection_def, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h3, hG]
  exact sub_mem (TauCeti.AppellHumbertData.mul_mem_thetaSpace_add hσ hW)
    (Submodule.smul_mem _ _ (TauCeti.AppellHumbertData.mul_mem_thetaSpace_add hσ
      (TauCeti.AppellHumbertData.mul_mem_thetaSpace_add hσ hθ)))

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For $`z + t \notin \Lambda`,
$`G (z) = ((\mathcal{P}' (z + t) - a_1 (\mathcal{P} (z + t) - \mathcal{P} (t))) / 2) \theta (z)^3`.
-/
theorem cubicSection_eq_mul_translatedTheta_cube (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    L.cubicSection t a₁ z =
      ((℘'[L] (z + t) - a₁ * (℘[L] (z + t) - ℘[L] t)) / 2) * L.translatedTheta t z ^ 3 := by
  have hopen : IsOpen {w : ℂ | w + t ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hdiff : deriv (fun w ↦ L.reducedSigma w ^ 2) z =
      deriv (fun w ↦ (℘[L] (w + t) - ℘[L] t) * L.translatedTheta t w ^ 2) z :=
    Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem (hopen.mem_nhds hzt) fun w hw ↦
      h.reducedSigma_sq_eq_mul_translatedTheta_sq hw
  have hσd : HasDerivAt (fun w ↦ L.reducedSigma w ^ 2)
      (2 * L.reducedSigma z * deriv L.reducedSigma z) z := by
    simpa [mul_comm, mul_left_comm] using (L.differentiable_reducedSigma z).hasDerivAt.fun_pow 2
  have hxd : HasDerivAt (fun w ↦ ℘[L] (w + t) - ℘[L] t) (℘'[L] (z + t)) z :=
    ((L.hasDerivAt_weierstrassP hzt).comp_add_const z t).sub_const (℘[L] t)
  have hθd : HasDerivAt (fun w ↦ L.translatedTheta t w ^ 2)
      (2 * L.translatedTheta t z * deriv (L.translatedTheta t) z) z := by
    simpa [mul_comm, mul_left_comm] using
      ((L.differentiable_translatedTheta t) z).hasDerivAt.fun_pow 2
  rw [hσd.deriv, (hxd.fun_mul hθd).deriv] at hdiff
  rw [cubicSection_def]
  linear_combination L.translatedTheta t z / 2 * hdiff -
    (deriv (L.translatedTheta t) z + a₁ / 2 * L.translatedTheta t z) *
      h.reducedSigma_sq_eq_mul_translatedTheta_sq hzt

/-- Everywhere on $`\mathbb{C}`, $`G` = {lean}`L.cubicSection t a₁` satisfies the homogeneous curve
equation $`G^2 + a_1 \sigma^2 \theta G = \sigma^6 + \sigma^2 \theta^4`. -/
theorem cubicSection_sq_add (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.cubicSection t a₁ z ^ 2 +
        a₁ * L.reducedSigma z ^ 2 * L.translatedTheta t z * L.cubicSection t a₁ z =
      L.reducedSigma z ^ 6 + L.reducedSigma z ^ 2 * L.translatedTheta t z ^ 4 := by
  have : Continuous (L.cubicSection t a₁) := (L.differentiable_cubicSection t a₁).continuous
  have : Continuous L.reducedSigma := L.differentiable_reducedSigma.continuous
  have : Continuous (L.translatedTheta t) := (L.differentiable_translatedTheta t).continuous
  refine congrFun (L.eq_of_eqOn_add_notMem_lattice t
    (f := fun w ↦ L.cubicSection t a₁ w ^ 2 +
      a₁ * L.reducedSigma w ^ 2 * L.translatedTheta t w * L.cubicSection t a₁ w)
    (g := fun w ↦ L.reducedSigma w ^ 6 + L.reducedSigma w ^ 2 * L.translatedTheta t w ^ 4)
    (by fun_prop) (by fun_prop) fun w (hw : w + t ∉ L.lattice) ↦ ?_) z
  dsimp only
  have hcub : ((℘'[L] (w + t) - a₁ * (℘[L] (w + t) - ℘[L] t)) / 2) ^ 2 +
      a₁ * (℘[L] (w + t) - ℘[L] t) * ((℘'[L] (w + t) - a₁ * (℘[L] (w + t) - ℘[L] t)) / 2) =
      (℘[L] (w + t) - ℘[L] t) ^ 3 + (℘[L] (w + t) - ℘[L] t) := by
    linear_combination (L.derivWeierstrassP_sq (w + t) hw +
      L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem -
      (℘[L] (w + t) - ℘[L] t) * h.g₂_eq - (℘[L] (w + t) - ℘[L] t) ^ 2 * h.a₁_sq) / 4
  rw [pow_mul (L.reducedSigma w) 2 3,
    h.reducedSigma_sq_eq_mul_translatedTheta_sq hw, h.cubicSection_eq_mul_translatedTheta_cube hw]
  linear_combination L.translatedTheta t w ^ 6 * hcub

end IsNormalizedPointed

/-! ### Monomial sections $`\theta^a (\sigma^2)^b G^c` -/

/-- The monomial section $`\theta^a (\sigma^2)^b G^c` of degree $`a + 2 b + 3 c`, where $`\theta` =
{lean}`L.translatedTheta t`, $`\sigma` = {name}`PeriodPair.reducedSigma` of $`L`, and $`G` =
{lean}`L.cubicSection t a₁`. -/
noncomputable def monomialSection (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) (z : ℂ) : ℂ :=
  L.translatedTheta t z ^ a * (L.reducedSigma z ^ 2) ^ b * L.cubicSection t a₁ z ^ c

/-- Entry formula for {name}`PeriodPair.monomialSection`. -/
@[simp]
theorem monomialSection_apply (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) (z : ℂ) :
    L.monomialSection t a₁ a b c z =
      L.translatedTheta t z ^ a * (L.reducedSigma z ^ 2) ^ b * L.cubicSection t a₁ z ^ c := by
  -- definitional unfolding of `monomialSection`
  rfl

/-- {name}`PeriodPair.monomialSection` as a product of powers of functions. -/
theorem monomialSection_eq_mul_pow (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) :
    L.monomialSection t a₁ a b c =
      L.translatedTheta t ^ a * (L.reducedSigma ^ 2) ^ b * L.cubicSection t a₁ ^ c := by
  funext z
  simp [Pi.pow_apply]

/-- Every {name}`PeriodPair.monomialSection` is entire on $`\mathbb{C}`. -/
@[fun_prop]
theorem differentiable_monomialSection (L : PeriodPair) (t a₁ : ℂ) (a b c : ℕ) :
    Differentiable ℂ (L.monomialSection t a₁ a b c) := by
  unfold monomialSection
  fun_prop

/-- For $`t \notin \Lambda`, every monomial section with $`a = 0` ($`(\sigma^2)^b G^c`) is nonzero
at $`-t`. -/
theorem monomialSection_zero_neg_self_ne_zero (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice)
    (a₁ : ℂ) (b c : ℕ) : L.monomialSection t a₁ 0 b c (-t) ≠ 0 := by
  have hσ : L.reducedSigma (-t) ≠ 0 :=
    mt L.reducedSigma_eq_zero_iff.mp (fun h ↦ ht (by simpa using neg_mem h))
  rw [monomialSection_apply, pow_zero, one_mul]
  exact mul_ne_zero (pow_ne_zero b (pow_ne_zero 2 hσ))
    (pow_ne_zero c (L.cubicSection_neg_self_ne_zero ht a₁))

/-- Multiplication by $`\theta` = {name}`PeriodPair.translatedTheta` of $`L` and $`t` maps the span
of the monomial sections with $`c \le 1` and $`a + 2 b + 3 c = m` into the span of those with
$`a + 2 b + 3 c = m + 1`. -/
theorem mul_translatedTheta_mem_span_monomialSection (L : PeriodPair) {t a₁ : ℂ} {m : ℕ}
    {q : ℂ → ℂ} (hq : q ∈ Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
      L.monomialSection t a₁ a b c = f}) :
    q * L.translatedTheta t ∈ Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m + 1 ∧ L.monomialSection t a₁ a b c = f} := by
  refine (Submodule.map_span_le (LinearMap.mulRight ℂ (L.translatedTheta t)) _ _).2 ?_
    (Submodule.mem_map_of_mem hq)
  rintro _ ⟨a, b, c, hc, rfl, rfl⟩
  refine Submodule.subset_span ⟨a + 1, b, c, hc, by ring, ?_⟩
  simp only [LinearMap.mulRight_apply, monomialSection_eq_mul_pow, pow_succ]
  ring

/-- For $`2 t \in \Lambda`, every monomial section $`\theta^a (\sigma^2)^b G^c` lies in the theta
space of degree $`a + 2 b + 3 c` for $`\theta` = {name}`PeriodPair.translatedTheta` of $`L` and
$`t`. -/
theorem monomialSection_mem_thetaSpace (L : PeriodPair) {t : ℂ} (h2t : 2 * t ∈ L.lattice)
    (a₁ : ℂ) (a b c : ℕ) :
    L.monomialSection t a₁ a b c ∈
      ((a + 2 * b + 3 * c) • (ZLattice.sigmaSignData L.lattice +
        TauCeti.AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  set D := ZLattice.sigmaSignData L.lattice
  set Dθ := D + TauCeti.AppellHumbertData.ofAddChar (D.riemannChar t)
  have hσ2 : L.reducedSigma ^ 2 ∈ (2 • Dθ).thetaSpace := L.reducedSigma_sq_mem_thetaSpace h2t
  have ha := TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul
    (L.translatedTheta_mem_thetaSpace t) a
  have hb := TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul hσ2 b
  have hc := TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul
    (L.cubicSection_mem_thetaSpace h2t a₁) c
  have hmul := TauCeti.AppellHumbertData.mul_mem_thetaSpace_add
    (TauCeti.AppellHumbertData.mul_mem_thetaSpace_add ha hb) hc
  have hdeg : a • Dθ + b • (2 • Dθ) + c • (3 • Dθ) = (a + 2 * b + 3 * c) • Dθ := by
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  rw [monomialSection_eq_mul_pow]
  exact hdeg ▸ hmul

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For $`z + t \notin \Lambda`, $`\theta^a (\sigma^2)^b G^c = \theta^{a + 2 b + 3 c} x^b y^c`. -/
theorem monomialSection_eq_mul_translatedTheta_pow (h : L.IsNormalizedPointed t a₁)
    (a b c : ℕ) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    L.monomialSection t a₁ a b c z =
      L.translatedTheta t z ^ (a + 2 * b + 3 * c) *
        (L.translatedX t z ^ b * L.translatedY t a₁ z ^ c) := by
  rw [monomialSection_apply, h.reducedSigma_sq_eq_mul_translatedTheta_sq hzt,
    h.cubicSection_eq_mul_translatedTheta_cube hzt, ← translatedX_apply, ← translatedY_apply]
  ring

/-- The Taylor series at $`0` of the monomial section $`\theta^a (\sigma^2)^b G^c` is
$`\theta^{a + 2 b + 3 c} x^b y^c`, computed from the Taylor series of $`\theta`, $`x` and $`y` at
$`0`. -/
theorem taylorSeries_monomialSection (h : L.IsNormalizedPointed t a₁) (a b c : ℕ) :
    TauCeti.taylorSeries (L.monomialSection t a₁ a b c) 0 =
      TauCeti.taylorSeries (L.translatedTheta t) 0 ^ (a + 2 * b + 3 * c) *
        (TauCeti.taylorSeries (L.translatedX t) 0 ^ b *
          TauCeti.taylorSeries (L.translatedY t a₁) 0 ^ c) := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hθ := (L.differentiable_translatedTheta t).analyticAt (0 : ℂ)
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  -- near `0` we have `z + t ∉ Λ`, where the monomial section factors as `θ^m x^b y^c`
  have heq : L.monomialSection t a₁ a b c =ᶠ[nhds 0] L.translatedTheta t ^ (a + 2 * b + 3 * c) *
      (L.translatedX t ^ b * L.translatedY t a₁ ^ c) :=
    Filter.Eventually.mono ((L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0) fun z hz ↦
      h.monomialSection_eq_mul_translatedTheta_pow a b c hz
  rw [TauCeti.taylorSeries_congr heq, TauCeti.taylorSeries_mul (hθ.pow _) ((hx.pow b).mul
    (hy.pow c)), TauCeti.taylorSeries_mul (hx.pow b) (hy.pow c), TauCeti.taylorSeries_pow hθ,
    TauCeti.taylorSeries_pow hx, TauCeti.taylorSeries_pow hy]

/-- For a polynomial {lean}`P` whose supported exponents $`i` satisfy $`2 i + 3 e \le m`,
$`\theta(z)^m y(z)^e P(x(z))` expands as
{lean}`∑ i ∈ P.support, P.coeff i * L.monomialSection t a₁ (m - 2 * i - 3 * e) i e z` off
$`-t + \Lambda`. -/
theorem translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum
    (h : L.IsNormalizedPointed t a₁) {P : Polynomial ℂ} {m e : ℕ}
    (hP : ∀ i : ℕ, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    L.translatedTheta t z ^ m * (L.translatedY t a₁ z ^ e * P.eval (L.translatedX t z)) =
      ∑ i ∈ P.support, P.coeff i * L.monomialSection t a₁ (m - 2 * i - 3 * e) i e z := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdeg : m - 2 * i - 3 * e + 2 * i + 3 * e = m := by
    have := hP i (Polynomial.mem_support_iff.mp hi); omega
  rw [h.monomialSection_eq_mul_translatedTheta_pow _ i e hzt, hdeg]
  ring

/-- *Expansion in monomial sections over a subring.* If a continuous {lean}`f` is
$`\theta^m (P_0(x) + y P_1(x))` off $`t + \Lambda` with terms of degree $`\le m` and coefficients in
a subring {lean}`S`, then {lean}`f` is in the {lean}`S`-span of the monomial sections
$`\theta^a (\sigma^2)^b G^c` of degree {lean}`m`. -/
theorem mem_span_monomialSection_of_coeff_mem (h : L.IsNormalizedPointed t a₁) {m : ℕ}
    {f : ℂ → ℂ} (hf : Continuous f) {S : Subring ℂ} {P₀ P₁ : Polynomial ℂ}
    (hP₀ : ∀ i, P₀.coeff i ≠ 0 → 2 * i ≤ m) (hP₁ : ∀ i, P₁.coeff i ≠ 0 → 2 * i + 3 ≤ m)
    (hS₀ : ∀ i, P₀.coeff i ∈ S) (hS₁ : ∀ i, P₁.coeff i ∈ S)
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z))) :
    f ∈ Submodule.span S {g | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
      L.monomialSection t a₁ a b c = g} := by
  -- The sum over the coefficients of `P` of the monomials `θ ^ (m - 2 i - 3 e) (σ²)ⁱ Gᵉ`.
  let g (P : Polynomial ℂ) (e : ℕ) : ℂ → ℂ :=
    ∑ i ∈ P.support, P.coeff i • L.monomialSection t a₁ (m - 2 * i - 3 * e) i e
  have hg {P : Polynomial ℂ} {e : ℕ} (he : e ≤ 1) (hP : ∀ i, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m)
      (hS : ∀ i, P.coeff i ∈ S) :
      g P e ∈ Submodule.span S {g | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
        L.monomialSection t a₁ a b c = g} :=
    Submodule.sum_mem _ fun i _ ↦ by
      rw [← Subring.smul_def (⟨P.coeff i, hS i⟩ : S)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, i, e, he, by grind, rfl⟩)
  have hgz {P : Polynomial ℂ} {e : ℕ} (hP : ∀ i, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) {z : ℂ}
      (hz : z + t ∉ L.lattice) : g P e z =
        L.translatedTheta t z ^ m * (L.translatedY t a₁ z ^ e * P.eval (L.translatedX t z)) := by
    simpa [g] using (h.translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum hP hz).symm
  have hcont (P : Polynomial ℂ) (e : ℕ) : Continuous (g P e) :=
    (Differentiable.sum fun _ _ ↦
      (L.differentiable_monomialSection t a₁ _ _ _).const_smul _).continuous
  have hfg : f = g P₀ 0 + g P₁ 1 := L.eq_of_eqOn_add_notMem_lattice t hf
      ((hcont _ _).add (hcont _ _)) fun z hz ↦ by
    rw [Pi.add_apply, hgz (by simpa using hP₀) hz, hgz (by simpa using hP₁) hz, h_eq z hz]
    ring
  exact hfg ▸ add_mem (hg zero_le_one (by simpa using hP₀) hS₀)
    (hg le_rfl (by simpa using hP₁) hS₁)

/-- *Expansion of theta functions without a $`y` term.* If a continuous {lean}`f` is
$`\theta^m P(x)` off $`t + \Lambda`, where $`x` = {lean}`L.translatedX t` and every term $`x^i` of
{lean}`P` has $`2 i \le m` (as for even theta functions), then
$`f = \sum_i P_i \theta^{m - 2 i} (\sigma^2)^i`, the sum being over $`i \le m / 2`. -/
theorem eq_sum_monomialSection_of_eq_translatedTheta_pow_mul_eval
    (h : L.IsNormalizedPointed t a₁) {m : ℕ} {f : ℂ → ℂ} (hf : Continuous f) {P : Polynomial ℂ}
    (hP : ∀ i, P.coeff i ≠ 0 → 2 * i ≤ m)
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m * P.eval (L.translatedX t z)) :
    f = ∑ i ∈ Finset.range (m / 2 + 1), P.coeff i • L.monomialSection t a₁ (m - 2 * i) i 0 := by
  refine L.eq_of_eqOn_add_notMem_lattice t hf (Differentiable.sum fun _ _ ↦
    (L.differentiable_monomialSection t a₁ _ _ _).const_smul _).continuous fun z hz ↦ ?_
  have hn : P.natDegree < m / 2 + 1 := by
    rcases eq_or_ne P 0 with rfl | hP0
    · simp
    · have := hP _ (Polynomial.leadingCoeff_ne_zero.mpr hP0)
      omega
  have hrange := P.sum_over_range' (f := fun i c ↦ c * L.monomialSection t a₁ (m - 2 * i) i 0 z)
    (fun _ ↦ zero_mul _) _ hn
  have hsum := h.translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum (e := 0) (a₁ := a₁)
    (by simpa using hP) hz
  simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero] at hsum
  rw [Polynomial.sum_def] at hrange
  rw [h_eq z hz, hsum, Finset.sum_apply, hrange]
  simp

end IsNormalizedPointed

/-- *Spanning by monomials.* For any nonzero half-period {lean}`t` ($`t \notin \Lambda`,
$`2 \cdot t \in \Lambda`) and any $`a_1 : \mathbb{C}`, the theta space of degree {lean}`m` of
$`\theta` = {lean}`L.translatedTheta t` is spanned by the monomial sections
$`\theta^a (\sigma^2)^b G^c` with $`c \le 1` and $`a + 2 b + 3 c = m`. -/
theorem thetaSpace_eq_span_monomialSection (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (a₁ : ℂ) (m : ℕ) :
    (m • (ZLattice.sigmaSignData L.lattice + TauCeti.AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace =
      Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
        L.monomialSection t a₁ a b c = f} := by
  set Dθ := ZLattice.sigmaSignData L.lattice +
    TauCeti.AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  swap
  · rintro _ ⟨a, b, c, -, rfl, rfl⟩
    exact L.monomialSection_mem_thetaSpace h2t a₁ a b c
  induction m using Nat.twoStepInduction with
  | zero =>
    intro f hf
    rw [zero_smul] at hf
    rw [show f = f 0 • L.monomialSection t a₁ 0 0 0 by
      funext z
      simp [TauCeti.AppellHumbertData.eq_const_of_mem_thetaSpace_zero hf z]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, 0, zero_le_one, rfl, rfl⟩)
  | one =>
    rw [one_smul, L.thetaSpace_eq_span_translatedTheta ht,
      Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨1, 0, 0, zero_le_one, rfl, ?_⟩
    funext z
    simp
  | more m _ ih =>
    intro f hf
    -- the monomial `e₀` of degree `m + 2` without the factor `θ` is nonzero at `-t`, so `f` minus a
    -- multiple of it vanishes at `-t` and is divisible by `θ`
    set b₀ := m / 2 + 1 - m % 2
    set c₀ := m % 2
    have hdeg : 0 + 2 * b₀ + 3 * c₀ = m + 2 := by omega
    have hne := L.monomialSection_zero_neg_self_ne_zero ht a₁ b₀ c₀
    set k := f (-t) / L.monomialSection t a₁ 0 b₀ c₀ (-t)
    set g := f - k • L.monomialSection t a₁ 0 b₀ c₀
    have hg : g ∈ ((m + 2) • Dθ).thetaSpace :=
      sub_mem hf (Submodule.smul_mem _ k
        (hdeg ▸ L.monomialSection_mem_thetaSpace h2t a₁ 0 b₀ c₀))
    have hg0 : g (-t) = 0 := by
      simp only [g, k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hne, sub_self]
    obtain ⟨q, hq, hqg⟩ := L.exists_mul_translatedTheta_eq_of_mem_thetaSpace ht hg hg0
    rw [show (m + 2) • Dθ - Dθ = (m + 1) • Dθ by rw [succ_nsmul, add_sub_cancel_right]] at hq
    rw [show f = q * L.translatedTheta t + k • L.monomialSection t a₁ 0 b₀ c₀ by
      rw [hqg, sub_add_cancel]]
    exact add_mem (L.mul_translatedTheta_mem_span_monomialSection (ih hq))
      (Submodule.smul_mem _ k (Submodule.subset_span ⟨0, b₀, c₀, by omega, hdeg, rfl⟩))

end PeriodPair
