/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Interpolation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import TauCeti.Analysis.Convex.McCannCondition
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import scripts.DocRoles

set_option doc.verso true

/-!
# McCann's displacement convexity of internal energies

Let $`E` be a real inner product space of finite dimension $`n` with an additive Haar measure
$`\rho`, and let $`U : \mathbb{R} \to \mathbb{R}` satisfy $`U(0) = 0` and *McCann's condition*:

  $`s \mapsto s^n U(s^{-n})` is convex and nonincreasing on $`(0, \infty)`.

For instance $`U(r) = r \log r`, $`U(r) = r^m / (m - 1)` for $`m > 1`, and, when $`n \ge 2`,
$`U(r) = -r^{1 - 1/n}` satisfy it. *McCann's theorem* says that the internal energy
$`\mathcal{U}(\mu) = \int U(d\mu/d\rho) \, d\rho + U'(\infty) \mu^s(E)`
({name}`TauCeti.internalEnergy`) is convex along displacement interpolations. Here, for a convex
$`f : E \to \operatorname{EReal}` with real representative $`F` and a σ-finite measure
$`\mu \ll \rho` carried by the interior $`D` of the effective domain of $`f`, the interpolant at
time $`t \in [0, 1]` is $`\mu_t = (T_t)_+ \mu` with $`T_t x = (1 - t) \cdot x + t \cdot \nabla F x`,
and

  $`\mathcal{U}(\mu_t) \le (1 - t) \mathcal{U}(\mu) + t \mathcal{U}((\nabla F)_+ \mu)`
  ({forward}`TauCeti.internalEnergy_map_smul_add_smul_gradient_le`),

provided neither endpoint energy $`\mathcal{U}(\mu)`, $`\mathcal{U}((\nabla F)_+ \mu)` is $`\bot`.

When $`\nabla F` is the Brenier map of $`\mu`, these interpolants form McCann's displacement
interpolation, the quadratic Wasserstein geodesic from $`\mu` to its target, so under the same
restriction on the endpoint energies the internal energy is convex along it
({forward}`TauCeti.WassersteinSpace.exists_isGeodesicSegment_convexAlong_internalEnergy`). The
target need not be absolutely continuous: its singular part is charged at the recession constant
$`U'(\infty)`, and the theorem holds with that convention.

The proof moves the time dependence of $`\mathcal{U}(\mu_t)` into the Jacobian of $`T_t`. Write $`r`
for the density of $`\mu` and $`H x` for the Alexandrov Hessian of $`F`. For $`t < 1` the
interpolant is absolutely continuous with $`\mathcal{U}(\mu_t) = \int_D J_t U(r / J_t) \, d\rho`,
where $`J_t x = \det ((1 - t) \cdot 1 + t \cdot H x)`
({forward}`TauCeti.internalEnergy_map_smul_add_smul_gradient`), by the change of variables of
{name}`TauCeti.lintegral_comp_rnDeriv_map_smul_add_smul_gradient`. At $`t = 1`, the gradient
collapses the degenerate set $`\{\det(H(x)) = 0\}` to a null set, which carries the singular part of
$`(\nabla F)_+ \mu` ({name}`TauCeti.singularPart_map_gradient_apply_univ`), and
$`\mathcal{U}((\nabla F)_+ \mu)` is the integral over $`D` of $`J_1 U(r / J_1)`, or of
$`U'(\infty) r` where $`J_1 = 0` ({forward}`TauCeti.internalEnergy_map_gradient`).

Pointwise, $`J_t U(r / J_t) = r \varphi(J_t^{1/n} r^{-1/n})` with $`\varphi(s) = s^n U(s^{-n})`. By
Minkowski's determinant inequality $`t \mapsto J_t^{1/n}` is concave
({name (scope := "TauCeti.Analysis.Matrix.MinkowskiDeterminant")}`LinearMap.concaveOn_det_rpow`),
and a convex nonincreasing function of a concave function is convex. When $`J_1 = 0`, the value
$`U'(\infty) r` at $`t = 1` is the limit of $`r \varphi(s)` as $`s \to 0^+`; it suffices that it
bounds $`r \varphi` from above, which holds because $`U'(\infty)` is the upper limit of $`U(r) / r`
as $`r \to \infty` and $`U(r) / r = \varphi(r^{-1/n})`.

## Main statements

* {forward}`TauCeti.internalEnergy_map_smul_add_smul_gradient`: the internal energy of an
  interpolant at time $`t < 1`, as an integral over the source.
* {forward}`TauCeti.internalEnergy_map_gradient`: the internal energy of the endpoint
  $`(\nabla F)_+ \mu`, as an integral over the source charging the degenerate set at the recession
  constant.
* {forward}`TauCeti.internalEnergy_map_smul_add_smul_gradient_le`: *McCann's displacement convexity*
  of the internal energy, when neither endpoint energy is $`\bot`.
* {forward}`TauCeti.WassersteinSpace.exists_isGeodesicSegment_convexAlong_internalEnergy`: for laws
  of finite second moment, the first absolutely continuous, and neither of internal energy $`\bot`,
  the internal energy is convex along a geodesic of the quadratic Wasserstein space joining them,
  the displacement interpolation of the Brenier map.

## References

* R. J. McCann, _A convexity principle for interacting gases_, Adv. Math. 128 (1997), 153–179,
  Theorem 2.2.
* C. Villani, _Topics in Optimal Transportation_, Graduate Studies in Mathematics 58, American
  Mathematical Society, 2003, Theorem 5.15.
* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, Proposition 9.3.9.
-/

public section

open MeasureTheory Measure Set Filter Module
open scoped ENNReal Topology Gradient

namespace TauCeti

section

variable {X : Type*} [MeasurableSpace X] (ρ : Measure X) {U : ℝ → ℝ}

/-- For a Jacobian $`J \ge 0` almost everywhere on a measurable {lean}`D`, the change of variables
integrand $`J \cdot \Phi(r / J)` with $`\Phi(a) = \operatorname{ofReal}(\varepsilon U(a))`
integrates to the integral of $`\operatorname{ofReal}(\varepsilon J U(r / J))` on {lean}`D`. -/
private theorem setLIntegral_ofReal_mul_ofReal_eq_lintegral_ofReal_indicator {D : Set X}
    (hD : MeasurableSet D) {J : X → ℝ} (hJ : ∀ᵐ x ∂ρ, x ∈ D → 0 ≤ J x) (r : X → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ x in D, ENNReal.ofReal (J x) * ENNReal.ofReal (ε * U (r x / ENNReal.ofReal (J x)).toReal)
        ∂ρ =
      ∫⁻ x, ENNReal.ofReal (ε * D.indicator (fun x => J x * U ((r x).toReal / J x)) x) ∂ρ := by
  rw [← lintegral_indicator hD]
  refine lintegral_congr_ae (hJ.mono fun x hx => ?_)
  dsimp only
  by_cases hxD : x ∈ D
  · rw [indicator_of_mem hxD, indicator_of_mem hxD, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hx hxD), ← ENNReal.ofReal_mul (hx hxD), mul_left_comm]
  · rw [indicator_of_notMem hxD, indicator_of_notMem hxD, mul_zero, ENNReal.ofReal_zero]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [ρ.IsAddHaarMeasure] {f : E → EReal}
  {U : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The degenerate set {lean}`S ∩ {x | (H' x).det = 0}` of a measurable {lean}`H'` on a measurable
{lean}`S` is measurable. -/
private theorem measurableSet_inter_setOf_det_eq_zero {S : Set E} (hSm : MeasurableSet S)
    {H' : E → E →L[ℝ] E} (hH'm : Measurable H') : MeasurableSet (S ∩ {x | (H' x).det = 0}) :=
  hSm.inter (measurableSet_eq_fun (ContinuousLinearMap.continuous_det.measurable.comp hH'm)
    measurable_const)

omit [BorelSpace E] in
/-- If $`\mu \ll \rho` gives no mass to the degenerate set {lean}`{x | (H x).det = 0}`, and
{lean}`H` agrees on a measurable {lean}`S` with a measurable {lean}`H'`, then the density of
{lean}`μ` vanishes almost everywhere on {lean}`S ∩ {x | (H' x).det = 0}`. -/
private theorem ae_rnDeriv_eq_zero_of_measure_setOf_det_eq_zero {S : Set E}
    (hSm : MeasurableSet S) {H H' : E → E →L[ℝ] E} (hH'm : Measurable H')
    (hHS : ∀ x ∈ S, H x = H' x) {μ : Measure E} [μ.HaveLebesgueDecomposition ρ] (hμ : μ ≪ ρ)
    (h0 : μ {x | (H x).det = 0} = 0) :
    ∀ᵐ x ∂ρ, x ∈ S → (H' x).det = 0 → μ.rnDeriv ρ x = 0 := by
  have h := measure_mono_null (s := S ∩ {x | (H' x).det = 0})
    (fun x hx => by simpa [hHS x hx.1] using hx.2) h0
  rw [← setLIntegral_rnDeriv hμ, setLIntegral_eq_zero_iff
    (measurableSet_inter_setOf_det_eq_zero hSm hH'm) (measurable_rnDeriv _ _)] at h
  filter_upwards [h] with x hx hxS hx0
  exact hx ⟨hxS, hx0⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [ρ.IsAddHaarMeasure] in
/-- The integrand of {forward}`internalEnergy_map_gradient` is almost everywhere strongly measurable
when $`r \ge 0` and $`U (\max \cdot 0)` are measurable, if {lean}`D` is, up to a null set, a
measurable set {lean}`S` on which {lean}`H` agrees with a measurable {lean}`H'` and has nonnegative
determinant. -/
private theorem aestronglyMeasurable_indicator_ite_det_eq_zero {D S : Set E}
    (hSm : MeasurableSet S) (hDS : D =ᵐ[ρ] S) {H H' : E → E →L[ℝ] E} (hH'm : Measurable H')
    (hHS : ∀ x ∈ S, H x = H' x) (hdet : ∀ x ∈ S, 0 ≤ (H x).det)
    (hUm : Measurable fun s : ℝ => U (max s 0)) {r : E → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (L : ℝ) :
    AEStronglyMeasurable (D.indicator fun x =>
      if (H x).det = 0 then L * r x else (H x).det * U (r x / (H x).det)) ρ := by
  have hdet' : Measurable fun x => (H' x).det :=
    ContinuousLinearMap.continuous_det.measurable.comp hH'm
  have hV : Measurable fun x => if (H' x).det = 0 then L * r x
      else (H' x).det * U (max (r x / (H' x).det) 0) :=
    Measurable.ite (measurableSet_eq_fun hdet' measurable_const) (measurable_const.mul hr)
      (hdet'.mul (hUm.comp (hr.div hdet')))
  -- Off a null set, `H` agrees with the measurable `H'`.
  refine (hV.indicator hSm).aestronglyMeasurable.congr ?_
  filter_upwards [hDS.mem_iff] with x hx
  by_cases hxS : x ∈ S
  · simp [indicator_of_mem hxS, indicator_of_mem (hx.2 hxS), hHS x hxS,
      max_eq_left (div_nonneg (hr0 x) (hHS x hxS ▸ hdet x hxS))]
  · simp [indicator_of_notMem hxS, indicator_of_notMem (mt hx.1 hxS)]

/-- *The internal energy along the interpolation of a convex gradient.* Let {lean}`f : E → EReal` be
convex (convex real epigraph, never $`\bot`), with real representative $`F` and $`D` the interior of
its effective domain, and let $`H x` be, for almost every $`x \in D`, a first-order expansion of the
subdifferential of {lean}`f` at $`x` (the Alexandrov Hessian). Let {lean}`μ` be a measure,
absolutely continuous with respect to an additive Haar measure {lean}`ρ` and carried by $`D`, and
let {lean}`U 0 = 0`. For $`0 \le t < 1`, the internal energy of the interpolant
$`\mu_t = (T_t)_+ \mu`, $`T_t x = (1 - t) \cdot x + t \cdot \nabla F x`, is the potential energy
against {lean}`ρ` of $`x \mapsto J_t x \cdot U(d\mu/d\rho(x) / J_t x)` on $`D`, where
$`J_t x = \det ((1 - t) \cdot 1 + t \cdot H x)`. -/
theorem internalEnergy_map_smul_add_smul_gradient (hU0 : U 0 = 0)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) {H : E → E →L[ℝ] E}
    (hH : ∀ᵐ x ∂ρ, x ∈ interior {x | f x ≠ ⊤} → ∃ y, (fun p : E × E => p.2 - y - H x (p.1 - x))
      =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x)
    {μ : Measure E} (hμ : μ ≪ ρ) (hμD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤})
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    internalEnergy U ρ (μ.map fun x => (1 - t) • x + t • (∇ fun x' => (f x').toReal) x) =
      potentialEnergy ((interior {x | f x ≠ ⊤}).indicator fun x =>
        ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det *
          U ((μ.rnDeriv ρ x).toReal / ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det)) ρ := by
  set D := interior {x | f x ≠ ⊤}
  obtain ⟨S, -, -, hDS, hS, -⟩ :=
    exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient ρ hf hbot hH
  -- The Jacobian is nonnegative almost everywhere on `D`.
  have hJ : ∀ᵐ x ∂ρ, x ∈ D → 0 ≤ ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det := by
    filter_upwards [hDS.mem_iff] with x hx hxD
    exact ((hS x (hx.1 hxD)).2.1.det_one_sub_smul_id_add_smul_pos ht₀ ht₁).le
  have hlint (ε : ℝ) :
      ∫⁻ y, ENNReal.ofReal (ε * U ((μ.map fun x => (1 - t) • x +
        t • (∇ fun x' => (f x').toReal) x).rnDeriv ρ y).toReal) ∂ρ =
      ∫⁻ x, ENNReal.ofReal (ε * D.indicator (fun x =>
        ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det *
          U ((μ.rnDeriv ρ x).toReal / ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det)) x)
        ∂ρ := by
    rw [lintegral_comp_rnDeriv_map_smul_add_smul_gradient ρ hf hbot hH hμ hμD ht₀ ht₁
      (Φ := fun a => ENNReal.ofReal (ε * U a.toReal)) (by simp [hU0])]
    exact setLIntegral_ofReal_mul_ofReal_eq_lintegral_ofReal_indicator ρ measurableSet_interior hJ
      _ ε
  have hpos := hlint 1
  have hneg := hlint (-1)
  simp only [one_mul, neg_one_mul] at hpos hneg
  rw [internalEnergy_of_absolutelyContinuous
    (map_smul_add_smul_gradient_absolutelyContinuous ρ hf hbot hμ hμD ht₀ ht₁)]
  exact potentialEnergy_eq_of_lintegral_eq hpos hneg

/-- *The internal energy of the endpoint of the interpolation.* Under the hypotheses of
{name}`internalEnergy_map_smul_add_smul_gradient`, with {lean}`μ` σ-finite, let {lean}`L` be the
recession constant of {lean}`U`, or any real number if {lean}`μ` gives no mass to the degenerate set
{lean}`{x | (H x).det = 0}`. Then the internal energy of $`(\nabla F)_+ \mu` is the potential energy
against {lean}`ρ` of the function equal on $`D` to $`\det(H(x)) \cdot U(d\mu/d\rho(x) / \det(H(x)))`
where $`\det(H(x)) \ne 0`, and to $`L \cdot d\mu/d\rho(x)` where $`\det(H(x)) = 0`. The degenerate
set carries the singular part of $`(\nabla F)_+ \mu` ({name}`singularPart_map_gradient_apply_univ`),
which the internal energy charges at the recession constant. -/
theorem internalEnergy_map_gradient (hU0 : U 0 = 0) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) {H : E → E →L[ℝ] E}
    (hH : ∀ᵐ x ∂ρ, x ∈ interior {x | f x ≠ ⊤} → ∃ y, (fun p : E × E => p.2 - y - H x (p.1 - x))
      =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x)
    {μ : Measure E} [SigmaFinite μ] (hμ : μ ≪ ρ)
    (hμD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤}) {L : ℝ}
    (hL : recessionConstant U = L ∨ μ {x | (H x).det = 0} = 0) :
    internalEnergy U ρ (μ.map (∇ fun x' => (f x').toReal)) =
      potentialEnergy ((interior {x | f x ≠ ⊤}).indicator fun x =>
        if (H x).det = 0 then L * (μ.rnDeriv ρ x).toReal
        else (H x).det * U ((μ.rnDeriv ρ x).toReal / (H x).det)) ρ := by
  set D := interior {x | f x ≠ ⊤}
  set G := ∇ fun x' => (f x').toReal
  obtain ⟨S, hSm, hSD, hDS, hS, H', hH'm, hHS⟩ :=
    exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient ρ hf hbot hH
  set Z₀ := S ∩ {x | (H' x).det = 0}
  have hZ₀m : MeasurableSet Z₀ := measurableSet_inter_setOf_det_eq_zero hSm hH'm
  -- The degenerate set is `Z₀` up to a `μ`-null set, and it carries the singular part.
  have hμS : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [hμ.ae_le hDS.mem_iff, hμD] with x hx hxD
    exact hx.1 hxD
  have hZ₀ : μ {x | (H x).det = 0} = μ Z₀ :=
    measure_congr (eventuallyEqSet_iff.2 (hμS.mono fun x hx => by simp [Z₀, hx, hHS x hx]))
  have hσ := singularPart_map_gradient_apply_univ ρ hf hbot hH hμ hμD
  rw [hZ₀] at hσ hL
  -- The singular contribution `(± U'(∞)) μˢ(E)` is the integral of `(± L) dμ/dρ` over `Z₀`.
  have hsing (ε : ℝ) : (ε * recessionConstant U).toENNReal * (μ.map G).singularPart ρ univ =
      ∫⁻ x in Z₀, ENNReal.ofReal (ε * (L * (μ.rnDeriv ρ x).toReal)) ∂ρ := by
    rw [hσ]
    exact Measure.toENNReal_mul_measure_eq_setLIntegral_ofReal_mul_rnDeriv hμ hZ₀m hL ε
  -- The absolutely continuous part, by the change of variables along the gradient.
  have hac (ε : ℝ) : ∫⁻ y, ENNReal.ofReal (ε * U ((μ.map G).rnDeriv ρ y).toReal) ∂ρ =
      ∫⁻ x, ENNReal.ofReal (ε * D.indicator (fun x =>
        (H x).det * U ((μ.rnDeriv ρ x).toReal / (H x).det)) x) ∂ρ := by
    rw [lintegral_comp_rnDeriv_map_gradient ρ hf hbot hH hμ hμD
      (Φ := fun a => ENNReal.ofReal (ε * U a.toReal)) (by simp [hU0])]
    exact setLIntegral_ofReal_mul_ofReal_eq_lintegral_ofReal_indicator ρ measurableSet_interior
      (hDS.mem_iff.mono fun x hx hxD => ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2
        (hS x (hx.1 hxD)).2.1).det_nonneg) _ ε
  -- Both parts together give the claimed potential.
  have hsum (ε : ℝ) : ∫⁻ y, ENNReal.ofReal (ε * U ((μ.map G).rnDeriv ρ y).toReal) ∂ρ +
      (ε * recessionConstant U).toENNReal * (μ.map G).singularPart ρ univ =
      ∫⁻ x, ENNReal.ofReal (ε * D.indicator (fun x =>
        if (H x).det = 0 then L * (μ.rnDeriv ρ x).toReal
        else (H x).det * U ((μ.rnDeriv ρ x).toReal / (H x).det)) x) ∂ρ := by
    have hm : Measurable fun x => ENNReal.ofReal (ε * (L * (μ.rnDeriv ρ x).toReal)) := by
      fun_prop
    rw [hac, hsing, ← lintegral_indicator hZ₀m, ← lintegral_add_right _ (hm.indicator hZ₀m)]
    refine lintegral_congr_ae (hDS.mem_iff.mono fun x hx => ?_)
    dsimp only
    by_cases hxD : x ∈ D
    · have hxS := hx.1 hxD
      rw [indicator_of_mem hxD, indicator_of_mem hxD]
      by_cases h0 : (H x).det = 0
      · have hxZ : x ∈ Z₀ := ⟨hxS, by simpa [hHS x hxS] using h0⟩
        simp [h0, indicator_of_mem hxZ]
      · have hxZ : x ∉ Z₀ := fun hxZ => h0 (by simpa [hHS x hxS] using hxZ.2)
        simp [h0, indicator_of_notMem hxZ]
    · have hxZ : x ∉ Z₀ := fun hxZ => hxD (hSD hxZ.1)
      simp [indicator_of_notMem hxD, indicator_of_notMem hxZ]
  refine internalEnergy_eq_potentialEnergy_of_lintegral_eq ?_ ?_
  · simpa only [EReal.coe_one, one_mul] using hsum 1
  · simpa only [EReal.coe_neg, EReal.coe_one, neg_one_mul] using hsum (-1)

/-- McCann's displacement convexity of internal energies, for the endpoint formula of
{name}`internalEnergy_map_gradient` with a real {lean}`L`: the energy of the endpoint is the
potential energy of the potential with $`L \cdot d\mu/d\rho` on the degenerate set
{lean}`{x | (H x).det = 0}`. -/
private theorem internalEnergy_map_smul_add_smul_gradient_le_of_hessian [Nontrivial E]
    (hU0 : U 0 = 0)
    (hc : ConvexOn ℝ (Ioi 0) fun s : ℝ => s ^ finrank ℝ E * U (s ^ finrank ℝ E)⁻¹)
    (ha : AntitoneOn (fun s : ℝ => s ^ finrank ℝ E * U (s ^ finrank ℝ E)⁻¹) (Ioi 0))
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) {H : E → E →L[ℝ] E}
    (hH : ∀ᵐ x ∂ρ, x ∈ interior {x | f x ≠ ⊤} → ∃ y, (fun p : E × E => p.2 - y - H x (p.1 - x))
      =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x)
    {L : ℝ} {μ : Measure E}
    [SigmaFinite μ] (hμ : μ ≪ ρ) (hμD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤})
    (hL : recessionConstant U = L ∨ μ {x | (H x).det = 0} = 0)
    (h₀ : internalEnergy U ρ μ ≠ ⊥)
    (h₁ : internalEnergy U ρ (μ.map (∇ fun x' => (f x').toReal)) ≠ ⊥) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    internalEnergy U ρ (μ.map fun x => (1 - t) • x + t • (∇ fun x' => (f x').toReal) x) ≤
      ((1 - t : ℝ) : EReal) * internalEnergy U ρ μ +
        (t : EReal) * internalEnergy U ρ (μ.map (∇ fun x' => (f x').toReal)) := by
  set D := interior {x | f x ≠ ⊤}
  set G := ∇ fun x' => (f x').toReal
  obtain ⟨S, hSm, hSD, hDS, hS, H', hH'm, hHS⟩ :=
    exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient ρ hf hbot hH
  have hE₀ := internalEnergy_map_smul_add_smul_gradient ρ hU0 hf hbot hH hμ hμD le_rfl one_pos
  simp only [sub_zero, one_smul, zero_smul, add_zero, Measure.map_id', ContinuousLinearMap.det,
    ContinuousLinearMap.coe_id, LinearMap.det_id, div_one, one_mul] at hE₀
  rw [internalEnergy_map_smul_add_smul_gradient ρ hU0 hf hbot hH hμ hμD ht₀.le ht₁, hE₀,
    internalEnergy_map_gradient ρ hU0 hf hbot hH hμ hμD hL]
  rw [hE₀] at h₀
  rw [internalEnergy_map_gradient ρ hU0 hf hbot hH hμ hμD hL] at h₁
  have hUm := measurable_apply_max_of_convexOn finrank_pos.ne' hc
  have hr : Measurable fun x => (μ.rnDeriv ρ x).toReal := (measurable_rnDeriv _ _).ennreal_toReal
  have hV₀ : Measurable fun x => U (μ.rnDeriv ρ x).toReal := by
    convert hUm.comp hr using 2 with x
    simp
  -- When the degenerate set is `μ`-null, the density vanishes almost everywhere on it.
  have hr0' : ∀ᵐ x ∂ρ, x ∈ S → (H' x).det = 0 → recessionConstant U ≠ L →
      μ.rnDeriv ρ x = 0 := by
    rcases hL with h | h
    · exact ae_of_all _ fun x _ _ hne => (hne h).elim
    · filter_upwards [ae_rnDeriv_eq_zero_of_measure_setOf_det_eq_zero ρ hSm hH'm hHS hμ h]
        with x hx hxS hx0 _
      exact hx hxS hx0
  refine potentialEnergy_le_mul_add_mul (hV₀.indicator measurableSet_interior).aestronglyMeasurable
    (aestronglyMeasurable_indicator_ite_det_eq_zero ρ hSm hDS hH'm hHS
      (fun x hx => ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 (hS x hx).2.1).det_nonneg)
      hUm hr (fun _ => ENNReal.toReal_nonneg) L) h₀ h₁ ⟨ht₀.le, ht₁.le⟩ ?_
  -- The pointwise inequality, from Minkowski's determinant inequality.
  filter_upwards [hDS.mem_iff, hr0'] with x hxS hr0x
  by_cases hxD : x ∈ D
  swap
  · rw [indicator_of_notMem hxD, indicator_of_notMem hxD, indicator_of_notMem hxD]
    simp
  have hxS' := hxS.1 hxD
  rw [indicator_of_mem hxD, indicator_of_mem hxD, indicator_of_mem hxD]
  refine (hS x hxS').2.1.det_mul_apply_div_det_le hU0 hc ha ENNReal.toReal_nonneg ht₀.le ht₁
    fun h0 hr s hs => ?_
  -- The bound `φ ≤ L` is needed only where the density is positive and `det (H x) = 0`.
  by_cases hrec : recessionConstant U = L
  · exact EReal.coe_le_coe_iff.1
      (hrec ▸ pow_mul_apply_inv_pow_le_recessionConstant finrank_pos.ne' ha hs)
  · rw [hHS x hxS'] at h0
    simp [hr0x hxS' h0 hrec] at hr

omit [FiniteDimensional ℝ E] [BorelSpace E] [ρ.IsAddHaarMeasure] in
/-- In a subsingleton space every map is the identity, so the interpolation is trivial and the
convexity inequality is that of a single energy. -/
private theorem internalEnergy_map_smul_add_smul_le_of_subsingleton [Subsingleton E]
    (μ : Measure E) (G : E → E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    internalEnergy U ρ (μ.map fun x => (1 - t) • x + t • G x) ≤
      ((1 - t : ℝ) : EReal) * internalEnergy U ρ μ +
        (t : EReal) * internalEnergy U ρ (μ.map G) := by
  have hid : ∀ g : E → E, g = id := fun g => funext fun x => Subsingleton.elim _ _
  rw [hid (fun x => (1 - t) • x + t • G x), hid G, Measure.map_id]
  refine le_of_eq ?_
  rw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.2 (sub_nonneg.2 ht.2))
    (EReal.coe_nonneg.2 ht.1), ← EReal.coe_add, sub_add_cancel, EReal.coe_one, one_mul]

/-- *McCann's displacement convexity of internal energies.* Let {lean}`E` be a real inner product
space of finite dimension $`n` with an additive Haar measure {lean}`ρ`, and let
$`U : \mathbb{R} \to \mathbb{R}` satisfy {lean}`U 0 = 0` and McCann's condition:
$`s \mapsto s^n U(s^{-n})` is convex and nonincreasing on $`(0, \infty)`. Let {lean}`f : E → EReal`
be convex (convex real epigraph, never $`\bot`), with real representative $`F`, and let {lean}`μ` be
a σ-finite measure, absolutely continuous with respect to {lean}`ρ` and carried by the interior of
the effective domain of {lean}`f`. Then the internal energy is convex along the interpolation
$`\mu_t = (T_t)_+ \mu`, $`T_t x = (1 - t) \cdot x + t \cdot \nabla F x`:
$`\mathcal{U}(\mu_t) \le (1 - t) \mathcal{U}(\mu) + t \mathcal{U}((\nabla F)_+ \mu)` for
$`t \in [0, 1]`, provided neither endpoint has energy $`\bot`. The endpoint $`(\nabla F)_+ \mu` need
not be absolutely continuous; its singular part is charged at the recession constant $`U'(\infty)`.
-/
theorem internalEnergy_map_smul_add_smul_gradient_le (hU0 : U 0 = 0)
    (hc : ConvexOn ℝ (Ioi 0) fun s : ℝ => s ^ finrank ℝ E * U (s ^ finrank ℝ E)⁻¹)
    (ha : AntitoneOn (fun s : ℝ => s ^ finrank ℝ E * U (s ^ finrank ℝ E)⁻¹) (Ioi 0))
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) {μ : Measure E}
    [SigmaFinite μ] (hμ : μ ≪ ρ) (hμD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤})
    (h₀ : internalEnergy U ρ μ ≠ ⊥)
    (h₁ : internalEnergy U ρ (μ.map (∇ fun x' => (f x').toReal)) ≠ ⊥) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    internalEnergy U ρ (μ.map fun x => (1 - t) • x + t • (∇ fun x' => (f x').toReal) x) ≤
      ((1 - t : ℝ) : EReal) * internalEnergy U ρ μ +
        (t : EReal) * internalEnergy U ρ (μ.map (∇ fun x' => (f x').toReal)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact internalEnergy_map_smul_add_smul_le_of_subsingleton ρ μ _ ht
  set D := interior {x | f x ≠ ⊤}
  set G := ∇ fun x' => (f x').toReal
  -- After the trivial endpoints `t = 0, 1` and the case where the endpoint has energy `⊤`, all
  -- three energies are potential energies against `ρ` of explicit functions on `D`
  -- (`internalEnergy_map_smul_add_smul_gradient`, `internalEnergy_map_gradient`), and the claim
  -- follows by integrating McCann's pointwise inequality
  -- (`ContinuousLinearMap.IsPositive.det_mul_apply_div_det_le`).
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp [Measure.map_id']
  rcases ht.2.eq_or_lt with rfl | ht₁
  · simp
  obtain ⟨H, hH₀, -⟩ := exists_mongeAmpereMeasure_eq_singularPart_add_withDensity ρ hf hbot
  have hH : ∀ᵐ x ∂ρ, x ∈ D → ∃ y, (fun p : E × E => p.2 - y - H x (p.1 - x))
      =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x := by
    filter_upwards [hH₀] with x hx hxD
    exact ⟨_, (hx (interior_subset hxD)).2⟩
  -- If the recession constant is `⊤` and the degenerate set has positive mass, the endpoint has
  -- energy `⊤`.
  by_cases hA : recessionConstant U = ⊤ ∧ μ {x | (H x).det = 0} ≠ 0
  · have hσ : (μ.map G).singularPart ρ ≠ 0 := fun h => hA.2 (by
      rw [← singularPart_map_gradient_apply_univ ρ hf hbot hH hμ hμD, h, FunLike.coe_zero,
        Pi.zero_apply])
    rw [internalEnergy_eq_top_of_recessionConstant_eq_top hA.1 hσ,
      EReal.coe_mul_add_coe_mul_eq_top (sub_pos.2 ht₁) ht₀ h₀ top_ne_bot (.inr rfl)]
    exact le_top
  -- Otherwise the endpoint is described by `internalEnergy_map_gradient` with a real `L`.
  refine internalEnergy_map_smul_add_smul_gradient_le_of_hessian ρ hU0 hc ha hf hbot hH hμ hμD
    (L := (recessionConstant U).toReal) ?_ h₀ h₁ ht₀ ht₁
  by_cases htop : recessionConstant U = ⊤
  · exact .inr (not_not.1 fun h => hA ⟨htop, h⟩)
  · exact .inl (EReal.coe_toReal htop
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
        (pow_mul_apply_inv_pow_le_recessionConstant (finrank_pos.ne') ha one_pos))).symm

/-- *McCann's displacement convexity in the quadratic Wasserstein space.* Let {lean}`E` be a real
inner product space of finite dimension $`n` with an additive Haar measure {lean}`ρ`, and let
{lean}`U` satisfy {lean}`U 0 = 0` and McCann's condition: $`s \mapsto s^n U(s^{-n})` is convex and
nonincreasing on $`(0, \infty)`. For laws $`\mu, \nu` of finite second moment with $`\mu \ll \rho`,
the internal energy is convex along McCann's displacement interpolation, a geodesic of $`P_2(E)`
from {lean}`μ` to {lean}`ν`, provided neither endpoint has energy $`\bot`. -/
theorem WassersteinSpace.exists_isGeodesicSegment_convexAlong_internalEnergy (hU0 : U 0 = 0)
    (hc : ConvexOn ℝ (Ioi 0) fun s : ℝ => s ^ finrank ℝ E * U (s ^ finrank ℝ E)⁻¹)
    (ha : AntitoneOn (fun s : ℝ => s ^ finrank ℝ E * U (s ^ finrank ℝ E)⁻¹) (Ioi 0))
    {μ ν : WassersteinSpace 2 E} (hμ : ((μ : ProbabilityMeasure E) : Measure E) ≪ ρ)
    (h₀ : internalEnergy U ρ ((μ : ProbabilityMeasure E) : Measure E) ≠ ⊥)
    (h₁ : internalEnergy U ρ ((ν : ProbabilityMeasure E) : Measure E) ≠ ⊥) :
    ∃ γ : ℝ → WassersteinSpace 2 E, IsGeodesicSegment γ μ ν ∧
      ConvexAlong 0 (fun ξ : WassersteinSpace 2 E =>
        internalEnergy U ρ ((ξ : ProbabilityMeasure E) : Measure E)) γ := by
  -- The Brenier map `∇u` from `μ` to `ν` induces an optimal plan for the squared distance.
  obtain ⟨u, hconv, -, hbot, hdiff, hT, hiff, -⟩ :=
    exists_isKantorovichOptimalTransportMap_gradient hμ
      (transportCost_norm_sub_sq_div_two_ne_top μ ν)
  set G := ∇ fun x => (u x).toReal
  have hopt := (isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 (isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
      ((hiff (graphPlan G ((μ : ProbabilityMeasure E) : Measure E))).2 rfl))
  obtain ⟨γ, hγ, hγlaw⟩ := WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul hopt.1 hopt.2
  refine ⟨γ, hγ, hγ.convexAlong_iff.2 fun t ht => ?_⟩
  have hν : ((ν : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map G :=
    hT.toHasLaw.map_eq.symm
  have hμD : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), x ∈ interior {x | u x ≠ ⊤} :=
    hdiff.mono fun x hx => mem_interior_iff_mem_nhds.2 hx.1
  have hG : Measurable fun x => (x, G x) := measurable_id'.prodMk (measurable_gradient _)
  rw [hγlaw t ht, graphPlan_def, Measure.map_map (by fun_prop) hG]
  simpa [hν, Function.comp_def] using internalEnergy_map_smul_add_smul_gradient_le ρ hU0 hc ha
    hconv hbot hμ hμD h₀ (hν ▸ h₁) ht

end TauCeti
