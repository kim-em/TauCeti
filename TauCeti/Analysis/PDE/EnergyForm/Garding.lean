/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import scripts.DocRoles

set_option doc.verso true

/-!
# Gårding's inequality and coercivity lower bounds for the $`H^1` energy form

This file proves *Gårding's inequality* $`a(u, u) \ge \alpha\|u\|^2_{H^1} - \beta\|u\|^2_{L^2}` and
the diagonal lower bounds used to establish coercivity of the divergence-form energy form
{name}`TauCeti.PDE.energyFormH1` from {module}`TauCeti.Analysis.PDE.EnergyForm.Sobolev` on
$`H^1(\Omega)` and $`H^1_0(\Omega)` under suitable hypotheses.

## Gårding, and what coercivity needs

The pointwise Gårding bound absorbs the drift by Young's inequality, paying for it out of half
of the ellipticity floor, and integrating it gives

$`a(u, u) \ge (\lambda/2)\|\nabla u\|^2_{L^2} - (\beta^2/2\lambda)\|u\|^2_{L^2}`

for every $`u \in H^1(\Omega)`, with $`\lambda` the lower ellipticity constant, $`\beta` a bound for
the drift and $`c \ge 0` ({forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self`).
This is _not yet_ coercivity, and under the hypotheses assumed here the negative $`L^2` term cannot
be dropped: $`c \ge 0` allows $`c = 0`, and then on a domain of finite measure a nonzero constant
lies in $`H^1(\Omega)` with zero gradient, so no lower bound by a positive multiple of
$`\|u\|^2_{H^1}` holds. It is the weakness of $`c \ge 0` that is responsible, not $`H^1(\Omega)`
itself: a mass coefficient bounded below by a constant $`\delta` satisfying
$`\beta^2 < 4\lambda\delta` controls constants too. A positive Young parameter $`\varepsilon`
between $`\beta^2/(4\delta)` and $`\lambda` makes both coefficients in
{forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`
positive, giving coercivity on all of $`H^1(\Omega)` with explicit constant
$`\min(\lambda - \varepsilon, \delta - \beta^2/(4\varepsilon))`, independently of the domain.

A *Poincaré inequality* $`\|u\|_{L^2} \le P\|\nabla u\|_{L^2}` closes the gap, and
{name}`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab` supplies one on $`H^1_0(\Omega)`
for a domain trapped in a slab (instantiated in
{module -checked}`TauCeti.Analysis.PDE.EnergyForm.Poincare`). The resulting bound

$`a(u, u) \ge (\lambda^2 - \beta^2P^2)/(2\lambda(P^2 + 1)) \cdot \|u\|^2_{H^1}`

holds outright
({forward}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`), and it
_is_ coercivity once its constant is positive, for which
{forward}`TauCeti.PDE.energyFormH1_poincare_constant_pos` supplies the sufficient smallness
condition $`\beta P < \lambda` relating the drift to the ellipticity and the domain; with no drift
there is no smallness condition at all. The condition is what this estimate needs, not a proof that
coercivity fails without it; when coercivity is genuinely unavailable, the Fredholm alternative
({module -checked}`TauCeti.Analysis.PDE.FredholmAlternative`) takes the place of Lax--Milgram.

This file supplies both lower bounds and does not package an {name}`IsCoercive` proof; that
packaging is
{name (scope := "TauCeti.Analysis.PDE.DirichletProblem")}`TauCeti.PDE.isCoercive_energyFormH1L0` in
{module -checked}`TauCeti.Analysis.PDE.DirichletProblem`. No boundary regularity of $`\Omega` is
used anywhere: the Poincaré hypothesis is carried explicitly, and the interior estimates do not see
the boundary.

## Main declarations

* {forward}`TauCeti.PDE.energyFormH1_poincare_constant_pos`: the smallness condition
  $`\beta P < \lambda` under which the Poincaré lower-bound constant is positive.
* {forward}`TauCeti.PDE.mul_norm_gradient_sq_le_energyFormH1_self`:
  $`\lambda\|\nabla u\|^2 \le a(u, u)` if $`b = 0` a.e., and
  {forward}`TauCeti.PDE.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`: the Gårding
  bound
  $`(\lambda - \varepsilon)\|\nabla u\|^2 + (\delta - \beta^2/(4\varepsilon))\|u\|^2 \le a(u, u)`,
  $`\varepsilon > 0`, from a.e. bounds $`\lambda\|\xi\|^2 \le \xi \cdot a \xi`, $`\|b\| \le \beta`,
  $`\delta \le c` ($`0 \le c` in the first); the uniformly elliptic versions follow.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self`: Gårding's inequality on
  $`H^1(\Omega)`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm`: the equivalent form
  with an $`H^1` norm and a negative $`L^2` term.
* {name (scope := "TauCeti.Analysis.PDE.EnergyForm.InverseCoercive")}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`,
  in {module -checked}`TauCeti.Analysis.PDE.EnergyForm.InverseCoercive`: the same form with no sign
  condition on the mass coefficient, only a bound $`\|c\| \le \gamma`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound`: the
  bound retaining an arbitrary mass floor $`\delta` with the half split.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`:
  the mass-floor bound with any positive Young parameter.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound`
  and
  {forward (full := TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter)}`UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter`:
  the $`H^1`-norm lower bounds with constants $`\min(\lambda/2, \delta - \beta^2/(2\lambda))` and
  $`\min(\lambda - \varepsilon, \delta - \beta^2/(4\varepsilon))`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`: the lower
  bound by $`\|u\|^2_{H^1}` obtained from a Poincaré inequality.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift`:
  the lower bound $`\lambda\|\nabla u\|^2_{L^2} \le a(u, u)` when the drift vanishes, and
  {forward}`TauCeti.PDE.UniformlyEllipticOn.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`: the
  corresponding $`H^1`-norm lower bound for any function satisfying a Poincaré inequality.

## References

L. C. Evans, _Partial Differential Equations_, Section 6.2 (energy estimates and Gårding's
inequality); D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, Chapter 8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma P : ℝ}

variable [mu.IsAddHaarMeasure]

/-- The coefficient in
{forward}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare` is positive
under the smallness condition $`\beta P < \lambda` relating the drift bound, the Poincaré constant
and the ellipticity; that is the sufficient condition under which the estimate is coercivity. -/
theorem energyFormH1_poincare_constant_pos (hbeta : 0 ≤ beta) (hP : 0 ≤ P)
    (hsmall : beta * P < lam) :
    0 < (lam ^ 2 - beta ^ 2 * P ^ 2) / (2 * lam * (P ^ 2 + 1)) := by
  have hlam : 0 < lam := (mul_nonneg hbeta hP).trans_lt hsmall
  have hD : 0 < 2 * lam * (P ^ 2 + 1) := by positivity
  refine div_pos ?_ hD
  nlinarith [mul_nonneg hbeta hP]

/-- *The drift-free energy dominates the Dirichlet energy.* If the drift vanishes almost everywhere
on $`\Omega`, the principal coefficient satisfies $`\lambda\|\xi\|^2 \le \xi \cdot a(x) \xi` and the
mass coefficient satisfies $`0 \le c(x)` for almost every $`x \in \Omega`, and the energy density is
essentially bounded, then $`\lambda\|\nabla u\|^2_{L^2} \le a(u, u)` for every $`u \in H^1(\Omega)`.
Only the lower quadratic bound on {lean}`a` enters, with no symmetry; for an inverse-coercive
{lean}`a` it is part of
{name (scope := "TauCeti.Analysis.PDE.Ellipticity.InverseCoercive")}`TauCeti.PDE.IsUniformlyEllipticAE.ae_bounds`.
-/
theorem mul_norm_gradient_sq_le_energyFormH1_self
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hb : b =ᵐ[mu.restrict Omega] 0)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hcoeff0 : MemLp (fun x => energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι) x) (c x)) ⊤ (mu.restrict Omega) :=
    hcoeff.ae_eq (hb.mono fun x hx => by rw [hx])
  have key := integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self
    (μ := mu.restrict Omega) (a := a) (c := c) (U := jetField u) ha hc
    ((integrable_norm_jetField_snd_sq u).const_mul lam)
    (integrable_energyIntegrand_jetField hcoeff0 u u)
  rw [energyFormH1_congr_ae .rfl hb .rfl, ← integral_norm_jetField_snd_sq_eq_norm_gradient_sq u,
    ← integral_const_mul, energyFormH1_def]
  exact key.trans_eq (energyFormIntegral_def _ _ _ _ _ _)

/-- *Gårding's inequality* with a Young parameter $`\varepsilon > 0`, from an essentially bounded
energy density and the bounds $`\lambda\|\xi\|^2 \le \xi \cdot a \xi`, $`\|b\| \le \beta` and
$`\delta \le c` almost everywhere on $`\Omega`. -/
theorem garding_energyFormH1_self_of_mass_lower_bound_with_parameter {delta eps : ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_lower : ∀ᵐ x ∂mu.restrict Omega, delta ≤ c x) (heps : 0 < eps) (u : W1p mu Omega 2) :
    (lam - eps) * ‖W1p.gradient u‖ ^ 2 +
        (delta - beta ^ 2 / (4 * eps)) * ‖W1p.value u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hgrad := integrable_norm_jetField_snd_sq u
  have hval := integrable_jetField_fst_sq u
  have key := garding_energyFormIntegral_self_of_mass_lower_bound_of_bounds_with_parameter
    (mu.restrict Omega) a b c (jetField u) (mu := delta) heps ha hb_bound hc_lower
    ((hgrad.const_mul _).add (hval.const_mul _)) (integrable_energyIntegrand_jetField hcoeff u u)
  rwa [integral_add (hgrad.const_mul _) (hval.const_mul _), integral_const_mul, integral_const_mul,
    integral_norm_jetField_snd_sq_eq_norm_gradient_sq, integral_jetField_fst_sq_eq_norm_value_sq,
    energyFormIntegral_def, ← energyFormH1_def] at key

namespace UniformlyEllipticOn

variable [DecidableEq ι]

/-- Gårding's inequality with a mass floor and any positive Young parameter $`\varepsilon`. The
coefficients $`\lambda - \varepsilon` and $`\delta - \beta^2/(4\varepsilon)` can both be positive
exactly when $`\beta^2 < 4\lambda\delta`. The estimate itself also holds when either coefficient is
nonpositive. -/
theorem garding_energyFormH1_self_of_mass_lower_bound_with_parameter {delta eps : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (heps : 0 < eps) (u : W1p mu Omega 2) :
    (lam - eps) * ‖W1p.gradient u‖ ^ 2 +
        (delta - beta ^ 2 / (4 * eps)) * ‖W1p.value u‖ ^ 2 ≤ energyFormH1 a b c u u :=
  have hmem := ae_restrict_mem Omega.isOpen.measurableSet (μ := mu)
  PDE.garding_energyFormH1_self_of_mass_lower_bound_with_parameter
    (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound)
    (hmem.mono fun _x hx ξ => by
      simpa only [Matrix.toQuadraticForm'_apply] using h.lower_bound hx ξ)
    (hmem.mono hb_bound) (hmem.mono hc_lower) heps u

/-- Gårding's inequality with a lower bound $`\delta` for the mass coefficient. The gradient
coefficient is $`\lambda/2` and the value coefficient is $`\delta - \beta^2/(2\lambda)`. The
estimate holds for arbitrary $`\delta`, including negative lower bounds. -/
theorem garding_energyFormH1_self_of_mass_lower_bound {delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (u : W1p mu Omega 2) :
    lam / 2 * ‖W1p.gradient u‖ ^ 2 +
        (delta - beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  convert h.garding_energyFormH1_self_of_mass_lower_bound_with_parameter ha hb hc
    hb_bound hc_bound hc_lower (half_pos h.pos) u using 1
  ring

/-- *Gårding's inequality on $`H^1(\Omega)`.* For a uniformly elliptic principal coefficient with
lower constant $`\lambda`, a drift bounded by $`\beta` and a nonnegative mass coefficient,

$`(\lambda/2)\|\nabla u\|^2_{L^2} - (\beta^2/2\lambda)\|u\|^2_{L^2} \le a(u, u)`

for every $`u \in H^1(\Omega)`. The drift is absorbed by Young's inequality at the cost of half of
the ellipticity floor, which is where the negative $`L^2` term comes from. Under the stated general
assumption $`c \ge 0`, either a Poincaré inequality or a sufficiently positive mass lower bound is
needed to eliminate that term. -/
theorem garding_energyFormH1_self
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (u : W1p mu Omega 2) :
    lam / 2 * ‖W1p.gradient u‖ ^ 2 - beta ^ 2 / (2 * lam) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  simpa only [sub_eq_add_neg, zero_add, neg_mul] using
    garding_energyFormH1_self_of_mass_lower_bound h ha hb hc hb_bound hc_bound hc_nonneg u

/-- *Gårding's inequality in $`H^1`-norm form.* This is the equivalent restatement

$`(\lambda/2)\|u\|^2_{H^1} - (\lambda/2 + \beta^2/2\lambda)\|u\|^2_{L^2} \le a(u,u)`.
-/
theorem garding_energyFormH1_self_norm
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (u : W1p mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 - (lam / 2 + beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  convert garding_energyFormH1_self h ha hb hc hb_bound hc_bound hc_nonneg u using 1
  ring

/-- A lower bound in the full Sobolev norm with constant
$`\min(\lambda - \varepsilon, \delta - \beta^2/(4\varepsilon))`. Positive coefficients give
coercivity on all of $`H^1(\Omega)`, independently of the domain. -/
theorem min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter {delta eps : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (heps : 0 < eps) (u : W1p mu Omega 2) :
    min (lam - eps) (delta - beta ^ 2 / (4 * eps)) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  refine le_trans ?_ (garding_energyFormH1_self_of_mass_lower_bound_with_parameter h ha hb hc
    hb_bound hc_bound hc_lower heps u)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- A lower bound for the energy form in the full $`H^1` norm, with constant
$`\min(\lambda/2, \delta - \beta^2/(2\lambda))`. This gives coercivity on all of $`H^1(\Omega)` when
$`\delta > \beta^2/(2\lambda)`, without a Poincaré inequality or a boundary condition. -/
theorem min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound {delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (u : W1p mu Omega 2) :
    min (lam / 2) (delta - beta ^ 2 / (2 * lam)) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hgrad : lam - lam / 2 = lam / 2 := by ring
  have hden : 4 * (lam / 2) = 2 * lam := by ring
  simpa only [hgrad, hden] using
    h.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter ha hb hc
      hb_bound hc_bound hc_lower (half_pos h.pos) u

/-- *An energy-form lower bound from a Poincaré inequality.* If $`u \in H^1(\Omega)` satisfies
$`\|u\|_{L^2} \le P\|\nabla u\|_{L^2}` then

$`(\lambda^2 - \beta^2P^2)/(2\lambda(P^2 + 1)) \cdot \|u\|^2_{H^1} \le a(u, u)`.

The estimate holds for every {lean}`P` for which the Poincaré bound is available; it _is_ coercivity
once its constant is positive, for which {name}`TauCeti.PDE.energyFormH1_poincare_constant_pos`
supplies the sufficient smallness condition $`\beta P < \lambda` relating the drift to the
ellipticity and the domain. The Poincaré hypothesis is carried on the single vector {lean}`u`, so a
caller may supply it from membership in $`W^{1,2}_0(\Omega)`, as the slab and ball corollaries in
{module -checked}`TauCeti.Analysis.PDE.EnergyForm.Poincare` do, or from any other source. -/
theorem mul_norm_sq_le_energyFormH1_self_of_poincare
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    (lam ^ 2 - beta ^ 2 * P ^ 2) / (2 * lam * (P ^ 2 + 1)) * ‖u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  have hlam : 0 < lam := h.pos
  have hAB : 0 ≤ lam / 2 + beta ^ 2 / (2 * lam) := by positivity
  have key := W1p.mul_norm_sq_le_of_gradient_sub_value_bound (P := P) hAB
    (garding_energyFormH1_self h ha hb hc hb_bound hc_bound hc_nonneg u) hu
  convert key using 1
  field_simp

/-- *The drift-free energy dominates the Dirichlet energy.* When the drift vanishes on $`\Omega`
and the mass coefficient is nonnegative, uniform ellipticity integrates to

$`\lambda\|\nabla u\|^2_{L^2} \le a(u, u)`

for every $`u \in H^1(\Omega)`. With no drift there is nothing for Young's inequality to absorb, so
this keeps the full ellipticity constant where {name}`garding_energyFormH1_self` is left with
$`\lambda/2`.
-/
theorem mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hmem := ae_restrict_mem Omega.isOpen.measurableSet (μ := mu)
  rw [energyFormH1_congr_ae .rfl (hmem.mono hb_zero) .rfl]
  exact mul_norm_gradient_sq_le_energyFormH1_self
    (h.memLp_energyIntegrand_zero_drift ha hc hc_bound) .rfl
    (hmem.mono fun x hx xi => by
      simpa [Matrix.toQuadraticForm'_apply] using h.lower_bound hx xi)
    (hmem.mono hc_nonneg) u

/-- *An $`H^1`-norm lower bound with no drift.* When the drift vanishes on $`\Omega` there is no
condition: a Poincaré inequality alone gives

$`\lambda/(P^2 + 1) \cdot \|u\|^2_{H^1} \le a(u, u)`.

This is the case of a divergence-form operator $`-\partial_i(a^{ij} \partial_j u) + c u`. The
constant is the one the ellipticity floor gives directly, without the factor $`2` that Young's
inequality costs when a drift has to be absorbed. -/
theorem div_mul_norm_sq_le_energyFormH1_self_of_zero_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    lam / (P ^ 2 + 1) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have key := mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift h ha hc hb_zero
    hc_bound hc_nonneg u
  simpa using W1p.mul_norm_sq_le_of_gradient_sub_value_bound (P := P) (by simpa using h.pos.le)
    (A := lam) (B := 0) (by simpa using key) hu

end UniformlyEllipticOn

end Domain

end PDE

end TauCeti
