/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.Analytic.ZeroCount
public import TauCeti.Analysis.Contour.Argument.Cycle
public import TauCeti.Analysis.Contour.Argument.Divisor
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Meromorphic.Divisor
import scripts.DocRoles

set_option doc.verso true

/-!
# Rouché's theorem

If $`f` and $`g` are holomorphic on a closed disc and $`\|f - g\| < \|f\| + \|g\|` everywhere on the
bounding circle, then $`f` and $`g` have the same number of zeros inside, counted with multiplicity.
This _symmetric_ hypothesis — Estermann's form of Rouché's theorem — is the one proved here; the
familiar asymmetric hypothesis $`\|f - g\| < \|f\|` implies it, so the classical statement is a
corollary.

The proof is the classical argument-principle one. On the circle the hypothesis forces both
$`f \ne 0` and $`g \ne 0`, so the quotient $`h = g / f` is defined and nonzero there; moreover $`h`
avoids the closed ray $`(-\infty, 0]`, since at a nonpositive real value $`t` of $`h` the hypothesis
would read $`(1 - t)\|f\| < (1 - t)\|f\|`. Avoiding that ray is exactly membership in
{name}`Complex.slitPlane`, where {name}`Complex.log` is holomorphic — so
{forward_lean}`Complex.log ∘ h` is a primitive of $`\operatorname{logDeriv}(h)` at every point of
the circle and $`\oint \operatorname{logDeriv}(h) = 0` by
{name}`circleIntegral.integral_eq_zero_of_hasDerivWithinAt`. Splitting $`\operatorname{logDeriv}(h)`
as $`\operatorname{logDeriv}(g) - \operatorname{logDeriv}(f)` ({name}`logDeriv_div`, valid pointwise
on the circle since neither function vanishes there) turns that into
$`\oint \operatorname{logDeriv}(g) = \oint \operatorname{logDeriv}(f)`, and the argument principle
({name}`TauCeti.Contour.argumentPrinciple_divisor`) converts each side into a sum of zero orders.

It is the passage to the slit plane, rather than to the disc $`\operatorname{ball}(1, 1)`, that buys
the symmetric hypothesis: $`\|h - 1\| < 1` says $`h` lies in a disc that happens to miss the ray,
whereas $`\|1 - h\| < 1 + \|h\|` says precisely that $`h` misses the ray, and nothing more.

Note that the primitive is only ever needed _on the circle_: the lemma consuming it asks for a
{name}`HasDerivWithinAt` there, not on a neighbourhood of the disc. That is what keeps the proof
free of any simply-connectedness or branch-construction machinery — $`h` may well have zeros and
poles inside the disc, and indeed the theorem is about exactly those.

The count is expressed with Mathlib's {name}`analyticOrderNatAt`, summed over the open disc. Care is
needed about infinite order: {name}`analyticOrderNatAt` sends a locally identically-zero function to
$`0`, and such a point is likewise absent from the support of {name}`MeromorphicOn.divisor`, so in
general the divisor support is the set of zeros _of finite order_ rather than the zero set outright.
Under the Rouché hypotheses that distinction is vacuous: the hypothesis forces $`f` to be zero-free
on the circle, and $`\operatorname{closedBall}(c, R)` is convex hence preconnected, so
{name}`MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected` propagates finite order from a
boundary point to the whole disc — neither $`f` nor $`g` vanishes identically near any point of it.

The circle is not essential to the argument, only convenient: the second half of the file replays it
along a closed absolutely continuous curve that is null-homologous in an open set carrying both
functions, weighting each zero by the winding number of the curve about it — and there the functions
may be meromorphic, the preserved quantity becoming zeros minus poles. The homological argument
principle {name}`TauCeti.Contour.argumentPrinciple_nullHomologous` replaces the circle one, and the
vanishing of the slit-plane integral along such a curve is
{name}`AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_zero_of_mem_slitPlane`.

That equality of logarithmic-derivative integrals also has a purely geometric reading, obtained by
running it through {name}`AbsolutelyContinuousOnInterval.windingNumber_comp_eq_integral_logDeriv`:
the two _image_ curves $`f \circ \gamma` and $`g \circ \gamma` wind equally often about the origin.
That is the classical "dog on a leash" form, and it is stronger than the counting statement, needing
only analyticity at each point of the curve — no single ambient open set, no finite $`S`, no
null-homology — because the vanishing of the slit-plane integral already holds there.

That same observation is what makes the count _detect_ zeros rather than merely count them:
{name}`AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff`, from
{module}`TauCeti.Analysis.Analytic.ZeroCount`, says the count vanishes exactly when the function has
no zero in the open disc, so Rouché transfers the _existence_ of a zero from one function to the
other. That transfer, not the numerical equality, is how Rouché is normally used.

## Main results

* {forward}`TauCeti.rouche_symm` — the symmetric (Estermann) form: if
  $`\|f z - g z\| < \|f z\| + \|g z\|` on $`\operatorname{sphere}(c, R)`, then $`f` and $`g` have
  equal zero counts in $`\operatorname{ball}(c, R)`.
* {forward}`TauCeti.rouche` — if $`\|f z - g z\| < \|f z\|` on $`\operatorname{sphere}(c, R)`, then
  $`f` and $`g` have equal zero counts in $`\operatorname{ball}(c, R)`, each counted with
  multiplicity.
* {forward}`TauCeti.rouche_add` — the classical additive phrasing: if $`\|g z\| < \|f z\|` on
  $`\operatorname{sphere}(c, R)`, then $`f` and $`f + g` have equal zero counts in
  $`\operatorname{ball}(c, R)`.
* {forward}`TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero` — the witness those
  transfers need: a function that is zero-free on the bounding circle does not vanish identically
  on the closed disc.
* {forward}`TauCeti.rouche_symm_exists_eq_zero_iff`, {forward}`TauCeti.rouche_exists_eq_zero_iff`,
  {forward}`TauCeti.rouche_add_exists_eq_zero_iff` — under the respective hypotheses, $`f` has a
  zero in $`\operatorname{ball}(c, R)` if and only if the function compared to it does.
* {forward}`TauCeti.rouche_symm_existsUnique_eq_zero_and_deriv_ne_zero_iff`,
  {forward}`TauCeti.rouche_existsUnique_eq_zero_and_deriv_ne_zero_iff`,
  {forward}`TauCeti.rouche_add_existsUnique_eq_zero_and_deriv_ne_zero_iff` — under the respective
  hypotheses, $`f` has a unique zero in $`\operatorname{ball}(c, R)` and a nonvanishing derivative
  there if and only if the function compared to it does.
* {forward}`TauCeti.rouche_symm_nullHomologous` — the homology form, for meromorphic $`f` and $`g`:
  if $`\|f - g\| < \|f\| + \|g\|` along a closed absolutely continuous curve that is null-homologous
  in an open set carrying both functions and avoids their exceptional points, the enclosed zeros
  minus poles agree, counted by multiplicity _and_ by the winding number of the curve about them.
* {forward}`TauCeti.rouche_symm_nullHomologous_of_analyticOnNhd`,
  {forward}`TauCeti.rouche_nullHomologous`, {forward}`TauCeti.rouche_add_nullHomologous` — its
  holomorphic specialization in the same three phrasings as the disc statements.
* {forward}`AbsolutelyContinuousOnInterval.rouche_symm_windingNumber_comp`,
  {forward}`AbsolutelyContinuousOnInterval.rouche_windingNumber_comp`,
  {forward}`AbsolutelyContinuousOnInterval.rouche_add_windingNumber_comp` — the "dog on a leash"
  form, in the same three phrasings: under the symmetric, the classical, respectively the additive
  hypothesis along the curve, the image curves wind equally often about the origin.

## References

* L. Ahlfors, _Complex Analysis_, Ch. 4.
* S. Lang, _Complex Analysis_ (GTM 103), Ch. VI.
-/

public section

open Complex Metric

namespace TauCeti

variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- The symmetric Rouché hypothesis forces {lean}`f` to be zero-free: at a zero of {lean}`f` it
would read {lean}`‖g z‖ < ‖g z‖`. -/
private lemma ne_zero_left {z : ℂ} (h : ‖f z - g z‖ < ‖f z‖ + ‖g z‖) : f z ≠ 0 := by
  intro h0
  rw [h0] at h
  simp only [zero_sub, norm_neg, norm_zero, zero_add] at h
  exact lt_irrefl _ h

/-- The symmetric Rouché hypothesis forces {lean}`g` to be zero-free too: at a zero of {lean}`g` it
would read {lean}`‖f z‖ < ‖f z‖`. -/
private lemma ne_zero_right {z : ℂ} (h : ‖f z - g z‖ < ‖f z‖ + ‖g z‖) : g z ≠ 0 := by
  intro h0
  rw [h0] at h
  simp only [sub_zero, norm_zero, add_zero] at h
  exact lt_irrefl _ h

/-- A holomorphic function has meromorphic order $`0` exactly where it does not vanish. This is the
form the argument principle's circle hypothesis takes. -/
private lemma order_eq_zero (hf : AnalyticOnNhd ℂ f (closedBall c R)) {z : ℂ}
    (hz : z ∈ closedBall c R) (hne : f z ≠ 0) : meromorphicOrderAt f z = 0 := by
  rw [(hf z hz).meromorphicOrderAt_eq, (hf z hz).analyticOrderAt_eq_zero.2 hne]
  rfl

/-- The logarithmic derivative of a function holomorphic and zero-free on a circle is continuous
there, hence circle-integrable. -/
private lemma circleIntegrable_logDeriv (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hne : ∀ z ∈ sphere c R, f z ≠ 0) : CircleIntegrable (logDeriv f) c R := by
  refine ContinuousOn.circleIntegrable hR ?_
  have hsub : sphere c R ⊆ closedBall c R := sphere_subset_closedBall
  have hd : ContinuousOn (deriv f) (sphere c R) := (hf.deriv.continuousOn).mono hsub
  have hc : ContinuousOn f (sphere c R) := (hf.continuousOn).mono hsub
  exact hd.div hc hne

/-- The contour integral of {lean}`logDeriv (g / f)` around the circle vanishes: the hypothesis
confines $`g / f` to the slit plane there, where {name}`Complex.log` supplies a primitive. -/
private lemma circleIntegral_logDeriv_div_eq_zero (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∮ z in C(c, R), logDeriv (fun w => g w / f w) z) = 0 := by
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun w => Complex.log (g w / f w)) hR.le (fun z hz => ?_)
  have hzc : z ∈ closedBall c R := sphere_subset_closedBall hz
  have hlt := hs z hz
  have hfz : f z ≠ 0 := ne_zero_left hlt
  have hslit : g z / f z ∈ slitPlane := div_mem_slitPlane_of_norm_sub_lt_add hlt
  have hf' : HasDerivAt f (deriv f z) z := (hf z hzc).differentiableAt.hasDerivAt
  have hg' : HasDerivAt g (deriv g z) z := (hg z hzc).differentiableAt.hasDerivAt
  have hq : HasDerivAt (fun w => g w / f w)
      ((deriv g z * f z - g z * deriv f z) / f z ^ 2) z := hg'.div hf' hfz
  have hcomp := (Complex.hasDerivAt_log hslit).comp z hq
  have hval : logDeriv (fun w => g w / f w) z
      = (g z / f z)⁻¹ * ((deriv g z * f z - g z * deriv f z) / f z ^ 2) := by
    rw [logDeriv_apply, hq.deriv]
    field_simp
  rw [hval]
  exact hcomp.hasDerivWithinAt

/-- The count produced by the argument principle, in the vocabulary of orders of vanishing: the
finitely supported sum of the divisor equals the cast of the finitely supported sum of
{name}`analyticOrderNatAt` over the open disc. Both sides assign $`0` at a point of infinite order,
so this counts zeros of finite order; the caller supplies the hypotheses that exclude the other
kind. -/
private lemma finsum_divisor_cast {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (closedBall c R)) :
    (∑ᶠ z, ((MeromorphicOn.divisor h (ball c R) z : ℤ) : ℂ))
      = ((∑ᶠ z ∈ ball c R, analyticOrderNatAt h z : ℕ) : ℂ) := by
  classical
  set S := (MeromorphicOn.divisor_ball_support_finite hh.meromorphicOn).toFinset with hS
  have hsub : (S : Set ℂ) ⊆ ball c R := fun z hz =>
    (MeromorphicOn.divisor h (ball c R)).supportWithinDomain
      (by simpa [hS, Set.Finite.mem_toFinset] using hz)
  have h1 : (∑ᶠ z, ((MeromorphicOn.divisor h (ball c R) z : ℤ) : ℂ))
      = ∑ z ∈ S, ((MeromorphicOn.divisor h (ball c R) z : ℤ) : ℂ) := by
    refine finsum_eq_finsetSum_of_support_subset _ (fun z hz => ?_)
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hz
    simpa [hS, Set.Finite.mem_toFinset] using hz
  have h2 : (∑ᶠ z ∈ ball c R, analyticOrderNatAt h z)
      = ∑ z ∈ S, analyticOrderNatAt h z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z hz => ?_) hsub
    obtain ⟨hzb, hzs⟩ := hz
    simp only [Function.mem_support, ne_eq] at hzs
    have hd : MeromorphicOn.divisor h (ball c R) z ≠ 0 := by
      rw [(hh.mono ball_subset_closedBall).meromorphicOn.divisor_eq_analyticOrderNatAt
        (hh _ (ball_subset_closedBall hzb)) hzb]
      exact_mod_cast hzs
    simpa [hS, Set.Finite.mem_toFinset] using hd
  rw [h1, h2]
  push_cast
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have hzb' := hsub (by simpa [hS] using hz)
  rw [(hh.mono ball_subset_closedBall).meromorphicOn.divisor_eq_analyticOrderNatAt
    (hh _ (ball_subset_closedBall hzb')) hzb']
  push_cast
  ring

/-- *Rouché's theorem, symmetric form* (Estermann). If {lean}`f` and {lean}`g` are holomorphic on
the closed disc {lean}`closedBall c R` and $`\|f z - g z\| < \|f z\| + \|g z\|` at every point $`z`
of the bounding circle, then {lean}`f` and {lean}`g` have the same number of zeros in
{lean}`ball c R`, each counted with multiplicity. The hypothesis forces both functions to be
zero-free on the circle, hence of finite order throughout the disc, so every zero is genuinely
counted.

The hypothesis is the strict form of the triangle inequality $`\|f z - g z\| \le \|f z\| + \|g z\|`,
so it says exactly that $`f(z)` and $`g(z)` never point in _opposite_ directions on the circle. It
is symmetric in {lean}`f` and {lean}`g` and strictly weaker than the classical
$`\|f z - g z\| < \|f z\|` of {forward}`TauCeti.rouche`.

The counts are the canonical finitely supported sums {lean}`∑ᶠ z ∈ ball c R, analyticOrderNatAt f z`
and {lean}`∑ᶠ z ∈ ball c R, analyticOrderNatAt g z`; no finiteness witness appears in the statement.
-/
theorem rouche_symm
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z)
      = ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have hnef : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz => ne_zero_left (hs z hz)
  have hneg : ∀ z ∈ sphere c R, g z ≠ 0 := fun z hz => ne_zero_right (hs z hz)
  have hsplit : (∮ z in C(c, R), logDeriv g z) = (∮ z in C(c, R), logDeriv f z) := by
    have heq : Set.EqOn (logDeriv (fun w => g w / f w))
        (fun z => logDeriv g z - logDeriv f z) (sphere c R) := by
      intro z hz
      exact logDeriv_div z (hneg z hz) (hnef z hz)
        (hg z (sphere_subset_closedBall hz)).differentiableAt
        (hf z (sphere_subset_closedBall hz)).differentiableAt
    have h0 := circleIntegral_logDeriv_div_eq_zero hR hf hg hs
    rw [circleIntegral.integral_congr hR.le heq,
      circleIntegral.integral_sub (circleIntegrable_logDeriv hR.le hg hneg)
        (circleIntegrable_logDeriv hR.le hf hnef)] at h0
    linear_combination h0
  rw [TauCeti.Contour.argumentPrinciple_divisor hR.le hg.meromorphicOn
        (fun z hz => order_eq_zero hg (sphere_subset_closedBall hz) (hneg z hz)),
    TauCeti.Contour.argumentPrinciple_divisor hR.le hf.meromorphicOn
        (fun z hz => order_eq_zero hf (sphere_subset_closedBall hz) (hnef z hz))] at hsplit
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsum := mul_left_cancel₀ hpi hsplit
  rw [finsum_divisor_cast hg, finsum_divisor_cast hf] at hsum
  exact_mod_cast hsum.symm

/-- *Rouché's theorem* for a disc, classical form. If {lean}`f` and {lean}`g` are holomorphic on the
closed disc {lean}`closedBall c R` and $`\|f z - g z\| < \|f z\|` at every point $`z` of the
bounding circle, then {lean}`f` and {lean}`g` have the same number of zeros in {lean}`ball c R`,
each counted with multiplicity.

This is the special case of {name}`TauCeti.rouche_symm` obtained by discarding the nonnegative
summand $`\|g z\|` from the symmetric hypothesis. -/
theorem rouche
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z)
      = ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z :=
  rouche_symm hf hg fun z hz => (hs z hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))

/-- *Rouché's theorem*, in the additive phrasing of most textbooks: a holomorphic perturbation
{lean}`g` that is dominated by {lean}`f` on the bounding circle does not change the number of zeros
inside. -/
theorem rouche_add
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z)
      = ∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w => f w + g w) z :=
  rouche hf (hf.add hg) fun z hz => by simpa using hs z hz

/-!
## Detecting zeros

Rouché is usually applied not to compare two counts but to transfer the _existence_ of a zero. The
bridge is {name}`AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff`: the count vanishes
exactly when there is no zero, provided the function is nonzero somewhere on the closed disc. The
Rouché hypothesis supplies that witness on the bounding circle.
-/

/-- A function that is zero-free on the bounding circle of a disc does not vanish identically on the
closed disc — the boundary point $`c + R` witnesses it. The radius may be $`0`, where both discs
degenerate to {lean}`({c} : Set ℂ)`. This is the shape in which
{name}`AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff` wants the Rouché hypothesis, and it
is the same shape every zero-detection argument on a disc needs. -/
theorem exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero (hR : 0 ≤ R)
    (hs : ∀ z ∈ sphere c R, f z ≠ 0) :
    ∃ z ∈ closedBall c R, f z ≠ 0 := by
  have hmem : c + (R : ℂ) ∈ sphere c R := by
    rw [mem_sphere_iff_norm]
    simp [Complex.norm_real, abs_of_nonneg hR]
  exact ⟨_, sphere_subset_closedBall hmem, hs _ hmem⟩

/-- *Rouché's theorem as a zero-detection principle*, symmetric form. Under the hypothesis
$`\|f z - g z\| < \|f z\| + \|g z\|` on the bounding circle, {lean}`f` has a zero in the open disc
if and only if {lean}`g` does. This is how Rouché is normally used: to import a zero of a comparison
function. -/
theorem rouche_symm_exists_eq_zero_iff
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∃ z ∈ ball c R, f z = 0) ↔ ∃ z ∈ ball c R, g z = 0 := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have hnef : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz => ne_zero_left (hs z hz)
  have hneg : ∀ z ∈ sphere c R, g z ≠ 0 := fun z hz => ne_zero_right (hs z hz)
  have hcount := rouche_symm hf hg hs
  have hef := hf.finsum_analyticOrderNatAt_ball_eq_zero_iff
    (exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hR.le hnef)
  have heg := hg.finsum_analyticOrderNatAt_ball_eq_zero_iff
    (exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hR.le hneg)
  constructor
  · rintro ⟨z, hz, h0⟩
    by_contra hcon
    push Not at hcon
    exact hef.1 (hcount.trans (heg.2 hcon)) z hz h0
  · rintro ⟨z, hz, h0⟩
    by_contra hcon
    push Not at hcon
    exact heg.1 (hcount.symm.trans (hef.2 hcon)) z hz h0

/-- *Rouché's theorem as a zero-detection principle*, classical form: under
$`\|f z - g z\| < \|f z\|` on the bounding circle, {lean}`f` has a zero in the open disc if and only
if {lean}`g` does. -/
theorem rouche_exists_eq_zero_iff
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖) :
    (∃ z ∈ ball c R, f z = 0) ↔ ∃ z ∈ ball c R, g z = 0 :=
  rouche_symm_exists_eq_zero_iff hf hg fun z hz =>
    (hs z hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))

/-- *Rouché's theorem as a zero-detection principle*, additive form: a holomorphic perturbation
{lean}`g` dominated by {lean}`f` on the bounding circle neither creates nor destroys zeros inside,
so {lean}`f` has a zero in the open disc if and only if $`f + g` does. This is the phrasing that
reads a zero of a perturbed function off the unperturbed one, the existence counterpart of
{name}`TauCeti.rouche_add`. -/
theorem rouche_add_exists_eq_zero_iff
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖g z‖ < ‖f z‖) :
    (∃ z ∈ ball c R, f z = 0) ↔ ∃ z ∈ ball c R, f z + g z = 0 :=
  rouche_exists_eq_zero_iff hf (hf.add hg) fun z hz => by simpa using hs z hz

/-- *Rouché's theorem for a unique simple zero*, symmetric form. Under
$`\|f z - g z\| < \|f z\| + \|g z\|` on {lean}`sphere c R`, {lean}`f` has a unique zero in
{lean}`ball c R` and a nonvanishing derivative there if and only if {lean}`g` does. Simplicity
cannot be omitted: a double zero splits into two simple zeros under perturbation without changing
the zero count. -/
theorem rouche_symm_existsUnique_eq_zero_and_deriv_ne_zero_iff
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ((∃! z, z ∈ ball c R ∧ f z = 0) ∧ ∀ z ∈ ball c R, f z = 0 → deriv f z ≠ 0) ↔
      (∃! z, z ∈ ball c R ∧ g z = 0) ∧ ∀ z ∈ ball c R, g z = 0 → deriv g z ≠ 0 := by
  rw [← hf.finsum_analyticOrderNatAt_ball_eq_one_iff_deriv_ne_zero,
    ← hg.finsum_analyticOrderNatAt_ball_eq_one_iff_deriv_ne_zero, rouche_symm hf hg hs]

/-- *Rouché's theorem for a unique simple zero*, classical form: under $`\|f z - g z\| < \|f z\|` on
{lean}`sphere c R`, {lean}`f` has a unique zero in {lean}`ball c R` with nonvanishing derivative
there if and only if {lean}`g` does. -/
theorem rouche_existsUnique_eq_zero_and_deriv_ne_zero_iff
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖) :
    ((∃! z, z ∈ ball c R ∧ f z = 0) ∧ ∀ z ∈ ball c R, f z = 0 → deriv f z ≠ 0) ↔
      (∃! z, z ∈ ball c R ∧ g z = 0) ∧ ∀ z ∈ ball c R, g z = 0 → deriv g z ≠ 0 :=
  rouche_symm_existsUnique_eq_zero_and_deriv_ne_zero_iff hf hg fun z hz =>
    (hs z hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))

/-- *Rouché's theorem for a unique simple zero*, additive form: a holomorphic perturbation {lean}`g`
dominated by {lean}`f` on {lean}`sphere c R` preserves the existence of a unique simple zero in
{lean}`ball c R`. -/
theorem rouche_add_existsUnique_eq_zero_and_deriv_ne_zero_iff
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖g z‖ < ‖f z‖) :
    ((∃! z, z ∈ ball c R ∧ f z = 0) ∧ ∀ z ∈ ball c R, f z = 0 → deriv f z ≠ 0) ↔
      (∃! z, z ∈ ball c R ∧ f z + g z = 0) ∧
        ∀ z ∈ ball c R, f z + g z = 0 → deriv (fun w => f w + g w) z ≠ 0 :=
  rouche_existsUnique_eq_zero_and_deriv_ne_zero_iff hf (hf.add hg) fun z hz => by
    simpa using hs z hz

/-!
## Rouché's theorem for a null-homologous cycle

The disc statements above compare the zeros enclosed by a _circle_. The homology forms below replace
the circle by a closed absolutely continuous curve $`\gamma`, null-homologous in an open set $`U`
carrying both functions: they compare the winding-weighted counts
$`\sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord} z` over a finite set $`S` carrying the
exceptional points. That is the form Rouché takes on a domain that is not a disc, and the form in
which the multiplicity of enclosure is visible.

At this generality the functions may be _meromorphic_, exactly as in the argument principle the
proof runs through: the quantity that is preserved is then zeros minus poles, each counted with
multiplicity and with winding number. {forward}`TauCeti.rouche_symm_nullHomologous` is that
statement, with the orders supplied by the caller;
{forward}`TauCeti.rouche_symm_nullHomologous_of_analyticOnNhd` is the holomorphic specialization,
whose orders are read off by {name}`analyticOrderNatAt`.

The proof is the disc one, run through {name}`TauCeti.Contour.argumentPrinciple_nullHomologous`
instead of the circle argument principle. What changes is the vanishing step. On a circle the
integral of $`\operatorname{logDeriv}(g / f)` was killed by
{name}`circleIntegral.integral_eq_zero_of_hasDerivWithinAt`; an absolutely continuous curve is
differentiable only almost everywhere, and there the step is the fundamental theorem of calculus
along an absolutely continuous contour. That step is contour theory rather than Rouché, and lives in
{module}`TauCeti.Analysis.Contour.LogDerivFTC` as
{name}`AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_zero_of_mem_slitPlane`. The
geometry is unchanged: the symmetric hypothesis confines $`g / f` to {name}`Complex.slitPlane`,
where the principal {name}`Complex.log` is a single-valued primitive of the logarithmic derivative,
so the integral is an endpoint difference and the curve is closed.

The two are stated and proved separately because their interfaces differ, not because the disc case
is out of reach from here. It _is_ reachable: analyticity on a neighbourhood of
$`\operatorname{closedBall}(c, R)` gives, by compactness, analyticity on a slightly larger open ball
$`U`, in which every closed curve is null-homologous; the zeros in
$`\operatorname{closedBall}(c, R)` are finite in number, so they can be collected into an $`S`; and
the winding number of the bounding circle is $`1` at each of them. What that route costs is exactly
that bookkeeping — producing $`S`, evaluating the winding numbers, and converting the resulting
weighted {name}`Finset` sum back into the $`\sum^{f}` count of {forward}`TauCeti.rouche_symm`, which
ranges over the whole open disc with no finiteness hypothesis. In the other direction there is no
route at all: on a general open set the zeros may accumulate at the boundary, so no finite $`S`
exists and the cycle form has nothing to say.

Unlike on a circle there is no zero-_detection_ corollary here, and that is not an omission: what
fails for a general cycle is the _equivalence_, not detection outright. With winding numbers of both
signs the weighted counts can cancel, so a vanishing count no longer means the function is zero-free
— {name}`AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff`, which the disc forms use, has no
cycle analogue. The converse direction survives and needs no corollary: if the weighted count of
$`f` is nonzero then by the theorem so is that of $`g`, so some $`z \in S` has nonzero winding
number and $`\operatorname{analyticOrderNatAt}(g, z) \ne 0`; null-homology places such a $`z` in
$`U`, where a nonzero order means $`g(z) = 0`. It is the iff that requires a sign hypothesis on the
cycle, which the disc case supplies by winding once.
-/

section Cycle

open MeasureTheory

open scoped Interval

variable {U : Set ℂ} {S : Finset ℂ} {γ : ℝ → ℂ} {a b : ℝ}

/-- *The two argument-principle integrals of a Rouché pair agree.* This is the analytic heart of
every homology form of Rouché's theorem: along a closed absolutely continuous curve on which
{lean}`f` and {lean}`g` are analytic and never point in opposite directions, the contour integrals
of {lean}`logDeriv f` and {lean}`logDeriv g` coincide, because their difference is the integral of
{lean}`logDeriv (g / f)` and the symmetric hypothesis puts $`g / f` in the slit plane. Nothing is
assumed off the curve, so the statement is available to the meromorphic and the holomorphic form
alike. -/
private lemma _root_.AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_of_norm_sub_lt
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hfa : ∀ t ∈ [[a, b]], AnalyticAt ℂ f (γ t)) (hga : ∀ t ∈ [[a, b]], AnalyticAt ℂ g (γ t))
    (hs : ∀ t ∈ [[a, b]], ‖f (γ t) - g (γ t)‖ < ‖f (γ t)‖ + ‖g (γ t)‖) :
    (∫ t in a..b, deriv γ t • logDeriv f (γ t))
      = ∫ t in a..b, deriv γ t • logDeriv g (γ t) := by
  have hfne : ∀ t ∈ [[a, b]], f (γ t) ≠ 0 := fun t ht => ne_zero_left (hs t ht)
  have hgne : ∀ t ∈ [[a, b]], g (γ t) ≠ 0 := fun t ht => ne_zero_right (hs t ht)
  have hzero := hγ.integral_deriv_smul_logDeriv_eq_zero_of_mem_slitPlane
    (h := fun w => g w / f w) hclosed
    (fun t ht => (hga t ht).div (hfa t ht) (hfne t ht))
    (fun t ht => div_mem_slitPlane_of_norm_sub_lt_add (hs t ht))
  have hcong : (∫ t in a..b, deriv γ t • logDeriv (fun w => g w / f w) (γ t))
      = ∫ t in a..b, (deriv γ t • logDeriv g (γ t) - deriv γ t • logDeriv f (γ t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [logDeriv_fun_div _ (hgne t ht) (hfne t ht) (hga t ht).differentiableAt
      (hfa t ht).differentiableAt, smul_sub]
  rw [hcong, intervalIntegral.integral_sub (hγ.intervalIntegrable_deriv_smul_logDeriv hga hgne)
    (hγ.intervalIntegrable_deriv_smul_logDeriv hfa hfne)] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- *Rouché's theorem for a null-homologous cycle, symmetric form* (Estermann). Let {lean}`f` and
{lean}`g` be meromorphic on an open set {lean}`U`, analytic and non-vanishing off a finite set
{lean}`S`, of orders {lean}`ordf` and {lean}`ordg` on {lean}`S`, and let {lean}`γ` be a closed
absolutely continuous curve in {lean}`U`, null-homologous in {lean}`U`, missing {lean}`S`, and
satisfying $`\|f (\gamma t) - g (\gamma t)\| < \|f (\gamma t)\| + \|g (\gamma t)\|` along its
length. Then {lean}`f` and {lean}`g` enclose the same number of zeros minus poles, each counted with
its multiplicity _and_ with the winding number of {lean}`γ` about it.

The hypothesis is the strict form of the triangle inequality $`\|f z - g z\| \le \|f z\| + \|g z\|`,
so it says exactly that {lean}`f` and {lean}`g` never point in _opposite_ directions along the
curve; it is symmetric in the two functions and strictly weaker than the classical
$`\|f (\gamma t) - g (\gamma t)\| < \|f (\gamma t)\|`.

Exactly as in {name}`TauCeti.Contour.argumentPrinciple_nullHomologous`, points of {lean}`S` outside
{lean}`U` are harmless rather than excluded — null-homology makes their winding number, hence their
contribution on either side, vanish — so the meromorphy and order hypotheses are conditional on
membership in {lean}`U`, and {lean}`S` may list ordinary points, of order $`0`.

{name}`TauCeti.rouche_symm` is the circle case, proved separately: see the section introduction for
how the two interfaces differ and what recovering the disc statement from this one would take. -/
theorem rouche_symm_nullHomologous {ordf ordg : ℂ → ℤ} (hU : IsOpen U)
    (hfoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hgoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ g z ∧ g z ≠ 0)
    (hfmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hgmero : ∀ s ∈ S, s ∈ U → MeromorphicAt g s)
    (hford : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ordf s : WithTop ℤ))
    (hgord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt g s = (ordg s : WithTop ℤ))
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ [[a, b]], γ t ∉ (↑S : Set ℂ))
    (hnull : Contour.IsNullHomologous γ a b U)
    (hs : ∀ t ∈ [[a, b]], ‖f (γ t) - g (γ t)‖ < ‖f (γ t)‖ + ‖g (γ t)‖) :
    (∑ z ∈ S, Contour.windingNumber γ a b z * (ordf z : ℂ))
      = ∑ z ∈ S, Contour.windingNumber γ a b z * (ordg z : ℂ) := by
  have key := hγ.integral_deriv_smul_logDeriv_eq_of_norm_sub_lt hclosed
    (fun t ht => (hfoff _ (hγU t ht) (hγoff t ht)).1)
    (fun t ht => (hgoff _ (hγU t ht) (hγoff t ht)).1) hs
  rw [Contour.argumentPrinciple_nullHomologous hU hfoff hfmero hford hγ hγU hclosed hγoff hnull,
    Contour.argumentPrinciple_nullHomologous hU hgoff hgmero hgord hγ hγU hclosed hγoff
      hnull] at key
  exact mul_left_cancel₀ two_pi_I_ne_zero key

/-- *Rouché's theorem for a null-homologous cycle*, holomorphic form. Let {lean}`f` and {lean}`g` be
analytic on an open set {lean}`U` with all their zeros in a finite set {lean}`S`, and let {lean}`γ`
be a closed absolutely continuous curve in {lean}`U`, null-homologous in {lean}`U`, along which
$`\|f (\gamma t) - g (\gamma t)\| < \|f (\gamma t)\| + \|g (\gamma t)\|`. Then {lean}`f` and
{lean}`g` have the same zero count enclosed by {lean}`γ`, each zero counted with its multiplicity
and with the winding number of {lean}`γ` about it.

The curve is not required to miss {lean}`S`: the hypothesis already forces both functions to be
zero-free along it, so it may run through the non-zeros that {lean}`S` happens to list. This is the
holomorphic specialization of {name}`TauCeti.rouche_symm_nullHomologous`, with the orders read off
by {name}`analyticOrderNatAt` instead of supplied by the caller. -/
theorem rouche_symm_nullHomologous_of_analyticOnNhd (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfS : ∀ z ∈ U, f z = 0 → z ∈ S) (hgS : ∀ z ∈ U, g z = 0 → z ∈ S)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : Contour.IsNullHomologous γ a b U)
    (hs : ∀ t ∈ [[a, b]], ‖f (γ t) - g (γ t)‖ < ‖f (γ t)‖ + ‖g (γ t)‖) :
    (∑ z ∈ S, Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ))
      = ∑ z ∈ S, Contour.windingNumber γ a b z * (analyticOrderNatAt g z : ℂ) := by
  have key := hγ.integral_deriv_smul_logDeriv_eq_of_norm_sub_lt hclosed
    (fun t ht => hf _ (hγU t ht)) (fun t ht => hg _ (hγU t ht)) hs
  rw [Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd hU hf hfS hγ hγU hclosed
      (fun t ht => ne_zero_left (hs t ht)) hnull,
    Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd hU hg hgS hγ hγU hclosed
      (fun t ht => ne_zero_right (hs t ht)) hnull] at key
  exact mul_left_cancel₀ two_pi_I_ne_zero key

/-- *Rouché's theorem for a null-homologous cycle*, classical form. Under
$`\|f (\gamma t) - g (\gamma t)\| < \|f (\gamma t)\|` along the curve, {lean}`f` and {lean}`g`
enclose the same winding-weighted number of zeros. This is the special case of
{name}`TauCeti.rouche_symm_nullHomologous_of_analyticOnNhd` obtained by discarding the nonnegative
summand $`\|g (\gamma t)\|`. -/
theorem rouche_nullHomologous (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfS : ∀ z ∈ U, f z = 0 → z ∈ S) (hgS : ∀ z ∈ U, g z = 0 → z ∈ S)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : Contour.IsNullHomologous γ a b U)
    (hs : ∀ t ∈ [[a, b]], ‖f (γ t) - g (γ t)‖ < ‖f (γ t)‖) :
    (∑ z ∈ S, Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ))
      = ∑ z ∈ S, Contour.windingNumber γ a b z * (analyticOrderNatAt g z : ℂ) :=
  rouche_symm_nullHomologous_of_analyticOnNhd hU hf hg hfS hgS hγ hγU hclosed hnull fun t ht =>
    (hs t ht).trans_le (le_add_of_nonneg_right (norm_nonneg _))

/-- *Rouché's theorem for a null-homologous cycle*, additive form: a holomorphic perturbation
{lean}`g` dominated by {lean}`f` along the curve does not change the winding-weighted number of
zeros enclosed. This is the phrasing of most textbooks, and the one that reads the zeros of a
perturbed function off the unperturbed one. -/
theorem rouche_add_nullHomologous (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfS : ∀ z ∈ U, f z = 0 → z ∈ S) (hsumS : ∀ z ∈ U, f z + g z = 0 → z ∈ S)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : Contour.IsNullHomologous γ a b U)
    (hs : ∀ t ∈ [[a, b]], ‖g (γ t)‖ < ‖f (γ t)‖) :
    (∑ z ∈ S, Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ))
      = ∑ z ∈ S, Contour.windingNumber γ a b z *
          (analyticOrderNatAt (fun w => f w + g w) z : ℂ) :=
  rouche_nullHomologous hU hf (hf.add hg) hfS hsumS hγ hγU hclosed hnull fun t ht => by
    simpa using hs t ht

/-- *Rouché's theorem as an equality of image winding numbers, symmetric form* — the "dog on a
leash" statement. If {lean}`f` and {lean}`g` are analytic along a closed absolutely continuous curve
{lean}`γ` and never point in opposite directions there, the image curves $`f \circ \gamma` and
$`g \circ \gamma` wind equally often about the origin.

Read through
{name (scope := "TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple")}`TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd`,
this is the geometric face of {name}`TauCeti.rouche_symm_nullHomologous_of_analyticOnNhd`; on its
own it is _stronger_, since apart from analyticity at each point of the curve — {name}`AnalyticAt`,
hence on some neighbourhood of that point — only the behaviour of the two functions *along the
curve* enters: no single ambient open set carrying both, no confinement of the zeros to a finite
set, and no null-homology. That is because the equality of the two logarithmic-derivative integrals
is already forced by the hypothesis: it puts $`g / f` in {name}`Complex.slitPlane`, where
{name}`Complex.log` is a single-valued primitive. It is only in _counting_ the winding that those
extra hypotheses are needed. -/
theorem _root_.AbsolutelyContinuousOnInterval.rouche_symm_windingNumber_comp
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hfa : ∀ t ∈ [[a, b]], AnalyticAt ℂ f (γ t)) (hga : ∀ t ∈ [[a, b]], AnalyticAt ℂ g (γ t))
    (hs : ∀ t ∈ [[a, b]], ‖f (γ t) - g (γ t)‖ < ‖f (γ t)‖ + ‖g (γ t)‖) :
    Contour.windingNumber (f ∘ γ) a b 0 = Contour.windingNumber (g ∘ γ) a b 0 := by
  rw [hγ.windingNumber_comp_eq_integral_logDeriv hfa fun t ht => ne_zero_left (hs t ht),
    hγ.windingNumber_comp_eq_integral_logDeriv hga fun t ht => ne_zero_right (hs t ht),
    hγ.integral_deriv_smul_logDeriv_eq_of_norm_sub_lt hclosed hfa hga hs]

/-- *Rouché's theorem as an equality of image winding numbers*, classical form. Under
$`\|f (\gamma t) - g (\gamma t)\| < \|f (\gamma t)\|` along a closed absolutely continuous curve on
which {lean}`f` and {lean}`g` are analytic, the image curves $`f \circ \gamma` and $`g \circ \gamma`
wind equally often about the origin. This is the special case of
{name}`AbsolutelyContinuousOnInterval.rouche_symm_windingNumber_comp` obtained by discarding the
nonnegative summand $`\|g (\gamma t)\|`. -/
theorem _root_.AbsolutelyContinuousOnInterval.rouche_windingNumber_comp
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hfa : ∀ t ∈ [[a, b]], AnalyticAt ℂ f (γ t)) (hga : ∀ t ∈ [[a, b]], AnalyticAt ℂ g (γ t))
    (hs : ∀ t ∈ [[a, b]], ‖f (γ t) - g (γ t)‖ < ‖f (γ t)‖) :
    Contour.windingNumber (f ∘ γ) a b 0 = Contour.windingNumber (g ∘ γ) a b 0 :=
  hγ.rouche_symm_windingNumber_comp hclosed hfa hga fun t ht =>
    (hs t ht).trans_le (le_add_of_nonneg_right (norm_nonneg _))

/-- *Rouché's theorem as an equality of image winding numbers, additive form.* A holomorphic
perturbation {lean}`g` dominated by {lean}`f` along a closed absolutely continuous curve, on which
both are analytic, does not change how often the image winds about the origin. This is the phrasing
that names the "dog on a leash" picture: the walker $`f \circ \gamma` and the dog
$`(f + g) \circ \gamma`, on a leash shorter than the walker's distance from the lamppost at the
origin, circle it the same number of times.

It is the special case of {name}`AbsolutelyContinuousOnInterval.rouche_windingNumber_comp` for the
pair {lean}`f`, $`f + g`. -/
theorem _root_.AbsolutelyContinuousOnInterval.rouche_add_windingNumber_comp
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hfa : ∀ t ∈ [[a, b]], AnalyticAt ℂ f (γ t)) (hga : ∀ t ∈ [[a, b]], AnalyticAt ℂ g (γ t))
    (hs : ∀ t ∈ [[a, b]], ‖g (γ t)‖ < ‖f (γ t)‖) :
    Contour.windingNumber (f ∘ γ) a b 0
      = Contour.windingNumber ((fun w => f w + g w) ∘ γ) a b 0 :=
  hγ.rouche_windingNumber_comp hclosed hfa (fun t ht => (hfa t ht).add (hga t ht)) fun t ht => by
    simpa using hs t ht

end Cycle

end TauCeti
