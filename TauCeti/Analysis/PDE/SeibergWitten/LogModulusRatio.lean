/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import TauCeti.Analysis.InnerProductSpace.Laplacian.TransverseLiouville
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.InnerProductSpace.Laplacian.Liouville
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The log-modulus ratio of two flat vortex fields with the same zeros

Let $`E` be a finite-dimensional real inner product space with an orthogonal complex structure $`J`,
such as $`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}`, and let $`(a, \alpha)` be
an abelian Higgs pair on $`E` with $`a = i b`: a real one-form $`b` and a complex function
$`\alpha`. Fix an orthonormal basis $`(e_i)` of $`E`. The flat vortex equations with coupling
$`\kappa` are

$`\bar\partial_a \alpha = 0`,  $`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)`.

On the plane $`\mathbb{C}` with $`J = i` the sum is
$`2 (\partial_1 b_2 - \partial_2 b_1) = -2 (\ast i F_a)`, so these are the plane vortex equations
$`\bar\partial_a \alpha = 0`, $`\ast i F_a = (1 - |\alpha|^2) / 8` for $`\kappa = 1 / 4`. On
$`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}`, with $`\kappa = 1 / 4`, they are
the $`(0,1)`-part of the Dirac equation and the $`\omega`-component of the curvature equation in the
flat limit of Taubes's large-parameter Seiberg–Witten equations rescaled near a pseudoholomorphic
curve; the pullback of a plane vortex along the normal projection solves them.

This file compares two such pairs $`(b, \alpha)` and $`(b', \alpha')` whose sections have the same
zeros with the same multiplicities, in the form $`\alpha = h \alpha'` for a nowhere-vanishing $`C^2`
function $`h`. The argument is Taubes's comparison of the log-modulus ratio
$`w = \log |h|^2 = \log |\alpha|^2 - \log |\alpha'|^2`:

* Where $`\alpha'` does not vanish, $`h = \alpha / \alpha'` is holomorphic for the difference of the
  connections, $`\bar\partial_{a - a'} h = 0`
  ({name}`TauCeti.SeibergWitten.covariantDBar_sub_eq_zero_of_mul`), by the product rule for
  $`\bar\partial`.
* For a nowhere-vanishing $`h` with $`\bar\partial_c h = 0`, the phase form
  $`\operatorname{Im}(h^{-1}(dh)) + c` is $`d^c_J \log |h|^2`
  ({name}`TauCeti.SeibergWitten.covariantPhaseForm_eq_twistedDifferential_log`), and the phase form
  $`\operatorname{Im}(h^{-1}(dh))` is closed, so $`dc = d d^c_J \log |h|^2`. Taking the $`J`-trace
  gives $`\Delta \log |h|^2 = \sum_i dc(e_i, J e_i)`
  ({forward (full := TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_sum_extDeriv)}`laplacian_log_norm_sq_eq_sum_extDeriv`,
  {name}`TauCeti.AlmostComplexStructure.sum_extDeriv_twistedDifferential_apply_eq_laplacian`).
* With $`c = b - b'` and the curvature equations of the two pairs, $`w` satisfies the difference
  equation $`\Delta w = \kappa |\alpha'|^2 (|h|^2 - 1) = \kappa |\alpha'|^2 (e^w - 1)` wherever
  $`h \ne 0`, across the common zeros
  ({forward (full := TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_mul_sub_one)}`laplacian_log_norm_sq_eq_mul_sub_one`).
  The zeros of $`\alpha'` enter only through the density of their complement, which carries the
  identity $`\bar\partial_{a - a'} h = 0` to all of $`E`
  ({name}`TauCeti.SeibergWitten.covariantDBar_sub_eq_zero_of_dense`).
* For $`\kappa \ge 0`, $`w \Delta w \ge 0`. If $`w` is bounded and both sections satisfy the
  transverse vacuum condition $`|\alpha| \to 1` as the component along a nonzero subspace $`K` (the
  normal factor) tends to infinity, uniformly in the complementary (base) directions, then
  $`w \to 0` in the same sense, and the transverse Liouville theorem
  {name}`TauCeti.eq_zero_of_tendsto_comap_norm_starProjection_of_mul_laplacian_nonneg` gives
  $`w = 0`. So $`|h| = 1`, and the holomorphicity of $`h` for $`a - a'` determines the connection:
  $`b = b' - \operatorname{Im}(h^{-1}(dh))`
  ({forward (full := TauCeti.SeibergWitten.norm_eq_one_and_eq_sub_phaseForm_of_tendsto)}`norm_eq_one_and_eq_sub_phaseForm_of_tendsto`).
  That is, $`(b, \alpha)` is the gauge transform of $`(b', \alpha')` by the unit-modulus function
  $`h`, in the convention $`(b, \alpha) \mapsto (b - \operatorname{Im}(u^{-1} du), u \alpha)` of
  {name}`TauCeti.SeibergWitten.covariantPhaseForm_sub_phaseForm_mul`.
* The boundedness of $`w` follows from the transverse vacuum condition when $`K` is the complex line
  spanned by a unit vector $`n` and $`J n`, and the difference of the curvatures of the two
  connections has bounded component $`d(b - b')(n, J n)` along it
  ({forward (full := TauCeti.SeibergWitten.isBounded_range_log_norm_sq_of_abs_extDeriv_sub_le)}`isBounded_range_log_norm_sq_of_abs_extDeriv_sub_le`).
  The relation $`d(b - b') = d d^c_J w`
  ({forward (full := TauCeti.SeibergWitten.extDeriv_eq_extDeriv_twistedDifferential_log)}`extDeriv_eq_extDeriv_twistedDifferential_log`)
  shows that on each translate of that line $`w` has Laplacian $`2\, d(b - b')(n, J n)`, which is
  bounded, while $`|w| \le 1` outside a disc whose radius does not depend on the translate. The
  maximum principle on that disc bounds $`w` uniformly. With this bound the two pairs differ by a
  gauge transformation under this curvature bound
  ({forward (full := TauCeti.SeibergWitten.norm_eq_one_and_eq_sub_phaseForm_of_abs_extDeriv_sub_le)}`norm_eq_one_and_eq_sub_phaseForm_of_abs_extDeriv_sub_le`).

*Zero-free fields.* When $`\alpha` vanishes nowhere, the comparison is with the vacuum $`(0, 1)`,
and $`v = -\log |\alpha|^2` satisfies $`\Delta v = \kappa (1 - |\alpha|^2) \ge 0` when
$`|\alpha| \le 1`. In place of a vacuum condition at infinity it suffices that the defect
$`1 - |\alpha|^2` has integral at most $`C R^{n-2}` over the balls of radius $`R \ge 1`, the
codimension-two growth of the defect of a large-parameter Seiberg–Witten solution near a curve: the
Liouville theorem {name}`TauCeti.eq_zero_of_laplacian_nonneg_of_setIntegral_ball_le` gives $`v = 0`,
so $`|\alpha| = 1` and $`b = -\operatorname{Im}(\alpha^{-1} d\alpha)`
({forward (full := TauCeti.SeibergWitten.norm_eq_one_and_eq_neg_phaseForm_of_setIntegral_ball_le)}`norm_eq_one_and_eq_neg_phaseForm_of_setIntegral_ball_le`).

No decay along the base directions is assumed, which is why the transverse Liouville theorem is used
rather than its cocompact form. For two plane vortices ($`K = E = \mathbb{C}`) this is the argument
of
{name (scope := "TauCeti.Analysis.PDE.Vortex.Uniqueness")}`TauCeti.Vortex.exists_eq_phaseGauge_of_forall_section_eq_mul`.

## Main results

* {forward}`TauCeti.SeibergWitten.extDeriv_eq_extDeriv_twistedDifferential_log`:
  $`dc = d d^c_J \log |h|^2` for a nowhere-vanishing $`h` with $`\bar\partial_c h = 0`.
* {forward}`TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_sum_extDeriv`:
  $`\Delta \log |h|^2 = \sum_i dc(e_i, J e_i)` for a nowhere-vanishing $`h` with
  $`\bar\partial_c h = 0`.
* {forward}`TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_mul_sub_one`: the difference equation of
  the log-modulus ratio.
* {forward}`TauCeti.SeibergWitten.tendsto_log_norm_sq_of_tendsto`: the transverse vacuum
  normalization $`\log |h|^2 \to 0` of the log-modulus ratio.
* {forward}`TauCeti.SeibergWitten.norm_eq_one_and_eq_sub_phaseForm_of_tendsto`: under boundedness of
  the log-modulus ratio and the transverse vacuum condition, the two pairs differ by a gauge
  transformation.
* {forward}`TauCeti.SeibergWitten.isBounded_range_log_norm_sq_of_abs_extDeriv_sub_le`: the
  log-modulus ratio is bounded when the normal component of the curvature difference is bounded.
* {forward}`TauCeti.SeibergWitten.norm_eq_one_and_eq_sub_phaseForm_of_abs_extDeriv_sub_le`: the
  gauge equivalence under that curvature bound and the transverse vacuum condition.
* {forward}`TauCeti.SeibergWitten.norm_eq_one_and_eq_neg_phaseForm_of_setIntegral_ball_le`: a
  zero-free field with $`|\alpha| \le 1` whose defect has codimension-two growth is a gauge
  transform of the vacuum.

## References

* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg-Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open ContinuousAlternatingMap Filter Set InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : AlmostComplexStructure E} {b b' c : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α α' h : E → ℂ} {x : E}
  {ι : Type*} [Fintype ι]

/-- *The curvature of the connection of a holomorphic unit.* Let {lean}`h` be $`C^2` at {lean}`x`,
with {lean}`h x ≠ 0` and $`\bar\partial_c h = 0` near {lean}`x` for the connection form {lean}`c`.
Then $`dc = d d^c_J \log |h|^2` at {lean}`x`. -/
theorem extDeriv_eq_extDeriv_twistedDifferential_log (hh : ContDiffAt ℝ 2 h x) (hx : h x ≠ 0)
    (hdbar : ∀ᶠ y in 𝓝 x, covariantDBar J c h y = 0) :
    extDeriv c x = extDeriv (J.twistedDifferential fun y ↦ Real.log (‖h y‖ ^ 2)) x := by
  have hu : ContDiffAt ℝ 2 (fun y ↦ Real.log (‖h y‖ ^ 2)) x :=
    ContDiffAt.log (ContDiffAt.norm_sq ℝ hh) (by positivity)
  -- Near `x`, the phase form `Im (h⁻¹ dh) + c` is `d^c_J log |h|²`.
  have hev : c =ᶠ[𝓝 x]
      J.twistedDifferential (fun y ↦ Real.log (‖h y‖ ^ 2)) - phaseForm h := by
    filter_upwards [hdbar, hh.eventually (by simp), hh.continuousAt.eventually_ne hx]
      with y hy hhy hy₀
    rw [Pi.sub_apply, ← covariantPhaseForm_eq_twistedDifferential_log J
      (hhy.differentiableAt (by simp)) hy₀ hy, covariantPhaseForm_apply, add_sub_cancel_left]
  rw [hev.extDeriv_eq, extDeriv_sub ((J.contDiffAt_twistedDifferential (n := 1) hu
      le_rfl).differentiableAt one_ne_zero)
      ((contDiffAt_phaseForm hh hx le_rfl).differentiableAt one_ne_zero),
    extDeriv_phaseForm hh hx, sub_zero]

/-- *The Laplacian of $`\log |h|^2` for a holomorphic unit.* Let {lean}`J` be orthogonal and let
{lean}`h` be $`C^2` at {lean}`x`, with {lean}`h x ≠ 0` and $`\bar\partial_c h = 0` near {lean}`x`
for the connection form {lean}`c`. Then $`\Delta \log |h|^2 = \sum_i dc(e_i, J e_i)` at {lean}`x`,
for every orthonormal basis $`(e_i)`. -/
theorem laplacian_log_norm_sq_eq_sum_extDeriv (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (hh : ContDiffAt ℝ 2 h x) (hx : h x ≠ 0) (hdbar : ∀ᶠ y in 𝓝 x, covariantDBar J c h y = 0)
    (e : OrthonormalBasis ι ℝ E) :
    Δ (fun y ↦ Real.log (‖h y‖ ^ 2)) x = ∑ i, extDeriv c x ![e i, J (e i)] := by
  rw [← J.sum_extDeriv_twistedDifferential_apply_eq_laplacian hJ _ x e,
    extDeriv_eq_extDeriv_twistedDifferential_log hh hx hdbar]

/-- *The difference equation of the log-modulus ratio.* Let {lean}`J` be orthogonal, $`(e_i)` an
orthonormal basis, and let $`(b, \alpha)` and $`(b', \alpha')` solve the flat vortex equations
$`\bar\partial_a \alpha = 0` everywhere and $`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)` at
{lean}`x`, with differentiable connection forms. If $`\alpha = h \alpha'` for a $`C^2` function
{lean}`h`, {lean}`α'` is differentiable and nonzero on a dense set, and {lean}`h x ≠ 0`, then the
log-modulus ratio $`w = \log |h|^2` satisfies $`\Delta w = \kappa |\alpha'|^2 (|h|^2 - 1)` at
{lean}`x`, even if {lean}`α'` vanishes there.
-/
theorem laplacian_log_norm_sq_eq_mul_sub_one (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ : ℝ} (hb : Differentiable ℝ b) (hb' : Differentiable ℝ b')
    (hh : ContDiff ℝ 2 h) (hα' : Differentiable ℝ α') (hα : α = h * α')
    (hdense : Dense {y | α' y ≠ 0}) (hdbar : ∀ y, covariantDBar J b α y = 0)
    (hdbar' : ∀ y, covariantDBar J b' α' y = 0)
    (hF : ∑ i, extDeriv b x ![e i, J (e i)] = κ * (‖α x‖ ^ 2 - 1))
    (hF' : ∑ i, extDeriv b' x ![e i, J (e i)] = κ * (‖α' x‖ ^ 2 - 1)) (hx : h x ≠ 0) :
    Δ (fun y ↦ Real.log (‖h y‖ ^ 2)) x = κ * ‖α' x‖ ^ 2 * (‖h x‖ ^ 2 - 1) := by
  have hratio := covariantDBar_sub_eq_zero_of_dense J hb.continuous hb'.continuous
    (hh.of_le (by norm_num)) hα' hα hdense hdbar hdbar'
  rw [laplacian_log_norm_sq_eq_sum_extDeriv hJ hh.contDiffAt hx
      (Eventually.of_forall fun y ↦ congrFun hratio y) e, extDeriv_sub (hb x) (hb' x)]
  simp only [sub_apply, Finset.sum_sub_distrib, hF, hF', hα,
    Pi.mul_apply, norm_mul]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- *Transverse vacuum normalization of the log-modulus ratio.* If $`\alpha = h \alpha'` and both
$`|\alpha|` and $`|\alpha'|` tend to $`1` along a filter {lean}`L`, such as the filter of points
whose component along a subspace tends to infinity, then $`\log |h|^2` tends to $`0` along
{lean}`L`.
-/
theorem tendsto_log_norm_sq_of_tendsto {L : Filter E} (hα : α = h * α')
    (hlim : Tendsto (fun y ↦ ‖α y‖) L (𝓝 1)) (hlim' : Tendsto (fun y ↦ ‖α' y‖) L (𝓝 1)) :
    Tendsto (fun y ↦ Real.log (‖h y‖ ^ 2)) L (𝓝 0) := by
  -- `log |h|² = log (|α|² / |α'|²) → log 1 = 0`.
  have hq := ((hlim.pow 2).div (hlim'.pow 2) (by norm_num)).log (by norm_num)
  rw [one_pow, div_one, Real.log_one] at hq
  refine hq.congr' ?_
  filter_upwards [hlim'.eventually_ne one_ne_zero] with y hy
  rw [Pi.div_apply, hα, Pi.mul_apply, norm_mul, mul_pow,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)]

/-- A vanishing log-modulus ratio gives a gauge transformation: if $`\alpha = h \alpha'` for a
nowhere vanishing $`C^2` function {lean}`h` with $`\log |h|^2 = 0`, where
$`\bar\partial_a \alpha = 0`, $`\bar\partial_{a'} \alpha' = 0` and {lean}`α'` is differentiable and
nonzero on a dense set, then $`|h| = 1` and $`b = b' - \operatorname{Im}(h^{-1}(dh))`. -/
private lemma norm_eq_one_and_eq_sub_phaseForm_of_log_eq_zero (hb : Differentiable ℝ b)
    (hb' : Differentiable ℝ b') (hh : ContDiff ℝ 2 h) (hα' : Differentiable ℝ α')
    (hh₀ : ∀ y, h y ≠ 0) (hα : α = h * α') (hdense : Dense {y | α' y ≠ 0})
    (hdbar : ∀ y, covariantDBar J b α y = 0) (hdbar' : ∀ y, covariantDBar J b' α' y = 0)
    (hw₀ : (fun y ↦ Real.log (‖h y‖ ^ 2)) = 0) :
    (∀ y, ‖h y‖ = 1) ∧ b = b' - phaseForm h := by
  refine ⟨fun y ↦ (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (Real.eq_one_of_pos_of_log_eq_zero (by have := hh₀ y; positivity) (congrFun hw₀ y)),
    funext fun y ↦ ?_⟩
  -- The phase form `Im (h⁻¹ dh) + (b - b')` is `d^c_J log |h|² = 0`.
  have hratio := covariantDBar_sub_eq_zero_of_dense J hb.continuous hb'.continuous
    (hh.of_le (by norm_num)) hα' hα hdense hdbar hdbar'
  have hτ := covariantPhaseForm_eq_twistedDifferential_log J (hh.differentiable (by simp) y)
    (hh₀ y) (congrFun hratio y)
  rw [hw₀, J.twistedDifferential_zero, Pi.zero_apply, covariantPhaseForm_apply, Pi.sub_apply] at hτ
  rw [Pi.sub_apply, ← sub_eq_zero, ← hτ]
  abel

/-- *Flat vortex fields with the same zeros differ by a gauge transformation.* Let {lean}`J` be
orthogonal, $`(e_i)` an orthonormal basis, $`\kappa \ge 0`, and let $`(b, \alpha)` and
$`(b', \alpha')` solve the flat vortex equations $`\bar\partial_a \alpha = 0`,
$`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)` with differentiable connection forms. Suppose
$`\alpha = h \alpha'` for a nowhere-vanishing $`C^2` function {lean}`h`, that {lean}`α'` is
differentiable and nonzero on a dense set, and that the log-modulus ratio $`\log |h|^2` is bounded.
If both sections satisfy the transverse vacuum condition $`|\alpha| \to 1` as the component along a
nonzero subspace {lean}`K` tends to infinity, then $`|h| = 1` and
$`b = b' - \operatorname{Im}(h^{-1}(dh))`: the pair $`(b, \alpha)` is the gauge transform of
$`(b', \alpha')` by {lean}`h`. -/
theorem norm_eq_one_and_eq_sub_phaseForm_of_tendsto (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ : ℝ} (hκ : 0 ≤ κ) {K : Submodule ℝ E} (hK : K ≠ ⊥)
    (hb : Differentiable ℝ b) (hb' : Differentiable ℝ b') (hh : ContDiff ℝ 2 h)
    (hα' : Differentiable ℝ α') (hh₀ : ∀ y, h y ≠ 0) (hα : α = h * α')
    (hdense : Dense {y | α' y ≠ 0}) (hdbar : ∀ y, covariantDBar J b α y = 0)
    (hdbar' : ∀ y, covariantDBar J b' α' y = 0)
    (hF : ∀ y, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hF' : ∀ y, ∑ i, extDeriv b' y ![e i, J (e i)] = κ * (‖α' y‖ ^ 2 - 1))
    (hbdd : Bornology.IsBounded (range fun y ↦ Real.log (‖h y‖ ^ 2)))
    (hlim : Tendsto (fun y ↦ ‖α y‖) (comap (fun y ↦ ‖K.starProjection y‖) atTop) (𝓝 1))
    (hlim' : Tendsto (fun y ↦ ‖α' y‖) (comap (fun y ↦ ‖K.starProjection y‖) atTop) (𝓝 1)) :
    (∀ y, ‖h y‖ = 1) ∧ b = b' - phaseForm h := by
  have hpos (y : E) : 0 < ‖h y‖ ^ 2 := by have := hh₀ y; positivity
  have hw : ContDiff ℝ 2 fun y ↦ Real.log (‖h y‖ ^ 2) :=
    ContDiff.log (ContDiff.norm_sq ℝ hh) fun y ↦ (hpos y).ne'
  -- `log |h|²` and `|h|² - 1` have the same sign, so `w Δ w ≥ 0` for `w = log |h|²`.
  have hsign (y : E) : 0 ≤ Real.log (‖h y‖ ^ 2) * Δ (fun y ↦ Real.log (‖h y‖ ^ 2)) y := by
    rw [laplacian_log_norm_sq_eq_mul_sub_one hJ e hb hb' hh hα' hα hdense hdbar hdbar' (hF y)
      (hF' y) (hh₀ y)]
    have hκα : 0 ≤ κ * ‖α' y‖ ^ 2 := by positivity
    rcases le_total (‖h y‖ ^ 2) 1 with h1 | h1
    · nlinarith [mul_nonneg (neg_nonneg.2 (Real.log_nonpos (hpos y).le h1)) (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg (Real.log_nonneg h1) (sub_nonneg.2 h1)]
  exact norm_eq_one_and_eq_sub_phaseForm_of_log_eq_zero hb hb' hh hα' hh₀ hα hdense hdbar hdbar'
    (eq_zero_of_tendsto_comap_norm_starProjection_of_mul_laplacian_nonneg hK hw hsign hbdd
      (tendsto_log_norm_sq_of_tendsto hα hlim hlim'))

/-- *The log-modulus ratio is bounded.* Let {lean}`J` be orthogonal, {lean}`n` a unit vector, and
let $`(b, \alpha)` and $`(b', \alpha')` satisfy $`\bar\partial_a \alpha = 0` and
$`\bar\partial_{a'} \alpha' = 0`, with differentiable connection forms. Suppose
$`\alpha = h \alpha'` for a nowhere-vanishing $`C^2` function {lean}`h`, with {lean}`α'`
differentiable and nonzero on a dense set. If the difference of the curvatures of the two
connections has bounded component $`|d(b - b')(n, J n)| \le C` along the complex line spanned by
{lean}`n`, and both sections satisfy the transverse vacuum condition $`|\alpha| \to 1` as the
component along that line tends to infinity, uniformly along the complementary directions, then the
log-modulus ratio $`\log |h|^2` is bounded. -/
theorem isBounded_range_log_norm_sq_of_abs_extDeriv_sub_le (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {n : E} (hn : ‖n‖ = 1) {C : ℝ} (hb : Differentiable ℝ b) (hb' : Differentiable ℝ b')
    (hh : ContDiff ℝ 2 h) (hα' : Differentiable ℝ α') (hh₀ : ∀ y, h y ≠ 0) (hα : α = h * α')
    (hdense : Dense {y | α' y ≠ 0}) (hdbar : ∀ y, covariantDBar J b α y = 0)
    (hdbar' : ∀ y, covariantDBar J b' α' y = 0)
    (hFb : ∀ y, |extDeriv b y ![n, J n] - extDeriv b' y ![n, J n]| ≤ C)
    (hlim : Tendsto (fun y ↦ ‖α y‖)
      (comap (fun y ↦ ‖(Submodule.span ℝ {n, J n}).starProjection y‖) atTop) (𝓝 1))
    (hlim' : Tendsto (fun y ↦ ‖α' y‖)
      (comap (fun y ↦ ‖(Submodule.span ℝ {n, J n}).starProjection y‖) atTop) (𝓝 1)) :
    Bornology.IsBounded (range fun y ↦ Real.log (‖h y‖ ^ 2)) := by
  set K := Submodule.span ℝ {n, J n}
  set w : E → ℝ := fun y ↦ Real.log (‖h y‖ ^ 2)
  have hwd : ContDiff ℝ 2 w :=
    ContDiff.log (ContDiff.norm_sq ℝ hh) fun y ↦ by have := hh₀ y; positivity
  have hratio := covariantDBar_sub_eq_zero_of_dense J hb.continuous hb'.continuous
    (hh.of_le (by norm_num)) hα' hα hdense hdbar hdbar'
  -- The component of `d d^c_J w = d(b - b')` along the line is at most `C`.
  have hcurv (y : E) : |extDeriv (J.twistedDifferential w) y ![n, J n]| ≤ C := by
    rw [← extDeriv_eq_extDeriv_twistedDifferential_log hh.contDiffAt (hh₀ y)
      (Eventually.of_forall fun z ↦ congrFun hratio z), extDeriv_sub (hb y) (hb' y),
      sub_apply]
    exact hFb y
  -- Far from the base along the line, `|w| ≤ 1`; the maximum principle on each translate of
  -- the line bounds `w` everywhere.
  obtain ⟨R, -, hR⟩ := (atTop_basis.comap fun y ↦ ‖K.starProjection y‖).tendsto_left_iff.1
    (tendsto_log_norm_sq_of_tendsto hα hlim hlim') (Metric.closedBall 0 1)
    (Metric.closedBall_mem_nhds 0 one_pos)
  have hbound := J.abs_le_add_mul_sq_div_two_of_abs_extDeriv_twistedDifferential_le hJ hn hwd
    (le_max_right R 0) hcurv fun y hy ↦ by
      have hy := hR (Set.mem_Ici.2 ((le_max_left R 0).trans hy))
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1 + C * max R 0 ^ 2 / 2, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact hbound p

/-- *Flat vortex fields with the same zeros and bounded normal curvature differ by a gauge
transformation.* Let {lean}`J` be orthogonal, $`(e_i)` an orthonormal basis, $`\kappa \ge 0`,
{lean}`n` a unit vector, and let $`(b, \alpha)` and $`(b', \alpha')` solve the flat vortex equations
$`\bar\partial_a \alpha = 0`, $`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)` with differentiable
connection forms, and suppose the difference of their curvatures has bounded component
$`|d(b - b')(n, J n)| \le C` along the complex line spanned by {lean}`n`. Suppose
$`\alpha = h \alpha'` for a nowhere-vanishing $`C^2` function {lean}`h`, with {lean}`α'`
differentiable and nonzero on a dense set, and that both sections satisfy the transverse vacuum
condition $`|\alpha| \to 1` as the component along the line tends to infinity. Then $`|h| = 1` and
$`b = b' - \operatorname{Im}(h^{-1}(dh))`: the pair $`(b, \alpha)` is the gauge transform of
$`(b', \alpha')` by {lean}`h`. -/
theorem norm_eq_one_and_eq_sub_phaseForm_of_abs_extDeriv_sub_le (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ : ℝ} (hκ : 0 ≤ κ) {n : E} (hn : ‖n‖ = 1) {C : ℝ}
    (hb : Differentiable ℝ b) (hb' : Differentiable ℝ b') (hh : ContDiff ℝ 2 h)
    (hα' : Differentiable ℝ α') (hh₀ : ∀ y, h y ≠ 0) (hα : α = h * α')
    (hdense : Dense {y | α' y ≠ 0}) (hdbar : ∀ y, covariantDBar J b α y = 0)
    (hdbar' : ∀ y, covariantDBar J b' α' y = 0)
    (hF : ∀ y, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hF' : ∀ y, ∑ i, extDeriv b' y ![e i, J (e i)] = κ * (‖α' y‖ ^ 2 - 1))
    (hFb : ∀ y, |extDeriv b y ![n, J n] - extDeriv b' y ![n, J n]| ≤ C)
    (hlim : Tendsto (fun y ↦ ‖α y‖)
      (comap (fun y ↦ ‖(Submodule.span ℝ {n, J n}).starProjection y‖) atTop) (𝓝 1))
    (hlim' : Tendsto (fun y ↦ ‖α' y‖)
      (comap (fun y ↦ ‖(Submodule.span ℝ {n, J n}).starProjection y‖) atTop) (𝓝 1)) :
    (∀ y, ‖h y‖ = 1) ∧ b = b' - phaseForm h := by
  have hK : Submodule.span ℝ {n, J n} ≠ ⊥ := fun hK ↦ by
    have hmem : n ∈ Submodule.span ℝ {n, J n} := Submodule.subset_span (by simp)
    rw [hK, Submodule.mem_bot] at hmem
    simp [hmem] at hn
  exact norm_eq_one_and_eq_sub_phaseForm_of_tendsto hJ e hκ hK hb hb' hh hα' hh₀ hα hdense hdbar
    hdbar' hF hF' (isBounded_range_log_norm_sq_of_abs_extDeriv_sub_le hJ hn hb hb' hh hα' hh₀ hα
      hdense hdbar hdbar' hFb hlim hlim') hlim hlim'

/-! ### Zero-free fields with codimension-two defect growth -/

section ZeroFree

open MeasureTheory Metric

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
/-- For a continuous {lean}`α` with $`0 < |\alpha| \le 1`, the truncation of $`-\log |\alpha|^2` has
integral over a ball at most twice that of the defect $`1 - |\alpha|^2`. -/
private lemma setIntegral_ball_min_neg_log_le (hα : Continuous α) (hα₀ : ∀ y, α y ≠ 0)
    (hα₁ : ∀ y, ‖α y‖ ≤ 1) (y : E) (R : ℝ) :
    ∫ x in ball y R, min (-Real.log (‖α x‖ ^ 2)) 1 ∂μ ≤
      2 * ∫ x in ball y R, (1 - ‖α x‖ ^ 2) ∂μ := by
  have hpos (x : E) : 0 < ‖α x‖ ^ 2 := by have := hα₀ x; positivity
  have hint {g : E → ℝ} (hg : Continuous g) : IntegrableOn g (ball y R) μ :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall y R)).mono_set
      ball_subset_closedBall
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hint (by fun_prop (disch := exact fun x ↦ (hpos x).ne')))
    (hint (by fun_prop)) measurableSet_ball fun x _ ↦
      Real.min_neg_log_one_le_two_mul_one_sub (pow_le_one₀ (norm_nonneg _) (hα₁ x))

/-- *Zero-free flat vortex fields with codimension-two defect growth are the vacuum.* Let {lean}`J`
be orthogonal on a nontrivial space of dimension $`n`, $`(e_i)` an orthonormal basis,
$`\kappa \ge 0`, and let $`(b, \alpha)` solve the flat vortex equations
$`\bar\partial_a \alpha = 0`, $`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)`, with a
differentiable connection form and a $`C^2` section {lean}`α` that vanishes nowhere and has
$`|\alpha| \le 1`. If the defect $`1 - |\alpha|^2` has integral at most $`C R^{n-2}` over every ball
of radius $`R \ge 1`, then $`|\alpha| = 1` and $`b = -\operatorname{Im}(\alpha^{-1} d\alpha)`: the
pair is the gauge transform of the vacuum $`(0, 1)` by the unimodular function {lean}`α`. -/
theorem norm_eq_one_and_eq_neg_phaseForm_of_setIntegral_ball_le
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (e : OrthonormalBasis ι ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : Differentiable ℝ b) (hα : ContDiff ℝ 2 α) (hα₀ : ∀ y, α y ≠ 0) (hα₁ : ∀ y, ‖α y‖ ≤ 1)
    (hdbar : ∀ y, covariantDBar J b α y = 0)
    (hF : ∀ y, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1)) {C : ℝ}
    (hC : ∀ y R, 1 ≤ R →
      ∫ x in ball y R, (1 - ‖α x‖ ^ 2) ∂μ ≤ C * R ^ ((Module.finrank ℝ E : ℤ) - 2)) :
    (∀ y, ‖α y‖ = 1) ∧ b = -phaseForm α := by
  have hpos (y : E) : 0 < ‖α y‖ ^ 2 := by have := hα₀ y; positivity
  have hle (y : E) : ‖α y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hα₁ y)
  -- Compare with the vacuum `(0, 1)`, which solves the flat vortex equations: `α = α · 1`.
  have hdbar₁ (y : E) : covariantDBar J (fun _ ↦ 0) (fun _ ↦ (1 : ℂ)) y = 0 := by
    ext w
    simp
  have hdense : Dense {y : E | (fun _ ↦ (1 : ℂ)) y ≠ 0} := by simp
  have hα1 : α = α * fun _ ↦ (1 : ℂ) := by
    ext y
    simp
  -- `v = -log |α|²` is nonnegative with `Δ v = κ (1 - |α|²)`.
  have hΔ (y : E) : Δ (fun y ↦ -Real.log (‖α y‖ ^ 2)) y = κ * (1 - ‖α y‖ ^ 2) := by
    have h := laplacian_log_norm_sq_eq_mul_sub_one hJ e hb (differentiable_const _) hα
      (differentiable_const _) hα1 hdense hdbar hdbar₁ (hF y) (by simp) (hα₀ y)
    rw [← Pi.neg_def, laplacian_neg, Pi.neg_apply, h]
    simp only [norm_one, one_pow, mul_one]
    ring
  have hzpow (R : ℝ) (hR : 1 ≤ R) : 0 ≤ R ^ ((Module.finrank ℝ E : ℤ) - 2) :=
    zpow_nonneg (by linarith) _
  -- Both growth conditions follow from the bound on the defect.
  have hΔC (y : E) (R : ℝ) (hR : 1 ≤ R) : ∫ x in ball y R, Δ (fun y ↦ -Real.log (‖α y‖ ^ 2)) x ∂μ ≤
      max (κ * C) (2 * C) * R ^ ((Module.finrank ℝ E : ℤ) - 2) := by
    rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦ hΔ x, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hC y R hR) hκ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hzpow R hR)
  have hvC (y : E) (R : ℝ) (hR : 1 ≤ R) : ∫ x in ball y R, min (-Real.log (‖α x‖ ^ 2)) 1 ∂μ ≤
      max (κ * C) (2 * C) * R ^ ((Module.finrank ℝ E : ℤ) - 2) := by
    refine (setIntegral_ball_min_neg_log_le hα.continuous hα₀ hα₁ y R).trans
      ((mul_le_mul_of_nonneg_left (hC y R hR) zero_le_two).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hzpow R hR)
  have hv := eq_zero_of_laplacian_nonneg_of_setIntegral_ball_le (μ := μ)
    ((ContDiff.log (hα.norm_sq ℝ) fun y ↦ (hpos y).ne').neg)
    (fun y ↦ neg_nonneg.2 (Real.log_nonpos (hpos y).le (hle y)))
    (fun y ↦ by rw [hΔ]; exact mul_nonneg hκ (sub_nonneg.2 (hle y))) hΔC hvC
  have h := norm_eq_one_and_eq_sub_phaseForm_of_log_eq_zero hb (differentiable_const _) hα
    (differentiable_const _) hα₀ hα1 hdense hdbar hdbar₁ (funext fun y ↦ by
      simpa using congrFun hv y)
  rwa [← Pi.zero_def, zero_sub] at h

end ZeroFree

end TauCeti.SeibergWitten
