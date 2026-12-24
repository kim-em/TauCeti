/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Signed
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.RotatingField
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.Normed.Group.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral continuation maps of the rotating continuation fields of the circle

On the circle $`S^1 = \mathbb{R} / 2\pi\mathbb{Z}`, let $`X` be a pseudo-gradient adapted to
$`f(\theta) = \delta \cos (2 \theta)` with $`\delta > 0`, and let $`t \mapsto r t` be a smooth path
of angles, equal to $`r_0` for $`t \le t_0` and to $`r_1` for $`t \ge t_1`, where
$`0 < t_0, t_1 < 1`. The rotating continuation field $`C t (1 - t^2) \partial_t + X(\theta - r(t))`
({forward}`TauCeti.circleRotatingContinuationField` applied to $`X`, $`r` and $`C`) is a smooth
continuation field from the rotation $`X_0` of $`X` by $`r_0`, adapted to
$`f_{r_0}(\theta) = \delta \cos (2 (\theta - r_0))`, to its rotation $`X_1` by $`r_1`, adapted to
$`f_{r_1}`. This file computes its integral continuation map, along its transition diffeomorphisms
({name}`TauCeti.continuationTransition`), for all large rates $`C`. It is the integral form of the
circle continuation examples, whose mod-two continuation maps are computed in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Basic`.

*The transition diffeomorphism is close to a rotation.* Let $`n` be an integer with
$`|c| < \pi / 2`, where $`c = r_1 - r_0 - n \pi` is the residual rotation carrying the critical
points of $`f_{r_0}` to those of $`f_{r_1}`. For window times $`s_0 = (U(t_0) - 1) / C` and
$`s_1 = (U(t_1) + 1) / C`, where $`U` is the time coordinate of the interval base
({name}`TauCeti.intervalBaseTimeCoordinate`), the transition diffeomorphism $`\Phi` from
$`a \le s_0` to $`b \ge s_1` is the flow of $`X_0`, then the time-dependent flow across the window,
then the flow of $`X_1`
({name}`TauCeti.continuationTransition_circleRotatingContinuationField_apply`). For large $`C` the
window flow moves every angle by less than $`\pi / 2 - |c|`
({name}`TauCeti.eventually_dist_timeDependentFlowOf_circleRotatingContinuationField_lt`). The flow
of $`X_0` fixes a minimum $`p` of $`f_{r_0}`, so the window carries $`p` into the open arc of length
$`\pi` around the minimum $`p + c` of $`f_{r_1}`, its stable manifold for $`X_1`
({name}`TauCeti.IsAdaptedPseudoGradient.mem_stableSet_circleCosTwoMin_iff`), which the flow of
$`X_1` preserves. So $`\Phi p = p + c + e` with $`|e| < \pi / 2`. Dually $`\Phi^{-1} q = q - c - e`
with $`|e| < \pi / 2` at every maximum $`q` of $`f_{r_1}`, and $`\Phi` preserves orientations, being
a time map of a time-dependent flow
({name}`TauCeti.isOrientationPreservingAt_continuationTransition`). These are the hypotheses of
{name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff_circleCosTwo`, which gives the
coefficients: the coefficient of $`q` in the image of $`p` is the product of the signs of $`p` and
$`q` when $`q = p + c`, and $`0` otherwise.

*The examples.* Orient the unstable lines of both maxima by $`+\partial_\theta` and both minima
negatively, as for the integral Morse differential $`I - S` of
{name}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_circleCosTwo_eq_ite`. Then each
critical point $`p` of $`f_{r_0}` goes to the critical point $`p + c` of $`f_{r_1}` with coefficient
$`1`. Let $`\rho` be smooth, $`0` for $`t \le 1/3` and $`1` for $`t \ge 2/3`.

* For the half-turn $`r = r_0 + \pi \rho`, from $`f_{r_0}` to the same function $`f_{r_0 + \pi}`,
  the integral continuation map is the identity in the fixed spatial basis: it sends the maximum
  $`p_j(r_0)` to the maximum $`p_{j + 1}(r_0 + \pi)` at the same angle, and similarly for the
  minima. In the labels $`p_j(r_0) \mapsto p_j(r_0 + \pi)` tracked along the path it is the exchange
  $`S`, in both degrees.
* For the third-turns $`\Gamma_1 = r_0 + (\pi / 3) \rho`, and $`\Gamma_2` the same from
  $`r_0 + \pi / 3`, the integral continuation map is the identity $`I` in the tracked labels, but
  for their concatenation $`\Gamma_2 \cdot \Gamma_1`, run at double speed on $`[0, 1/2]` and
  $`[1/2, 1]`, it is $`S`. The concatenation is smooth: it is
  $`r_0 + (\pi / 3) \rho (2 t) + (\pi / 3) \rho (2 t - 1)`, since $`\rho (2 t - 1) = 0` for
  $`t \le 1/2` and $`\rho (2 t) = 1` for $`t \ge 1/2`.

So $`\Phi_{\Gamma_1} = \Phi_{\Gamma_2} = I` but $`\Phi_{\Gamma_2 \cdot \Gamma_1} = S` over
$`\mathbb{Z}`: integral continuation maps do not compose strictly either. The exchange $`S` is chain
homotopic to the identity through $`K = -I`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Circle.Homology")}`TauCeti.IsAdaptedPseudoGradient.circleCosTwoExchangeHomotopy`),
so the maps agree on homology.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationCoeff_circleRotatingContinuationField)}`eventually_signedContinuationCoeff_circleRotatingContinuationField`:
  for all large rates, the integral continuation coefficients along the transition diffeomorphisms
  from beyond the window.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_circleRotatingContinuationField_single_max)}`eventually_signedContinuationMap_circleRotatingContinuationField_single_max`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_circleRotatingContinuationField_single_min)}`eventually_signedContinuationMap_circleRotatingContinuationField_single_min`:
  the integral continuation map sends each critical point $`p` to $`p + c`, weighted by the product
  of their signs.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi)}`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi)}`eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi`:
  the half-turn exchanges the tracked labels.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three)}`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi_div_three)}`eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi_div_three`:
  a third-turn keeps them.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_two_mul_pi_div_three)}`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_two_mul_pi_div_three`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_two_mul_pi_div_three)}`eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_two_mul_pi_div_three`:
  the concatenation of two third-turns exchanges them.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1–4.2 (continuation maps over $`\mathbb{Z}`).
-/

public section

open Filter Module Set
open scoped ContDiff Manifold Real

namespace TauCeti

local instance circleRotatingSignedTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

namespace IsAdaptedPseudoGradient

variable {δ r₀ r₁ t₀ t₁ C : ℝ} {r : ℝ → ℝ} {X : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hX : IsAdaptedPseudoGradient (circleCosTwo δ 0) X) (hr : ContDiff ℝ ∞ r)

/-- The flow of the rotation of {lean}`X` by {lean}`r`, adapted to the rotation of
$`\delta \cos (2 \theta)`, is its flow adapted to $`\delta \cos (2 (\theta - r))`: both are the flow
of the same field. -/
private theorem flow_circleRotatedField_eq (r : ℝ) :
    (hX.circleRotatedField r).flow = (hX.circleRotatedField_circleCosTwo r).flow :=
  Flow.ext fun t y ↦ by rw [flow_apply, flow_apply]

/-! ### The transition diffeomorphism at the critical points -/

section Transition

variable (ht₀ : t₀ ∈ Ioo 0 1) (ht₁ : t₁ ∈ Ioo 0 1) (hr₀ : ∀ t ≤ t₀, r t = r₀)
  (hr₁ : ∀ t ≥ t₁, r t = r₁) (hδ : 0 < δ) (hC : 0 < C) {n : ℤ} {ε : ℝ}
  (hε : |r₁ - r₀ - n * π| + ε ≤ π / 2) {a b : ℝ}
  (ha : a ≤ (intervalBaseTimeCoordinate t₀ - 1) / C)
  (hb : (intervalBaseTimeCoordinate t₁ + 1) / C ≤ b)
include ht₀ ht₁ hr₀ hr₁ hδ hC hε ha hb

/-- *The transition diffeomorphism near the minima.* If the window flow, from
$`s_0 = (U(t_0) - 1) / C` to $`s_1 = (U(t_1) + 1) / C`, moves every angle by less than {lean}`ε`,
where $`|c| + \varepsilon \le \pi / 2` for the residual rotation $`c = r_1 - r_0 - n \pi`, then the
transition diffeomorphism from $`a \le s_0` to $`b \ge s_1` moves each minimum $`p` of $`f_{r_0}` to
$`p + c + e` with $`|e| < \pi / 2`. -/
private theorem exists_continuationTransition_circleCosTwoMin_eq
    (hdrift : ∀ θ, dist (timeDependentFlowOf
      (continuationSpaceField C (circleRotatingContinuationField X r C))
        ((intervalBaseTimeCoordinate t₀ - 1) / C) ((intervalBaseTimeCoordinate t₁ + 1) / C) θ)
          θ < ε)
    (i : Fin 2) :
    ∃ e, |e| < π / 2 ∧
      continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C) a b
          (circleCosTwoMin r₀ i) =
        circleCosTwoMin r₀ i + ((r₁ - r₀ - n * π + e : ℝ) : AddCircle (2 * π)) := by
  -- The minimum `p + c` of `f_{r₁}`.
  obtain ⟨k, hk⟩ := exists_circleCosTwoMin_eq_add r₀ r₁ n i
  set c := r₁ - r₀ - n * π with hc
  rw [continuationTransition_circleRotatingContinuationField_apply hX hr ht₀ ht₁ hr₀ hr₁ hC
    (div_lt_div_of_pos_right (by linarith) hC) (div_lt_div_of_pos_right (by linarith) hC) ha hb,
    flow_circleRotatedField_eq hX, flow_circleRotatedField_eq hX,
    (hX.circleRotatedField_circleCosTwo r₀).flow_apply_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 (circleCosTwoMin_mem_criticalPoints δ r₀ i))]
  -- The window moves the minimum `p` to `p + e'` with `|e'| < ε`.
  obtain ⟨e', he', hwin⟩ :=
    AddCircle.exists_abs_lt_and_eq_add_of_dist_lt (hdrift (circleCosTwoMin r₀ i))
  rw [hwin]
  -- `p + e'` lies on the arc around the minimum `p + c` of `f_{r₁}`, its stable manifold.
  have hmem : circleCosTwoMin r₀ i + (e' : AddCircle (2 * π)) ∈
      (hX.circleRotatedField_circleCosTwo r₁).flow.stableSet (circleCosTwoMin r₁ k) := by
    have h := (hX.circleRotatedField_circleCosTwo r₁).coe_mem_stableSet_circleCosTwo_of_mem_Ioo hδ
      (n := (i : ℕ) - n) (y := r₀ + π / 2 + i * π + e')
      ⟨by push_cast; linarith [abs_lt.1 he', le_abs_self c, neg_abs_le c],
        by push_cast; linarith [abs_lt.1 he', le_abs_self c, neg_abs_le c]⟩
    rw [hk, circleCosTwoMin_def, ← AddCircle.coe_add, ← AddCircle.coe_add]
    convert h using 3
    rw [hc]
    push_cast
    ring
  -- Read off a real lift of the image on that arc.
  obtain ⟨y, hy, hyx⟩ := (mem_stableSet_circleCosTwoMin_iff hδ
    (hX.circleRotatedField_circleCosTwo r₁) k).1
    ((Flow.apply_mem_stableSet_iff _ (b - (intervalBaseTimeCoordinate t₁ + 1) / C)).2 hmem)
  refine ⟨y - (r₁ + π / 2 + k * π), abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  rw [← hyx, AddCircle.coe_add, ← add_assoc, ← hk, circleCosTwoMin_def, ← AddCircle.coe_add]
  congr 1
  ring

/-- *The transition diffeomorphism near the maxima.* If the window flow, from
$`s_1 = (U(t_1) + 1) / C` back to $`s_0 = (U(t_0) - 1) / C`, moves every angle by less than
{lean}`ε`, where $`|c| + \varepsilon \le \pi / 2` for the residual rotation
$`c = r_1 - r_0 - n \pi`, then the inverse of the transition diffeomorphism from $`a \le s_0` to
$`b \ge s_1` moves each maximum $`q` of $`f_{r_1}` to $`q - c - e` with $`|e| < \pi / 2`. -/
private theorem exists_continuationTransition_symm_circleCosTwoMax_eq
    (hdrift : ∀ θ, dist (timeDependentFlowOf
      (continuationSpaceField C (circleRotatingContinuationField X r C))
        ((intervalBaseTimeCoordinate t₁ + 1) / C) ((intervalBaseTimeCoordinate t₀ - 1) / C) θ)
          θ < ε)
    (j : Fin 2) :
    ∃ e, |e| < π / 2 ∧
      (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C) a
          b).symm (circleCosTwoMax r₁ j) =
        circleCosTwoMax r₁ j - ((r₁ - r₀ - n * π + e : ℝ) : AddCircle (2 * π)) := by
  -- The maximum `q - c` of `f_{r₀}`, the rotation of `q` by `r₀ - r₁ + n π`.
  obtain ⟨k, hk⟩ := exists_circleCosTwoMax_eq_add r₁ r₀ (-n) j
  rw [show r₀ - r₁ - ((-n : ℤ) : ℝ) * π = -(r₁ - r₀ - n * π) by push_cast; ring,
    AddCircle.coe_neg, ← sub_eq_add_neg] at hk
  set c := r₁ - r₀ - n * π with hc
  rw [continuationTransition_circleRotatingContinuationField_symm_apply hX hr ht₀ ht₁ hr₀ hr₁ hC
    (div_lt_div_of_pos_right (by linarith) hC) (div_lt_div_of_pos_right (by linarith) hC) ha hb,
    flow_circleRotatedField_eq hX, flow_circleRotatedField_eq hX,
    (hX.circleRotatedField_circleCosTwo r₁).flow_apply_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 (circleCosTwoMax_mem_criticalPoints δ r₁ j))]
  -- The window moves the maximum `q` back to `q + e'` with `|e'| < ε`.
  obtain ⟨e', he', hwin⟩ :=
    AddCircle.exists_abs_lt_and_eq_add_of_dist_lt (hdrift (circleCosTwoMax r₁ j))
  rw [hwin]
  -- `q + e'` lies on the arc around the maximum `q - c` of `f_{r₀}`, its unstable manifold.
  have hmem : circleCosTwoMax r₁ j + (e' : AddCircle (2 * π)) ∈
      (hX.circleRotatedField_circleCosTwo r₀).flow.unstableSet (circleCosTwoMax r₀ k) := by
    have h := (hX.circleRotatedField_circleCosTwo r₀).coe_mem_unstableSet_circleCosTwo_of_mem_Ioo
      hδ (n := (j : ℕ) + n) (y := r₁ + j * π + e')
      ⟨by push_cast; linarith [abs_lt.1 he', le_abs_self c, neg_abs_le c],
        by push_cast; linarith [abs_lt.1 he', le_abs_self c, neg_abs_le c]⟩
    rw [hk, circleCosTwoMax_def, ← AddCircle.coe_add, ← AddCircle.coe_sub]
    convert h using 3
    rw [hc]
    push_cast
    ring
  -- Read off a real lift of the image on that arc.
  obtain ⟨y, hy, hyx⟩ := (mem_unstableSet_circleCosTwoMax_iff hδ
    (hX.circleRotatedField_circleCosTwo r₀) k).1
    ((Flow.apply_mem_unstableSet_iff _ (a - (intervalBaseTimeCoordinate t₀ - 1) / C)).2 hmem)
  refine ⟨r₀ + k * π - y, abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
  rw [← hyx, AddCircle.coe_add, ← sub_sub, ← hk, circleCosTwoMax_def, ← AddCircle.coe_sub]
  congr 1
  ring

end Transition

/-! ### The integral continuation coefficients -/

section Coeff

variable (ht₀ : t₀ ∈ Ioo 0 1) (ht₁ : t₁ ∈ Ioo 0 1) (hr₀ : ∀ t ≤ t₀, r t = r₀)
  (hr₁ : ∀ t ≥ t₁, r t = r₁) (hδ : 0 < δ)
  (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))
  (𝔬₁ : MorseOrientation (circleCosTwo δ r₁) (circleRotatedField X r₁))
include ht₀ ht₁ hr₀ hr₁ hδ

open scoped Classical in
/-- *The integral continuation coefficients of a rotating continuation field.* Let {lean}`X` be a
pseudo-gradient adapted to $`\delta \cos (2 \theta)` with $`\delta > 0`, let {lean}`r` be a smooth
path of angles, {lean}`r₀` for $`t \le t_0` and {lean}`r₁` for $`t \ge t_1`, with
$`t_0, t_1 \in (0, 1)`, and let {lean}`n` be an integer with $`|c| < \pi / 2`, where
$`c = r_1 - r_0 - n \pi`. For all large rates $`C`, and all times $`a` before $`(U(t_0) - 1) / C`
and $`b` after $`(U(t_1) + 1) / C`, the coefficient of a critical point $`q` of $`f_{r_1}` in the
image of a critical point $`p` of $`f_{r_0}` under the integral continuation map along the
transition diffeomorphism of the rotating continuation field from $`a` to $`b` is the product of the
signs of $`p` and $`q` when $`q = p + c`, and $`0` otherwise. The sign of a critical point is its
augmentation sign at a minimum and its fundamental sign for {lean}`oM` at a maximum, the other
summand being $`0`. -/
theorem eventually_signedContinuationCoeff_circleRotatingContinuationField (n : ℤ)
    (hn : |r₁ - r₀ - n * π| < π / 2)
    (oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate t₀ - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate t₁ + 1) / C,
      ∀ (p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₀))
        (q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₁)),
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationCoeff
            (hX.circleRotatedField_circleCosTwo r₁) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C)
              a b) p q =
          if (q : AddCircle (2 * π)) = p + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)) then
            (𝔬₀.augmentationSign p +
                (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM p) *
              (𝔬₁.augmentationSign q +
                (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM q)
          else 0 := by
  -- Make the window drift smaller than `π / 2 - |c|`.
  have hε : |r₁ - r₀ - n * π| + (π / 2 - |r₁ - r₀ - n * π|) ≤ π / 2 := by linarith
  filter_upwards [eventually_gt_atTop 0,
    eventually_dist_timeDependentFlowOf_circleRotatingContinuationField_lt hX.contMDiff hr t₀ t₁
      (sub_pos.2 hn)] with C hC hdrift a ha b hb p q
  exact signedContinuationCoeff_circleCosTwo _ _ 𝔬₀ 𝔬₁ _ hδ hδ n oM
    (exists_continuationTransition_circleCosTwoMin_eq hX hr ht₀ ht₁ hr₀ hr₁ hδ hC hε ha hb
      fun θ ↦ (hdrift θ).1)
    (exists_continuationTransition_symm_circleCosTwoMax_eq hX hr ht₀ ht₁ hr₀ hr₁ hδ hC hε ha hb
      fun θ ↦ (hdrift θ).2)
    (fun j ↦ isOrientationPreservingAt_continuationTransition _ oM a b _) p q

/-- *A rotating continuation field sends a maximum to its residual rotation.* In the setting of
{name}`IsAdaptedPseudoGradient.eventually_signedContinuationCoeff_circleRotatingContinuationField`,
if the maximum $`p_j(r_1)` of $`f_{r_1}` is the rotation by $`c = r_1 - r_0 - n \pi` of the maximum
$`p_i(r_0)` of $`f_{r_0}`, then for all large rates $`C` the integral continuation map along the
transition diffeomorphisms from beyond the window sends $`p_i(r_0)` to $`p_j(r_1)`, weighted by the
product of their fundamental signs. -/
theorem eventually_signedContinuationMap_circleRotatingContinuationField_single_max
    (n : ℤ) (hn : |r₁ - r₀ - n * π| < π / 2)
    (oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) {i j : Fin 2}
    (hij : circleCosTwoMax r₁ j =
      circleCosTwoMax r₀ i + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate t₀ - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate t₁ + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo r₁) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C)
              a b) (isMorse_circleCosTwo hδ.ne' r₁) R
            (Finsupp.single (circleCosTwoMaxCrit δ r₀ i) 1) =
          Finsupp.single (circleCosTwoMaxCrit δ r₁ j)
            (((hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
                (circleCosTwoMaxCrit δ r₀ i) *
              (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁ oM
                (circleCosTwoMaxCrit δ r₁ j) : ℤ) : R) := by
  filter_upwards [eventually_signedContinuationCoeff_circleRotatingContinuationField hX hr ht₀ ht₁
    hr₀ hr₁ hδ 𝔬₀ 𝔬₁ n hn oM] with C hC a ha b hb
  ext q
  rw [signedContinuationMap_single_apply, hC a ha b hb, Finsupp.single_apply, one_mul]
  by_cases hq : circleCosTwoMaxCrit δ r₁ j = q
  · subst hq
    rw [ite_eq_left (by rw [coe_circleCosTwoMaxCrit, coe_circleCosTwoMaxCrit, hij]),
      ite_eq_left rfl,
      MorseOrientation.augmentationSign_of_morseIndex_ne_zero _ (by
        rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero),
      MorseOrientation.augmentationSign_of_morseIndex_ne_zero _ (by
        rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero), zero_add, zero_add]
  · rw [ite_eq_right fun h ↦ hq (Subtype.ext (by
        rw [coe_circleCosTwoMaxCrit, hij, h, coe_circleCosTwoMaxCrit])), ite_eq_right (Ne.symm hq),
      Int.cast_zero]

/-- *A rotating continuation field sends a minimum to its residual rotation.* In the setting of
{name}`IsAdaptedPseudoGradient.eventually_signedContinuationCoeff_circleRotatingContinuationField`,
if the minimum $`q_j(r_1)` of $`f_{r_1}` is the rotation by $`c = r_1 - r_0 - n \pi` of the minimum
$`q_i(r_0)` of $`f_{r_0}`, then for all large rates $`C` the integral continuation map along the
transition diffeomorphisms from beyond the window sends $`q_i(r_0)` to $`q_j(r_1)`, weighted by the
product of their augmentation signs. -/
theorem eventually_signedContinuationMap_circleRotatingContinuationField_single_min
    (n : ℤ) (hn : |r₁ - r₀ - n * π| < π / 2) {i j : Fin 2}
    (hij : circleCosTwoMin r₁ j =
      circleCosTwoMin r₀ i + ((r₁ - r₀ - n * π : ℝ) : AddCircle (2 * π)))
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate t₀ - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate t₁ + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo r₁) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff hr C)
              a b) (isMorse_circleCosTwo hδ.ne' r₁) R
            (Finsupp.single (circleCosTwoMinCrit δ r₀ i) 1) =
          Finsupp.single (circleCosTwoMinCrit δ r₁ j)
            ((𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ i) *
              𝔬₁.augmentationSign (circleCosTwoMinCrit δ r₁ j) : ℤ) : R) := by
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  filter_upwards [eventually_signedContinuationCoeff_circleRotatingContinuationField hX hr ht₀ ht₁
    hr₀ hr₁ hδ 𝔬₀ 𝔬₁ n hn oM] with C hC a ha b hb
  ext q
  rw [signedContinuationMap_single_apply, hC a ha b hb, Finsupp.single_apply, one_mul]
  by_cases hq : circleCosTwoMinCrit δ r₁ j = q
  · subst hq
    rw [ite_eq_left (by rw [coe_circleCosTwoMinCrit, coe_circleCosTwoMinCrit, hij]),
      ite_eq_left rfl,
      fundamentalSign_of_morseIndex_ne (by
        rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one),
      fundamentalSign_of_morseIndex_ne (by
        rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one),
      add_zero, add_zero]
  · rw [ite_eq_right fun h ↦ hq (Subtype.ext (by
        rw [coe_circleCosTwoMinCrit, hij, h, coe_circleCosTwoMinCrit])), ite_eq_right (Ne.symm hq),
      Int.cast_zero]

end Coeff

/-! ### The rotation paths -/

/-- The rotation path $`r_0 + \kappa \rho` is {lean}`r₀` up to $`t = 1/3`. -/
private theorem rotation_eq_of_le {ρ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 3, ρ t = 0) {r₀ κ t : ℝ}
    (ht : t ≤ 1 / 3) :
    r₀ + κ * ρ t = r₀ := by
  rw [h0 t ht, mul_zero, add_zero]

/-- The rotation path $`r_0 + \kappa \rho` is $`r_0 + \kappa` from $`t = 2/3` on. -/
private theorem rotation_eq_of_ge {ρ : ℝ → ℝ} (h1 : ∀ t ≥ 2 / 3, ρ t = 1) {r₀ κ t : ℝ}
    (ht : t ≥ 2 / 3) :
    r₀ + κ * ρ t = r₀ + κ := by
  rw [h1 t ht, mul_one]

/-! ### The half-turn and the third-turn -/

/-- The half-turn carries the maximum $`p_j` to the maximum $`p_{j + 1}` of the rotation by $`\pi`,
with no residual rotation. -/
private theorem circleCosTwoMax_add_pi_shift (r₀ : ℝ) (j : Fin 2) :
    circleCosTwoMax (r₀ + π) (j + 1) =
      circleCosTwoMax r₀ j + ((r₀ + π - r₀ - ((1 : ℤ) : ℝ) * π : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMax_add_pi, add_assoc, show (1 : Fin 2) + 1 = 0 by decide, add_zero,
    show r₀ + π - r₀ - ((1 : ℤ) : ℝ) * π = 0 by push_cast; ring, AddCircle.coe_zero, add_zero]

/-- The half-turn carries the minimum $`q_j` to the minimum $`q_{j + 1}` of the rotation by $`\pi`,
with no residual rotation. -/
private theorem circleCosTwoMin_add_pi_shift (r₀ : ℝ) (j : Fin 2) :
    circleCosTwoMin (r₀ + π) (j + 1) =
      circleCosTwoMin r₀ j + ((r₀ + π - r₀ - ((1 : ℤ) : ℝ) * π : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMin_add_pi, add_assoc, show (1 : Fin 2) + 1 = 0 by decide, add_zero,
    show r₀ + π - r₀ - ((1 : ℤ) : ℝ) * π = 0 by push_cast; ring, AddCircle.coe_zero, add_zero]

/-- The residual rotation $`\pi / 3` of a third-turn is less than $`\pi / 2` in absolute value. -/
private theorem abs_pi_div_three_sub_lt (r₀ : ℝ) :
    |r₀ + π / 3 - r₀ - ((0 : ℤ) : ℝ) * π| < π / 2 := by
  rw [Int.cast_zero, zero_mul, sub_zero, add_sub_cancel_left,
    abs_of_pos (div_pos Real.pi_pos three_pos)]
  linarith [Real.pi_pos]

/-! ### Two third-turns -/

/-- The concatenation $`r_0 + (\pi / 3) \rho (2 t) + (\pi / 3) \rho (2 t - 1)` of two third-turns is
{lean}`r₀` up to $`t = 1/6`. -/
private theorem concat_eq_of_le {ρ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 3, ρ t = 0) {r₀ t : ℝ}
    (ht : t ≤ 1 / 6) :
    r₀ + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1) = r₀ := by
  rw [h0 _ (by linarith), h0 _ (by linarith), mul_zero, add_zero, add_zero]

/-- The concatenation $`r_0 + (\pi / 3) \rho (2 t) + (\pi / 3) \rho (2 t - 1)` of two third-turns is
$`r_0 + 2 \pi / 3` from $`t = 5/6` on. -/
private theorem concat_eq_of_ge {ρ : ℝ → ℝ} (h1 : ∀ t ≥ 2 / 3, ρ t = 1) {r₀ t : ℝ}
    (ht : t ≥ 5 / 6) :
    r₀ + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1) = r₀ + 2 * π / 3 := by
  rw [h1 _ (by linarith), h1 _ (by linarith)]
  ring

/-- The residual rotation $`2 \pi / 3 - \pi` of two third-turns carries the maximum $`p_j` to the
maximum $`p_{j + 1}` of the rotation by $`2 \pi / 3`. -/
private theorem circleCosTwoMax_add_two_mul_pi_div_three (r₀ : ℝ) (j : Fin 2) :
    circleCosTwoMax (r₀ + 2 * π / 3) (j + 1) =
      circleCosTwoMax r₀ j +
        ((r₀ + 2 * π / 3 - r₀ - ((1 : ℤ) : ℝ) * π : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMax_add_coe, ← circleCosTwoMax_add_pi, circleCosTwoMax_def, circleCosTwoMax_def]
  exact AddCircle.coe_eq_coe_iff_exists_zsmul.2 ⟨1, by rw [one_zsmul]; push_cast; ring⟩

/-- The residual rotation $`2 \pi / 3 - \pi` of two third-turns carries the minimum $`q_j` to the
minimum $`q_{j + 1}` of the rotation by $`2 \pi / 3`. -/
private theorem circleCosTwoMin_add_two_mul_pi_div_three (r₀ : ℝ) (j : Fin 2) :
    circleCosTwoMin (r₀ + 2 * π / 3) (j + 1) =
      circleCosTwoMin r₀ j +
        ((r₀ + 2 * π / 3 - r₀ - ((1 : ℤ) : ℝ) * π : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMin_add_coe, ← circleCosTwoMin_add_pi, circleCosTwoMin_def, circleCosTwoMin_def]
  exact AddCircle.coe_eq_coe_iff_exists_zsmul.2 ⟨1, by rw [one_zsmul]; push_cast; ring⟩

/-- The residual rotation $`2 \pi / 3 - \pi` of two third-turns is less than $`\pi / 2` in absolute
value. -/
private theorem abs_two_mul_pi_div_three_sub_lt (r₀ : ℝ) :
    |r₀ + 2 * π / 3 - r₀ - ((1 : ℤ) : ℝ) * π| < π / 2 := by
  rw [Int.cast_one, one_mul, add_sub_cancel_left, abs_lt]
  constructor <;> linarith [Real.pi_pos]

/-! ### The examples -/

section Examples

variable {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ t ≤ 1 / 3, ρ t = 0) (h1 : ∀ t ≥ 2 / 3, ρ t = 1)
  (hδ : 0 < δ) (oM : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
include hρ h0 h1 hδ

/-- *The half-turn exchanges the tracked maxima, over $`\mathbb{Z}`.* For the path
$`r = r_0 + \pi \rho`, from $`f_{r_0}` to the same function $`f_{r_0 + \pi}`, and orientations of
the maxima for which their fundamental signs are $`1`, for all large rates $`C` the integral
continuation map sends the maximum $`p_j(r_0)` to the maximum $`p_{j + 1}(r_0 + \pi)` at the same
angle: in the fixed spatial basis it is the identity, while in the labels tracked along the path it
is the exchange $`S`. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi
    (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π)) (circleRotatedField X (r₀ + π))) (j : Fin 2)
    (h𝔬₀ : (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
      (circleCosTwoMaxCrit δ r₀ j) = 1)
    (h𝔬₁ : (hX.circleRotatedField_circleCosTwo (r₀ + π)).fundamentalSign 𝔬₁ oM
      (circleCosTwoMaxCrit δ (r₀ + π) (j + 1)) = 1)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 3) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (2 / 3) + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo (r₀ + π)) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦ r₀ + π * ρ t) C) a b)
            (isMorse_circleCosTwo hδ.ne' (r₀ + π)) R
            (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
          Finsupp.single (circleCosTwoMaxCrit δ (r₀ + π) (j + 1)) 1 := by
  filter_upwards [eventually_signedContinuationMap_circleRotatingContinuationField_single_max hX
    (r := fun t ↦ r₀ + π * ρ t) (by fun_prop) (t₀ := 1 / 3) (t₁ := 2 / 3) (by norm_num)
    (by norm_num) (fun t ht ↦ rotation_eq_of_le h0 ht)
    (fun t ht ↦ rotation_eq_of_ge h1 ht) hδ 𝔬₀ 𝔬₁ 1 (by simp [Real.pi_pos]) oM (i := j)
    (j := j + 1)
    (circleCosTwoMax_add_pi_shift r₀ j)
    R] with C hC a ha b hb
  rw [hC a ha b hb, h𝔬₀, h𝔬₁, mul_one, Int.cast_one]

/-- *The half-turn exchanges the tracked minima, over $`\mathbb{Z}`.* For the path
$`r = r_0 + \pi \rho`, and orientations of the minima for which their augmentation signs are $`-1`,
for all large rates $`C` the integral continuation map sends the minimum $`q_j(r_0)` to the minimum
$`q_{j + 1}(r_0 + \pi)` at the same angle, not to the minimum $`q_j(r_0 + \pi)` tracked from it
along the path. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi
    (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π)) (circleRotatedField X (r₀ + π))) (j : Fin 2)
    (h𝔬₀ : 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ j) = -1)
    (h𝔬₁ : 𝔬₁.augmentationSign (circleCosTwoMinCrit δ (r₀ + π) (j + 1)) = -1)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 3) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (2 / 3) + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo (r₀ + π)) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦ r₀ + π * ρ t) C) a b)
            (isMorse_circleCosTwo hδ.ne' (r₀ + π)) R
            (Finsupp.single (circleCosTwoMinCrit δ r₀ j) 1) =
          Finsupp.single (circleCosTwoMinCrit δ (r₀ + π) (j + 1)) 1 := by
  filter_upwards [eventually_signedContinuationMap_circleRotatingContinuationField_single_min hX
    (r := fun t ↦ r₀ + π * ρ t) (by fun_prop) (t₀ := 1 / 3) (t₁ := 2 / 3) (by norm_num)
    (by norm_num) (fun t ht ↦ rotation_eq_of_le h0 ht)
    (fun t ht ↦ rotation_eq_of_ge h1 ht) hδ 𝔬₀ 𝔬₁ 1 (by simp [Real.pi_pos]) (i := j)
    (j := j + 1)
    (circleCosTwoMin_add_pi_shift r₀ j)
    R] with C hC a ha b hb
  rw [hC a ha b hb, h𝔬₀, h𝔬₁]
  norm_num

/-- *A third of a turn agrees with the tracked maxima, over $`\mathbb{Z}`.* For the path
$`r = r_0 + (\pi / 3) \rho`, and orientations of the maxima for which their fundamental signs are
$`1`, for all large rates $`C` the integral continuation map sends the maximum $`p_j(r_0)` to the
maximum $`p_j(r_0 + \pi / 3)` tracked from it: in the tracked labels it is the identity. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three
    (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π / 3)) (circleRotatedField X (r₀ + π / 3)))
    (j : Fin 2)
    (h𝔬₀ : (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
      (circleCosTwoMaxCrit δ r₀ j) = 1)
    (h𝔬₁ : (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)).fundamentalSign 𝔬₁ oM
      (circleCosTwoMaxCrit δ (r₀ + π / 3) j) = 1)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 3) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (2 / 3) + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦ r₀ + π / 3 * ρ t) C) a b)
            (isMorse_circleCosTwo hδ.ne' (r₀ + π / 3)) R
            (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
          Finsupp.single (circleCosTwoMaxCrit δ (r₀ + π / 3) j) 1 := by
  filter_upwards [eventually_signedContinuationMap_circleRotatingContinuationField_single_max hX
    (r := fun t ↦ r₀ + π / 3 * ρ t) (by fun_prop) (t₀ := 1 / 3) (t₁ := 2 / 3) (by norm_num)
    (by norm_num) (fun t ht ↦ rotation_eq_of_le h0 ht)
    (fun t ht ↦ rotation_eq_of_ge h1 ht) hδ 𝔬₀ 𝔬₁ 0
    (abs_pi_div_three_sub_lt r₀) oM (i := j) (j := j)
    (by rw [Int.cast_zero, zero_mul, sub_zero, add_sub_cancel_left, circleCosTwoMax_add_coe]) R]
    with C hC a ha b hb
  rw [hC a ha b hb, h𝔬₀, h𝔬₁, mul_one, Int.cast_one]

/-- *A third of a turn agrees with the tracked minima, over $`\mathbb{Z}`.* For the path
$`r = r_0 + (\pi / 3) \rho`, and orientations of the minima for which their augmentation signs are
$`-1`, for all large rates $`C` the integral continuation map sends the minimum $`q_j(r_0)` to the
minimum $`q_j(r_0 + \pi / 3)` tracked from it: in the tracked labels it is the identity. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi_div_three
    (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + π / 3)) (circleRotatedField X (r₀ + π / 3)))
    (j : Fin 2) (h𝔬₀ : 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ j) = -1)
    (h𝔬₁ : 𝔬₁.augmentationSign (circleCosTwoMinCrit δ (r₀ + π / 3) j) = -1)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 3) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (2 / 3) + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo (r₀ + π / 3)) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦ r₀ + π / 3 * ρ t) C) a b)
            (isMorse_circleCosTwo hδ.ne' (r₀ + π / 3)) R
            (Finsupp.single (circleCosTwoMinCrit δ r₀ j) 1) =
          Finsupp.single (circleCosTwoMinCrit δ (r₀ + π / 3) j) 1 := by
  filter_upwards [eventually_signedContinuationMap_circleRotatingContinuationField_single_min hX
    (r := fun t ↦ r₀ + π / 3 * ρ t) (by fun_prop) (t₀ := 1 / 3) (t₁ := 2 / 3) (by norm_num)
    (by norm_num) (fun t ht ↦ rotation_eq_of_le h0 ht)
    (fun t ht ↦ rotation_eq_of_ge h1 ht) hδ 𝔬₀ 𝔬₁ 0
    (abs_pi_div_three_sub_lt r₀) (i := j) (j := j)
    (by rw [Int.cast_zero, zero_mul, sub_zero, add_sub_cancel_left, circleCosTwoMin_add_coe]) R]
    with C hC a ha b hb
  rw [hC a ha b hb, h𝔬₀, h𝔬₁]
  norm_num

/-- *The concatenation of two third-turns exchanges the tracked maxima, over $`\mathbb{Z}`.* Let
$`\Gamma_1 = r_0 + (\pi / 3) \rho` and $`\Gamma_2 = r_0 + \pi / 3 + (\pi / 3) \rho` be the
third-turns, and run them at double speed on $`[0, 1/2]` and $`[1/2, 1]`: their concatenation is
$`r_0 + (\pi / 3) \rho (2 t) + (\pi / 3) \rho (2 t - 1)`, since $`\rho (2 t - 1) = 0` for
$`t \le 1/2` and $`\rho (2 t) = 1` for $`t \ge 1/2`. For orientations of the maxima for which their
fundamental signs are $`1`, for all large rates $`C` its integral continuation map sends the maximum
$`p_j(r_0)` to the maximum $`p_{j + 1}(r_0 + 2 \pi / 3)`, not to the maximum $`p_j(r_0 + 2 \pi / 3)`
tracked from it. Each third-turn agrees with the tracked labels
({name}`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three`), but their
concatenation exchanges them: integral continuation maps do not compose strictly. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_two_mul_pi_div_three
    (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + 2 * π / 3))
      (circleRotatedField X (r₀ + 2 * π / 3)))
    (j : Fin 2)
    (h𝔬₀ : (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀ oM
      (circleCosTwoMaxCrit δ r₀ j) = 1)
    (h𝔬₁ : (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)).fundamentalSign 𝔬₁ oM
      (circleCosTwoMaxCrit δ (r₀ + 2 * π / 3) (j + 1)) = 1)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 6) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (5 / 6) + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦
                r₀ + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1)) C) a b)
            (isMorse_circleCosTwo hδ.ne' (r₀ + 2 * π / 3)) R
            (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
          Finsupp.single (circleCosTwoMaxCrit δ (r₀ + 2 * π / 3) (j + 1)) 1 := by
  filter_upwards [eventually_signedContinuationMap_circleRotatingContinuationField_single_max hX
    (r := fun t ↦ r₀ + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1)) (by fun_prop) (t₀ := 1 / 6)
    (t₁ := 5 / 6) (by norm_num) (by norm_num) (fun t ht ↦ concat_eq_of_le h0 ht)
    (fun t ht ↦ concat_eq_of_ge h1 ht) hδ 𝔬₀ 𝔬₁ 1 (abs_two_mul_pi_div_three_sub_lt r₀) oM
    (i := j) (j := j + 1) (circleCosTwoMax_add_two_mul_pi_div_three r₀ j) R]
    with C hC a ha b hb
  rw [hC a ha b hb, h𝔬₀, h𝔬₁, mul_one, Int.cast_one]

/-- *The concatenation of two third-turns exchanges the tracked minima, over $`\mathbb{Z}`.* For the
concatenation $`r_0 + (\pi / 3) \rho (2 t) + (\pi / 3) \rho (2 t - 1)` of the third-turns
$`r_0 + (\pi / 3) \rho` and $`r_0 + \pi / 3 + (\pi / 3) \rho`, and orientations of the minima for
which their augmentation signs are $`-1`, for all large rates $`C` the integral continuation map
sends the minimum $`q_j(r_0)` to the minimum $`q_{j + 1}(r_0 + 2 \pi / 3)`, not to the minimum
$`q_j(r_0 + 2 \pi / 3)` tracked from it. -/
theorem eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_two_mul_pi_div_three
    (𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀))
    (𝔬₁ : MorseOrientation (circleCosTwo δ (r₀ + 2 * π / 3))
      (circleRotatedField X (r₀ + 2 * π / 3)))
    (j : Fin 2) (h𝔬₀ : 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ j) = -1)
    (h𝔬₁ : 𝔬₁.augmentationSign (circleCosTwoMinCrit δ (r₀ + 2 * π / 3) (j + 1)) = -1)
    (R : Type*) [Ring R] :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 6) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (5 / 6) + 1) / C,
        (hX.circleRotatedField_circleCosTwo r₀).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo (r₀ + 2 * π / 3)) 𝔬₀ 𝔬₁
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦
                r₀ + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1)) C) a b)
            (isMorse_circleCosTwo hδ.ne' (r₀ + 2 * π / 3)) R
            (Finsupp.single (circleCosTwoMinCrit δ r₀ j) 1) =
          Finsupp.single (circleCosTwoMinCrit δ (r₀ + 2 * π / 3) (j + 1)) 1 := by
  filter_upwards [eventually_signedContinuationMap_circleRotatingContinuationField_single_min hX
    (r := fun t ↦ r₀ + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1)) (by fun_prop) (t₀ := 1 / 6)
    (t₁ := 5 / 6) (by norm_num) (by norm_num) (fun t ht ↦ concat_eq_of_le h0 ht)
    (fun t ht ↦ concat_eq_of_ge h1 ht) hδ 𝔬₀ 𝔬₁ 1 (abs_two_mul_pi_div_three_sub_lt r₀)
    (i := j) (j := j + 1) (circleCosTwoMin_add_two_mul_pi_div_three r₀ j) R]
    with C hC a ha b hb
  rw [hC a ha b hb, h𝔬₀, h𝔬₁]
  norm_num

end Examples

end IsAdaptedPseudoGradient

end TauCeti
