/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.QuadraticCorrection
public import TauCeti.Analysis.Sobolev.QuasilinearSection
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.ContinuousMap.Bounded.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# Zeros of a quasilinear section near an approximate solution

Let $`S` = {name}`TauCeti.quasilinearSection` applied to $`e`, $`A`, $`G`, $`w` and $`b` be the
quasilinear section of the operator $`F(u) = \partial s u + A(z, u) \partial t u + G(z, u)` around a
reference map $`w`, on a space $`X` of $`L^p(\mu)` jets $`x = (\xi, \xi_s, \xi_t)` whose values have
the continuous representatives $`e`, such as $`W^{1,p}` of the cylinder or of the strip for
$`p > 2`. When $`b = \partial t w`, on jets of differentiable sections it is $`F(w + \xi) - F(w)`.
When $`w` is only an approximate solution, as a pre-glued map is, the defect $`F(w)` is a small
element $`c` of $`L^p`, and for $`b = \partial t w` the maps $`w + \xi` solving $`F(w + \xi) = 0`
weakly near $`w` are the zeros of $`x \mapsto c + S x`. This file finds them by the Newton
iteration, given a bounded right inverse of the linearization $`D_0` =
{name}`TauCeti.quasilinearLinearization` applied to $`e`, $`A`, $`A'`, $`G'`, $`w`, $`b` and $`0` of
$`S` at the reference map.

*The linearization is Lipschitz in the base point.* If the coefficients $`A`, $`A'` and $`G'` are
Lipschitz in the value $`y`, uniformly in the domain point $`z`, and $`A'` is bounded, then the
linearizations at two points $`x_0`, $`x_1` of $`X` satisfy

$`\|D_{x_0} - D_{x_1}\| \le \|e\| (K + K' + M B + N + M \|e\| \|x_1\|) \|x_0 - x_1\|`,

for Lipschitz constants $`K` of $`A`, $`M` of $`A'` and $`N` of $`G'`, a bound $`K'` on $`A'` and a
bound $`B` on $`b` ({forward}`TauCeti.norm_quasilinearLinearization_sub_le`). The coefficients enter
through their values at $`w + \xi_0` and $`w + \xi_1`, which are uniformly within
$`\|e\| \|x_0 - x_1\|` of each other, and the weak derivative $`{\xi_0}_t`, which enters the
zeroth-order term of $`D_{x_0}`, differs from $`{\xi_1}_t` by at most $`\|x_0 - x_1\|` in $`L^p`. In
particular $`D_x` is within $`\|e\| (K + K' + M B + N) \|x\|` of $`D_0`, so a right inverse $`Q` of
$`D_0` corrects, by a Neumann series, to a right inverse of $`D_x` of norm at most $`2 \|Q\|`
wherever $`2 \|Q\| \|e\| (K + K' + M B + N) \|x\| \le 1`
({forward}`TauCeti.exists_rightInverse_quasilinearLinearization_of_mul_norm_le`): surjectivity of
the linearization, with a bounded right inverse, persists on a ball around the reference map whose
radius depends only on these constants and on $`\|Q\|`.

*The Newton step.* By the quadratic mean value inequality this Lipschitz bound turns the remainder
$`S x - D_0 x` into a quadratic one, which is what the contraction argument of
{name}`TauCeti.exists_mem_range_norm_le_apply_eq_zero_of_norm_hasFDerivWithin_sub_le` needs. For
coefficients that are moreover $`C^1` in $`y`, so that $`D_x` is the derivative of $`S`
({name}`TauCeti.hasStrictFDerivAt_quasilinearSection`) and $`A` is $`K`-Lipschitz because its
derivative $`A'` is bounded by $`K' = K`, let $`Q` be a right inverse of $`D_0` and write
$`\Lambda = \|e\| (2 K + M B + N)`.

* *Existence.* If $`X` is complete and $`2 \|Q\|^2 \Lambda \|c\| < 1`, there is a zero $`x` of
  $`c + S` in the range of $`Q` with $`\|x\| \le 2 \|Q\| \|c\|`
  ({forward}`TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero`).
* *Uniqueness.* Two zeros of $`c + S` in the range of $`Q`, of norm at most $`r` with
  $`\|Q\| \Lambda r < 1`, coincide ({forward}`TauCeti.eq_of_add_quasilinearSection_eq_zero`).

So a defect of size $`\|c\|` is corrected by a section of size at most $`2 \|Q\| \|c\|`. For a
family of approximate solutions, such as pre-glued Floer cylinders with the Floer section
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Section")}`TauCeti.SymplecticForm.floerSection`,
whose coefficient bounds and right inverses are uniform in the gluing parameter, the correction
therefore tends to zero with the defect. The normalization $`x \in \operatorname{range}(Q)` singles
out one zero near $`w` among the zeros of a section whose linearization has a kernel.

*All zeros near the reference map.* The other zeros near $`w` are described by their kernel
components $`x - Q(D_0(x))`, which lie in the kernel of $`D_0`.

* *Injectivity.* Two zeros $`x`, $`y` of $`c + S` of norm at most $`r` satisfy
  $`(1 - \|Q\| \Lambda r) \|x - y\| \le \|(x - Q (D_0 x)) - (y - Q (D_0 y))\|`
  ({forward}`TauCeti.one_sub_mul_norm_sub_le_norm_sub_sub_of_add_quasilinearSection_eq_zero`).
* *Surjectivity.* If $`X` is complete, every $`k` in the kernel of $`D_0` with $`\|k\| \le \kappa`
  is the kernel component of a zero $`x` with $`\|x - k\| \le \rho`, as soon as
  $`2 \|Q\| \Lambda (\kappa + \rho) \le 1` and $`2 \|Q\| \|c\| + \|Q\| \Lambda \kappa^2 \le \rho`
  ({forward}`TauCeti.exists_norm_sub_le_add_quasilinearSection_eq_zero_and_sub_apply_eq`).

So the zeros of $`c + S` near $`0` form a Lipschitz graph over a ball in the kernel of $`D_0`, with
radii depending only on $`\|Q\|`, $`\Lambda` and $`\|c\|`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.5, on the quadratic estimate and the zeros of the
  nonlinear Cauchy–Riemann section near an approximate solution, and Chapter 10, on gluing.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
  {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V} {w b : ℝ × ℝ → V}
  {B C : ℝ} {K K' L M N : ℝ≥0}

/-! ### The linearization is Lipschitz in the base point -/

/-- The pointwise algebra of the difference of two linearizations. Let {lean}`v` be the jet of $`h`
at a point, {lean}`η` its value read through the continuous representative, {lean}`v₀`, {lean}`v₁`
the jets of $`x_0`, $`x_1` there, $`vd = v_0 - v_1`, and {lean}`u₀`, {lean}`u₁` the values
$`w + \xi_0`, $`w + \xi_1`. The difference of the pointwise expressions of the linearizations at
$`x_0` and $`x_1`, applied to $`h`, is the sum of $`(A(u_0) - A(u_1)) v_t`,
$`((A'(u_0) - A'(u_1)) v) b`, $`(G'(u_0) - G'(u_1)) v`, $`(A'(u_0) \eta) vd_t` and
$`((A'(u_0) - A'(u_1)) \eta) {v_1}_t`; bounding each term gives the stated estimate, for bounds
{lean}`D` on $`\|u_0 - u_1\|` and {lean}`H` on $`\|\eta\|`. -/
private theorem norm_linearization_sub_apply_le (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAL : ∀ z, LipschitzWith K (A z)) (hA'K : ∀ z y, ‖A' z y‖ ≤ K')
    (hA'L : ∀ z, LipschitzWith M (A' z)) (hG'L : ∀ z, LipschitzWith N (G' z)) (z : ℝ × ℝ)
    {u₀ u₁ η : V} {v v₀ v₁ vd : V × V × V} (hvd : vd = v₀ - v₁) {D H : ℝ}
    (hu : ‖u₀ - u₁‖ ≤ D) (hη : ‖η‖ ≤ H) :
    ‖v.2.1 + A z u₀ v.2.2 + A' z u₀ v.1 (b z) + G' z u₀ v.1 + A' z u₀ η v₀.2.2 -
        (v.2.1 + A z u₁ v.2.2 + A' z u₁ v.1 (b z) + G' z u₁ v.1 + A' z u₁ η v₁.2.2)‖ ≤
      D * (K + M * B + N) * ‖v‖ + K' * H * ‖vd‖ + M * D * H * ‖v₁‖ := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hu
  have hH : 0 ≤ H := (norm_nonneg _).trans hη
  have h0 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hd2 : ‖v₀.2.2 - v₁.2.2‖ ≤ ‖vd‖ := by
    rw [hvd]
    exact (norm_snd_le (v₀ - v₁).2).trans (norm_snd_le (v₀ - v₁))
  have h₁2 : ‖v₁.2.2‖ ≤ ‖v₁‖ := (norm_snd_le v₁.2).trans (norm_snd_le v₁)
  have hAd : ‖A z u₀ - A z u₁‖ ≤ K * D := ((hAL z).norm_sub_le _ _).trans (by gcongr)
  have hA'd : ‖A' z u₀ - A' z u₁‖ ≤ M * D := ((hA'L z).norm_sub_le _ _).trans (by gcongr)
  have hG'd : ‖G' z u₀ - G' z u₁‖ ≤ N * D := ((hG'L z).norm_sub_le _ _).trans (by gcongr)
  -- The difference is the sum of five terms, each linear in the difference of the coefficients
  -- or in the difference `vd` of the jets.
  have hid : v.2.1 + A z u₀ v.2.2 + A' z u₀ v.1 (b z) + G' z u₀ v.1 + A' z u₀ η v₀.2.2 -
      (v.2.1 + A z u₁ v.2.2 + A' z u₁ v.1 (b z) + G' z u₁ v.1 + A' z u₁ η v₁.2.2) =
      (A z u₀ - A z u₁) v.2.2 + (A' z u₀ - A' z u₁) v.1 (b z) + (G' z u₀ - G' z u₁) v.1 +
        A' z u₀ η (v₀.2.2 - v₁.2.2) + (A' z u₀ - A' z u₁) η v₁.2.2 := by
    simp only [sub_apply, map_sub]
    abel
  have t₁ : ‖(A z u₀ - A z u₁) v.2.2‖ ≤ K * D * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hAd h2 (norm_nonneg _) (by positivity))
  have t₂ : ‖(A' z u₀ - A' z u₁) v.1 (b z)‖ ≤ M * D * ‖v‖ * B :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hA'd h0 (norm_nonneg _) (by positivity)))
      (hbB z) (norm_nonneg _) (by positivity))
  have t₃ : ‖(G' z u₀ - G' z u₁) v.1‖ ≤ N * D * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hG'd h0 (norm_nonneg _) (by positivity))
  have t₄ : ‖A' z u₀ η (v₀.2.2 - v₁.2.2)‖ ≤ K' * H * ‖vd‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hA'K z u₀) hη (norm_nonneg _) (by positivity)))
      hd2 (norm_nonneg _) (by positivity))
  have t₅ : ‖(A' z u₀ - A' z u₁) η v₁.2.2‖ ≤ M * D * H * ‖v₁‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hA'd hη (norm_nonneg _) (by positivity)))
      h₁2 (norm_nonneg _) (by positivity))
  rw [hid]
  refine ((norm_add_le _ _).trans (add_le_add norm_add₄_le le_rfl)).trans ?_
  linarith

/-- *The linearization of the quasilinear section is Lipschitz in the base point.* Let {lean}`b` be
bounded by {lean}`B`, let {lean}`A` be bounded and {lean}`K`-Lipschitz in the value $`y` uniformly
in $`z`, let {lean}`A'` be bounded by {lean}`K'` and {lean}`M`-Lipschitz in $`y`, and let {lean}`G'`
be bounded and {lean}`N`-Lipschitz in $`y`, all three continuous in $`(z, y)` on $`U \times V`. Then
the linearizations of the quasilinear section at two points {lean}`x₀`, {lean}`x₁` of {lean}`X`
satisfy $`\|D_{x_0} - D_{x_1}\| \le \|e\| (K + K' + M B + N + M \|e\| \|x_1\|) \|x_0 - x_1\|`, with
{lean}`e` the continuous representatives of the values. The functions {lean}`A'` and {lean}`G'` need
not be the derivatives of {lean}`A` and $`G`. -/
theorem norm_quasilinearLinearization_sub_le (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hAL : ∀ z, LipschitzWith K (A z)) (hA'K : ∀ z y, ‖A' z y‖ ≤ K')
    (hA'L : ∀ z, LipschitzWith M (A' z)) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) (x₀ x₁ : X) :
    ‖quasilinearLinearization e A A' G' w b x₀ - quasilinearLinearization e A A' G' w b x₁‖ ≤
      ‖e‖ * (K + K' + M * B + N + M * ‖e‖ * ‖x₁‖) * ‖x₀ - x₁‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [sub_apply]
  refine (Lp.norm_le_add_add_of_ae_norm_le
    (g := (h : Lp (V × V × V) p μ)) (h := ((x₀ - x₁ : X) : Lp (V × V × V) p μ))
    (k := (x₁ : Lp (V × V × V) p μ)) (a := ‖e‖ * ‖x₀ - x₁‖ * (K + M * B + N))
    (b := K' * (‖e‖ * ‖h‖)) (c := M * (‖e‖ * ‖x₀ - x₁‖) * (‖e‖ * ‖h‖))
    (by positivity) (by positivity) (by positivity) ?_).trans_eq ?_
  · filter_upwards [Lp.coeFn_sub (quasilinearLinearization e A A' G' w b x₀ h)
        (quasilinearLinearization e A A' G' w b x₁ h),
      quasilinearLinearization_apply_ae hU hAc hA'c hG'c hw hb hbB hAC hA'K hG'K x₀ h,
      quasilinearLinearization_apply_ae hU hAc hA'c hG'c hw hb hbB hAC hA'K hG'K x₁ h,
      Lp.coeFn_sub (x₀ : Lp (V × V × V) p μ) x₁] with z e₁ e₂ e₃ e₄
    rw [e₁, Pi.sub_apply, e₂, e₃]
    exact norm_linearization_sub_apply_le hbB hAL hA'K hA'L hG'L z
      (by rw [Submodule.coe_sub, e₄, Pi.sub_apply])
      (by rw [add_sub_add_left_eq_sub]; exact e.norm_apply_sub_apply_le x₀ x₁ z)
      (((e h).norm_coe_le_norm z).trans (e.le_opNorm h))
  · simp only [Submodule.norm_coe]
    ring

/-- *Right inverses of the linearization persist near the base point.* Under the hypotheses of
{name}`TauCeti.norm_quasilinearLinearization_sub_le`, with {lean}`V` complete, let {lean}`Q` be a
right inverse of the linearization $`D_0` of the quasilinear section at $`0`. At every $`x \in X`
with $`2 \|Q\| \|e\| (K + K' + M B + N) \|x\| \le 1` the linearization $`D_x` has a bounded linear
right inverse of norm at most $`2 \|Q\|`. When $`D_x` is the derivative of the section, this makes
every zero in that ball a regular zero. -/
theorem exists_rightInverse_quasilinearLinearization_of_mul_norm_le [CompleteSpace V]
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hAL : ∀ z, LipschitzWith K (A z)) (hA'K : ∀ z y, ‖A' z y‖ ≤ K')
    (hA'L : ∀ z, LipschitzWith M (A' z)) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) {Q : Lp V p μ →L[ℝ] X}
    (hQ : (quasilinearLinearization e A A' G' w b 0).comp Q = ContinuousLinearMap.id ℝ _) {x : X}
    (hx : 2 * ‖Q‖ * (‖e‖ * (K + K' + M * B + N)) * ‖x‖ ≤ 1) :
    ∃ Q' : Lp V p μ →L[ℝ] X,
      (quasilinearLinearization e A A' G' w b x).comp Q' = ContinuousLinearMap.id ℝ _ ∧
        ‖Q'‖ ≤ 2 * ‖Q‖ := by
  -- `‖D_x - D₀‖ ≤ ‖e‖ (K + K' + M B + N) ‖x‖`.
  have hd := norm_quasilinearLinearization_sub_le (e := e) hU hAc hA'c hG'c hw hb hbB hAC hAL hA'K
    hA'L hG'K hG'L x 0
  rw [norm_zero, mul_zero, add_zero, sub_zero] at hd
  refine ContinuousLinearMap.exists_rightInverse_of_norm_sub_mul_le_half hQ _ ?_
  calc _ ≤ ‖e‖ * (K + K' + M * B + N) * ‖x‖ * ‖Q‖ := by gcongr
    _ = 2 * ‖Q‖ * (‖e‖ * (K + K' + M * B + N)) * ‖x‖ / 2 := by ring
    _ ≤ 1 / 2 := by gcongr

/-! ### Zeros near an approximate solution -/

/-- The inputs of the contraction theorems for $`c + S`: when the coefficients are differentiable in
the value with bounded, Lipschitz derivatives {lean}`A'` and {lean}`G'`, the map
$`x \mapsto c + S x` has derivative the linearization $`D_x` at every $`x`, and $`D_x` is within
$`\|e\| (2 K + M B + N) \|x\|` of $`D_0`. -/
private theorem hasFDerivAt_add_quasilinearSection_and_norm_sub_le
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA'L : ∀ z, LipschitzWith M (A' z))
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) (c : Lp V p μ) :
    (∀ x, HasFDerivAt (fun x ↦ c + quasilinearSection e A G w b x)
      (quasilinearLinearization e A A' G' w b x) x) ∧
    ∀ x, ‖quasilinearLinearization e A A' G' w b x - quasilinearLinearization e A A' G' w b 0‖ ≤
      ‖e‖ * (2 * K + M * B + N) * ‖x‖ := by
  have hAL (z : ℝ × ℝ) : LipschitzWith K (A z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hA z) (hA'K z)
  have hS := hasStrictFDerivAt_quasilinearSection he hU hAc hGc hA'c hG'c hw hb hbB hAC hA hA'K
    (LipschitzWith.uniformEquicontinuous A' M hA'L) hG hG'K
    (LipschitzWith.uniformEquicontinuous G' N hG'L)
  refine ⟨fun x ↦ (hS x).hasFDerivAt.const_add c, fun x ↦ ?_⟩
  simpa [two_mul] using norm_quasilinearLinearization_sub_le hU hAc hA'c hG'c hw hb hbB hAC hAL hA'K
    hA'L hG'K hG'L x 0

/-- *Zeros of a quasilinear section near an approximate solution.* Let {lean}`e` give continuous
representatives of the values of the elements of a complete space {lean}`X` of jets, and let
{lean}`b` be bounded by {lean}`B`. Let the coefficients {lean}`A` and {lean}`G` be continuous in
$`(z, y)` on $`U \times V`, with {lean}`A` bounded, and differentiable in the value $`y` with
derivatives {lean}`A'` and {lean}`G'` continuous in $`(z, y)` on $`U \times V`, {lean}`A'` bounded
by {lean}`K` and {lean}`M`-Lipschitz in $`y`, {lean}`G'` bounded and {lean}`N`-Lipschitz in $`y`,
uniformly in $`z`. Let {lean}`Q` be a right inverse of the linearization $`D_0` of the quasilinear
section $`S` at $`0`, and let $`c \in L^p` satisfy $`2 \|Q\|^2 \Lambda \|c\| < 1`, where
$`\Lambda = \|e\| (2 K + M B + N)`. Then there is a zero $`x` of $`c + S` in the range of {lean}`Q`
with $`\|x\| \le 2 \|Q\| \|c\|`. For $`b = \partial t w` and $`c = F(w)`, the defect of an
approximate solution {lean}`w`, the map $`w + \xi` with $`\xi` the value of $`x` solves
$`F(w + \xi) = 0` weakly. -/
theorem exists_mem_range_norm_le_add_quasilinearSection_eq_zero [CompleteSpace X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA'L : ∀ z, LipschitzWith M (A' z))
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) {Q : Lp V p μ →L[ℝ] X}
    (hQ : (quasilinearLinearization e A A' G' w b 0).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p μ} (hc : 2 * ‖Q‖ ^ 2 * (‖e‖ * (2 * K + M * B + N)) * ‖c‖ < 1) :
    ∃ x ∈ range Q, ‖x‖ ≤ 2 * ‖Q‖ * ‖c‖ ∧ c + quasilinearSection e A G w b x = 0 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  obtain ⟨hf, hf'⟩ := hasFDerivAt_add_quasilinearSection_and_norm_sub_le he hU hAc hGc hA'c hG'c hw
    hb hbB hAC hA hA'K hA'L hG hG'K hG'L c
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ) = ‖e‖ * (2 * K + M * B + N) := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨x, hxQ, hx, hxc⟩ := exists_mem_range_norm_le_apply_eq_zero_of_norm_hasFDerivWithin_sub_le
    (f := fun x ↦ c + quasilinearSection e A G w b x)
    (f' := quasilinearLinearization e A A' G' w b) (Q := Q) (C := ‖Q‖₊)
    (L := Λ) (δ := 2 * ‖Q‖ * ‖c‖)
    (fun x _ ↦ (hf x).hasFDerivWithinAt) (fun x _ ↦ by simpa [hΛ] using hf' x)
    (fun y ↦ by simpa using DFunLike.congr_fun hQ y) Q.le_opNorm (by simp)
    (by simpa [hΛ] using hc)
  exact ⟨x, hxQ, by simpa using hx, hxc⟩

/-- *Uniqueness of the zeros near an approximate solution.* Under the hypotheses of
{name}`TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero`, without completeness of
{lean}`X`, two zeros of $`c + S` in the range of the right inverse {lean}`Q` of $`D_0`, both of norm
at most {lean}`r` with $`\|Q\| \Lambda r < 1`, where $`\Lambda = \|e\| (2 K + M B + N)`, coincide.
-/
theorem eq_of_add_quasilinearSection_eq_zero
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA'L : ∀ z, LipschitzWith M (A' z))
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) {Q : Lp V p μ →L[ℝ] X}
    (hQ : (quasilinearLinearization e A A' G' w b 0).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p μ} {r : ℝ} (hr : ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * r < 1) {x y : X}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxQ : x ∈ range Q)
    (hxc : c + quasilinearSection e A G w b x = 0) (hyQ : y ∈ range Q)
    (hyc : c + quasilinearSection e A G w b y = 0) : x = y := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  obtain ⟨hf, hf'⟩ := hasFDerivAt_add_quasilinearSection_and_norm_sub_le he hU hAc hGc hA'c hG'c hw
    hb hbB hAC hA hA'K hA'L hG hG'K hG'L c
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ) = ‖e‖ * (2 * K + M * B + N) := ⟨⟨_, by positivity⟩, rfl⟩
  exact eq_of_apply_eq_zero_of_norm_hasFDerivWithin_sub_le
    (f := fun x ↦ c + quasilinearSection e A G w b x)
    (f' := quasilinearLinearization e A A' G' w b) (Q := Q) (C := ‖Q‖₊)
    (L := Λ) (δ := r)
    (fun x _ ↦ (hf x).hasFDerivWithinAt) (fun x _ ↦ by simpa [hΛ] using hf' x)
    (fun y ↦ by simpa using DFunLike.congr_fun hQ y) Q.le_opNorm le_rfl (by simpa [hΛ] using hr)
    hx hy hxQ hxc hyQ hyc

/-! ### All zeros near an approximate solution -/

/-- *Zeros near an approximate solution are determined by their kernel components.* Under the
hypotheses of {name}`TauCeti.eq_of_add_quasilinearSection_eq_zero`, let {lean}`Q` be any bounded
linear map $`L^p \to X`, typically a right inverse of the linearization $`D_0` of the quasilinear
section $`S` at $`0`, and let $`\Lambda = \|e\| (2 K + M B + N)`. Two zeros {lean}`x` and {lean}`y`
of $`c + S`, of norm at most {lean}`r`, satisfy
$`(1 - \|Q\| \Lambda r) \|x - y\| \le \|(x - Q (D_0 x)) - (y - Q (D_0 y))\|`. Neither zero needs to
lie in the range of {lean}`Q`: when {lean}`Q` is a right inverse of $`D_0`, $`x - Q(D_0(x))` is the
component of {lean}`x` in the kernel of $`D_0`, and for $`\|Q\| \Lambda r < 1` it determines the
zero. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_add_quasilinearSection_eq_zero
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA'L : ∀ z, LipschitzWith M (A' z))
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) (Q : Lp V p μ →L[ℝ] X) {c : Lp V p μ} {r : ℝ}
    {x y : X} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxc : c + quasilinearSection e A G w b x = 0)
    (hyc : c + quasilinearSection e A G w b y = 0) :
    (1 - ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * r) * ‖x - y‖ ≤
      ‖(x - Q (quasilinearLinearization e A A' G' w b 0 x)) -
        (y - Q (quasilinearLinearization e A A' G' w b 0 y))‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  obtain ⟨hf, hf'⟩ := hasFDerivAt_add_quasilinearSection_and_norm_sub_le he hU hAc hGc hA'c hG'c hw
    hb hbB hAC hA hA'K hA'L hG hG'K hG'L c
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ) = ‖e‖ * (2 * K + M * B + N) := ⟨⟨_, by positivity⟩, rfl⟩
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_apply_eq_zero
    (f := fun x ↦ c + quasilinearSection e A G w b x)
    (f' := quasilinearLinearization e A A' G' w b) (Q := Q) (C := ‖Q‖₊) (L := Λ) (δ := r)
    (fun x _ ↦ (hf x).hasFDerivWithinAt) (fun x _ ↦ by simpa [hΛ] using hf' x) Q.le_opNorm le_rfl
    hx hy hxc hyc
  simpa only [coe_nnNorm, hΛ] using h

/-- *A zero near an approximate solution with a prescribed kernel component.* Under the hypotheses
of {name}`TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero`, with {lean}`X` complete,
let {lean}`Q` be a right inverse of the linearization $`D_0` of the quasilinear section $`S` at
$`0`, let $`\Lambda = \|e\| (2 K + M B + N)`, and let {lean}`k` lie in the kernel of $`D_0` with
$`\|k\| \le \kappa`. If $`2 \|Q\| \Lambda (\kappa + \rho) \le 1` and
$`2 \|Q\| \|c\| + \|Q\| \Lambda \kappa^2 \le \rho`, then $`c + S` has a zero $`x` with
$`\|x - k\| \le \rho` whose kernel component $`x - Q(D_0(x))` is {lean}`k`. For $`k = 0` this is the
zero of {name}`TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero`, in the range of
{lean}`Q`. -/
theorem exists_norm_sub_le_add_quasilinearSection_eq_zero_and_sub_apply_eq [CompleteSpace X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA'L : ∀ z, LipschitzWith M (A' z))
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) {Q : Lp V p μ →L[ℝ] X}
    (hQ : (quasilinearLinearization e A A' G' w b 0).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p μ} {k : X} (hk : quasilinearLinearization e A A' G' w b 0 k = 0) {κ ρ : ℝ}
    (hkκ : ‖k‖ ≤ κ) (hκρ : 2 * ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * (κ + ρ) ≤ 1)
    (hρ : 2 * ‖Q‖ * ‖c‖ + ‖Q‖ * (‖e‖ * (2 * K + M * B + N)) * κ ^ 2 ≤ ρ) :
    ∃ x, ‖x - k‖ ≤ ρ ∧ c + quasilinearSection e A G w b x = 0 ∧
      x - Q (quasilinearLinearization e A A' G' w b 0 x) = k := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  obtain ⟨hf, hf'⟩ := hasFDerivAt_add_quasilinearSection_and_norm_sub_le he hU hAc hGc hA'c hG'c hw
    hb hbB hAC hA hA'K hA'L hG hG'K hG'L c
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ) = ‖e‖ * (2 * K + M * B + N) := ⟨⟨_, by positivity⟩, rfl⟩
  exact exists_norm_sub_le_apply_eq_zero_and_sub_apply_eq
    (f := fun x ↦ c + quasilinearSection e A G w b x)
    (f' := quasilinearLinearization e A A' G' w b) (Q := Q) (C := ‖Q‖₊) (L := Λ) (δ := κ + ρ)
    (fun x _ ↦ (hf x).hasFDerivWithinAt) (fun x _ ↦ by simpa [hΛ] using hf' x)
    (fun y ↦ by simpa using DFunLike.congr_fun hQ y) Q.le_opNorm hk hkκ le_rfl
    (by simpa only [coe_nnNorm, hΛ] using hκρ) (by simpa [hΛ] using hρ)

end TauCeti
