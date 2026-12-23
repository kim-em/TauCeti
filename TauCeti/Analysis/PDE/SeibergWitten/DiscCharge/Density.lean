/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.SliceMeasure
public import TauCeti.MeasureTheory.Integral.Tent
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Polynomial.SimpleRoots.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower density of the normalized current from its slices

In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic curves, the fields are read
in a tube $`E \times \mathbb{C}` about a curve, with base coordinate $`z` and dilated normal
coordinate $`w`. Over each base point the normal slice of the cutoff current is a signed measure
$`F(z, \cdot)\, d\lambda / 2\pi` on the closed disc of radius $`R`, where $`F (z, \cdot)` is the
slice density of the normal disc over $`z` ({name}`TauCeti.SeibergWitten.sliceDensity`). Once its
negative mass and Newton variance are small, the compact moment lemma makes it close, in the
bounded-Lipschitz distance, to the counting measure of the roots of its Newton polynomial
({name}`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`). The limiting
curve is the root graph, and its locally finite two-dimensional Hausdorff measure comes from a lower
bound $`\nu (B_{\rho}(x)) \ge c \rho^2` on the mass measure $`\nu` of the limiting normalized
current at the points $`x` of its support
({name (scope := "TauCeti.MeasureTheory.Covering.HausdorffDensity")}`MeasureTheory.Measure.mul_hausdorffMeasure_le_measure`).
This file derives lower bounds of this kind from the slices alone.

The test function is the product
$`\psi(z, w) = \max(r - \operatorname{dist}(z, z_0), 0) \cdot \max(t - \operatorname{dist}(w, w_0), 0)`
of a base tent of height $`r` and a fibre tent of height $`t \le 1`. For $`0 < r \le t` it is
supported in the closed ball of radius $`t` about $`(z_0, w_0)` and bounded by $`r t` there.

* *One slice.* If a normalized slice is within $`\varepsilon` of the counting measure of a multiset
  $`S` and some point of $`S` lies within $`t / 2` of $`w_0`, it integrates the tent about $`w_0` to
  at least $`t / 2 - \varepsilon`
  ({forward}`TauCeti.SeibergWitten.div_two_sub_le_inv_mul_setIntegral_mul_max_sub_dist`). The tent
  is $`1`-Lipschitz, bounded by $`1` and nonnegative on $`S`.
* *The tube.* Integrating over the base by Fubini's theorem, a nonnegative weight $`\varphi` on the
  base, vanishing off the base points where these hypotheses hold, gives
  $`2\pi (t / 2 - \varepsilon) \int \varphi \le \int \varphi(z) g(w) F(z, w)` for the tent $`g`
  about $`w_0` ({forward}`TauCeti.SeibergWitten.mul_integral_le_integral_mul_max_sub_dist_mul`). For
  $`\varphi` the tent of height $`r` about $`z_0` and $`\varepsilon \le t / 4`, the pairing of $`F`
  with $`\psi` is at least $`\pi t r / 4` times the measure of the base ball of radius $`r / 2`
  ({forward}`TauCeti.SeibergWitten.mul_measureReal_closedBall_le_integral_max_sub_dist_mul`).
* *The limit.* This lower bound concerns one fixed test function, so it survives distributional
  convergence of the densities. A measure $`\nu` dominating the limit pairing,
  $`T \le \int \psi \, d\nu`, as the mass measure of a limit current does, then satisfies
  $`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge (\pi / 4)(\mu, \operatorname{closedBall}(z_0, r / 2))`,
  since $`\psi \le r t` on that ball
  ({forward}`TauCeti.SeibergWitten.ofReal_mul_measure_closedBall_le_of_tendsto`). With the compact
  moment lemma, the inputs are the mass, the negative mass and the Newton variance of the slices,
  and a root of their Newton polynomials within $`t / 2` of $`w_0` over the base ball of radius
  $`r`; the tolerance $`\delta` depends only on the degree $`m`, the radius $`R` and the scale $`t`,
  not on $`r`
  ({forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_measure_closedBall_le_of_tendsto`).

For Lebesgue measure on a two-dimensional base,
$`\mu(\operatorname{closedBall}(z_0, r / 2)) = \pi(r^2) / 4`, so the bound reads
$`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge \pi^2(r^2) / 16`. The root hypothesis is needed
over the whole base ball $`\operatorname{closedBall}(z_0, r)`. At a point $`(z_0, w_0)` of the
limiting root graph of monic polynomials with continuous coefficients, the continuity of roots
({name (scope := "TauCeti.Analysis.Polynomial.ContinuityOfRoots.RootGraph")}`Polynomial.eventually_forall_rel_roots_norm_sub_lt`)
supplies it only on a base ball whose radius $`r` depends on $`t` in an uncontrolled way. If, for
some $`L \ge 1 / 2`, a root lies within $`L |z - z_0|` of $`w_0` over every $`z` in
$`\operatorname{closedBall}(z_0, t / (2 L))`, the choice $`r = t / (2 L)` gives
$`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge c(t^2)` with $`c = \pi^2 / (64 L^2)`; at a
branch point, where the roots move like $`|z - z_0|^{1/2}`, these theorems alone give no quadratic
bound.

*Simple roots.* At a simple root $`w_0` of a monic polynomial $`f` of degree $`m`, the root
hypothesis holds whenever the Newton coefficients are close to those of $`f`: a simple root moves
linearly with the coefficients
({name}`Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul`). So there are $`C > 0` and
$`t_0 > 0` such that at every scale $`t \le t_0` the root hypothesis over
$`\operatorname{closedBall}(z_0, r)` follows from Newton coefficients within $`t / C` of those of
$`f` there
({forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_measure_closedBall_le_of_rootMultiplicity_eq_one`).
For the base $`\mathbb{C}` and a base radius $`r = \kappa t` with $`0 < \kappa \le 1`, the bound
reads $`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge (\pi^2(\kappa^2) / 16)(t^2)`
(TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_rootMultiplicity_eq_one)}`exists_forall_ofReal_mul_sq_le_measure_closedBall_of_rootMultiplicity_eq_one`);
here $`\kappa` and the coefficient condition over $`\operatorname{closedBall}(z_0, \kappa(t))` are
hypotheses. The bound is quadratic in $`t` whenever that condition holds for one $`\kappa` at every
small scale $`t`. One expects this when the Newton coefficients tend to those of a family that is
Lipschitz in the base point and equal to $`f` at $`z_0`, but no theorem here proves that step. The
bound is a normalized estimate: it uses the slices of the dilated current, not the monotonicity of
the physical defect measure of the undilated fields, whose lower density is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Density")}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_tendsto`.
The smallness of the negative mass and of the Newton variance are inputs that the coupled equations
have to supply.

## Main results

* {forward}`TauCeti.SeibergWitten.div_two_sub_le_inv_mul_setIntegral_mul_max_sub_dist`: a slice
  close to a counting measure with a point near $`w_0` integrates the tent about $`w_0` to almost
  $`t / 2`.
* {forward}`TauCeti.SeibergWitten.mul_measureReal_closedBall_le_integral_max_sub_dist_mul`: the
  pairing of the density with $`\psi` is at least $`\pi t r / 4` times the measure of a base ball.
* {forward}`TauCeti.SeibergWitten.ofReal_mul_measure_closedBall_le_of_tendsto`: the lower bound for
  a measure dominating a limit of such pairings.
* {forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_measure_closedBall_le_of_tendsto`: the
  same from small negative mass and Newton variance of the slices.
* {forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_measure_closedBall_le_of_rootMultiplicity_eq_one`:
  the same at a simple root of a limit polynomial, from Newton coefficients close to it.
* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_rootMultiplicity_eq_one)}`exists_forall_ofReal_mul_sq_le_measure_closedBall_of_rootMultiplicity_eq_one`:
  the resulting quadratic lower density over the base $`\mathbb{C}`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set Topology
open scoped Real

namespace TauCeti.SeibergWitten

/-! ### One slice -/

/-- *A slice near a counting measure charges the tent about a nearby atom.* Let {lean}`f` be a
density whose normalized slice $`f\, d\lambda / 2\pi` on the closed disc of radius {lean}`R` is
within {lean}`ε` of the counting measure of a multiset {lean}`S`, against every $`1`-Lipschitz
function bounded by $`1`. If a point of {lean}`S` lies within $`t / 2` of {lean}`w₀` and $`t \le 1`,
the slice integrates the tent $`\max(t - \operatorname{dist}(w, w_0), 0)` of height {lean}`t` about
{lean}`w₀` to at least $`t / 2 - \varepsilon`. -/
theorem div_two_sub_le_inv_mul_setIntegral_mul_max_sub_dist {f : ℂ → ℝ} {R ε t : ℝ}
    {S : Multiset ℂ}
    (hS : ∀ g : ℂ → ℝ, LipschitzWith 1 g → (∀ w, |g w| ≤ 1) →
      |(2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * g w) - (S.map g).sum| ≤ ε)
    (ht : t ≤ 1) {w₀ V : ℂ} (hV : V ∈ S) (hVw : dist V w₀ ≤ t / 2) :
    t / 2 - ε ≤ (2 * π)⁻¹ * ∫ w in closedBall 0 R, f w * max (t - dist w w₀) 0 := by
  set g : ℂ → ℝ := fun w ↦ max (t - dist w w₀) 0
  -- The tent is at least `t / 2` at `V` and nonnegative at the other points of `S`.
  have hsum : t / 2 ≤ (S.map g).sum :=
    (le_max_of_le_left (by linarith) : t / 2 ≤ g V).trans
      (Multiset.single_le_sum (fun x hx ↦ by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        exact le_max_right _ _) _ (Multiset.mem_map_of_mem g hV))
  linarith [(abs_sub_le_iff.1 (hS g (lipschitzWith_max_sub_dist w₀ t)
    (abs_max_sub_dist_le_one ht · w₀))).2]

/-! ### Fibrewise integration over a tube -/

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]

/-- *Fibrewise lower bound on a tube.* Let {lean}`F` be a density on the tube $`E \times \mathbb{C}`
whose normalized slices $`F(z, \cdot)\, d\lambda / 2\pi` on the closed disc of radius {lean}`R` are,
over the base points $`z \in s`, within {lean}`ε` of the counting measures of multisets $`S(z)` with
a point within $`t / 2` of {lean}`w₀`, where $`t \le 1` and
{lean}`closedBall w₀ t ⊆ closedBall 0 R`. For a nonnegative integrable weight {lean}`φ` on the base
vanishing off {lean}`s`, the pairing of {lean}`F` with
$`\varphi(z) \max(t - \operatorname{dist}(w, w_0), 0)` is at least
$`2\pi (t / 2 - \varepsilon) \int \varphi`. -/
theorem mul_integral_le_integral_mul_max_sub_dist_mul {F : E × ℂ → ℝ}
    {R ε t : ℝ} {s : Set E} {S : E → Multiset ℂ} {φ : E → ℝ} {w₀ : ℂ}
    (hS : ∀ z ∈ s, ∀ g : ℂ → ℝ, LipschitzWith 1 g → (∀ w, |g w| ≤ 1) →
      |(2 * π)⁻¹ * (∫ w in closedBall 0 R, F (z, w) * g w) - ((S z).map g).sum| ≤ ε)
    (hroot : ∀ z ∈ s, ∃ V ∈ S z, dist V w₀ ≤ t / 2) (ht : t ≤ 1)
    (hR : closedBall w₀ t ⊆ closedBall 0 R) (hφ : ∀ z, 0 ≤ φ z) (hφs : ∀ z ∉ s, φ z = 0)
    (hφi : Integrable φ μ)
    (hFi : Integrable (fun p : E × ℂ ↦ φ p.1 * max (t - dist p.2 w₀) 0 * F p) (μ.prod volume)) :
    2 * π * (t / 2 - ε) * ∫ z, φ z ∂μ ≤
      ∫ p, φ p.1 * max (t - dist p.2 w₀) 0 * F p ∂μ.prod volume := by
  rw [integral_prod _ hFi, ← integral_const_mul]
  refine integral_mono (hφi.const_mul _) hFi.integral_prod_left fun z ↦ ?_
  by_cases hz : z ∈ s
  · obtain ⟨V, hV, hVw⟩ := hroot z hz
    have h₁ := div_two_sub_le_inv_mul_setIntegral_mul_max_sub_dist (hS z hz) ht hV hVw
    -- Off `closedBall 0 R` the tent vanishes, so the fibre integral is the slice integral.
    have h₂ : ∫ w, φ z * max (t - dist w w₀) 0 * F (z, w) =
        φ z * ∫ w in closedBall 0 R, F (z, w) * max (t - dist w w₀) 0 := by
      rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · congr 1
        ext w
        ring
      · intro w hw
        simp [max_sub_dist_eq_zero_of_notMem_closedBall (y := w₀) (t := t) fun h ↦ hw (hR h)]
    have h₃ : 2 * π * (t / 2 - ε) ≤ ∫ w in closedBall 0 R, F (z, w) * max (t - dist w w₀) 0 := by
      have := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 2 * π)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
    rw [h₂, mul_comm]
    exact mul_le_mul_of_nonneg_left h₃ (hφ z)
  · simp [hφs z hz]

/-! ### Closed balls of the tube -/

variable [MetricSpace E] [ProperSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ]

/-- *The tested current over a ball of the tube.* Let {lean}`F` be a density on the tube
$`E \times \mathbb{C}` whose normalized slices $`F(z, \cdot)\, d\lambda / 2\pi` on the closed disc
of radius {lean}`R` are, over the base ball {lean}`closedBall z₀ r`, within $`\varepsilon \le t / 4`
of the counting measures of multisets $`S(z)` against every $`1`-Lipschitz function bounded by $`1`,
and suppose that each $`S(z)` has a point within $`t / 2` of {lean}`w₀`. Then, for $`0 \le r`,
$`0 \le t \le 1` and {lean}`closedBall w₀ t ⊆ closedBall 0 R`, the pairing of {lean}`F` with the
product $`\psi` of the tents of height {lean}`r` about {lean}`z₀` and of height {lean}`t` about
{lean}`w₀` is at least $`\pi t r / 4` times the measure of the base ball of radius $`r / 2`. -/
theorem mul_measureReal_closedBall_le_integral_max_sub_dist_mul {F : E × ℂ → ℝ}
    {R ε r t : ℝ} {S : E → Multiset ℂ} {z₀ : E} {w₀ : ℂ}
    (hS : ∀ z ∈ closedBall z₀ r, ∀ g : ℂ → ℝ, LipschitzWith 1 g → (∀ w, |g w| ≤ 1) →
      |(2 * π)⁻¹ * (∫ w in closedBall 0 R, F (z, w) * g w) - ((S z).map g).sum| ≤ ε)
    (hroot : ∀ z ∈ closedBall z₀ r, ∃ V ∈ S z, dist V w₀ ≤ t / 2) (hr : 0 ≤ r) (ht₀ : 0 ≤ t)
    (ht : t ≤ 1) (hε : ε ≤ t / 4) (hR : closedBall w₀ t ⊆ closedBall 0 R)
    (hFi : Integrable (fun p : E × ℂ ↦
      max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F p) (μ.prod volume)) :
    π * t * r / 4 * μ.real (closedBall z₀ (r / 2)) ≤
      ∫ p, max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F p ∂μ.prod volume := by
  have h₁ := mul_integral_le_integral_mul_max_sub_dist_mul hS hroot ht hR (fun _ ↦ le_max_right _ _)
    (fun _ ↦ max_sub_dist_eq_zero_of_notMem_closedBall) (integrable_max_sub_dist z₀ r) hFi
  have h₂ := mul_measureReal_closedBall_le_integral_max_sub_dist (μ := μ) z₀ r
  have h₃ : π * t / 2 ≤ 2 * π * (t / 2 - ε) := by nlinarith [Real.pi_pos]
  calc π * t * r / 4 * μ.real (closedBall z₀ (r / 2))
      = π * t / 2 * (r / 2 * μ.real (closedBall z₀ (r / 2))) := by ring
    _ ≤ 2 * π * (t / 2 - ε) * ∫ z, max (r - dist z z₀) 0 ∂μ :=
        mul_le_mul h₃ h₂ (by positivity) (by nlinarith [Real.pi_pos])
    _ ≤ _ := h₁

/-- *Lower density of a limit of tested currents.* Let $`F(i)` be densities on the tube
$`E \times \mathbb{C}`, along a filter {lean}`l`, satisfying eventually the hypotheses of
{name}`TauCeti.SeibergWitten.mul_measureReal_closedBall_le_integral_max_sub_dist_mul` over the base
ball {lean}`closedBall z₀ r`, with $`0 < r \le t`: their normalized slices are within
$`\varepsilon \le t / 4` of counting measures of multisets with a point within $`t / 2` of
{lean}`w₀`. Suppose that their pairings with the product $`\psi` of the tents of height {lean}`r`
about {lean}`z₀` and of height {lean}`t` about {lean}`w₀` converge to {lean}`T`, and that a measure
{lean}`ν` on the tube dominates this limit pairing, $`T \le \int \psi \, d\nu`, as the mass measure
of a limit current dominates its pairings with nonnegative test functions. Then
$`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge (\pi / 4)(\mu, \operatorname{closedBall}(z_0, r / 2))`.
For Lebesgue measure on a two-dimensional base this is a lower bound
$`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge \pi^2(r^2) / 16`. -/
theorem ofReal_mul_measure_closedBall_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → E × ℂ → ℝ} {S : ι → E → Multiset ℂ} {R ε r t T : ℝ} {z₀ : E} {w₀ : ℂ}
    {ν : Measure (E × ℂ)}
    (hS : ∀ᶠ i in l, ∀ z ∈ closedBall z₀ r, ∀ g : ℂ → ℝ, LipschitzWith 1 g → (∀ w, |g w| ≤ 1) →
      |(2 * π)⁻¹ * (∫ w in closedBall 0 R, F i (z, w) * g w) - ((S i z).map g).sum| ≤ ε)
    (hroot : ∀ᶠ i in l, ∀ z ∈ closedBall z₀ r, ∃ V ∈ S i z, dist V w₀ ≤ t / 2)
    (hFi : ∀ᶠ i in l, Integrable (fun p : E × ℂ ↦
      max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p) (μ.prod volume))
    (hr₀ : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) (hε : ε ≤ t / 4)
    (hR : closedBall w₀ t ⊆ closedBall 0 R)
    (hT : Tendsto (fun i ↦ ∫ p, max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p
      ∂μ.prod volume) l (𝓝 T))
    (hν : T ≤ ∫ p, max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 ∂ν) :
    ENNReal.ofReal (π / 4) * μ (closedBall z₀ (r / 2)) ≤ ν (closedBall (z₀, w₀) t) := by
  have ht₀ : 0 < t := hr₀.trans_le hrt
  have hlow : π * t * r / 4 * μ.real (closedBall z₀ (r / 2)) ≤ T :=
    ge_of_tendsto hT ((hS.and (hroot.and hFi)).mono fun i ⟨hSi, hri, hFii⟩ ↦
      mul_measureReal_closedBall_le_integral_max_sub_dist_mul hSi hri hr₀.le ht₀.le ht hε
        hR hFii)
  by_cases hK : ν (closedBall (z₀, w₀) t) = ⊤
  · simp [hK]
  have hup := integral_max_sub_dist_mul_max_sub_dist_le ν z₀ w₀ hr₀.le hrt hK
  have hB : μ (closedBall z₀ (r / 2)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have key : π / 4 * μ.real (closedBall z₀ (r / 2)) ≤ ν.real (closedBall (z₀, w₀) t) := by
    have h : r * t * (π / 4 * μ.real (closedBall z₀ (r / 2))) ≤
        r * t * ν.real (closedBall (z₀, w₀) t) := by linarith
    exact le_of_mul_le_mul_left h (by positivity)
  rw [← ofReal_measureReal hB, ← ofReal_measureReal hK, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

/-- *Lower density from small Newton variance.* Given the degree {lean}`m`, the radius {lean}`R` of
the normal discs and a scale $`0 < t \le 1`, there is $`\delta > 0` with the following property. Let
$`0 < r \le t`, and let $`F(i)` be densities on the tube $`E \times \mathbb{C}`, along a filter
$`l`, such that eventually, over every base point $`z` of $`\operatorname{closedBall}(z_0, r)`, the
normalized slice $`F(i)(z, \cdot)\, d\lambda / 2\pi` on the closed disc of radius {lean}`R` has mass
{lean}`m`, negative mass at most $`\delta` and Newton variance at most $`\delta`, and its Newton
polynomial has a root within $`t / 2` of $`w_0`. If the pairings of the $`F(i)` with the product
$`\psi` of the tents of height $`r` about $`z_0` and of height {lean}`t` about $`w_0` converge to
$`T` and a measure $`\nu` on the tube dominates the limit, $`T \le \int \psi \, d\nu`, then
$`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge (\pi / 4)(\mu, \operatorname{closedBall}(z_0, r / 2))`.

The constant $`\delta` depends only on {lean}`m`, {lean}`R` and {lean}`t`, not on the base radius
$`r`, the densities, the base point or the filter. The slices are compared with the counting
measures of the roots of their Newton polynomials by the compact moment lemma
({name}`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`). -/
theorem exists_forall_ofReal_mul_measure_closedBall_le_of_tendsto (m : ℕ) {R t : ℝ}
    (ht₀ : 0 < t) (ht : t ≤ 1) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → E × ℂ → ℝ} {r T : ℝ} {z₀ : E}
      {w₀ : ℂ} {ν : Measure (E × ℂ)}, 0 < r → r ≤ t → closedBall w₀ t ⊆ closedBall 0 R →
      (∀ᶠ i in l, ∀ z ∈ closedBall z₀ r,
        IntegrableOn (fun w ↦ F i (z, w)) (closedBall 0 R) ∧
        (posSliceMeasure (fun w ↦ F i (z, w)) R).real univ -
          (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ = m ∧
        (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ ≤ δ ∧
        ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
          ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).eval w‖ ^ 2
            ∂posSliceMeasure (fun w ↦ F i (z, w)) R ≤ δ ∧
        ∃ V ∈ (newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
          ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).roots, dist V w₀ ≤ t / 2) →
      (∀ᶠ i in l, Integrable (fun p : E × ℂ ↦
        max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p) (μ.prod volume)) →
      Tendsto (fun i ↦ ∫ p, max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p
        ∂μ.prod volume) l (𝓝 T) →
      T ≤ ∫ p, max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 ∂ν →
      ENNReal.ofReal (π / 4) * μ (closedBall z₀ (r / 2)) ≤ ν (closedBall (z₀, w₀) t) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_setIntegral_mul_sub_sum_roots_le m R
    (by positivity : 0 < t / 4)
  refine ⟨δ, hδ, fun hr₀ hrt hR hF hFi hT hν ↦ ?_⟩
  exact ofReal_mul_measure_closedBall_le_of_tendsto
    (hF.mono fun i hi z hz ↦ h _ (hi z hz).1 (hi z hz).2.1 (hi z hz).2.2.1 (hi z hz).2.2.2.1)
    (hF.mono fun i hi z hz ↦ (hi z hz).2.2.2.2) hFi hr₀ hrt ht le_rfl hR hT hν

/-! ### Simple roots of the limit -/

/-- *Lower density at a simple root.* Let {lean}`f` be a monic polynomial of degree {lean}`m` with a
simple root {lean}`w₀`, and let {lean}`R` be a radius. There are $`C > 0` and $`t_0 > 0` such that,
for every scale $`0 < t \le t_0`, there is $`\delta > 0` with the following property. Let
$`0 < r \le t`, and let $`F(i)` be densities on the tube $`E \times \mathbb{C}`, along a filter
$`l`, such that eventually, over every base point $`z` of $`\operatorname{closedBall}(z_0, r)`, the
normalized slice $`F(i)(z, \cdot)\, d\lambda / 2\pi` on the closed disc of radius {lean}`R` has mass
{lean}`m`, negative mass at most $`\delta` and Newton variance at most $`\delta`, and the
coefficients of its Newton polynomial below degree {lean}`m` are within $`t / C` of those of
{lean}`f`. If the pairings of the $`F(i)` with the product $`\psi` of the tents of height $`r` about
$`z_0` and of height $`t` about {lean}`w₀` converge to $`T` and a measure $`\nu` on the tube
dominates the limit, $`T \le \int \psi \, d\nu`, then
$`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge (\pi / 4)(\mu, \operatorname{closedBall}(z_0, r / 2))`.

A simple root moves linearly with the coefficients
({name}`Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul`), so the Newton polynomials
have a root within $`t / 2` of {lean}`w₀` over the whole base ball. For a base $`\mathbb{C}` and
$`r = \kappa t`, see TauCeti.SeibergWitten.
{forward}`exists_forall_ofReal_mul_sq_le_measure_closedBall_of_rootMultiplicity_eq_one`. -/
theorem exists_forall_ofReal_mul_measure_closedBall_le_of_rootMultiplicity_eq_one {m : ℕ}
    {f : Polynomial ℂ} (hf : f.Monic) (hfm : f.natDegree = m) {w₀ : ℂ}
    (hw₀ : f.rootMultiplicity w₀ = 1) (R : ℝ) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot]
      {F : ι → E × ℂ → ℝ} {r T : ℝ} {z₀ : E} {ν : Measure (E × ℂ)}, 0 < r → r ≤ t →
      closedBall w₀ t ⊆ closedBall 0 R →
      (∀ᶠ i in l, ∀ z ∈ closedBall z₀ r,
        IntegrableOn (fun w ↦ F i (z, w)) (closedBall 0 R) ∧
        (posSliceMeasure (fun w ↦ F i (z, w)) R).real univ -
          (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ = m ∧
        (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ ≤ δ ∧
        ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
          ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).eval w‖ ^ 2
            ∂posSliceMeasure (fun w ↦ F i (z, w)) R ≤ δ ∧
        ∀ j < m, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
          ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).coeff j - f.coeff j‖ ≤ t / C) →
      (∀ᶠ i in l, Integrable (fun p : E × ℂ ↦
        max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p) (μ.prod volume)) →
      Tendsto (fun i ↦ ∫ p, max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p
        ∂μ.prod volume) l (𝓝 T) →
      T ≤ ∫ p, max (r - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 ∂ν →
      ENNReal.ofReal (π / 4) * μ (closedBall z₀ (r / 2)) ≤ ν (closedBall (z₀, w₀) t) := by
  obtain ⟨δr, hδr, Cr, hCr, hroot⟩ := hf.exists_forall_exists_mem_roots_norm_sub_le_mul hw₀
  -- With `C = 2 (Cr + 1)`, a defect `t / C` of the coefficients moves the root by at most `t / 2`.
  set C := 2 * (Cr + 1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, min 1 (δr * C / 2), lt_min one_pos (by positivity), fun t ht₀ ht ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_forall_ofReal_mul_measure_closedBall_le_of_tendsto (E := E) (μ := μ)
    m (R := R) ht₀ (ht.trans (min_le_left _ _))
  have hη : t / C < δr := by
    rw [div_lt_iff₀ hC]
    nlinarith [min_le_right 1 (δr * C / 2)]
  have hCt : Cr * (t / C) ≤ t / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hC two_pos]
    nlinarith
  refine ⟨δ, hδ, fun hr₀ hrt hR hF hFi hT hν ↦ h hr₀ hrt hR ?_ hFi hT hν⟩
  refine hF.mono fun i hi z hz ↦ ⟨(hi z hz).1, (hi z hz).2.1, (hi z hz).2.2.1,
    (hi z hz).2.2.2.1, ?_⟩
  obtain ⟨V, hV, hVw⟩ := hroot _ (monic_newtonPolynomial _ m)
    ((natDegree_newtonPolynomial _ m).trans hfm.symm) _ hη
    fun j hj ↦ (hi z hz).2.2.2.2 j (hfm ▸ hj)
  exact ⟨V, hV, (dist_eq_norm V w₀).trans_le (hVw.trans hCt)⟩

/-- *Quadratic lower bound at a simple root, over a base $`\mathbb{C}`.* There are $`C`, $`t_0` and,
at each scale $`t \le t_0`, a tolerance $`\delta` such that the bound of
{name}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_measure_closedBall_le_of_rootMultiplicity_eq_one`
holds for Lebesgue measure on the base $`\mathbb{C}` and a base radius $`r = \kappa t` with
$`0 < \kappa \le 1`, where it reads
$`\nu(\operatorname{closedBall}((z_0, w_0), t)) \ge (\pi^2(\kappa^2) / 16)(t^2)` at the scale $`t`.
The hypotheses on $`F`, $`T` and $`\nu`, and the tolerance $`\delta`, concern this one scale; the
measure $`\nu` has quadratic lower density at $`(z_0, w_0)` only when they hold at every small scale
$`t` with the same $`\kappa`. -/
theorem exists_forall_ofReal_mul_sq_le_measure_closedBall_of_rootMultiplicity_eq_one {m : ℕ}
    {f : Polynomial ℂ} (hf : f.Monic) (hfm : f.natDegree = m) {w₀ : ℂ}
    (hw₀ : f.rootMultiplicity w₀ = 1) (R : ℝ) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot]
      {F : ι → ℂ × ℂ → ℝ} {κ T : ℝ} {z₀ : ℂ} {ν : Measure (ℂ × ℂ)}, 0 < κ → κ ≤ 1 →
      closedBall w₀ t ⊆ closedBall 0 R →
      (∀ᶠ i in l, ∀ z ∈ closedBall z₀ (κ * t),
        IntegrableOn (fun w ↦ F i (z, w)) (closedBall 0 R) ∧
        (posSliceMeasure (fun w ↦ F i (z, w)) R).real univ -
          (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ = m ∧
        (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ ≤ δ ∧
        ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
          ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).eval w‖ ^ 2
            ∂posSliceMeasure (fun w ↦ F i (z, w)) R ≤ δ ∧
        ∀ j < m, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
          ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).coeff j - f.coeff j‖ ≤ t / C) →
      (∀ᶠ i in l, Integrable (fun p : ℂ × ℂ ↦
        max (κ * t - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p) (volume.prod volume)) →
      Tendsto (fun i ↦ ∫ p, max (κ * t - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 * F i p
        ∂volume.prod volume) l (𝓝 T) →
      T ≤ ∫ p, max (κ * t - dist p.1 z₀) 0 * max (t - dist p.2 w₀) 0 ∂ν →
      ENNReal.ofReal (π ^ 2 * κ ^ 2 / 16 * t ^ 2) ≤ ν (closedBall (z₀, w₀) t) := by
  obtain ⟨C, hC, t₀, ht₀, h⟩ :=
    exists_forall_ofReal_mul_measure_closedBall_le_of_rootMultiplicity_eq_one (E := ℂ)
      (μ := volume) hf hfm hw₀ R
  refine ⟨C, hC, t₀, ht₀, fun t ht htt₀ ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := h t ht htt₀
  refine ⟨δ, hδ, ?_⟩
  intro ι l _ F κ T z₀ ν hκ hκ₁ hR hF hFi hT hν
  have hb := h (mul_pos hκ ht) (mul_le_of_le_one_left ht.le hκ₁) hR hF hFi hT hν
  -- The base ball of radius `κ t / 2` has Lebesgue measure `π (κ t / 2) ^ 2`.
  rw [Complex.volume_closedBall] at hb
  refine le_of_eq_of_le ?_ hb
  -- The real identity `π² κ² t² / 16 = (π / 4) ((κ t / 2)² π)`, then split `ENNReal.ofReal`.
  rw [show π ^ 2 * κ ^ 2 / 16 * t ^ 2 = π / 4 * ((κ * t / 2) ^ 2 * π) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

end TauCeti.SeibergWitten
