/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Pre-gluing a Floer cylinder at the output end of the input-exchange family

The output end of the input-exchange family {forward_lean}`TauCeti.Floer.exchangePerturbation H c`
is the output end of the pair of pants recentred at $`c`, read through
$`z \mapsto c + \varphi_{\infty}(z)`: it is the end $`\infty` moved by the affine map
$`w \mapsto c + w`, so a Floer cylinder breaking off it can be pre-glued there
({name}`TauCeti.Floer.preglueAffineEnd`, in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine`).

* *The pre-gluing error is exponentially small.* For $`0 \le c \le 1` the moved datum is
  $`H_{\infty}(t) dt` far out on the output end, so when a solution $`u` of the Floer equation of
  the family converges to an orbit $`x` in $`C^1` at an exponential rate in the recentred chart
  $`\zeta \mapsto \varphi'_{\infty}(\zeta) + (c, 0)`, the Floer operator of the pre-glued map in
  that chart is at most $`C' e^{-\kappa R}` for large $`R` (in the namespace
  {name}`TauCeti.SymplecticForm`:
  {forward (full := TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_exchange)}`exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_exchange`).
* *The far-end estimate of the formal adjoint.* If moreover the formal adjoint of the linearized
  operator along $`v` satisfies an injectivity estimate with constant $`Cv`, then for every large
  $`R` the formal adjoint $`D^*_{w_R}` along the pre-glued map $`w_R` satisfies the injectivity
  estimate with constant $`64 \pi^2 Cv` and weight $`|z - c|^2` on covector fields supported in the
  part $`s > R / 2` of the recentred output end (in the namespace {name}`TauCeti.SymplecticForm`:
  {forward (full := TauCeti.SymplecticForm.eventually_le_mul_integral_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd)}`eventually_le_mul_integral_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd`).
  This is the case of the recentred output end of the estimate at a moved end, in
  {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Adjoint`.
* *The pre-glued map is $`u` below the neck.* Near every point below the height $`R - 1` of the
  output end recentred at $`c`, including the recentred centre, the pre-glued map is $`u`
  ({forward}`TauCeti.Floer.preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt`).
* *The ends of the pre-glued map.* For $`0 \le c \le 1` and $`R > 2` it is $`u` near every point
  beyond the height $`0` of an input end
  ({forward}`TauCeti.Floer.preglueAffineEnd_eventuallyEq_of_ne_inf`), and beyond the height $`R + 1`
  of the recentred output end it is the translate $`v(s - 2R, t)`
  ({forward}`TauCeti.Floer.preglueAffineEnd_positiveEndChart_inf_add_of_add_one_le`). So its loops
  and slice defects on the input ends are those of $`u`, and on the recentred output end those of
  $`v` at $`s - 2R`
  ({forward}`TauCeti.Floer.tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_of_ne_inf`,
  {forward}`TauCeti.Floer.tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_inf_add` and the
  corresponding statements for slice defects).
* *The pre-glued map solves the Floer equation far out on every end* of the input-exchange datum
  ({forward (full := TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueAffineEnd)}`isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueAffineEnd`,
  in the namespace {name}`TauCeti.SymplecticForm`): on the input ends it is $`u` there, and on the
  recentred output end it is the translate of the Floer cylinder $`v`
  ({forward (full := TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_positiveEndChart_inf_add)}`isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_positiveEndChart_inf_add`,
  in the namespace {name}`TauCeti.SymplecticForm`).

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Function ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_ofReal_add realChart_ofReal_add_one_mul)
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- *Below the neck, the map pre-glued at the recentred output end is {lean}`u`.* For $`R \ge 1` and
a real {lean}`c`, near every point whose longitudinal coordinate on the output end recentred at
{lean}`c` is below $`R - 1`, including the recentred centre {lean}`c`, the map
$`\operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` is {lean}`u`. -/
theorem preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt {c : ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {R : ℝ} (hR : 1 ≤ R) {z : ℝ × ℝ}
    (hz : (positiveEndCoord inf (z - (c, 0))).1 < R - 1) :
    preglueAffineEnd c 1 inf x u v R =ᶠ[𝓝 z] u := by
  by_cases hzc : _root_.Complex.equivRealProdCLM.symm z = c + 1 * inf.endCenter
  · rw [endCenter_inf, mul_zero, add_zero] at hzc
    -- Back in real coordinates, `z` is the recentred centre `c`.
    have hz' : z = _root_.Complex.equivRealProdCLM c := by
      rw [← hzc, ContinuousLinearEquiv.apply_symm_apply]
    rw [hz']
    exact preglueAffineEnd_inf_eventuallyEq one_ne_zero hR
  · exact preglueAffineEnd_eventuallyEq_of_lt one_ne_zero hzc
      (by rwa [TauCeti.Complex.realChart_sub_ofReal_div_one])


section RecentredOutputEnd

variable {c R : ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}

/-- *On the input ends the map pre-glued at the recentred output end is {lean}`u`.* For
$`0 \le c \le 1` and $`R > 2`, near every point beyond the height $`0` of an input end the map
$`\operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` is {lean}`u`: such a point lies within
$`5/2` of the recentred centre {lean}`c`, far below the neck. -/
theorem preglueAffineEnd_eventuallyEq_of_ne_inf (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {q : Puncture}
    (hq : q ≠ inf) {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord q z).1) (hR : 2 < R) :
    preglueAffineEnd c 1 inf x u v R =ᶠ[𝓝 z] u := by
  refine preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt (by linarith) ?_
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hz
  have h₁ := norm_lt_three_halves_of_re_endCoord_pos hq hz
  have h₂ : ‖Complex.equivRealProdCLM.symm (z - (c, 0))‖ ≤ 2 * Real.exp (2 * Real.pi * 1) := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
    have h := norm_sub_le (Complex.equivRealProdCLM.symm z) (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    linarith [Real.add_one_le_exp (2 * Real.pi * 1), Real.two_le_pi]
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul]
  linarith [neg_re_endCoord_inf_le zero_le_one h₂]

/-- *Far out on the recentred output end the pre-glued map is the cylinder.* If the loop {lean}`x`
and the map {lean}`v` have period one in {lean}`t` and $`R \ge 0`, then at the point
$`\varphi'_{\infty}(s, t) + (c, 0)` of the output end recentred at {lean}`c`, with $`s \ge R + 1`,
the map $`\operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` is $`v(s - 2R, t)`. -/
theorem preglueAffineEnd_positiveEndChart_inf_add_of_add_one_le (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {s : ℝ} (hs : R + 1 ≤ s) (t : ℝ) :
    preglueAffineEnd c 1 inf x u v R (positiveEndChart inf (s, t) + (c, 0)) = v (s - 2 * R, t) := by
  rw [← TauCeti.Complex.realChart_ofReal_add_one_mul c]
  exact preglueAffineEnd_realChart_add_mul_positiveEndChart_of_add_one_le one_ne_zero hx hv hR hs t

/-- *The input-end loops of the map pre-glued at the recentred output end.* If the loops of
{lean}`u` in the positive end chart of an input end converge uniformly to {lean}`x'`, then so do
those of $`\operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)`, for $`0 \le c \le 1` and
$`R > 2`. -/
theorem tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_of_ne_inf (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {q : Puncture} (hq : q ≠ inf) {x' : ℝ → V}
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x' atTop (Icc 0 1))
    (hR : 2 < R) :
    TendstoUniformlyOn (fun s t ↦ preglueAffineEnd c 1 inf x u v R (positiveEndChart q (s, t))) x'
      atTop (Icc 0 1) := by
  refine hux.congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs t _
  exact ((preglueAffineEnd_eventuallyEq_of_ne_inf (x := x) (v := v) hc₀ hc₁ hq
    (by rwa [fst_positiveEndCoord_positiveEndChart]) hR).eq_of_nhds).symm

/-- *The output-end loops of the map pre-glued at the recentred output end.* If the loops of
{lean}`v` converge uniformly to {lean}`y` as $`s \to \infty`, with {lean}`v` and the loop {lean}`x`
of period one in $`t`, then the loops of
$`\operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` in the recentred output end chart
converge uniformly to {lean}`y`, for $`R \ge 0`. -/
theorem tendstoUniformlyOn_preglueAffineEnd_positiveEndChart_inf_add (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {y : ℝ → V}
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1)) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun s t ↦ preglueAffineEnd c 1 inf x u v R (positiveEndChart inf (s, t) + (c, 0))) y atTop
      (Icc 0 1) := by
  simpa only [realChart_ofReal_add_one_mul] using
    tendstoUniformlyOn_preglueAffineEnd_realChart_add_mul_positiveEndChart (c := c) (q := inf)
      (u := u) one_ne_zero hx hv hvy hR

/-- *The input-end slice defects of the map pre-glued at the recentred output end.* If the slice
defects of {lean}`u` read in the positive end chart of an input end tend uniformly to zero, then so
do those of $`\operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)`, for $`0 \le c \le 1` and
$`R > 2`. -/
theorem tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_of_ne_inf
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {q : Puncture} (hq : q ≠ inf) (X : ℝ → V → V)
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X (u ∘ positiveEndChart q) (s, t)) 0 atTop
      (Icc 0 1)) (hR : 2 < R) :
    TendstoUniformlyOn
      (fun s t ↦ sliceDefect X (preglueAffineEnd c 1 inf x u v R ∘ positiveEndChart q) (s, t)) 0
      atTop (Icc 0 1) :=
  tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 0)
    (contDiff_positiveEndChart q 0).continuous
    (fun _ hζ ↦ preglueAffineEnd_eventuallyEq_of_ne_inf hc₀ hc₁ hq
      (by rwa [fst_positiveEndCoord_positiveEndChart]) hR) hδ

/-- *The output-end slice defects of the map pre-glued at the recentred output end.* If the slice
defects of {lean}`v` tend uniformly to zero as $`s \to \infty`, with {lean}`v` and the loop
{lean}`x` of period one in $`t`, then so do those of
$`\operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` read in the recentred output end chart,
for $`R \ge 0`. -/
theorem tendstoUniformlyOn_sliceDefect_preglueAffineEnd_positiveEndChart_inf_add
    (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (X : ℝ → V → V)
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect X v (s, t)) 0 atTop (Icc 0 1)) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X
      (fun ζ ↦ preglueAffineEnd c 1 inf x u v R (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop
      (Icc 0 1) := by
  simpa only [comp_def, realChart_ofReal_add_one_mul] using
    tendstoUniformlyOn_sliceDefect_preglueAffineEnd_realChart_add_mul_positiveEndChart (c := c)
      (q := inf) (u := u) one_ne_zero hx hv X hδv hR

end RecentredOutputEnd

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- *The pre-gluing error at the output end of the input-exchange family.* For $`0 \le c \le 1`, let
{lean}`u` solve the Floer equation of the input-exchange datum
{lean}`TauCeti.Floer.exchangePerturbation H c` at the points of the recentred output end chart
$`\zeta \mapsto \varphi'_{\infty}(\zeta) + (c, 0)` beyond the height $`2`, for an almost complex
structure which is $`J_{\infty}(t)` there, with $`J_{\infty}` continuous, and for one-periodic
$`C^2` Hamiltonians {lean}`H`. Let {lean}`x` be a one-periodic orbit of the end Hamiltonian
$`H'_{\infty}` of the positive output end, and {lean}`v` a Floer cylinder for $`J_{\infty}`,
$`H'_{\infty}`, of period one in $`t`. If {lean}`u` read in the recentred chart converges to
{lean}`x` in $`C^1` at the exponential rate $`\kappa > 0` as $`s \to \infty`, and {lean}`v` as
$`s \to -\infty`, then for every large $`R` the Floer operator of the pre-glued map at the recentred
output end, read in the recentred chart, is at most $`C' e^{-\kappa R}` on
$`(2, \infty) \times [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x : ℝ → V}
    {u v : ℝ × ℝ → V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jq : ℝ → V → AlmostComplexStructure V} {C κ : ℝ}
    (hJq : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxper : Periodic x 1) (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤
        C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi 2 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2)
        (fun ζ ↦ preglueAffineEnd c 1 inf x u v R (positiveEndChart inf ζ + (c, 0))) z‖ ≤
          C' * Real.exp (-(κ * R)) := by
  -- The recentred chart `w ↦ c + 1 w` is the translation by `(c, 0)`.
  have hA (z : ℝ × ℝ) : realChart (fun w ↦ (c : ℂ) + 1 * w) z = z + (c, 0) := by
    simp only [one_mul, realChart_ofReal_add]
  simp only [← hA] at hJq hu hfloer hu' hdu
  simpa only [comp_def, hA] using
    ω.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer one_ne_zero
      (exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hc₀ hc₁) hH
      hHs hJq hJc hu hfloer hx hxper hκ hu' hdu hvd hv hdv hvper hvF


/-- *The far-end estimate of the formal adjoint at the output end of the input-exchange family.* For
$`0 \le c \le 1` and one-periodic jointly $`C^2` Hamiltonians {lean}`H`, let $`J(z, y)` be
structures which are $`J_e(t)` at the points of the recentred output end chart
$`\zeta \mapsto \varphi'_{\infty}(\zeta) + (c, 0)` beyond the height $`2`, for a $`C^2` family
$`J_e`, with {lean}`J` $`C^1` there. Let {lean}`x` be a one-periodic orbit of the end Hamiltonian
$`H'_{\infty}` of the positive output end, let {lean}`u` be $`C^2` and solve the Floer equation of
the input-exchange datum {lean}`TauCeti.Floer.exchangePerturbation H c` at those points, and let
{lean}`v` be a $`C^2` Floer cylinder for $`J_e(t)` and $`H'_{\infty}(t) dt`, of period one in $`t`.
Suppose that {lean}`u` read in the recentred chart converges to {lean}`x` in $`C^1` at the
exponential rate $`\kappa > 0` as $`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that the
formal adjoint $`D^*_v` satisfies the injectivity estimate
$`\|\eta\|^2_{W^{1,2}} \le Cv \|D^*_v \eta\|^2_{L^2}` on $`C^2` covector fields of period one in
$`t` vanishing outside a strip. Then for every large gluing parameter $`R`, every $`C^2` covector
field $`\eta` with compact support in the part $`s > R / 2` of the recentred output end satisfies

$`\int_{(0, \infty) \times [0, 1]} (\|\partial_s \eta'\|^2 + \|\partial_t \eta'\|^2 + \|\eta'\|^2) \le 64 \pi^2 Cv \int |z - c|^2 \|D^*_{w_R} \eta(z)\|^2`

for the formal adjoint $`D^*_{w_R}` of the linearized Floer operator of the input-exchange datum
along the map $`w_R = \operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` pre-glued at the
recentred output end, where $`\eta'` is $`\eta` read in the recentred chart as a $`(0, 1)`-form
({name}`TauCeti.Floer.covectorPullback`). -/
theorem
eventually_le_mul_integral_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (positiveEndChart inf ζ + (c, 0), y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ (fun z ↦ z - (c, 0)) ⁻¹' endRegion inf (R / 2) →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (fun ζ ↦ positiveEndChart inf ζ + (c, 0))
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (preglueAffineEnd c 1 inf x u v R) η) ζ ≤
        64 * Real.pi ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z - c‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c 1 inf x u v R) η z‖ ^ 2 := by
  -- The recentred chart `w ↦ c + 1 w` is the translation by `(c, 0)`, with inverse the
  -- translation by `-(c, 0)`.
  have hA (z : ℝ × ℝ) : realChart (fun w ↦ (c : ℂ) + 1 * w) z = z + (c, 0) :=
    realChart_ofReal_add_one_mul c z
  have hA' (z : ℝ × ℝ) : realChart (fun w ↦ (w - c) / 1) z = z - (c, 0) :=
    TauCeti.Complex.realChart_sub_ofReal_div_one c z
  -- Beyond the height `2` the recentred output end lies on the pair of pants, where the
  -- input-exchange datum is smooth.
  have hS (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :
      positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
      (by linarith)
  -- The estimate at the output end moved by `w ↦ c + 1 w`.
  have h :=
  eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueAffineEnd
    ω inf one_ne_zero (exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hc₀ hc₁)
      (hH inf) (hHs inf)
    (fun ζ hζ y ↦ by
      rw [hA]
      exact contDiffAt_uncurry_exchangePerturbation hH hHs c (hS ζ hζ) y 1)
    (fun ζ hζ y ↦ by
      rw [hA]
      exact contDiffAt_uncurry_exchangePerturbation hH hHs c (hS ζ hζ) y Complex.I)
    (fun ζ hζ y ↦ by rw [hA]; exact hJ ζ hζ y) hJe (fun ζ hζ ↦ by rw [hA]; exact hJeq ζ hζ) hx hxp
    (fun ζ hζ ↦ by rw [hA]; exact hu ζ hζ) (fun ζ hζ ↦ by rw [hA]; exact hF ζ hζ) hv hvp hvF hκ
    (by simpa only [Function.comp_apply, hA] using hux) (by simpa only [comp_def, hA] using hdux)
    hvx hdvx hCv hestv
  have hψ : (realChart fun w ↦ (c : ℂ) + 1 * w) ∘ positiveEndChart inf =
      fun ζ ↦ positiveEndChart inf ζ + (c, 0) := funext fun ζ ↦ hA _
  filter_upwards [h] with R hR η hη hηc hηR
  have hηR' : tsupport η ⊆ realChart (fun w ↦ (w - c) / 1) ⁻¹' endRegion inf (R / 2) :=
    fun z hz ↦ by simpa only [mem_preimage, hA'] using hηR hz
  simpa only [hψ, endCenter_inf, mul_zero, add_zero] using hR hη hηc hηR'


/-- *The map pre-glued at the recentred output end solves the Floer equation far out there.* Let
{lean}`H` be period-one Hamiltonians differentiable in the target point and $`0 \le c \le 1`, let
{lean}`x` be a $`C^1` loop and {lean}`v` a $`C^1` Floer cylinder for $`J_e(t)` and
$`H'_{\infty}(t) dt`, both of period one in $`t`, and let {lean}`u` be $`C^1` on $`S`. Then for
$`R \ge 1`, at every point $`\varphi'_{\infty}(\zeta) + (c, 0)` of the recentred output end with
{lean}`ζ.1 ≥ R + 2` at which the structure is {lean}`Je ζ.2`, the map
$`w_R = \operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` solves the Floer equation of the
input-exchange datum {lean}`TauCeti.Floer.exchangePerturbation H c`: there it is the translate
$`v(s - 2R, t)`. -/
theorem isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_positiveEndChart_inf_add
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, Differentiable ℝ (H q t)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {R : ℝ} (hR : 1 ≤ R) {ζ : ℝ × ℝ} (hζ : R + 2 ≤ ζ.1)
    (hJ : J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0))
        (preglueAffineEnd c 1 inf x u v R (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd c 1 inf x u v R) (positiveEndChart inf ζ + (c, 0)) :
          ℝ × ℝ →ₗ[ℝ] V) := by
  -- The input-exchange datum read through the recentring `w ↦ c + 1 w` is `H_∞(t) dt` beyond the
  -- height `2` of the output end.
  have hS : positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
      (by linarith)
  have hwd : DifferentiableAt ℝ (preglueAffineEnd c 1 inf x u v R)
      (positiveEndChart inf ζ + (c, 0)) :=
    ((contDiffOn_preglueAffineEnd_inf (n := 1) one_ne_zero hx hxp hv hvp hR
      isOpen_thricePuncturedSphereReal hu).differentiableOn one_ne_zero _ hS).differentiableAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hS)
  have h :=
    ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart
      (q := inf) (c := c) (a := 1) one_ne_zero (K := exchangePerturbation H c) (T₀ := 2)
      (fun w y hw ↦ exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hc₀ hc₁ w y hw)
      (hH inf) (hHd inf) (J := J) (Jq := Je) hxp hvp hvF (by linarith : (0 : ℝ) ≤ R)
      (by linarith) (by linarith) (by rw [realChart_ofReal_add_one_mul]; exact hJ)
      (by rw [realChart_ofReal_add_one_mul]; exact hwd)
  simpa only [realChart_ofReal_add_one_mul] using h

/-- *The map pre-glued at the recentred output end solves the Floer equation far out on every end.*
Under the hypotheses of
{name}`isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_positiveEndChart_inf_add`, with the
structure $`J_e,\infty(t)` beyond the height {lean}`R₁` of the recentred output end, let {lean}`u`
solve the Floer equation of the input-exchange datum beyond the height {lean}`R₁` on the input ends.
Then for $`R > 2` the map $`w_R = \operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` solves
it beyond the height {lean}`max R₁ (R + 2)` on the input ends, where it is {lean}`u`, and on the
recentred output end, where it is the translate of {lean}`v`. -/
theorem isComplexLinearMap_perturbedFDeriv_exchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, Differentiable ℝ (H q t)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {R : ℝ} (hR : 2 < R) :
    (∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      max R₁ (R + 2) ≤ (positiveEndCoord q z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (preglueAffineEnd c 1 inf x u v R z)) (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueAffineEnd c 1 inf x u v R) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ z : ℝ × ℝ, max R₁ (R + 2) ≤ (positiveEndCoord inf z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J (z + (c, 0)) (preglueAffineEnd c 1 inf x u v R (z + (c, 0)))) (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueAffineEnd c 1 inf x u v R) (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
  refine ⟨fun q hq z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · -- On the input ends, `w_R` agrees with `u` near `z`.
    have heq := preglueAffineEnd_eventuallyEq_of_ne_inf (x := x) (u := u) (v := v) hc₀ hc₁ hq
      (by linarith [le_max_right R₁ (R + 2)]) hR
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hF q hq z hz ((le_max_left _ _).trans hzR)
  · -- On the recentred output end, `z` is the image under the end chart of its end coordinates.
    have hz : positiveEndChart inf (positiveEndCoord inf z) = z :=
      positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
        (by linarith [le_max_right R₁ (R + 2)])
    have h := ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_positiveEndChart_inf_add hH hHd
      hc₀ hc₁ hx hxp hu hv hvp hvF (by linarith) (ζ := positiveEndCoord inf z)
      ((le_max_right _ _).trans hzR) (hJeq_inf _ ((le_max_left _ _).trans hzR))
    rwa [hz] at h

end SymplecticForm

end TauCeti
