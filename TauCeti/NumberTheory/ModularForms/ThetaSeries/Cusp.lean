/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Translation
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Algebra.Module.ZLattice.Summable
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta series at the cusp $`\infty`

Let $`L` be a discrete subgroup of a finite-dimensional real normed space $`E`. This file studies
the theta series $`\Theta_L(\tau) = \sum_{v \in L} \exp(\pi i \|v\|^2 \tau)` and the theta series
$`\theta_{\gamma+L}(\tau) = \sum_{v \in L} \exp(\pi i \|\gamma + v\|^2 \tau)` of a translate as
$`im \tau \to \infty`, and on the imaginary axis.

The term of index $`v` has norm $`\exp(-\pi \|\gamma + v\|^2 \operatorname{im} \tau)`. On a
half-plane $`\{\tau \mid y \le \operatorname{im} \tau\}`, $`0 < y`, the terms are therefore
dominated by the summable Gaussian $`\exp(-\pi y \|\gamma + v\|^2)`, so the series are bounded at
$`i\infty`; and as $`im \tau \to \infty` every term tends to $`0`, except the term of the vector
$`v = -\gamma`, which is constantly $`1` and exists only when $`\gamma \in L`. By dominated
convergence, $`\Theta_L(\tau) \to 1`, while $`\theta_{\gamma+L}(\tau) \to 0` for $`\gamma \notin L`.
Together with holomorphy and periodicity this identifies the constant term of the $`q`-expansion of
$`\Theta_L`: it is $`1`, in $`q = \exp(2 \pi i \tau)` for an even lattice and in
$`\exp(\pi(i, \tau))` for an integral one. It also shows that $`\Theta_L` is never a cusp form, for
any group having $`\infty` as a cusp.

On the imaginary axis $`\tau = i y` every term is the positive real number
$`\exp(-\pi y \|\gamma + v\|^2)`, so $`\theta_{\gamma+L}(i y)` is a positive real number and
$`\Theta_L(i y) \ge 1`. In particular $`\Theta_L` does not vanish there; this is the nonvanishing
used to show that the rank of an even unimodular lattice is divisible by $`8`. Splitting a discrete
subgroup $`L` into the cosets of $`M \le L` further shows that
$`\theta_{\gamma+M}(i y) \le \theta_{\gamma+L}(i y)` and $`\Theta_M(i y) \le \Theta_L(i y)` on real
parts, with equality if and only if $`M = L`. In particular the theta series $`\theta_{\gamma+M}`
and $`\theta_{\gamma+L}` (and $`\Theta_M` and $`\Theta_L`) are equal as functions if and only if
$`M = L`.

## Main statements

* {forward}`ZLattice.tendsto_tsum_mul_thetaTerm_atImInfty`: a theta sum weighted by coefficients of
  norm at most $`1` tends at $`i\infty` to the sum of the weights of the vectors $`v \in L` with
  $`\gamma + v = 0`.
* {forward}`ZLattice.isBoundedAtImInfty_thetaCoset`,
  {forward}`ZLattice.isBoundedAtImInfty_thetaSeries`: the theta series are bounded at $`i\infty`.
* {forward}`ZLattice.tendsto_thetaSeries_atImInfty`, {forward}`ZLattice.valueAtInfty_thetaSeries`:
  $`\Theta_L(\tau) \to 1` as $`im \tau \to \infty`.
* {forward}`ZLattice.not_isZeroAtImInfty_thetaSeries`, {forward}`ZLattice.coe_ne_thetaSeries`,
  {forward}`ZLattice.not_isCuspForm_of_coe_eq_thetaSeries`: $`\Theta_L` does not vanish at
  $`\infty`, so it is not a cusp form on any group having $`\infty` as a cusp.
* {forward}`ZLattice.isZeroAtImInfty_thetaCoset`: $`\theta_{\gamma+L}(\tau) \to 0` as
  $`im \tau \to \infty` when $`\gamma \notin L`.
* {forward}`ZLattice.IsEven.qExpansion_thetaSeries_coeff_zero`: for even $`L` the constant term of
  the $`q`-expansion of $`\Theta_L` is $`1`;
  {forward}`ZLattice.IsIntegral.qExpansion_two_thetaSeries_coeff_zero` is the same statement in
  $`\exp(\pi(i, \tau))` for integral $`L`.
* {forward}`ZLattice.thetaCoset_eq_ofReal_of_re_eq_zero`,
  {forward}`ZLattice.thetaSeries_eq_ofReal_of_re_eq_zero`, {forward}`ZLattice.re_thetaCoset_pos`,
  {forward}`ZLattice.one_le_re_thetaSeries`, {forward}`ZLattice.thetaSeries_ne_zero`,
  {forward}`ZLattice.ne_zero_of_coe_eq_thetaSeries`: on the imaginary axis $`\theta_{\gamma+L}` and
  $`\Theta_L` are real and positive and $`\Theta_L \ge 1`, so $`\Theta_L` and any bundled form with
  underlying function $`\Theta_L` are nonzero.
* {forward}`ZLattice.re_thetaCoset_mono`, {forward}`ZLattice.re_thetaCoset_lt_of_lt`,
  {forward}`ZLattice.re_thetaSeries_mono`, {forward}`ZLattice.re_thetaSeries_lt_of_lt`,
  {forward}`ZLattice.thetaCoset_eq_iff_eq_of_le_of_re_eq_zero`,
  {forward}`ZLattice.thetaSeries_eq_iff_eq_of_le_of_re_eq_zero`: for a subgroup $`M \le L` of a
  discrete $`L`, on the imaginary axis $`\theta_{\gamma+M} \le \theta_{\gamma+L}` and
  $`\Theta_M \le \Theta_L` on real parts, with equality if and only if $`M = L`.
* {forward}`ZLattice.thetaCoset_eq_iff_of_le`, {forward}`ZLattice.thetaSeries_eq_iff_of_le`,
  {forward}`ZLattice.thetaSeries_ne_of_lt`: for $`M \le L` with $`L` discrete,
  $`\theta_{\gamma+M} = \theta_{\gamma+L}` and $`\Theta_M = \Theta_L` as functions on $`\mathbb{H}`
  if and only if $`M = L`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Ch. VII §6.
* W. Ebeling, _Lattices and Codes_, Ch. 2.
-/

public section

open Complex Filter Topology
open UpperHalfPlane (atImInfty IsBoundedAtImInfty IsZeroAtImInfty valueAtInfty qExpansion
  ofComplex)
open scoped Real UpperHalfPlane

namespace ZLattice

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- On the half-plane {lean}`{τ | y ≤ im τ}`, the theta series of $`\gamma + L` is bounded in norm
by $`\sum_{v \in L} \exp(-\pi y \|\gamma + v\|^2)`, its value at $`i y`, provided this Gaussian sum
converges (it does for a discrete {lean}`L`, by {name}`summable_exp_neg_mul_norm_add_sq`). -/
theorem norm_thetaCoset_le (γ : E) {y : ℝ}
    (hs : Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)) {τ : ℍ}
    (hτ : y ≤ τ.im) :
    ‖thetaCoset L γ τ‖ ≤ ∑' v : L, Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2) := by
  rw [thetaCoset_apply]
  exact tsum_of_norm_bounded hs.hasSum
    fun _ => norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hτ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- The theta series of a translate of a subgroup is bounded at $`i\infty`. -/
theorem isBoundedAtImInfty_thetaCoset (γ : E) : IsBoundedAtImInfty (thetaCoset L γ) := by
  by_cases h : ∃ y : ℝ, 0 < y ∧ Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)
  · obtain ⟨y, _, hs⟩ := h
    exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr
      ⟨_, y, fun _ hτ => norm_thetaCoset_le L γ hs hτ⟩
  · rw [thetaCoset_eq_zero_of_forall_not_summable L γ fun y hy hs => h ⟨y, hy, hs⟩]
    exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨0, 0, fun _ _ => by simp⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- The theta series of a subgroup is bounded at $`i\infty`. -/
theorem isBoundedAtImInfty_thetaSeries : IsBoundedAtImInfty (thetaSeries L) := by
  simpa using isBoundedAtImInfty_thetaCoset L 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
open Classical in
/-- *Weighted theta sums at $`i\infty`.* For weights $`w(v)` of norm at most $`1`, the weighted
theta sum $`\sum_{v \in L} w(v) \exp(\pi i \|\gamma + v\|^2 \tau)` tends at $`i\infty` to the sum of
the weights of the vectors $`v \in L` with $`\gamma + v = 0`, by dominated convergence: the term of
such a $`v` is constantly $`w(v)`, and every other term tends to $`0`. The Gaussian sum
$`\sum_{v \in L} \exp(-\pi y \|\gamma + v\|^2)` has to converge for some {lean}`y`, as it does for a
discrete {lean}`L`, by {name}`summable_exp_neg_mul_norm_add_sq`. -/
theorem tendsto_tsum_mul_thetaTerm_atImInfty (γ : E) (w : L → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    {y : ℝ} (hs : Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)) :
    Tendsto (fun τ : ℍ => ∑' v : L, w v * cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ))
      atImInfty (𝓝 (∑' v : L, if γ + (v : E) = 0 then w v else 0)) := by
  refine tendsto_tsum_of_dominated_convergence hs (fun v => ?_) ?_
  · split_ifs with hv
    · simp [hv]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun τ => (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hw v))) ?_
    simp_rw [norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im]
    exact Real.tendsto_exp_atBot.comp <|
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hv) 2)))
  · filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | y ≤ τ.im}).mpr ⟨y, fun _ h => h⟩]
      with τ hτ v
    exact (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) (hw v)).trans <|
      norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hτ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
open Classical in
/-- The theta series of $`\gamma + L` tends at $`i\infty` to the number of vectors $`v \in L` with
$`\gamma + v = 0`, provided the Gaussian sum $`\sum_{v \in L} \exp(-\pi y \|\gamma + v\|^2)`
converges for some {lean}`y`. -/
private theorem tendsto_thetaCoset_atImInfty_tsum_ite (γ : E) {y : ℝ}
    (hs : Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)) :
    Tendsto (thetaCoset L γ) atImInfty (𝓝 (∑' v : L, if γ + (v : E) = 0 then 1 else 0)) :=
  (tendsto_tsum_mul_thetaTerm_atImInfty L γ (fun _ => 1) (fun _ => norm_one.le) hs).congr
    fun τ => by simp [thetaCoset_apply]

/-- The theta series of a discrete subgroup tends to $`1` at $`i\infty`: every term except the term
{lean}`exp 0 = 1` of the zero vector tends to $`0`. -/
theorem tendsto_thetaSeries_atImInfty : Tendsto (thetaSeries L) atImInfty (𝓝 1) := by
  classical
  convert tendsto_thetaCoset_atImInfty_tsum_ite L 0
    (summable_exp_neg_mul_norm_add_sq L (c := π * 1) (by positivity) 0) using 2
  · simp
  · rw [← tsum_ite_eq (0 : L) fun _ => (1 : ℂ)]
    exact tsum_congr fun v => by split_ifs <;> simp_all

/-- The value of the theta series of a discrete subgroup at the cusp $`\infty` is $`1`. -/
@[simp]
theorem valueAtInfty_thetaSeries : valueAtInfty (thetaSeries L) = 1 :=
  (tendsto_thetaSeries_atImInfty L).limUnder_eq

/-- The theta series of a discrete subgroup does not vanish at $`i\infty`, since it tends to $`1`.
-/
@[simp]
theorem not_isZeroAtImInfty_thetaSeries : ¬ IsZeroAtImInfty (thetaSeries L) := fun h =>
  one_ne_zero <| tendsto_nhds_unique (tendsto_thetaSeries_atImInfty L) h

/-- *The theta series is never a cusp form.* For a subgroup {lean}`Γ` of
$`\operatorname{GL}(2, \mathbb{R})` having $`\infty` as a cusp, no cusp form on {lean}`Γ`, of any
weight, has $`\Theta_L` as its underlying function, because $`\Theta_L` does not vanish at
$`\infty`. -/
theorem coe_ne_thetaSeries {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    [CuspFormClass F Γ k] [Fact (IsCusp OnePoint.infty Γ)] (f : F) :
    ⇑f ≠ thetaSeries L := fun h =>
  not_isZeroAtImInfty_thetaSeries L (h ▸ CuspFormClass.zero_at_infty f)

/-- A modular form whose underlying function is $`\Theta_L`, on a subgroup {lean}`Γ` of
$`\operatorname{GL}(2, \mathbb{R})` having $`\infty` as a cusp, is not a cusp form. -/
theorem not_isCuspForm_of_coe_eq_thetaSeries {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [Fact (IsCusp OnePoint.infty Γ)] {k : ℤ} {f : ModularForm Γ k}
    (hf : ⇑f = thetaSeries L) : ¬ ModularForm.IsCuspForm f := by
  rintro ⟨g, rfl⟩
  exact coe_ne_thetaSeries L g <| funext fun z =>
    (CuspForm.toModularFormₗ_apply g z).symm.trans (congrFun hf z)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- For $`\gamma \notin L` the theta series of the translate $`\gamma + L` tends to $`0` at
$`i\infty`, since no vector of $`\gamma + L` is zero. -/
theorem isZeroAtImInfty_thetaCoset {γ : E} (hγ : γ ∉ L) : IsZeroAtImInfty (thetaCoset L γ) := by
  have h (v : L) : γ + (v : E) ≠ 0 := fun h0 => hγ <| by
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem v.property
  by_cases hex : ∃ y : ℝ, 0 < y ∧ Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)
  · obtain ⟨y, _, hs⟩ := hex
    simpa [h, UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter] using
      tendsto_thetaCoset_atImInfty_tsum_ite L γ hs
  · rw [thetaCoset_eq_zero_of_forall_not_summable L γ fun y hy hs => hex ⟨y, hy, hs⟩]
    exact tendsto_const_nhds

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- For $`\gamma \notin L` the value of the theta series of $`\gamma + L` at the cusp $`\infty` is
$`0`. -/
theorem valueAtInfty_thetaCoset {γ : E} (hγ : γ ∉ L) : valueAtInfty (thetaCoset L γ) = 0 :=
  (isZeroAtImInfty_thetaCoset L hγ).valueAtInfty_eq_zero

/-- The constant term of the $`q`-expansion with period {lean}`h` of the theta series of a discrete
subgroup is $`1`, whenever the theta series has period {lean}`h`. -/
theorem qExpansion_thetaSeries_coeff_zero {h : ℝ} (hh : 0 < h)
    (hper : ∀ τ : ℍ, thetaSeries L (h +ᵥ τ) = thetaSeries L τ) :
    (qExpansion h (thetaSeries L)).coeff 0 = 1 := by
  have hper' := UpperHalfPlane.periodic_comp_ofComplex hper
  rw [UpperHalfPlane.qExpansion_coeff_zero hh (UpperHalfPlane.analyticAt_cuspFunction_zero hh hper'
    (mdifferentiable_thetaSeries L) (isBoundedAtImInfty_thetaSeries L)) hper',
    valueAtInfty_thetaSeries]

variable {L} in
omit [DiscreteTopology L] in
/-- For an even lattice, the constant term of the $`q`-expansion of $`\Theta_L` in
$`q = \exp(2 \pi i \tau)` is $`1`. -/
theorem IsEven.qExpansion_thetaSeries_coeff_zero (hL : IsEven L) :
    (qExpansion 1 (thetaSeries L)).coeff 0 = 1 := by
  have := hL.discreteTopology
  exact ZLattice.qExpansion_thetaSeries_coeff_zero L one_pos hL.thetaSeries_one_vadd

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L]

omit [DiscreteTopology L] in
/-- For an integral lattice, the constant term of the $`q`-expansion of $`\Theta_L` with period
$`2`, in $`\exp(\pi(i, \tau))`, is $`1`. -/
theorem IsIntegral.qExpansion_two_thetaSeries_coeff_zero (hL : IsIntegral L) :
    (qExpansion 2 (thetaSeries L)).coeff 0 = 1 := by
  have := hL.discreteTopology
  exact ZLattice.qExpansion_thetaSeries_coeff_zero L two_pos hL.thetaSeries_two_vadd

end InnerProduct

section ImaginaryAxis

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)

/-- On the imaginary axis the theta series of $`\gamma + L` is real:
$`\theta_{\gamma+L}(i y) = \sum_{v \in L} \exp(-\pi y \|\gamma + v\|^2)`. -/
theorem thetaCoset_eq_ofReal_of_re_eq_zero (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    thetaCoset L γ τ = ((∑' v : L, Real.exp (-(π * τ.im) * ‖γ + (v : E)‖ ^ 2) : ℝ) : ℂ) := by
  have hτ' : (τ : ℂ) = τ.im * I := Complex.ext (by simp [hτ]) (by simp)
  rw [thetaCoset_apply, ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [hτ', ofReal_exp]
  congr 1
  push_cast
  linear_combination (π * ‖γ + (v : E)‖ ^ 2 * τ.im : ℂ) * I_sq

/-- On the imaginary axis the theta series of {lean}`L` is real:
$`\Theta_L(i y) = \sum_{v \in L} \exp(-\pi y \|v\|^2)`. -/
theorem thetaSeries_eq_ofReal_of_re_eq_zero {τ : ℍ} (hτ : τ.re = 0) :
    thetaSeries L τ = ((∑' v : L, Real.exp (-(π * τ.im) * ‖(v : E)‖ ^ 2) : ℝ) : ℂ) := by
  simpa using thetaCoset_eq_ofReal_of_re_eq_zero L 0 hτ

/-- On the imaginary axis the theta series of $`\gamma + L` has zero imaginary part. -/
theorem im_thetaCoset_eq_zero_of_re_eq_zero (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaCoset L γ τ).im = 0 := by
  rw [thetaCoset_eq_ofReal_of_re_eq_zero L γ hτ, ofReal_im]

/-- On the imaginary axis the theta series of {lean}`L` has zero imaginary part. -/
theorem im_thetaSeries_eq_zero_of_re_eq_zero {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries L τ).im = 0 := by
  simpa using im_thetaCoset_eq_zero_of_re_eq_zero L 0 hτ

/-- On the imaginary axis $`\theta_{\gamma+L}(\tau)` equals the coercion of its real part. -/
theorem ofReal_re_thetaCoset_of_re_eq_zero (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    ((thetaCoset L γ τ).re : ℂ) = thetaCoset L γ τ :=
  Complex.ext (ofReal_re _) ((ofReal_im _).trans (im_thetaCoset_eq_zero_of_re_eq_zero L γ hτ).symm)

/-- On the imaginary axis $`\Theta_L(\tau)` equals the coercion of its real part. -/
theorem ofReal_re_thetaSeries_of_re_eq_zero {τ : ℍ} (hτ : τ.re = 0) :
    ((thetaSeries L τ).re : ℂ) = thetaSeries L τ := by
  simpa using ofReal_re_thetaCoset_of_re_eq_zero L 0 hτ

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- On the imaginary axis the theta series of $`\gamma + L` has positive real part (and is real, by
{name}`ZLattice.thetaCoset_eq_ofReal_of_re_eq_zero`). -/
theorem re_thetaCoset_pos (γ : E) {τ : ℍ} (hτ : τ.re = 0) : 0 < (thetaCoset L γ τ).re := by
  rw [thetaCoset_eq_ofReal_of_re_eq_zero L γ hτ, ofReal_re]
  exact (summable_exp_neg_mul_norm_add_sq L (by positivity) γ).tsum_pos
    (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- On the imaginary axis the theta series of a discrete subgroup has real part at least $`1`, the
contribution of the zero vector (and is real, by
{name}`ZLattice.thetaSeries_eq_ofReal_of_re_eq_zero`). -/
theorem one_le_re_thetaSeries {τ : ℍ} (hτ : τ.re = 0) : 1 ≤ (thetaSeries L τ).re := by
  rw [← thetaCoset_zero, thetaCoset_eq_ofReal_of_re_eq_zero L 0 hτ, ofReal_re]
  simpa using (summable_exp_neg_mul_norm_add_sq L (c := π * τ.im) (by positivity) 0).le_tsum 0
    fun _ _ => (Real.exp_pos _).le

/-- The theta series of a discrete subgroup does not vanish on the imaginary axis. -/
theorem thetaSeries_ne_zero_of_re_eq_zero {τ : ℍ} (hτ : τ.re = 0) : thetaSeries L τ ≠ 0 :=
  fun h => (one_le_re_thetaSeries L hτ).not_gt (by rw [h, zero_re]; exact one_pos)

/-- The theta series of a discrete subgroup is not the zero function: its real part on the
imaginary axis is at least $`1`. -/
@[simp]
theorem thetaSeries_ne_zero : thetaSeries L ≠ 0 := fun h =>
  thetaSeries_ne_zero_of_re_eq_zero L UpperHalfPlane.I_re <|
    (congrFun h UpperHalfPlane.I).trans (Pi.zero_apply _)

/-- Any bundled function on $`\mathbb{H}` whose underlying function is $`\Theta_L` is nonzero. -/
theorem ne_zero_of_coe_eq_thetaSeries {F : Type*} [FunLike F ℍ ℂ] [Zero F] [IsZeroApply F]
    {f : F} (hf : ⇑f = thetaSeries L) : f ≠ 0 := fun h =>
  thetaSeries_ne_zero L <| hf.symm.trans <| (congrArg DFunLike.coe h).trans FunLike.coe_zero

section Sublattice

variable {M : Submodule ℤ E} {L}

/-- For a proper subgroup $`M < L` of a discrete subgroup {lean}`L` in a finite-dimensional real
normed space, on the imaginary axis {lean}`(thetaCoset M γ τ).re < (thetaCoset L γ τ).re`: every
nontrivial coset of {lean}`M` in {lean}`L` contributes a strictly positive Gaussian sum. -/
theorem re_thetaCoset_lt_of_lt (hML : M < L) (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaCoset M γ τ).re < (thetaCoset L γ τ).re := by
  have : DiscreteTopology M := DiscreteTopology.of_subset ‹DiscreteTopology L› hML.le
  have hsum : HasSum (fun y : L ⧸ M.submoduleOf L ↦
      (thetaCoset M (γ + ((Quotient.out y : L) : E)) τ).re) (thetaCoset L γ τ).re :=
    Complex.reCLM.hasSum (hasSum_thetaCoset_add_out L hML.le γ τ)
  have hzero : thetaCoset M (γ + ((Quotient.out (0 : L ⧸ M.submoduleOf L) : L) : E)) τ =
      thetaCoset M γ τ := by
    refine congrFun (thetaCoset_eq_of_sub_mem M ?_) τ
    rw [add_sub_cancel_left]
    have h0 : Submodule.Quotient.mk (Quotient.out (0 : L ⧸ M.submoduleOf L)) =
        (0 : L ⧸ M.submoduleOf L) := Submodule.Quotient.mk_out 0
    simpa [Submodule.submoduleOf] using (Submodule.Quotient.mk_eq_zero _).mp h0
  obtain ⟨x, hxL, hxM⟩ := exists_mem_notMem_of_lt hML
  let q : L ⧸ M.submoduleOf L := Submodule.Quotient.mk ⟨x, hxL⟩
  have hq : q ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply]
    exact hxM
  rw [← hzero]
  exact lt_hasSum hsum 0 (fun _ _ ↦ (re_thetaCoset_pos M _ hτ).le) q hq
    (re_thetaCoset_pos M _ hτ)

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`(thetaCoset M γ τ).re ≤ (thetaCoset L γ τ).re`. -/
theorem re_thetaCoset_mono (hML : M ≤ L) (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaCoset M γ τ).re ≤ (thetaCoset L γ τ).re := by
  rcases hML.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (re_thetaCoset_lt_of_lt hlt γ hτ).le

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`(thetaCoset M γ τ).re < (thetaCoset L γ τ).re` holds if and only
if $`M < L`. -/
theorem re_thetaCoset_lt_iff_lt_of_le (hML : M ≤ L) (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaCoset M γ τ).re < (thetaCoset L γ τ).re ↔ M < L := by
  refine ⟨fun h ↦ hML.lt_of_ne ?_, fun h ↦ re_thetaCoset_lt_of_lt h γ hτ⟩
  rintro rfl
  exact lt_irrefl _ h

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`(thetaCoset M γ τ).re = (thetaCoset L γ τ).re` holds if and only
if $`M = L`. -/
theorem re_thetaCoset_eq_iff_eq_of_le (hML : M ≤ L) (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaCoset M γ τ).re = (thetaCoset L γ τ).re ↔ M = L := by
  rw [← not_iff_not, ← ne_eq, (re_thetaCoset_mono hML γ hτ).lt_iff_ne.symm,
    re_thetaCoset_lt_iff_lt_of_le hML γ hτ, hML.lt_iff_ne]

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`thetaCoset M γ τ = thetaCoset L γ τ` holds if and only if
$`M = L`. -/
theorem thetaCoset_eq_iff_eq_of_le_of_re_eq_zero (hML : M ≤ L) (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    thetaCoset M γ τ = thetaCoset L γ τ ↔ M = L := by
  refine ⟨fun h ↦ (re_thetaCoset_eq_iff_eq_of_le hML γ hτ).mp (congrArg Complex.re h), ?_⟩
  rintro rfl
  rfl

/-- For a proper subgroup $`M < L` of a discrete subgroup {lean}`L` in a finite-dimensional real
normed space, on the imaginary axis $`\theta_{\gamma+M}(\tau) \ne \theta_{\gamma+L}(\tau)`. -/
theorem thetaCoset_ne_of_lt_of_re_eq_zero (hML : M < L) (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    thetaCoset M γ τ ≠ thetaCoset L γ τ :=
  mt (thetaCoset_eq_iff_eq_of_le_of_re_eq_zero hML.le γ hτ).mp hML.ne

/-- For a proper subgroup $`M < L` of a discrete subgroup {lean}`L` in a finite-dimensional real
normed space, on the imaginary axis {lean}`(thetaSeries M τ).re < (thetaSeries L τ).re`. -/
theorem re_thetaSeries_lt_of_lt (hML : M < L) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries M τ).re < (thetaSeries L τ).re := by
  simpa using re_thetaCoset_lt_of_lt hML 0 hτ

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`(thetaSeries M τ).re ≤ (thetaSeries L τ).re`. -/
theorem re_thetaSeries_mono (hML : M ≤ L) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries M τ).re ≤ (thetaSeries L τ).re := by
  simpa using re_thetaCoset_mono hML 0 hτ

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`(thetaSeries M τ).re < (thetaSeries L τ).re` holds if and only
if $`M < L`. -/
theorem re_thetaSeries_lt_iff_lt_of_le (hML : M ≤ L) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries M τ).re < (thetaSeries L τ).re ↔ M < L := by
  simpa using re_thetaCoset_lt_iff_lt_of_le hML 0 hτ

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`(thetaSeries M τ).re = (thetaSeries L τ).re` holds if and only
if $`M = L`. -/
theorem re_thetaSeries_eq_iff_eq_of_le (hML : M ≤ L) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries M τ).re = (thetaSeries L τ).re ↔ M = L := by
  simpa using re_thetaCoset_eq_iff_eq_of_le hML 0 hτ

/-- For a subgroup $`M \le L` of a discrete subgroup {lean}`L` in a finite-dimensional real normed
space, on the imaginary axis {lean}`thetaSeries M τ = thetaSeries L τ` holds if and only if
$`M = L`. -/
theorem thetaSeries_eq_iff_eq_of_le_of_re_eq_zero (hML : M ≤ L) {τ : ℍ} (hτ : τ.re = 0) :
    thetaSeries M τ = thetaSeries L τ ↔ M = L := by
  simpa using thetaCoset_eq_iff_eq_of_le_of_re_eq_zero hML 0 hτ

/-- For a proper subgroup $`M < L` of a discrete subgroup {lean}`L` in a finite-dimensional real
normed space, on the imaginary axis $`\Theta_M(\tau) \ne \Theta_L(\tau)`. -/
theorem thetaSeries_ne_of_lt_of_re_eq_zero (hML : M < L) {τ : ℍ} (hτ : τ.re = 0) :
    thetaSeries M τ ≠ thetaSeries L τ :=
  mt (thetaSeries_eq_iff_eq_of_le_of_re_eq_zero hML.le hτ).mp hML.ne

end Sublattice

end ImaginaryAxis

section SublatticeFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M L : Submodule ℤ E} [DiscreteTopology L]

/-- For $`M \le L`, the coset theta series $`\theta_{\gamma+M}` and $`\theta_{\gamma+L}` are equal
as functions on $`\mathbb{H}` if and only if $`M = L`. -/
theorem thetaCoset_eq_iff_of_le (hML : M ≤ L) (γ : E) :
    thetaCoset M γ = thetaCoset L γ ↔ M = L :=
  ⟨fun h => (thetaCoset_eq_iff_eq_of_le_of_re_eq_zero hML γ UpperHalfPlane.I_re).mp
    (congrFun h UpperHalfPlane.I), fun h => h ▸ rfl⟩

/-- For $`M \le L`, the theta series $`\Theta_M` and $`\Theta_L` are equal as functions on
$`\mathbb{H}` if and only if $`M = L`. -/
theorem thetaSeries_eq_iff_of_le (hML : M ≤ L) :
    thetaSeries M = thetaSeries L ↔ M = L := by
  simpa using thetaCoset_eq_iff_of_le hML 0

/-- For a proper subgroup $`M < L`, $`\Theta_M \ne \Theta_L`. -/
theorem thetaSeries_ne_of_lt (hML : M < L) : thetaSeries M ≠ thetaSeries L :=
  mt (thetaSeries_eq_iff_of_le hML.le).mp hML.ne

end SublatticeFunction

end ZLattice
