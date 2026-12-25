/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.PointPair
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.RealAnalytic
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.NumberTheory.Modular.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The automorphic Green function of level $`N`

For $`N : \mathbb{N}`, a complex $`s` with $`1 < \operatorname{re} s`, and $`z, w \in \mathbb{H}`,
the *automorphic Green function of level $`N`* of Gross and Zagier is

$`G_{N,s}(z, w) = \sum_{\gamma \in \Gamma_0(N) / \{\pm 1\}} g_s(z, \gamma w)`,

where $`g_s(z, w) = -2 Q_{s-1}(\cosh d(z, w))` is the point-pair invariant
({name}`TauCeti.UpperHalfPlane.pointPairInvariant`) and the sum runs over the image
{forward_lean}`TauCeti.CongruenceSubgroup.Gamma0Projective N` of $`\Gamma_0(N)` in
$`\operatorname{PSL}(2, \mathbb{Z})`, so that each pair $`\pm\gamma` is counted once. For $`z` off
the $`\Gamma_0(N)`-orbit of $`w`, Gross and Zagier identify it with $`-4\pi` times the resolvent
kernel of the hyperbolic Laplacian on $`\Gamma_0(N) \backslash \mathbb{H}`; that identification is
not formalized here. On the orbit the summand with $`\gamma w = z` takes the junk value $`0` of
$`Q_{s-1}(1)`, and the sum carries no meaning there.

This file proves that the series converges absolutely for $`1 < \operatorname{re} s`, that its value
is $`\Gamma_0(N)`-invariant in each variable, and that it is symmetric in $`z` and $`w`.

The convergence rests on a lattice-point estimate for the orbit $`\Gamma_0(N) w`, a comparison with
the real-analytic Eisenstein series $`E_N`
({name}`TauCeti.EisensteinSeries.realAnalyticEisenstein`): for $`1 < \sigma`,

$`\sum_{\gamma \in \Gamma_0(N) / \{\pm 1\}} (\cosh d(z, \gamma w))^{-\sigma} \le (2 \operatorname{Im} w)^{\sigma} M(\operatorname{Im} w, \sigma) E_N(z, \sigma)`,

with $`M(b, \sigma) = \int (t^2 + b^2)^{-\sigma} \, dt + 2 b^{-2\sigma}`. Writing $`\gamma = r T^n`
with $`r` a representative of the coset $`\gamma \langle T\rangle` and $`\zeta = r^{-1} z`, the
identity
$`\cosh d(\zeta + n, w) = \frac{(n + \operatorname{Re} \zeta - \operatorname{Re} w)^2 + (\operatorname{Im} \zeta)^2 + (\operatorname{Im} w)^2}{2 \operatorname{Im} \zeta \operatorname{Im} w}`
bounds the sum over each coset by
$`(2 \operatorname{Im} \zeta \operatorname{Im} w)^{\sigma} \sum_n ((n + \operatorname{Re} \zeta - \operatorname{Re} w)^2 + (\operatorname{Im} w)^2)^{-\sigma}`.
By the comparison {name}`TauCeti.abs_tsum_int_add_sq_add_sq_rpow_neg_sub_integral_le` of this sum
with an integral, the sum over $`n` is at most $`M(\operatorname{Im} w, \sigma)` whatever
$`\operatorname{Re} \zeta` is. Since $`Q_{s-1}(t) = O(t^{-re s})` as $`t \to \infty`
({name}`Complex.isBigO_legendreQ_rpow_atTop`), the Green series converges absolutely as soon as
$`1 < \operatorname{re} s`.

## Main definitions

* {forward}`TauCeti.UpperHalfPlane.automorphicGreen`: the automorphic Green function
  $`G_{N,s}(z, w)`.

## Main results

* {forward}`TauCeti.UpperHalfPlane.tsum_cosh_dist_smul_rpow_neg_le`: the lattice-point estimate
  above, with the summability {forward}`TauCeti.UpperHalfPlane.summable_cosh_dist_smul_rpow_neg`.
* {forward}`TauCeti.UpperHalfPlane.tendsto_cosh_dist_smul_cofinite_atTop`,
  {forward}`TauCeti.UpperHalfPlane.finite_setOf_dist_smul_le`: the orbit $`\Gamma_0(N) w` is locally
  finite, with finitely many points in each hyperbolic ball.
* {forward}`TauCeti.UpperHalfPlane.summable_norm_pointPairInvariant_smul` and
  {forward}`TauCeti.UpperHalfPlane.hasSum_automorphicGreen`: absolute convergence of the defining
  series for $`1 < \operatorname{re} s`.
* {forward}`TauCeti.UpperHalfPlane.automorphicGreen_smul_left`,
  {forward}`TauCeti.UpperHalfPlane.automorphicGreen_smul_right`: $`\Gamma_0(N)`-invariance in each
  variable.
* {forward}`TauCeti.UpperHalfPlane.automorphicGreen_comm`: $`G_{N,s}(z, w) = G_{N,s}(w, z)`.

## References

* B. Gross and D. Zagier, _Heegner points and derivatives of L-series_, Invent. Math. 84 (1986),
  Chapter II, §2, (2.10)–(2.13).
* H. Iwaniec, _Spectral Methods of Automorphic Forms_, second edition, Sections 2.6 and 4.1
  (lattice-point estimates by the Eisenstein series, and the automorphic kernel of a point-pair
  invariant).
-/

public section

noncomputable section

open Complex Filter Asymptotics
open UpperHalfPlane hiding I
open scoped MatrixGroups

open TauCeti.CongruenceSubgroup TauCeti.EisensteinSeries ModularGroup

namespace TauCeti.UpperHalfPlane

/-! ### The lattice-point estimate -/

section LatticePoint

/-- The left cosets of $`\langle T\rangle` in $`\Gamma_0(N) / \{\pm 1\}`, which index the Eisenstein
series $`E_N`. -/
private abbrev CosetT (N : ℕ) :=
  Gamma0Projective N ⧸ (Subgroup.zpowers (T : PSL(2, ℤ))).subgroupOf (Gamma0Projective N)

/-- The point $`r^{-1} z` attached to the chosen representative $`r` of a coset {lean}`q` of
$`\langle T\rangle`. -/
private def cosetPoint {N : ℕ} (z : ℍ) (q : CosetT N) : ℍ :=
  ((q.out : Gamma0Projective N) : PSL(2, ℤ))⁻¹ • z

/-- An element {lean}`γ` of $`\Gamma_0(N) / \{\pm 1\}` is $`r T^n` for the representative $`r` of
its coset. -/
private theorem exists_zpow_T_eq {N : ℕ} (γ : Gamma0Projective N) :
    ∃ n : ℤ, (T : PSL(2, ℤ)) ^ n =
      (γ : PSL(2, ℤ))⁻¹ * (((QuotientGroup.mk γ : CosetT N).out : Gamma0Projective N) :
        PSL(2, ℤ)) := by
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk γ : CosetT N)).symm
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff] at h
  simpa using h

/-- The position $`(\gamma \langle T\rangle, n)` of $`\gamma = r T^n`. -/
private def cosetIndex {N : ℕ} (γ : Gamma0Projective N) : CosetT N × ℤ :=
  (QuotientGroup.mk γ, (exists_zpow_T_eq γ).choose)

private theorem cosetIndex_injective {N : ℕ} :
    Function.Injective (cosetIndex (N := N)) := by
  intro γ₁ γ₂ h
  obtain ⟨hq, hn⟩ := Prod.mk.inj h
  have h₁ := (exists_zpow_T_eq γ₁).choose_spec
  have h₂ := (exists_zpow_T_eq γ₂).choose_spec
  rw [hn, h₂, hq, mul_left_inj, inv_inj] at h₁
  exact Subtype.ext h₁.symm

/-- $`\gamma^{-1} z` is the translate $`r^{-1} z + n` for $`\gamma = r T^n`. -/
private theorem inv_smul_eq_vadd_cosetPoint {N : ℕ} (γ : Gamma0Projective N) (z : ℍ) :
    (γ : PSL(2, ℤ))⁻¹ • z = ((cosetIndex γ).2 : ℝ) +ᵥ cosetPoint z (cosetIndex γ).1 := by
  have h := (exists_zpow_T_eq γ).choose_spec
  rw [cosetPoint, ← TauCeti.ModularGroup.coe_T_zpow_smul, ← mul_smul]
  simp only [cosetIndex]
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

/-- The bound
$`(\cosh d(\zeta + x, w))^{-\sigma} \le (2 \operatorname{Im} \zeta \operatorname{Im} w)^{\sigma} ((x + \operatorname{Re} \zeta - \operatorname{Re} w)^2 + (\operatorname{Im} w)^2)^{-\sigma}`,
which forgets the contribution of $`\operatorname{Im} \zeta` to the numerator of
{forward_lean}`cosh d`.
-/
private theorem cosh_dist_vadd_rpow_neg_le (ζ w : ℍ) (x : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.cosh (dist (x +ᵥ ζ) w) ^ (-σ) ≤
      (2 * ζ.im * w.im) ^ σ * ((x + (ζ.re - w.re)) ^ 2 + w.im ^ 2) ^ (-σ) := by
  have hA : 0 < (x + (ζ.re - w.re)) ^ 2 + w.im ^ 2 := by positivity
  have hB : 0 < 2 * ζ.im * w.im := by positivity
  rw [cosh_dist', vadd_re, vadd_im]
  calc (((x + ζ.re - w.re) ^ 2 + ζ.im ^ 2 + w.im ^ 2) / (2 * ζ.im * w.im)) ^ (-σ)
      ≤ (((x + (ζ.re - w.re)) ^ 2 + w.im ^ 2) / (2 * ζ.im * w.im)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ζ.im]) hB.le) (by linarith)
    _ = (2 * ζ.im * w.im) ^ σ * ((x + (ζ.re - w.re)) ^ 2 + w.im ^ 2) ^ (-σ) := by
        rw [Real.div_rpow hA.le hB.le, Real.rpow_neg hB.le, div_inv_eq_mul, mul_comm]

/-- The majorant of $`(\cosh d(z, \gamma w))^{-\sigma}` at the position $`(q, n)` of $`\gamma`: the
Eisenstein summand of $`q` times
$`(2 \operatorname{Im} w)^{\sigma} ((n + \operatorname{Re} \zeta - \operatorname{Re} w)^2 + (\operatorname{Im} w)^2)^{-\sigma}`,
where $`\zeta` is the point of the coset $`q`. -/
private def majorant (N : ℕ) (z w : ℍ) (σ : ℝ) (p : CosetT N × ℤ) : ℝ :=
  (2 * w.im) ^ σ * realAnalyticEisensteinSummand N z σ p.1 *
    (((p.2 : ℝ) + ((cosetPoint z p.1).re - w.re)) ^ 2 + w.im ^ 2) ^ (-σ)

private theorem majorant_nonneg (N : ℕ) (z w : ℍ) (σ : ℝ) (p : CosetT N × ℤ) :
    0 ≤ majorant N z w σ p := by
  have := w.im_pos
  have := realAnalyticEisensteinSummand_nonneg N z σ p.1
  unfold majorant
  positivity

private theorem cosh_dist_smul_rpow_neg_le_majorant (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 0 ≤ σ)
    (γ : Gamma0Projective N) :
    Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ) ≤ majorant N z w σ (cosetIndex γ) := by
  have hdist : dist z ((γ : PSL(2, ℤ)) • w) = dist ((γ : PSL(2, ℤ))⁻¹ • z) w := by
    rw [← dist_smul ((γ : PSL(2, ℤ))⁻¹) z, inv_smul_smul]
  rw [hdist, inv_smul_eq_vadd_cosetPoint]
  refine (cosh_dist_vadd_rpow_neg_le _ w _ hσ).trans_eq ?_
  have hζ := (cosetPoint z (cosetIndex γ).1).im_pos
  rw [majorant, realAnalyticEisensteinSummand_eq_out, ← cosetPoint,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * (cosetPoint z (cosetIndex γ).1).im) w.im_pos.le,
    Real.mul_rpow zero_le_two hζ.le, Real.mul_rpow zero_le_two w.im_pos.le]
  ring

/-- The sum over a coset is at most its Eisenstein summand times
$`(2 \operatorname{Im} w)^{\sigma} \left(\int (t^2 + (\operatorname{Im} w)^2)^{-\sigma} \, dt + 2 (\operatorname{Im} w)^{-2\sigma}\right)`,
whatever the coset. -/
private theorem tsum_majorant_le (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 / 2 < σ) (q : CosetT N) :
    ∑' n : ℤ, majorant N z w σ (q, n) ≤
      (2 * w.im) ^ σ * realAnalyticEisensteinSummand N z σ q *
        ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) := by
  have := realAnalyticEisensteinSummand_nonneg N z σ q
  -- the integer sum is within `2 (Im w)^{-2σ}` of the translation-invariant integral
  have h := (abs_le.1 (abs_tsum_int_add_sq_add_sq_rpow_neg_sub_integral_le
    ((cosetPoint z q).re - w.re) w.im_pos hσ)).2
  rw [MeasureTheory.integral_add_right_eq_self (fun t : ℝ ↦ (t ^ 2 + w.im ^ 2) ^ (-σ))] at h
  simp only [majorant]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem summable_majorant (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (majorant N z w σ) := by
  refine (summable_prod_of_nonneg (majorant_nonneg N z w σ)).2 ⟨fun q ↦ ?_, ?_⟩
  · simp only [majorant]
    exact (summable_int_add_sq_add_sq_rpow_neg _ w.im (by linarith)).mul_left _
  · refine ((summable_realAnalyticEisensteinSummand N z hσ).mul_left ((2 * w.im) ^ σ)
      |>.mul_right ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ))).of_nonneg_of_le
      (fun q ↦ tsum_nonneg fun n ↦ majorant_nonneg N z w σ (q, n))
      fun q ↦ tsum_majorant_le N z w (by linarith) q

/-- For $`1 < \sigma`, the series
$`\sum_{\gamma \in \Gamma_0(N) / \{\pm 1\}} (\cosh d(z, \gamma w))^{-\sigma}` converges. -/
theorem summable_cosh_dist_smul_rpow_neg (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun γ : Gamma0Projective N ↦ Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ) :=
  ((summable_majorant N z w hσ).comp_injective cosetIndex_injective).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (Real.cosh_pos _).le _)
    (cosh_dist_smul_rpow_neg_le_majorant N z w (by linarith))

/-- *Lattice-point estimate for $`\Gamma_0(N)`.* For $`1 < \sigma`, the orbit sum
$`\sum_{\gamma \in \Gamma_0(N) / \{\pm 1\}} (\cosh d(z, \gamma w))^{-\sigma}` is at most
$`(2 \operatorname{Im} w)^{\sigma} M(\operatorname{Im} w, \sigma) E_N(z, \sigma)`, where
$`M(b, \sigma) = \int (t^2 + b^2)^{-\sigma} \, dt + 2 b^{-2\sigma}` and $`E_N` is the real-analytic
Eisenstein series at $`\infty`. -/
theorem tsum_cosh_dist_smul_rpow_neg_le (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    ∑' γ : Gamma0Projective N, Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ) ≤
      (2 * w.im) ^ σ * ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) *
        realAnalyticEisenstein N z σ := by
  have hm := summable_majorant N z w hσ
  calc ∑' γ : Gamma0Projective N, Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ)
      ≤ ∑' p, majorant N z w σ p :=
        (summable_cosh_dist_smul_rpow_neg N z w hσ).tsum_le_tsum_of_inj cosetIndex
          cosetIndex_injective (fun p _ ↦ majorant_nonneg N z w σ p)
          (cosh_dist_smul_rpow_neg_le_majorant N z w (by linarith)) hm
    _ = ∑' q, ∑' n : ℤ, majorant N z w σ (q, n) := hm.tsum_prod
    _ ≤ ∑' q, (2 * w.im) ^ σ * realAnalyticEisensteinSummand N z σ q *
          ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) :=
        hm.prod.tsum_le_tsum (tsum_majorant_le N z w (by linarith))
          (((summable_realAnalyticEisensteinSummand N z hσ).mul_left _).mul_right _)
    _ = (2 * w.im) ^ σ * ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) *
          realAnalyticEisenstein N z σ := by
        rw [tsum_mul_right, tsum_mul_left, realAnalyticEisenstein_def]
        ring

/-- The orbit $`\Gamma_0(N) w` is locally finite: $`\cosh d(z, \gamma w) \to \infty` as $`\gamma`
leaves every finite subset of $`\Gamma_0(N) / \{\pm 1\}`. -/
theorem tendsto_cosh_dist_smul_cofinite_atTop (N : ℕ) (z w : ℍ) :
    Tendsto (fun γ : Gamma0Projective N ↦ Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)))
      cofinite atTop := by
  have h0 := (summable_cosh_dist_smul_rpow_neg N z w one_lt_two).tendsto_cofinite_zero
  refine tendsto_atTop.2 fun B ↦ ?_
  have hB : 0 < max B 1 := lt_max_of_lt_right one_pos
  filter_upwards [h0.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hB (-2)))] with γ hγ
  refine le_trans (le_max_left B 1) (not_lt.1 fun hlt ↦ hγ.not_ge ?_)
  exact (Real.rpow_lt_rpow_of_neg (Real.cosh_pos _) hlt (by norm_num)).le

/-- Only finitely many $`\gamma \in \Gamma_0(N) / \{\pm 1\}` move {lean}`w` into the closed
hyperbolic ball of radius {lean}`R` around {lean}`z`. -/
theorem finite_setOf_dist_smul_le (N : ℕ) (z w : ℍ) (R : ℝ) :
    {γ : Gamma0Projective N | dist z ((γ : PSL(2, ℤ)) • w) ≤ R}.Finite := by
  refine (eventually_cofinite.1 ((tendsto_cosh_dist_smul_cofinite_atTop N z w).eventually_gt_atTop
    (Real.cosh R))).subset fun γ hγ ↦ not_lt.2 (Real.cosh_le_cosh.2 ?_)
  exact (abs_of_nonneg dist_nonneg).trans_le (hγ.trans (le_abs_self R))

end LatticePoint

/-! ### The automorphic Green function -/

section Green

variable {s : ℂ}

/-- *The automorphic Green function of level {lean}`N`*,
$`G_{N,s}(z, w) = \sum_{\gamma \in \Gamma_0(N) / \{\pm 1\}} g_s(z, \gamma w)`, where $`g_s` is the
point-pair invariant {name}`TauCeti.UpperHalfPlane.pointPairInvariant` and the sum runs over the
image of $`\Gamma_0(N)` in $`\operatorname{PSL}(2, \mathbb{Z})`. The series converges absolutely for
{lean}`1 < re s` ({forward}`TauCeti.UpperHalfPlane.hasSum_automorphicGreen`); outside this range the
value carries no meaning. For {lean}`z` in the orbit $`\Gamma_0(N) w`, the summand with
$`\gamma w = z` is the junk value $`0`. -/
def automorphicGreen (N : ℕ) (s : ℂ) (z w : ℍ) : ℂ :=
  ∑' γ : Gamma0Projective N, pointPairInvariant s z ((γ : PSL(2, ℤ)) • w)

/-- Unfolds {name}`TauCeti.UpperHalfPlane.automorphicGreen` as a sum over
$`\Gamma_0(N) / \{\pm 1\}`. -/
theorem automorphicGreen_def (N : ℕ) (s : ℂ) (z w : ℍ) :
    automorphicGreen N s z w =
      ∑' γ : Gamma0Projective N, pointPairInvariant s z ((γ : PSL(2, ℤ)) • w) :=
  (rfl)

/-- *Absolute convergence of the automorphic Green function.* For {lean}`1 < re s` the series
$`\sum_{\gamma \in \Gamma_0(N) / \{\pm 1\}} \lVert g_s(z, \gamma w) \rVert` converges. -/
theorem summable_norm_pointPairInvariant_smul (N : ℕ) (hs : 1 < s.re) (z w : ℍ) :
    Summable fun γ : Gamma0Projective N ↦ ‖pointPairInvariant s z ((γ : PSL(2, ℤ)) • w)‖ := by
  have hν : -1 < (s - 1).re := by simp; linarith
  have hQ := (isBigO_legendreQ_rpow_atTop hν).comp_tendsto
    (tendsto_cosh_dist_smul_cofinite_atTop N z w)
  simp only [sub_re, one_re, sub_add_cancel] at hQ
  refine summable_of_isBigO (summable_cosh_dist_smul_rpow_neg N z w hs) ?_
  simp only [pointPairInvariant_def, norm_mul]
  exact hQ.norm_left.const_mul_left _

/-- The defining series of the automorphic Green function converges to it for {lean}`1 < re s`. -/
theorem hasSum_automorphicGreen (N : ℕ) (hs : 1 < s.re) (z w : ℍ) :
    HasSum (fun γ : Gamma0Projective N ↦ pointPairInvariant s z ((γ : PSL(2, ℤ)) • w))
      (automorphicGreen N s z w) :=
  (summable_norm_pointPairInvariant_smul N hs z w).of_norm.hasSum

/-- *$`\Gamma_0(N)`-invariance in the first variable*: $`G_{N,s}(\gamma z, w) = G_{N,s}(z, w)` for
$`\gamma \in \Gamma_0(N)`. -/
theorem automorphicGreen_smul_left {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (s : ℂ) (z w : ℍ) : automorphicGreen N s (γ • z) w = automorphicGreen N s z w := by
  let g : Gamma0Projective N := ⟨(γ : PSL(2, ℤ)), (mem_Gamma0Projective_mk N γ).mpr hγ⟩
  rw [automorphicGreen_def, automorphicGreen_def, ← (Equiv.mulLeft g).tsum_eq
    (fun δ : Gamma0Projective N ↦ pointPairInvariant s (γ • z) ((δ : PSL(2, ℤ)) • w))]
  refine tsum_congr fun δ ↦ ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_smul, g, UpperHalfPlane.pslMk_smul,
    pointPairInvariant_smul]

/-- *$`\Gamma_0(N)`-invariance in the second variable*: $`G_{N,s}(z, \gamma w) = G_{N,s}(z, w)` for
$`\gamma \in \Gamma_0(N)`. -/
theorem automorphicGreen_smul_right {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (s : ℂ) (z w : ℍ) : automorphicGreen N s z (γ • w) = automorphicGreen N s z w := by
  let g : Gamma0Projective N := ⟨(γ : PSL(2, ℤ)), (mem_Gamma0Projective_mk N γ).mpr hγ⟩
  rw [automorphicGreen_def, automorphicGreen_def, ← (Equiv.mulRight g).tsum_eq
    (fun δ : Gamma0Projective N ↦ pointPairInvariant s z ((δ : PSL(2, ℤ)) • w))]
  refine tsum_congr fun δ ↦ ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_smul, g, UpperHalfPlane.pslMk_smul]

/-- *Symmetry of the automorphic Green function*: $`G_{N,s}(z, w) = G_{N,s}(w, z)`. -/
theorem automorphicGreen_comm (N : ℕ) (s : ℂ) (z w : ℍ) :
    automorphicGreen N s z w = automorphicGreen N s w z := by
  rw [automorphicGreen_def, automorphicGreen_def, ← (Equiv.inv (Gamma0Projective N)).tsum_eq
    (fun δ : Gamma0Projective N ↦ pointPairInvariant s w ((δ : PSL(2, ℤ)) • z))]
  refine tsum_congr fun δ ↦ ?_
  rw [Equiv.inv_apply, Subgroup.coe_inv, pointPairInvariant_comm s w,
    ← pointPairInvariant_smul (δ : PSL(2, ℤ)) s ((δ : PSL(2, ℤ))⁻¹ • z) w, smul_inv_smul]

end Green

end TauCeti.UpperHalfPlane
