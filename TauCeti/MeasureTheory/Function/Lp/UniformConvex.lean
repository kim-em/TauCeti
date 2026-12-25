/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convex.Uniform.Rpow
import TauCeti.Analysis.InnerProductSpace.Clarkson
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform convexity of $`L^p` spaces for $`1 < p < \infty`

Let $`E` be a uniformly convex real normed space and $`1 < p < \infty`. For every $`\eta > 0` there
is $`\delta > 0` such that

$`\|f + g\|^p + \delta \cdot \|f - g\|^p \le (2^{p - 1} + \delta \cdot \eta) \cdot (\|f\|^p + \|g\|^p)`

for all $`f, g` in {forward_lean (ns := MeasureTheory.Lp)}`MeasureTheory.Lp E p μ`. This is the
integral of the pointwise inequality
{name}`TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le`. On the unit sphere, taking
$`\eta` small compared with $`\|f - g\|^p` bounds $`\|f + g\|` away from $`2`, so the
Lebesgue–Bochner space $`\operatorname{Lp}(E, p, \mu)` is uniformly convex. By the Milman–Pettis
theorem it is then reflexive when $`E` is complete. The scalar spaces
{forward_lean (ns := MeasureTheory.Lp)}`Lp ℝ p μ` and
{forward_lean (ns := MeasureTheory.Lp)}`Lp ℂ p μ` are the main examples, and so is
$`\operatorname{Lp}(E, p, \mu)` for a Hilbert space $`E`.

When the norm of $`E` satisfies the parallelogram identity and $`2 \le p < \infty`, integrating the
pointwise Clarkson inequality {name}`TauCeti.norm_add_rpow_add_norm_sub_rpow_le` gives the sharper
*Clarkson inequality*

$`\|f + g\|^p + \|f - g\|^p \le 2^{p - 1} \cdot (\|f\|^p + \|g\|^p)`,

which yields an explicit modulus of convexity. For $`p \le 2`, integrating
{name}`TauCeti.norm_add_rpow_add_norm_sub_rpow_le_two_mul` gives instead
$`\|f + g\|^p + \|f - g\|^p \le 2 \cdot (\|f\|^p + \|g\|^p)`. Both integrate a two-point bound
({name}`MeasureTheory.Lp.norm_add_rpow_add_mul_norm_sub_rpow_le_mul_of_forall`), as does the uniform
convexity estimate.

For scalar {name}`MeasureTheory.Lp` with Hölder conjugates $`p` and $`q` and $`1 < p \le 2`, the
pointwise complex inequality and two-coordinate Minkowski give the *second Clarkson inequality*:
$`\|f + g\|^q + \|f - g\|^q \le 2 \cdot (\|f\|^p + \|g\|^p)^{q - 1}`. For $`2 \le p < \infty` its
dual is the *mixed Clarkson inequality*
$`\|f + g\|^p + \|f - g\|^p \le 2 \cdot (\|f\|^q + \|g\|^q)^{p - 1}`: testing $`f + g` and $`f - g`
against their extremal functions $`\|u\|^{p - 2} u` in $`L^q` reduces it to the second Clarkson
inequality in $`L^q` and Hölder's inequality in $`\mathbb{R}^2`. In terms of
$`a = (\|f + g\|, \|f - g\|)` and $`b = (\|f\|, \|g\|)` these give $`\|a\|_p \le 2^{1 / p} \|b\|_p`
for $`p \le 2`, $`\|a\|_q \le 2^{1 / q} \|b\|_p` for $`1 < p \le 2` and
$`\|a\|_p \le 2^{1 / p} \|b\|_q` for $`2 \le p < \infty`.

## Main statements

* {forward}`MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le`: Clarkson's inequality for $`L^p`,
  $`2 \le p < \infty`.
* {forward}`MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le_two_mul`: Clarkson's inequality for
  $`L^p`, $`p \le 2`.
* {forward}`MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate`: the second
  Clarkson inequality for scalar $`L^p`, $`1 < p \le 2`.
* {forward}`MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate_of_two_le`: the
  mixed Clarkson inequality for scalar $`L^p`, $`2 \le p < \infty`.
* {forward}`MeasureTheory.Lp.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le`: the uniform
  convexity estimate for $`L^p`, $`1 < p < \infty`, with values in a uniformly convex space.
* {forward}`MeasureTheory.Lp.uniformConvexSpace`: $`\operatorname{Lp}(E, p, \mu)` is uniformly
  convex for $`1 < p < \infty`.
* {forward}`MeasureTheory.Lp.surjective_inclusionInDoubleDual`: for complete uniformly convex $`E`,
  $`\operatorname{Lp}(E, p, \mu)` is reflexive for $`1 < p < \infty`.
* {forward}`MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_antilipschitz`: the same for a
  Banach space $`E` that embeds into a uniformly convex Banach space by an antilipschitz bounded
  linear map, for example a Sobolev space with its graph norm.
* {forward}`MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional`: the same for
  every finite-dimensional real or complex $`E`, such as a space of matrices with its operator norm.

## References

* J. A. Clarkson, _Uniformly convex spaces_, Trans. Amer. Math. Soc. 40 (1936), 396–414.
* M. M. Day, _Some more uniformly convex spaces_, Bull. Amer. Math. Soc. 47 (1941), 504–507.
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Theorem 4.10.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Springer, 2016, §2.2, for Clarkson's inequalities as norm bounds of
  $`(f, g) \mapsto (f + g, f - g)` and the duality between the two mixed forms.
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞}

section Clarkson

variable [InnerProductSpaceable E]

/-- *Clarkson's inequality.* For $`2 \le p < \infty` and $`f, g` in
{forward_lean (ns := MeasureTheory.Lp)}`MeasureTheory.Lp E p μ`, where the norm of {lean}`E`
satisfies the parallelogram identity,
$`\|f + g\|^p + \|f - g\|^p \le 2^{p - 1} \cdot (\|f\|^p + \|g\|^p)`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le (hp : 2 ≤ p) (hp_top : p ≠ ∞) (f g : Lp E p μ) :
    ‖f + g‖ ^ p.toReal + ‖f - g‖ ^ p.toReal ≤
      2 ^ (p.toReal - 1) * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) := by
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  simpa only [one_mul] using norm_add_rpow_add_mul_norm_sub_rpow_le_mul_of_forall (δ := 1)
    (fun a b ↦ by simpa only [one_mul] using TauCeti.norm_add_rpow_add_norm_sub_rpow_le hq a b) f g

/-- *Clarkson's inequality for $`p \le 2`.* For $`p \le 2` and $`f, g` in
{forward_lean (ns := MeasureTheory.Lp)}`MeasureTheory.Lp E p μ`, where the norm of {lean}`E`
satisfies the parallelogram identity, $`\|f + g\|^p + \|f - g\|^p \le 2 \cdot (\|f\|^p + \|g\|^p)`.
-/
theorem norm_add_rpow_add_norm_sub_rpow_le_two_mul (hp : p ≤ 2) (f g : Lp E p μ) :
    ‖f + g‖ ^ p.toReal + ‖f - g‖ ^ p.toReal ≤ 2 * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) := by
  have hq : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp
  simpa only [one_mul] using norm_add_rpow_add_mul_norm_sub_rpow_le_mul_of_forall (δ := 1)
    (fun a b ↦ by
      simpa only [one_mul] using
        TauCeti.norm_add_rpow_add_norm_sub_rpow_le_two_mul ENNReal.toReal_nonneg hq a b) f g

end Clarkson

/-- *Clarkson’s second inequality* for scalar $`L^p` over $`\mathbb{R}` or $`\mathbb{C}`: for Hölder
conjugates {lean}`p.toReal` and {lean}`q` with {lean}`p.toReal ≤ 2`, the sum of the {lean}`q`-th
powers of the norms of $`f + g` and $`f - g` is bounded by
{lean}`2 * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) ^ (q - 1)`. See Clarkson, _Uniformly convex spaces_
(1936), Theorem 2. -/
theorem norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate {𝕜 : Type*} [RCLike 𝕜] {q : ℝ}
    (hpq : p.toReal.HolderConjugate q) (hp : p.toReal ≤ 2) (f g : Lp 𝕜 p μ) :
    ‖f + g‖ ^ q + ‖f - g‖ ^ q ≤ 2 * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) ^ (q - 1) := by
  obtain ⟨hp0, hpt⟩ := ENNReal.toReal_pos_iff.mp hpq.pos
  have : Fact (1 ≤ p) := ⟨le_of_not_gt fun h ↦
    hpq.lt.not_ge (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h.le)⟩
  set r := q - 1 with hr_def
  have hr : 1 ≤ r := by
    rw [hr_def]
    nlinarith [hpq.sub_one_mul_conj, mul_nonneg (sub_nonneg.mpr hp) hpq.symm.sub_one_pos.le]
  have hpr : p.toReal * r = q := by rw [hr_def, mul_comm, hpq.symm.sub_one_mul_conj]
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let u (f : Lp 𝕜 p μ) (x : α) := ‖f x‖ ^ p.toReal
  have hu (f : Lp 𝕜 p μ) : Integrable (u f) μ := (Lp.memLp f).integrable_norm_rpow hp0.ne' hpt.ne
  have hint (f : Lp 𝕜 p μ) : ∫ x, u f x ∂μ = ‖f‖ ^ p.toReal :=
    integral_norm_rpow_eq_norm_rpow hp0.ne' hpt.ne f
  have hpow (x : ℝ) (hx : 0 ≤ x) : |x ^ p.toReal| ^ r = x ^ q := by
    rw [abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx, hpr]
  have hptwise : ∀ᵐ x ∂μ, (|u (f + g) x| ^ r + |u (f - g) x| ^ r) ^ r⁻¹ ≤
      2 ^ r⁻¹ * (u f x + u g x) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
    have he (a : 𝕜) : ‖RCLike.map 𝕜 ℂ a‖ = ‖a‖ := RCLike.norm_to_complex a
    have hc := Complex.norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate
      hpq hp (RCLike.map 𝕜 ℂ (f x)) (RCLike.map 𝕜 ℂ (g x))
    rw [← map_add, ← map_sub] at hc
    have hs : ‖f x + g x‖ ^ q + ‖f x - g x‖ ^ q ≤ 2 * (u f x + u g x) ^ r := by
      simpa only [he] using hc
    simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    simp only [u, hpow _ (norm_nonneg _), hadd, hsub]
    exact (Real.rpow_inv_le_mul_iff (by positivity) zero_le_two (by positivity) hr₀).2 hs
  have h := TauCeti.abs_integral_pair_rpow_le_of_ae_le hr
    (((hu f).add (hu g)).const_mul _) hptwise
  simp only [integral_const_mul, Pi.add_apply, integral_add (hu f) (hu g), hint,
    hpow _ (norm_nonneg (f + g)), hpow _ (norm_nonneg (f - g))] at h
  exact (Real.rpow_inv_le_mul_iff (by positivity) zero_le_two (by positivity) hr₀).1 h

/-- *Clarkson's mixed inequality* for scalar $`L^p`, $`2 \le p < \infty`: for Hölder conjugates
{lean}`p.toReal` and {lean}`q`,
$`\|f + g\|^p + \|f - g\|^p \le 2 \cdot (\|f\|^q + \|g\|^q)^{p - 1}`.
This is the inequality dual to the second Clarkson inequality in $`L^q`,
{name}`MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate_of_two_le {𝕜 : Type*} [RCLike 𝕜]
    {q : ℝ} (hpq : p.toReal.HolderConjugate q) (hp : 2 ≤ p.toReal) (f g : Lp 𝕜 p μ) :
    ‖f + g‖ ^ p.toReal + ‖f - g‖ ^ p.toReal ≤ 2 * (‖f‖ ^ q + ‖g‖ ^ q) ^ (p.toReal - 1) := by
  obtain ⟨hp0, hpt⟩ := ENNReal.toReal_pos_iff.mp hpq.pos
  set r := p.toReal
  set q' := ENNReal.ofReal q
  have hq' : q'.toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have : p.HolderConjugate q' := ENNReal.HolderConjugate.of_toReal (by rwa [hq'])
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q'⟩
  have : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' p⟩
  have hq2 : q ≤ 2 := by nlinarith [hpq.sub_one_mul_conj, hpq.symm.lt]
  -- Test `f + g` and `f - g` against their extremal functions `Φ` and `Ψ` in `L^q`.
  have hext := exists_norm_le_rpow_and_ae_eq_rpow_sub_two_smul 𝕜 (H := 𝕜) (q := q') hpt.ne (μ := μ)
  obtain ⟨Φ, hΦ, -, hΦu⟩ := hext (f + g)
  obtain ⟨Ψ, hΨ, -, hΨv⟩ := hext (f - g)
  have hpair : ∀ᵐ x ∂μ, ⟪f x, (Φ + Ψ) x⟫_𝕜 + ⟪g x, (Φ - Ψ) x⟫_𝕜 =
      ((‖(f + g) x‖ ^ r : ℝ) : 𝕜) + ((‖(f - g) x‖ ^ r : ℝ) : 𝕜) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g, Lp.coeFn_add Φ Ψ, Lp.coeFn_sub Φ Ψ,
      hΦu, hΨv] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [← h₅, ← h₆, h₁, h₂, h₃, h₄]
    simp only [Pi.add_apply, Pi.sub_apply, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right]; ring
  have hint (h : Lp 𝕜 p μ) : Integrable (fun x => ((‖h x‖ ^ r : ℝ) : 𝕜)) μ :=
    ((Lp.memLp h).integrable_norm_rpow hp0.ne' hpt.ne).ofReal
  set S := ‖f + g‖ ^ r + ‖f - g‖ ^ r
  -- Integrating `hpair` expresses `S` through the two pairings.
  have hS : ((S : ℝ) : 𝕜) = ∫ x, ⟪f x, (Φ + Ψ) x⟫_𝕜 ∂μ + ∫ x, ⟪g x, (Φ - Ψ) x⟫_𝕜 ∂μ := by
    rw [← integral_add ((Lp.memLp f).integrable_inner_of_holderConjugate (Lp.memLp _))
      ((Lp.memLp g).integrable_inner_of_holderConjugate (Lp.memLp _)), integral_congr_ae hpair,
      integral_add (hint _) (hint _)]
    simp only [integral_ofReal, r, Lp.integral_norm_rpow_eq_norm_rpow hp0.ne' hpt.ne, S,
      RCLike.ofReal_add]
  -- Hölder's inequality for the pairing of `Lᵖ` with `L^q`.
  have hH (u : Lp 𝕜 p μ) (v : Lp 𝕜 q' μ) : ‖∫ x, ⟪u x, v x⟫_𝕜 ∂μ‖ ≤ ‖u‖ * ‖v‖ := by
    rw [← MemLp.innerLpCLM_apply (Lp.memLp u)]
    exact ((Lp.memLp u).innerLpCLM 𝕜).le_of_opNorm_le (MemLp.norm_innerLpCLM_le _) v
  -- Hölder's inequality in `ℝ²` and absorbing a power of `S` conclude.
  have key := Real.le_mul_sum_rpow_rpow_of_le_sum_mul (s := Finset.univ) (a := ![‖f‖, ‖g‖])
    (b := ![‖Φ + Ψ‖, ‖Φ - Ψ‖]) (S := S) hpq zero_le_two (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  refine key ?_ ?_
  · calc S = ‖((S : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      _ ≤ _ := by rw [hS]; exact (norm_add_le _ _).trans (add_le_add (hH _ _) (hH _ _))
  -- The second Clarkson inequality in `L^q` bounds the test functions by `S`.
  · have hc := norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate (p := q') (q := r)
      (by rw [hq']; exact hpq.symm) (by rwa [hq']) Φ Ψ
    rw [hq'] at hc
    have hpow {u : Lp 𝕜 p μ} {v : Lp 𝕜 q' μ} (h : ‖v‖ ≤ ‖u‖ ^ (r - 1)) : ‖v‖ ^ q ≤ ‖u‖ ^ r := by
      rw [← hpq.sub_one_mul_conj, Real.rpow_mul (norm_nonneg u)]
      exact Real.rpow_le_rpow (norm_nonneg v) h hpq.symm.nonneg
    exact hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (add_le_add (hpow hΦ) (hpow hΨ)) (by linarith)) zero_le_two)

section UniformConvex

variable [NormedSpace ℝ E] [UniformConvexSpace E]

/-- *The uniform convexity estimate for $`L^p`.* Let {lean}`E` be a uniformly convex real normed
space and $`1 < p < \infty`. For every $`\eta > 0` there is $`\delta > 0` such that for all $`f, g`
in {forward_lean (ns := MeasureTheory.Lp)}`MeasureTheory.Lp E p μ`,
$`\|f + g\|^p + \delta \cdot \|f - g\|^p \le (2^{p - 1} + \delta \cdot \eta) \cdot (\|f\|^p + \|g\|^p)`.
The constant $`\delta` depends only on {lean}`E`, {lean}`p` and {lean}`η`. -/
theorem exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le (hp : 1 < p) (hp_top : p ≠ ∞)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ f g : Lp E p μ, ‖f + g‖ ^ p.toReal + δ * ‖f - g‖ ^ p.toReal ≤
      (2 ^ (p.toReal - 1) + δ * η) * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) := by
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  obtain ⟨δ, hδ, h⟩ := TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le (E := E) hq hη
  exact ⟨δ, hδ, norm_add_rpow_add_mul_norm_sub_rpow_le_mul_of_forall h⟩

/-- *$`L^p` is uniformly convex for $`1 < p < \infty`* when {lean}`E` is a uniformly convex real
normed space. -/
theorem uniformConvexSpace [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (Lp E p μ) := by
  refine ⟨fun ε hε ↦ ?_⟩
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  set q := p.toReal
  have hq0 : 0 < q := by linarith
  have hεq : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  -- Apply the estimate with `η = ε ^ q / 4`; on the unit sphere it bounds `‖f + g‖ ^ q`
  -- by `2 ^ q - δ * ε ^ q / 2`.
  obtain ⟨δ, hδ, h⟩ := exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le (E := E) (μ := μ)
    hp hp_top (div_pos hεq four_pos)
  set A := max (2 ^ q - δ * ε ^ q / 2) 0
  have hA : A < 2 ^ q := max_lt (by linarith [mul_pos hδ hεq]) (by positivity)
  have hroot : A ^ q⁻¹ < 2 := by
    calc A ^ q⁻¹ < ((2 : ℝ) ^ q) ^ q⁻¹ :=
          Real.rpow_lt_rpow (le_max_right _ _) hA (inv_pos.2 hq0)
      _ = 2 := Real.rpow_rpow_inv zero_le_two hq0.ne'
  refine ⟨2 - A ^ q⁻¹, sub_pos.2 hroot, fun f hf g hg hfg ↦ ?_⟩
  rw [sub_sub_cancel]
  have hfg' := h f g
  rw [hf, hg, Real.one_rpow] at hfg'
  have hsub : ε ^ q ≤ ‖f - g‖ ^ q := Real.rpow_le_rpow hε.le hfg hq0.le
  have h2 : (2 : ℝ) ^ (q - 1) * (1 + 1) = 2 ^ q := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  have hadd : ‖f + g‖ ^ q ≤ A := le_max_of_le_left (by nlinarith)
  calc ‖f + g‖ = (‖f + g‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
    _ ≤ A ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hadd (inv_nonneg.2 hq0.le)

end UniformConvex

/-- *$`L^p` is reflexive for $`1 < p < \infty`* when {lean}`E` is a real or complex Banach space
that is uniformly convex, such as $`\mathbb{R}`, $`\mathbb{C}` or a Hilbert space. This is the
Milman–Pettis theorem applied to {name}`MeasureTheory.Lp.uniformConvexSpace`. -/
theorem surjective_inclusionInDoubleDual {𝕜 : Type*} [RCLike 𝕜] [Fact (1 ≤ p)]
    [NormedSpace 𝕜 E] [CompleteSpace E] [UniformConvexSpace E] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (Lp E p μ)) :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have := uniformConvexSpace (E := E) (μ := μ) hp hp_top
  TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- *$`L^p` is reflexive for $`1 < p < \infty`* when {lean}`E` is a real or complex Banach space
that embeds into a uniformly convex Banach space {lean}`F` by an antilipschitz bounded linear map
{lean}`T`. The norm of {lean}`E` itself need not be uniformly convex: composition with {lean}`T`
embeds {lean}`Lp E p μ` into the reflexive space {lean}`Lp F p μ`, again antilipschitz. -/
theorem surjective_inclusionInDoubleDual_of_antilipschitz {𝕜 F : Type*} [RCLike 𝕜]
    [Fact (1 ≤ p)] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] [UniformConvexSpace F] (hp : 1 < p) (hp_top : p ≠ ∞) (T : E →L[𝕜] F)
    {K : NNReal} (hT : AntilipschitzWith K T) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (Lp E p μ)) := by
  refine (T.compLpL p μ).surjective_inclusionInDoubleDual_of_antilipschitz
    ((T.compLpL p μ).antilipschitz_of_bound (K := K) fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    (surjective_inclusionInDoubleDual hp hp_top)
  filter_upwards [T.coeFn_compLpL f] with x hx
  rw [hx]
  exact T.bound_of_antilipschitz hT (f x)

/-- *$`L^p` is reflexive for $`1 < p < \infty`* when {lean}`E` is a finite-dimensional real or
complex normed space, whatever its norm: {lean}`E` is isomorphic to a Euclidean space, which is
uniformly convex. -/
theorem surjective_inclusionInDoubleDual_of_finiteDimensional {𝕜 : Type*} [RCLike 𝕜]
    [Fact (1 ≤ p)] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (Lp E p μ)) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := InnerProductSpace.uniformConvexSpace 𝕜 (F := EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)))
  let e : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  exact surjective_inclusionInDoubleDual_of_antilipschitz hp hp_top e.toContinuousLinearMap
    e.antilipschitzWith

end MeasureTheory.Lp
