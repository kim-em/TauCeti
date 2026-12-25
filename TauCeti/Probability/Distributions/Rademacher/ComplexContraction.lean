/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Module.RademacherSum.ComplexSignHull
import TauCeti.MeasureTheory.Function.LpSeminorm.ComplexSign
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.Sign
import TauCeti.Statistics.Learning.Risk.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex contraction for real signs with the constant $`\pi / 2`

For independent real random signs $`r_i`, vectors $`x_i` of a complex normed space and complex
coefficients $`c_i` in the closed unit disc, the contraction principle holds with the constant
$`\pi / 2`: for $`1 \le p \le \infty`,
$`\|\sum_i (c_i r_i) \cdot x_i\|_{L^p} \le (\pi / 2) \|\sum_i r_i \cdot x_i\|_{L^p}`. The constant
is optimal over complex Banach spaces. For real coefficients the constant is $`1`
({name (scope := "TauCeti.Analysis.Normed.Module.RademacherSum.Contraction")}`TauCeti.rademacherMoment_smul_le`
on the sign cube), and so it is for complex coefficients acting on independent unit-circle variables
whose laws are invariant under all rotations, that is, Haar-distributed Steinhaus variables
({name (scope := "TauCeti.Probability.Distributions.Steinhaus.Basic")}`TauCeti.IndependentPhases.eLpNorm_sum_mul_smul_le`).

The inequality reduces to a deterministic one. The vector $`c` is a complex combination
$`c = \sum_\varepsilon w(\varepsilon) \cdot \varepsilon` of real sign vectors
$`\varepsilon : \iota \to \mathbb{Z}^x` with $`\sum_\varepsilon \|w(\varepsilon)\| \le \pi / 2`
({name}`TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one`). Changing the signs of the
$`r_i` coordinatewise does not change their joint law
({name}`ProbabilityTheory.iIndepFun.map_units_smul_eq`), so each sum
$`\sum_i (\varepsilon_i r_i) \cdot x_i` has the same $`L^p` norm as $`\sum_i r_i \cdot x_i`
({name}`TauCeti.eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq`), and the triangle inequality
in $`L^p` gives the bound. Only the invariance of the joint law under sign changes is used, so the
inequality holds for any family of independent real random variables with symmetric laws. Rademacher
signs, with law
{name (scope := "TauCeti.Probability.Distributions.Rademacher.Basic")}`TauCeti.Probability.rademacherMeasure`,
are such a family.

For the optimality the example lives on the sign cube {forward_lean}`Fin n → Bool` with its uniform
probability measure, whose coordinates are independent fair signs. Let
$`\zeta_j = \exp(2\pi j i / n)` and take the vectors $`x_j(e) = \pm\zeta_j`, the sign being that of
$`e_j`, in the space of complex functions on the sign cube with the supremum norm, and the
coefficients $`c_j = \zeta_j^{-1} = \exp(-2\pi j i / n)`, so that $`c_j \zeta_j = 1`.

* For every choice of signs $`r`, the coordinate of $`\sum_j r_j c_j x_j` at $`e = r` is $`n`, and
  no coordinate exceeds $`n` in modulus; so this sum has norm exactly $`n`.
* Every coordinate of $`\sum_j r_j x_j` is a real sign sum of the roots of unity $`\zeta_j`, of
  modulus at most $`2n / \pi + 2\pi` ({name}`TauCeti.norm_sum_units_smul_exp_le`).

Both norms are independent of the signs, so the two $`L^p` norms are $`n` and at most
$`2n / \pi + 2\pi`, whose ratio tends to $`\pi / 2`, at every exponent $`0 < p \le \infty`.

## Main declarations

* {forward}`TauCeti.eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq`,
  {forward}`ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul`: the contraction
  principle with constant $`\pi / 2`.
* {forward}`TauCeti.exists_complex_contraction_counterexample`: no constant below $`\pi / 2` works
  in the contraction principle for complex coefficients and real signs, at any exponent
  $`0 < p \le \infty`; so $`\pi / 2` is optimal for every $`1 \le p \le \infty`, where the principle
  holds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces I_, Springer,
  2016, Section 3.2, pp. 181–186.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Real ENNReal NNReal

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- *Contraction principle for real signs with complex coefficients.* If the joint law of real
random variables $`r_i` is invariant under coordinatewise sign changes, then for vectors $`x_i` of a
complex normed space, complex coefficients $`c_i` in the closed unit disc and $`1 \le p \le \infty`,
$`\|\sum_i (c_i r_i) \cdot x_i\|_{L^p} \le (\pi / 2) \|\sum_i r_i \cdot x_i\|_{L^p}`. -/
theorem eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Measure Ω} {r : ι → Ω → ℝ}
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hsign : ∀ ε : ι → ℤˣ, μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω))
    (x : ι → X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ ≤
      ENNReal.ofReal (π / 2) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ := by
  classical
  have h := eLpNorm_sum_smul_le_pi_div_two_mul_of_forall_units_smul_le
    (μ := μ) (s := Finset.univ) hp (fun i ω ↦ (r i ω : ℂ) • x i) (M :=
      eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ) ?_ (fun i _ ↦ hc i)
  · simpa only [Finset.sum_fn, Pi.smul_apply, smul_smul] using h
  · intro ε
    have heq := eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq hr (hsign ε) x p
    simp only [smul_assoc] at heq
    simpa only [Finset.sum_fn, Pi.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.coe_algebraMap] using heq.le

/-- *Contraction principle for independent symmetric real random variables with complex
coefficients.* For independent real random variables $`r_i` with symmetric laws (for instance
independent Rademacher signs), vectors $`x_i` of a complex normed space, complex coefficients $`c_i`
in the closed unit disc and $`1 \le p \le \infty`,
$`\|\sum_i (c_i r_i) \cdot x_i\|_{L^p} \le (\pi / 2) \|\sum_i r_i \cdot x_i\|_{L^p}`. The constant
$`\pi / 2` is optimal ({forward}`TauCeti.exists_complex_contraction_counterexample`). -/
theorem _root_.ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul [Fintype ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Measure Ω} {r : ι → Ω → ℝ}
    (hind : iIndepFun r μ) (hr : ∀ i, AEMeasurable (r i) μ)
    (hsymm : ∀ i, (μ.map (r i)).IsNegInvariant) (x : ι → X) {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ ≤
      ENNReal.ofReal (π / 2) * eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ :=
  eLpNorm_sum_mul_smul_le_pi_div_two_mul_of_map_units_smul_eq hr
    (fun ε ↦ hind.map_units_smul_eq hr (ε := ε) (fun i _ ↦ hsymm i)) x hc hp

/-- The {lean}`n`-th root of unity $`\zeta_j = \exp(2\pi j i / n)`, the {lean}`j`-th power of
$`\exp(2\pi i / n)`. -/
private def rootOfUnity (n : ℕ) (j : Fin n) : Circle :=
  Circle.exp (2 * π * j / n)

/-- The test vector $`x_j`: the function $`e \mapsto \pm\zeta_j` on the sign cube, with the sign
{forward_lean}`labelUnit eⱼ`. -/
private def signedRootOfUnity (n : ℕ) (j : Fin n) (e : Fin n → Bool) : ℂ :=
  labelUnit (e j) • (rootOfUnity n j : ℂ)

/-- The coordinate at {lean}`e` of the Rademacher sum of the test vectors with coefficients $`c_j`:
the $`j`-th term is $`c_j \zeta_j` times the product of the unit signs of $`r_j` and $`e_j`. -/
private lemma sum_ite_smul_signedRootOfUnity_apply (n : ℕ) (c : Fin n → ℂ) (r e : Fin n → Bool) :
    (∑ j, (if r j then c j else -c j) • signedRootOfUnity n j) e =
      ∑ j, (labelUnit (r j) * labelUnit (e j)) • (c j * rootOfUnity n j) := by
  simp only [Finset.sum_apply, Pi.smul_apply, signedRootOfUnity]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, ← smul_mul_smul_comm]
  congr 1
  cases r j <;> simp

/-- The coordinates of the Rademacher sum with coefficients $`1` are real sign sums of the
{lean}`n`-th roots of unity, so its supremum norm is at most $`2n / \pi + 2\pi` for every choice of
signs. -/
private lemma norm_sum_ite_smul_signedRootOfUnity_le (n : ℕ) (r : Fin n → Bool) :
    ‖∑ j, (if r j then (1 : ℂ) else -1) • signedRootOfUnity n j‖ ≤ 2 * n / π + 2 * π := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e ↦ ?_
  have h := sum_ite_smul_signedRootOfUnity_apply n 1 r e
  simp only [Pi.one_apply, one_mul] at h
  rw [h]
  simpa only [rootOfUnity, Circle.coe_exp] using
    norm_sum_units_smul_exp_le fun j ↦ labelUnit (r j) * labelUnit (e j)

/-- With the inverse roots of unity $`\zeta_j^{-1}` as coefficients, every coordinate of the
Rademacher sum is a sum of {lean}`n` signs, and the coordinate at the signs themselves is {lean}`n`;
so its supremum norm is exactly {lean}`n` for every choice of signs. -/
private lemma norm_sum_ite_inv_rootOfUnity_smul_signedRootOfUnity_eq (n : ℕ) (r : Fin n → Bool) :
    ‖∑ j, (if r j then (rootOfUnity n j : ℂ)⁻¹ else -(rootOfUnity n j : ℂ)⁻¹) •
      signedRootOfUnity n j‖ = n := by
  -- each term at the coordinate `e` is the sign comparing `r j` with `e j`, acting on `1`
  have hcoord (e : Fin n → Bool) :
      (∑ j, (if r j then (rootOfUnity n j : ℂ)⁻¹ else -(rootOfUnity n j : ℂ)⁻¹) •
        signedRootOfUnity n j) e = ∑ j, (labelUnit (r j) * labelUnit (e j)) • (1 : ℂ) := by
    rw [sum_ite_smul_signedRootOfUnity_apply]
    simp
  refine le_antisymm ((pi_norm_le_iff_of_nonneg n.cast_nonneg).2 fun e ↦ ?_) ?_
  · rw [hcoord]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_units_zsmul]
  · refine le_of_eq_of_le ?_ (norm_le_pi_norm _ r)
    rw [hcoord]
    simp

/-- *The constant $`\pi / 2` in the complex contraction principle for real signs is optimal* for
every exponent $`1 \le p \le \infty`. More precisely, for every $`C < \pi / 2` there are $`n`,
vectors $`x_i` of the complex space of functions on the sign cube {forward_lean}`Fin n → Bool` with
the supremum norm, and complex coefficients $`c_i` with $`\|c_i\| = 1` such that, under the uniform
probability measure on the sign cube and for every exponent $`p \ne 0` (including $`p = \infty`),
the $`L^p` norm of $`r \mapsto \sum_i (\pm c_i) \cdot x_i` exceeds {lean}`C` times that of
$`r \mapsto \sum_i (\pm 1) \cdot x_i`, the signs being those of the coordinates $`r_i`; the
coordinates of a uniform point of the sign cube are independent fair signs. -/
theorem exists_complex_contraction_counterexample {C : ℝ≥0} (hC : (C : ℝ) < π / 2) :
    ∃ (n : ℕ) (x : Fin n → (Fin n → Bool) → ℂ) (c : Fin n → ℂ), (∀ i, ‖c i‖ = 1) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 →
        (C : ℝ≥0∞) * eLpNorm (fun r : Fin n → Bool ↦ ∑ i, (if r i then (1 : ℂ) else -1) • x i) p
            (Measure.uniformOfFinset univ) <
          eLpNorm (fun r : Fin n → Bool ↦ ∑ i, (if r i then c i else -c i) • x i) p
            (Measure.uniformOfFinset univ) := by
  -- choose `n` with `C (2n / π + 2π) < n`
  have hπ := Real.pi_pos
  have ha : 0 < 1 - 2 * C / π := by
    rw [sub_pos, div_lt_one hπ]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π * C / (1 - 2 * C / π))
  have hnpos : (0 : ℝ) < n := (div_nonneg (by positivity) ha.le).trans_lt hn
  have hCn : (C : ℝ) * (2 * n / π + 2 * π) < n := by
    have h := (div_lt_iff₀ ha).1 hn
    have hexpand : (C : ℝ) * (2 * n / π + 2 * π) = n - n * (1 - 2 * C / π) + 2 * π * C := by
      field_simp
      ring
    linarith
  refine ⟨n, signedRootOfUnity n, fun j ↦ (rootOfUnity n j : ℂ)⁻¹, fun j ↦ by simp,
    fun p hp ↦ ?_⟩
  set μ := Measure.uniformOfFinset (univ : Finset (Fin n → Bool))
  -- the sum with coefficients `1` is at most `2n / π + 2π` in every `Lᵖ`
  have hle : eLpNorm (fun r : Fin n → Bool ↦
      ∑ j, (if r j then (1 : ℂ) else -1) • signedRootOfUnity n j) p μ ≤
        ENNReal.ofReal (2 * n / π + 2 * π) := by
    simpa using eLpNorm_le_of_ae_bound (μ := μ) (p := p) .of_discrete
      (.of_forall (norm_sum_ite_smul_signedRootOfUnity_le n))
  -- the sum with the inverse coefficients has norm `n` everywhere, hence `Lᵖ` norm `n`
  have heq : eLpNorm (fun r : Fin n → Bool ↦
      ∑ j, (if r j then (rootOfUnity n j : ℂ)⁻¹ else -(rootOfUnity n j : ℂ)⁻¹) •
        signedRootOfUnity n j) p μ = n := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ (n : ℝ)) .of_discrete aestronglyMeasurable_const
      (.of_forall fun r ↦ by
        rw [norm_sum_ite_inv_rootOfUnity_smul_signedRootOfUnity_eq, Real.norm_natCast])]
    simpa using eLpNorm_const (n : ℝ) hp (IsProbabilityMeasure.ne_zero μ)
  rw [heq]
  calc (C : ℝ≥0∞) * _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * n / π + 2 * π) := by gcongr
    _ = ENNReal.ofReal (C * (2 * n / π + 2 * π)) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < n := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hnpos).2 hCn

end TauCeti
