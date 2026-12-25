/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Esseen
import scripts.DocRoles

set_option doc.verso true

/-!
# Small balls of sums of independent random variables

The characteristic function of a sum of independent real random variables is the product of the
characteristic functions of the summands. Combined with Esseen's concentration inequality
{name}`MeasureTheory.measureReal_closedBall_le_integral_norm_charFun`, this bounds the probability
that the sum lies within $`\varepsilon` of any point by $`(24 / 23)^2 \cdot \varepsilon` times the
integral over $`[-\varepsilon^{-1}, \varepsilon^{-1}]` of the product of the moduli of those
characteristic functions. The bound is stated for a finite set of indices $`s`
({forward}`ProbabilityTheory.iIndepFun.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun`)
and for a finite index type
({forward}`ProbabilityTheory.iIndepFun.measureReal_abs_sum_sub_le_le_integral_prod_norm_charFun`).

For a weighted sum $`\sum_{i \in s} a(i) \cdot \xi(i)`, the factors are the characteristic functions
of the $`\xi i` evaluated at $`a(i) \cdot t`
({forward}`ProbabilityTheory.iIndepFun.measureReal_abs_finsetSum_mul_sub_le_le_integral_prod_norm_charFun`,
and
{forward}`ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_sub_le_le_integral_prod_norm_charFun`
over a finite index type). The bound is small when the product
$`\prod_{i \in s} \lVert \operatorname{charFun}(\operatorname{map}(\xi(i), P))(a(i) \cdot t) \rVert`
is small for most $`t` in $`[-\varepsilon^{-1}, \varepsilon^{-1}]`; for general summand laws nothing
more is claimed. For symmetric signs $`\xi i`, each factor is $`|\cos(a(i) \cdot t)|`, which is
close to one only when $`a(i) \cdot t` is close to a multiple of $`\pi`, so the product is small at
every $`t` for which $`t \cdot a` is far from the lattice of multiples of $`\pi` in Euclidean
distance. This is how Rudelson and Vershynin bound small-ball probabilities through the arithmetic
structure of $`a`.

## References

* C.-G. Esseen, _On the Kolmogorov–Rogozin inequality for the concentration function_,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 5 (1966), 210–216.
* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Advances in Mathematics 218 (2008), §4.
-/

public section

open MeasureTheory Metric

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- *Esseen's inequality for independent sums.* For a finite set {lean}`s` of indices and
independent real random variables $`X(i)`, $`i \in s`, the probability that {lean}`∑ i ∈ s, X i`
lies within $`\varepsilon > 0` of {lean}`v` is at most $`(24 / 23)^2 \cdot \varepsilon` times the
integral over $`[-\varepsilon^{-1}, \varepsilon^{-1}]` of the product of the moduli of the
characteristic functions of the $`X(i)`. -/
theorem iIndepFun.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
    {X : ι → Ω → ℝ} {s : Finset ι} (hX : iIndepFun (s.restrict X) P)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) P) (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | |∑ i ∈ s, X i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i ∈ s, ‖charFun (P.map (X i)) t‖ := by
  have := hX.isProbabilityMeasure
  have hS : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := Finset.aemeasurable_fun_sum _ hmeas
  have hset : {ω | |∑ i ∈ s, X i ω - v| ≤ ε} = (fun ω ↦ ∑ i ∈ s, X i ω) ⁻¹' closedBall v ε := by
    ext ω
    simp [Real.dist_eq]
  rw [hset, ← map_measureReal_apply_of_aemeasurable hS measurableSet_closedBall]
  refine (measureReal_closedBall_le_integral_norm_charFun v hε).trans_eq ?_
  simp [hX.charFun_map_fun_finsetSum_eq_prod hmeas, Finset.prod_apply, norm_prod]

/-- *Esseen's inequality for independent sums* over a finite index type: the probability that
{lean}`∑ i, X i` lies within $`\varepsilon > 0` of {lean}`v` is at most
$`(24 / 23)^2 \cdot \varepsilon` times the integral over $`[-\varepsilon^{-1}, \varepsilon^{-1}]` of
the product of the moduli of the characteristic functions of the $`X(i)`. -/
theorem iIndepFun.measureReal_abs_sum_sub_le_le_integral_prod_norm_charFun [Fintype ι]
    {X : ι → Ω → ℝ} (hX : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P) (v : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    P.real {ω | |∑ i, X i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i, ‖charFun (P.map (X i)) t‖ :=
  (hX.restrict _).measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
    (fun i _ ↦ hmeas i) v hε

/-- *Esseen's inequality for independent weighted sums.* For a finite set {lean}`s` of indices,
independent real random variables $`\xi i`, $`i \in s`, and real weights $`a(i)`, the probability
that $`\sum_{i \in s} a(i) \cdot \xi(i)` lies within $`\varepsilon > 0` of {lean}`v` is at most
$`(24 / 23)^2 \cdot \varepsilon` times the integral over $`[-\varepsilon^{-1}, \varepsilon^{-1}]` of
$`\prod_{i \in s} \lVert \varphi(i)(a(i) \cdot t) \rVert`, where $`\varphi i` is the characteristic
function of $`\xi i`. -/
theorem iIndepFun.measureReal_abs_finsetSum_mul_sub_le_le_integral_prod_norm_charFun
    {ξ : ι → Ω → ℝ} {s : Finset ι} (hξ : iIndepFun (s.restrict ξ) P)
    (hmeas : ∀ i ∈ s, AEMeasurable (ξ i) P) (a : ι → ℝ) (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | |∑ i ∈ s, a i * ξ i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i ∈ s, ‖charFun (P.map (ξ i)) (a i * t)‖ := by
  have hX : iIndepFun (s.restrict fun i ω ↦ a i * ξ i ω) P := by
    simpa [Finset.restrict_def, Function.comp_def] using
      hξ.comp (fun i x ↦ a i * x) fun i ↦ measurable_const_mul (a i)
  refine (hX.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
    (fun i hi ↦ (hmeas i hi).const_mul (a i)) v hε).trans_eq ?_
  refine congrArg ((24 / 23) ^ 2 * ε * ·) (intervalIntegral.integral_congr fun t _ ↦
    Finset.prod_congr rfl fun i hi ↦ ?_)
  rw [charFun_map_mul_comp (hmeas i hi)]

/-- *Esseen's inequality for independent weighted sums* over a finite index type: the probability
that $`\sum_{i} a(i) \cdot \xi(i)` lies within $`\varepsilon > 0` of {lean}`v` is at most
$`(24 / 23)^2 \cdot \varepsilon` times the integral over $`[-\varepsilon^{-1}, \varepsilon^{-1}]` of
$`\prod_{i} \lVert \varphi(i)(a(i) \cdot t) \rVert`, where $`\varphi i` is the characteristic
function of $`\xi i`. -/
theorem iIndepFun.measureReal_abs_sum_mul_sub_le_le_integral_prod_norm_charFun [Fintype ι]
    {ξ : ι → Ω → ℝ} (hξ : iIndepFun ξ P) (hmeas : ∀ i, AEMeasurable (ξ i) P) (a : ι → ℝ)
    (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | |∑ i, a i * ξ i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i, ‖charFun (P.map (ξ i)) (a i * t)‖ :=
  (hξ.restrict _).measureReal_abs_finsetSum_mul_sub_le_le_integral_prod_norm_charFun
    (fun i _ ↦ hmeas i) a v hε

end ProbabilityTheory
