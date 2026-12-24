/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Cpow
public import TauCeti.Analysis.SpecialFunctions.Pow.Norm
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Calculus.FDeriv.RadialField
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed coordinate derivatives of complex powers of $`a + \|\xi\|^2`

For $`a \ge 0` and a complex order $`z`, consider the symbol $`\xi \mapsto (a + \|\xi\|^2)^{z / 2}`
on $`\mathbb{R}^{\iota}` = {name}`EuclideanSpace` $`\mathbb{R}` $`\iota`. For $`a = 0` it is the
homogeneous power $`\|\xi\|^z`, in particular the homogeneous imaginary power $`|\xi|^{is}`; for
$`a = 1` it is the complex power $`\langle\xi\rangle^z` of the Japanese bracket
({name}`TauCeti.japaneseBracketCpow`), in particular the Bessel symbol of imaginary order.
Mihlin-type multiplier theorems with one derivative in each coordinate need the mixed partial
derivatives $`\partial^A = \prod_{j \in A} \partial_j` of such a symbol, for each set $`A` of
coordinates, with explicit bounds. This file computes them in closed form: on the open set where
$`a + \|\xi\|^2 > 0`,

$`\partial^A (a + \|\xi\|^2)^{z / 2} = \left(\prod_{k < |A|} (z - 2k)\right) \left(\prod_{j \in A} \xi_j\right) (a + \|\xi\|^2)^{z / 2 - |A|}`

({forward}`TauCeti.addNormSqCpowMixedDeriv`, {forward}`TauCeti.hasDerivAt_addNormSqCpowMixedDeriv`).
For $`a \ge 0` the only point excluded is the origin when $`a = 0`, where the homogeneous power need
not be differentiable (in positive dimension and for $`z = is` with $`s \ne 0` it is not even
continuous there); at that point {forward}`TauCeti.addNormSqCpowMixedDeriv` is only the value of the
closed-form expression. The formula comes from the coordinate chain rule for radial functions
({name}`TauCeti.hasDerivAt_prod_smul_comp_norm_sq_add_smul_single`, in
{module}`TauCeti.Analysis.Calculus.FDeriv.RadialField`): the partial derivative in a coordinate
$`i \notin A` of $`\left(\prod_{j \in A} \xi_j\right) \varphi(\|\xi\|^2)` is
$`2 \left(\prod_{j \in \operatorname{insert}(i, A)} \xi_j\right) \varphi'(\|\xi\|^2)`, since
$`\partial_i \|\xi\|^2 = 2\xi_i` and the product does not depend on $`\xi_i`. Applied to
$`\varphi(r) = (a + r)^{z / 2 - n}`, the factor $`2 (z / 2 - n) = z - 2n` is the next coefficient.

Since $`\|\xi\|^{|A|} \left|\prod_{j \in A} \xi_j\right| \le (a + \|\xi\|^2)^{|A|}`, the closed-form
family satisfies, for every $`\xi`,

$`\|\xi\|^{|A|} \|\operatorname{addNormSqCpowMixedDeriv}(a, z, A, \xi)\| \le \left(\prod_{k < |A|} \|z - 2k\|\right) (a + \|\xi\|^2)^{\operatorname{re} z / 2}`

({forward}`TauCeti.norm_pow_mul_norm_addNormSqCpowMixedDeriv_le`); where $`a + \|\xi\|^2 > 0` this
bounds the weighted mixed derivative $`\|\xi\|^{|A|} \|\partial^A (a + \|\xi\|^2)^{z / 2}\|`. The
sum of these constants over all sets of coordinates is at most $`(\|z\| + d)^d` in dimension $`d`
({name}`TauCeti.sum_prod_range_norm_sub_two_mul_le`, in
{module}`TauCeti.Analysis.SpecialFunctions.Pow.Norm`). For an imaginary order $`z = is` the weight
$`(a + \|\xi\|^2)^{\operatorname{re} z / 2}` is one: the weighted mixed derivatives of $`|\xi|^{is}`
on $`\xi \ne 0` and of $`\langle\xi\rangle^{is}` on all of $`\mathbb{R}^{\iota}` are bounded
uniformly in $`\xi`, with total constant $`(|s| + d)^d`, linear in $`|s|` in dimension one.

## Main declarations

* {forward}`TauCeti.addNormSqCpowMixedDeriv`: the closed-form mixed derivative, with
  {forward}`TauCeti.addNormSqCpowMixedDeriv_empty`,
  {forward}`TauCeti.addNormSqCpowMixedDeriv_zero_empty` and
  {forward}`TauCeti.addNormSqCpowMixedDeriv_one_empty` identifying the symbol itself.
* {forward}`TauCeti.hasDerivAt_addNormSqCpowMixedDeriv`: the coordinate derivative identities, and
  {forward}`TauCeti.continuousAt_addNormSqCpowMixedDeriv`.
* {forward}`TauCeti.norm_pow_mul_norm_addNormSqCpowMixedDeriv_le`,
  {forward}`TauCeti.norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le`: the weighted bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces I_, Springer,
  2016, Corollaries 5.3.19 and 5.5.11.
-/

public noncomputable section

open Finset Complex

namespace TauCeti

variable {ι : Type*}

section Cpow

variable [Fintype ι]

/-- The mixed partial derivative $`\partial^A = \prod_{j \in A} \partial_j` of
$`\xi \mapsto (a + \|\xi\|^2)^{z / 2}` in a set {lean}`A` of coordinates, in closed form:
$`\left(\prod_{j \in A} \xi_j\right) \left(\prod_{k < |A|} (z - 2k)\right) (a + \|\xi\|^2)^{z / 2 - |A|}`.
It is the derivative wherever $`a + \|\xi\|^2 > 0`
({forward}`TauCeti.hasDerivAt_addNormSqCpowMixedDeriv`). -/
def addNormSqCpowMixedDeriv (a : ℝ) (z : ℂ) (A : Finset ι) (ξ : EuclideanSpace ℝ ι) : ℂ :=
  (∏ j ∈ A, ξ j) • ((∏ k ∈ range #A, (z - 2 * k)) * ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A))

theorem addNormSqCpowMixedDeriv_def (a : ℝ) (z : ℂ) (A : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv a z A ξ =
      (∏ j ∈ A, ξ j) • ((∏ k ∈ range #A, (z - 2 * k)) * ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A)) :=
  (rfl)

/-- With no coordinates differentiated, {name}`addNormSqCpowMixedDeriv` is the symbol
$`(a + \|\xi\|^2)^{z / 2}` itself. -/
@[simp]
theorem addNormSqCpowMixedDeriv_empty (a : ℝ) (z : ℂ) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv a z ∅ ξ = ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2) := by
  simp [addNormSqCpowMixedDeriv_def]

/-- For $`a = 0` the symbol is the homogeneous power $`\|\xi\|^z` ({name}`TauCeti.normCpow`). -/
theorem addNormSqCpowMixedDeriv_zero_empty (z : ℂ) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv 0 z ∅ ξ = normCpow z ξ := by
  simpa using (normCpow_eq_norm_sq_cpow z ξ).symm

/-- For $`a = 1` the symbol is the complex power $`\langle\xi\rangle^z` of the Japanese bracket. -/
theorem addNormSqCpowMixedDeriv_one_empty (z : ℂ) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv 1 z ∅ ξ = japaneseBracketCpow z ξ := by
  rw [addNormSqCpowMixedDeriv_empty, japaneseBracketCpow_def]

/-- *Coordinate derivative identity.* Where $`a + \|\xi\|^2 > 0`, the partial derivative in a
coordinate $`i \notin A` of {lean}`addNormSqCpowMixedDeriv a z A` is
{lean}`addNormSqCpowMixedDeriv a z (insert i A)`.
-/
theorem hasDerivAt_addNormSqCpowMixedDeriv [DecidableEq ι] {a : ℝ} (z : ℂ) {A : Finset ι} {i : ι}
    (hi : i ∉ A) {ξ : EuclideanSpace ℝ ι} (hξ : 0 < a + ‖ξ‖ ^ 2) :
    HasDerivAt (fun t : ℝ ↦ addNormSqCpowMixedDeriv a z A (ξ + t • EuclideanSpace.single i 1))
      (addNormSqCpowMixedDeriv a z (insert i A) ξ) 0 := by
  have hpow : HasDerivAt (fun r : ℝ ↦
        (∏ k ∈ range #A, (z - 2 * k)) * ((a + r : ℝ) : ℂ) ^ (z / 2 - #A))
      ((∏ k ∈ range #A, (z - 2 * k)) *
        ((z / 2 - #A) * ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A - 1))) (‖ξ‖ ^ 2) :=
    (((hasStrictDerivAt_cpow_const (c := z / 2 - #A) (ofReal_mem_slitPlane.2 hξ)).hasDerivAt
      |>.comp_ofReal).comp_const_add a (‖ξ‖ ^ 2)).const_mul _
  convert hasDerivAt_prod_smul_comp_norm_sq_add_smul_single hi hpow using 1
  · ext t
    rw [addNormSqCpowMixedDeriv_def]
  · rw [addNormSqCpowMixedDeriv_def, card_insert_of_notMem hi, prod_range_succ, real_smul,
      real_smul]
    push_cast
    rw [sub_sub]
    ring

/-- Where $`a + \|\xi\|^2 > 0`, each mixed derivative {lean}`addNormSqCpowMixedDeriv a z A` is
continuous.
-/
theorem continuousAt_addNormSqCpowMixedDeriv {a : ℝ} (z : ℂ) (A : Finset ι)
    {ξ : EuclideanSpace ℝ ι} (hξ : 0 < a + ‖ξ‖ ^ 2) :
    ContinuousAt (addNormSqCpowMixedDeriv a z A) ξ := by
  have hcoord (j : ι) : Continuous fun ξ : EuclideanSpace ℝ ι ↦ ξ j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hbase : Continuous fun ξ : EuclideanSpace ℝ ι ↦ a + ‖ξ‖ ^ 2 := by fun_prop
  have hpow : ContinuousAt (fun ξ : EuclideanSpace ℝ ι ↦
      ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A)) ξ :=
    (continuousAt_ofReal_cpow_const _ _ (Or.inr hξ.ne')).comp
      (f := fun ξ : EuclideanSpace ℝ ι ↦ a + ‖ξ‖ ^ 2) hbase.continuousAt
  simp_rw [funext (addNormSqCpowMixedDeriv_def a z A)]
  exact (continuous_finsetProd A fun j _ ↦ hcoord j).continuousAt.smul
    (continuousAt_const.mul hpow)

/-- *Weighted bound.* For $`a \ge 0`, the closed-form mixed derivative
{lean}`addNormSqCpowMixedDeriv a z A ξ` in a set {lean}`A` of coordinates, weighted by
$`\|\xi\|^{|A|}`, is at most
$`\left(\prod_{k < |A|} \|z - 2k\|\right) (a + \|\xi\|^2)^{\operatorname{re} z / 2}`, for every
{lean}`ξ`. Where $`a + \|\xi\|^2 > 0` this bounds the actual weighted mixed derivative
({name}`TauCeti.hasDerivAt_addNormSqCpowMixedDeriv`). For an imaginary order {lean}`z` the bound
does not depend on {lean}`ξ`. -/
theorem norm_pow_mul_norm_addNormSqCpowMixedDeriv_le {a : ℝ} (ha : 0 ≤ a) (z : ℂ)
    (A : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ‖ ^ #A * ‖addNormSqCpowMixedDeriv a z A ξ‖ ≤
      (∏ k ∈ range #A, ‖z - 2 * k‖) * (a + ‖ξ‖ ^ 2) ^ (z.re / 2) := by
  have hR : 0 ≤ a + ‖ξ‖ ^ 2 := by positivity
  rcases hR.eq_or_lt with h0 | hpos
  · -- The degenerate case `a = 0`, `ξ = 0`.
    have hξ : ‖ξ‖ = 0 := by nlinarith [norm_nonneg ξ]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have h := norm_cpow_le ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) (z / 2)
      rw [arg_ofReal_of_nonneg hR, norm_real, Real.norm_of_nonneg hR] at h
      simpa using h
    · rw [hξ, zero_pow (card_ne_zero.2 hA), zero_mul]
      positivity
  · have hcoord : ‖ξ‖ ^ #A * ∏ j ∈ A, ‖ξ j‖ ≤ (a + ‖ξ‖ ^ 2) ^ #A := by
      calc ‖ξ‖ ^ #A * ∏ j ∈ A, ‖ξ j‖ ≤ ‖ξ‖ ^ #A * ∏ _j ∈ A, ‖ξ‖ := by
            gcongr with j
            exact PiLp.norm_apply_le ξ j
        _ = (‖ξ‖ ^ 2) ^ #A := by rw [prod_const]; ring
        _ ≤ (a + ‖ξ‖ ^ 2) ^ #A := by gcongr; linarith
    simp only [addNormSqCpowMixedDeriv_def, norm_smul, norm_mul, norm_prod,
      norm_cpow_eq_rpow_re_of_pos hpos, sub_re, div_ofNat_re, natCast_re]
    calc ‖ξ‖ ^ #A * ((∏ j ∈ A, ‖ξ j‖) * ((∏ k ∈ range #A, ‖z - 2 * k‖) *
          (a + ‖ξ‖ ^ 2) ^ (z.re / 2 - #A)))
        = (∏ k ∈ range #A, ‖z - 2 * k‖) *
          ((‖ξ‖ ^ #A * ∏ j ∈ A, ‖ξ j‖) * (a + ‖ξ‖ ^ 2) ^ (z.re / 2 - #A)) := by ring
      _ ≤ (∏ k ∈ range #A, ‖z - 2 * k‖) *
          ((a + ‖ξ‖ ^ 2) ^ #A * (a + ‖ξ‖ ^ 2) ^ (z.re / 2 - #A)) := by gcongr
      _ = (∏ k ∈ range #A, ‖z - 2 * k‖) * (a + ‖ξ‖ ^ 2) ^ (z.re / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos, add_sub_cancel]

/-- For an imaginary order $`is`, the weighted closed-form mixed derivatives are bounded uniformly
in {lean}`ξ`:
$`\|\xi\|^{|A|} \|\operatorname{addNormSqCpowMixedDeriv}(a, is, A, \xi)\| \le \prod_{k < |A|} \|is - 2k\|`.
Where $`a + \|\xi\|^2 > 0` this bounds the actual weighted mixed derivative of
$`(a + \|\xi\|^2)^{is / 2}`. -/
theorem norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le {a : ℝ} (ha : 0 ≤ a) (s : ℝ)
    (A : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ‖ ^ #A * ‖addNormSqCpowMixedDeriv a (s * I) A ξ‖ ≤ ∏ k ∈ range #A, ‖s * I - 2 * k‖ := by
  simpa using norm_pow_mul_norm_addNormSqCpowMixedDeriv_le ha (s * I) A ξ

end Cpow

end TauCeti
