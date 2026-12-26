/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Probability.MarkovRandomField.FullConditional
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Auto-models

For finitely many sites $`S` with state spaces $`E(i)`, Besag's _auto-model_ with site parameters
$`\alpha i`, pair parameters $`\beta i j` and functions $`B(i)`, $`C i : E i \to \mathbb{R}` has the
unnormalized density $`\exp(\operatorname{autoModel}(\alpha, \beta, B, C, x))` with exponent
$`\sum_i (\alpha_i B_i(x_i) + C_i(x_i)) + \frac{1}{2} \sum_{i \ne j} \beta_{ij} B_i(x_i) B_j(x_j)`.
Each unordered pair has weight $`(\beta_{ij} + \beta_{ji}) / 2`. For symmetric $`\beta`, the pair
term is $`\sum_{i<j} \beta_{ij} B_i(x_i) B_j(x_j)` after choosing any linear order on the sites.

Changing the configuration at one site $`i` changes the exponent through the terms that involve
$`x_i` only. So, for symmetric $`\beta`, the full conditional at $`i` of this density, with respect
to any reference measure $`\rho i`, is the one-parameter exponential family
$`\exp(\eta_i B_i(y) + C_i(y)) / \int \exp(\eta_i B_i(z) + C_i(z)) \, d\rho_i(z)` with natural
parameter $`\eta_i = \alpha_i + \sum_{j \ne i} \beta_{ij} B_j(x_j)`. For the _auto-logistic model_,
with states $`\{0, 1\}`, $`B_i(x) = x`, $`C_i = 0` and the counting measure, this gives
$`\pi_i(1 \mid x_{-i}) = e^{\eta_i} / (1 + e^{\eta_i})`.

## Main definitions

* {forward}`TauCeti.autoModel`: the exponent
  $`\operatorname{autoModel}(\alpha, \beta, B, C, x)` of the auto-model.

## Main results

* {forward}`TauCeti.autoModel_update_sub`: the change of the exponent when the configuration changes
  at one site, for every $`\beta`; the pair $`\{i, j\}` enters with the weight
  $`(\beta i j + \beta j i) / 2`.
* {forward}`TauCeti.fullConditional_autoModel`: the full conditionals of an auto-model with
  symmetric $`\beta` are exponential families.
* {forward}`TauCeti.fullConditional_autoLogistic`: the full conditionals of the auto-logistic model.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236: (4.2)–(4.4), p. 200, and (4.7)–(4.8), p. 201.
* C. Gaetan and X. Guyon, _Spatial Statistics and Modeling_, Springer, 2010: Theorem 2.2(2),
  p. 67, Corollary 2.3, p. 68, and p. 69.
* M. N. M. van Lieshout, _Theory of Spatial Statistics: A Concise Introduction_, CRC Press,
  2019: Example 3.3, p. 51.

The definition and the proofs are adapted from B. Braams,
[bjbraams/lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`), file MSSS/Lattice/MarkovField.lean
({forward (full := TauCeti.autoModel)}`autoModel`,
{forward (full := TauCeti.autoModel_update_sub)}`autoModel_update_sub`, the source's
full-conditional lemma for the auto-model density,
{forward (full := TauCeti.fullConditional_autoLogistic)}`fullConditional_autoLogistic`), with AI
assistance, recast for densities against a product of reference measures with values in
$`\mathbb{R}\ge0\infty`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → Type*}

/-- The exponent
$`\sum_i (\alpha_i B_i(x_i) + C_i(x_i)) + \frac{1}{2} \sum_{i \ne j} \beta_{ij} B_i(x_i) B_j(x_j)`
of an auto-model. Each unordered pair has weight $`(\beta_{ij} + \beta_{ji}) / 2`; for symmetric
{lean}`β`, the pair term is $`\sum_{i<j} \beta_{ij} B_i(x_i) B_j(x_j)` after choosing any linear
order on the sites. -/
noncomputable def autoModel (α : S → ℝ) (β : S → S → ℝ) (B C : ∀ i, E i → ℝ) (x : ∀ i, E i) : ℝ :=
  ∑ i, (α i * B i (x i) + C i (x i)) +
    2⁻¹ * ∑ i, ∑ j ∈ univ.erase i, β i j * B i (x i) * B j (x j)

/-- The exponent of an auto-model, unfolded. -/
theorem autoModel_def (α : S → ℝ) (β : S → S → ℝ) (B C : ∀ i, E i → ℝ) (x : ∀ i, E i) :
    autoModel α β B C x = ∑ i, (α i * B i (x i) + C i (x i)) +
      2⁻¹ * ∑ i, ∑ j ∈ univ.erase i, β i j * B i (x i) * B j (x j) :=
  (rfl)

/-- *The exponent of an auto-model along one site.* Changing the configuration at the site {lean}`i`
from {lean}`z` to {lean}`y` changes the exponent by
$`(\alpha_i + \sum_{j \ne i} ((\beta_{ij} + \beta_{ji}) / 2) B_j(x_j)) (B_i(y) - B_i(z)) + (C_i(y) - C_i(z))`.
-/
theorem autoModel_update_sub (α : S → ℝ) (β : S → S → ℝ) (B C : ∀ i, E i → ℝ) (i : S)
    (x : ∀ i, E i) (y z : E i) :
    autoModel α β B C (Function.update x i y) - autoModel α β B C (Function.update x i z) =
      (α i + 2⁻¹ * ∑ j ∈ univ.erase i, (β i j + β j i) * B j (x j)) * (B i y - B i z) +
        (C i y - C i z) := by
  have hpair := univ.sum_sum_erase_mul_sub (mem_univ i) (β := β)
    (b := fun j ↦ B j (Function.update x i y j)) (b' := fun j ↦ B j (Function.update x i z j))
    fun j _ hj ↦ by rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hi : ∑ k ∈ univ.erase i, (β i k + β k i) * B k (Function.update x i z k) =
      ∑ k ∈ univ.erase i, (β i k + β k i) * B k (x k) :=
    sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have hone : ∑ j, (α j * B j (Function.update x i y j) + C j (Function.update x i y j)) -
      ∑ j, (α j * B j (Function.update x i z j) + C j (Function.update x i z j)) =
        α i * (B i y - B i z) + (C i y - C i z) := by
    rw [← sum_sub_distrib, sum_eq_single i
      (fun j _ hj ↦ by rw [Function.update_of_ne hj, Function.update_of_ne hj, sub_self])
      (fun hi ↦ (hi (mem_univ i)).elim), Function.update_self, Function.update_self]
    ring
  rw [Function.update_self, Function.update_self, hi] at hpair
  rw [autoModel_def, autoModel_def]
  linear_combination hone + 2⁻¹ * hpair

variable [∀ i, MeasurableSpace (E i)]

/-- *The full conditionals of an auto-model* (Gaetan–Guyon, Theorem 2.2(2)). For symmetric
{lean}`β`, the full conditional at the site {lean}`i` of the density
$`\exp(\operatorname{autoModel}(\alpha, \beta, B, C))` is
$`\exp(\eta_i B_i(y) + C_i(y)) / \int \exp(\eta_i B_i(z) + C_i(z)) \, d\rho_i(z)` with
$`\eta_i = \alpha_i + \sum_{j \ne i} \beta_{ij} B_j(x_j)`, for every reference measure {lean}`ρ i`
and every configuration {lean}`x`. Where the site integral is $`0` or $`\infty`, both sides are the
same junk value of the division in $`\mathbb{R}\ge0\infty`. -/
theorem fullConditional_autoModel (ρ : ∀ i, Measure (E i)) (α : S → ℝ) {β : S → S → ℝ}
    (hβ : ∀ i j, β i j = β j i) (B C : ∀ i, E i → ℝ) (i : S) (x : ∀ i, E i) (y : E i) :
    fullConditional ρ (fun x ↦ (Real.exp (autoModel α β B C x)).toNNReal) i x y =
      ENNReal.ofReal (Real.exp ((α i + ∑ j ∈ univ.erase i, β i j * B j (x j)) * B i y + C i y)) /
        ∫⁻ z, ENNReal.ofReal
          (Real.exp ((α i + ∑ j ∈ univ.erase i, β i j * B j (x j)) * B i z + C i z)) ∂ρ i := by
  have hη : 2⁻¹ * ∑ j ∈ univ.erase i, (β i j + β j i) * B j (x j) =
      ∑ j ∈ univ.erase i, β i j * B j (x j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [hβ j i]; ring
  -- The density on the fibre is a positive constant times the exponential family.
  let c := (Real.exp (autoModel α β B C (Function.update x i y) -
    ((α i + ∑ j ∈ univ.erase i, β i j * B j (x j)) * B i y + C i y))).toNNReal
  let π' : (∀ i, E i) → ℝ≥0 := fun u ↦
    (Real.exp ((α i + ∑ j ∈ univ.erase i, β i j * B j (x j)) * B i (u i) + C i (u i))).toNNReal
  have hfactor (z : E i) :
      (Real.exp (autoModel α β B C (Function.update x i z))).toNNReal =
        (c • π') (Function.update x i z) := by
    simp only [Pi.smul_apply, smul_eq_mul, π', c, Function.update_self]
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    rw [← Real.exp_add]
    congr 1
    have h := autoModel_update_sub α β B C i x z y
    rw [hη] at h
    linear_combination h
  rw [congrFun (fullConditional_congr hfactor) y,
    fullConditional_smul (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne']
  simp only [fullConditional_def, siteNormalizer_def, π', Function.update_self,
    ENNReal.ofNNReal_toNNReal]

/-- *The auto-logistic model* (Besag, (4.7)–(4.8)). On $`\{0, 1\}^S`, with {name}`true` for $`1`,
and for symmetric {lean}`β`, the full conditional at $`1` of the density
$`\exp(\sum_i \alpha_i x_i + \sum_{i<j} \beta_{ij} x_i x_j)` with respect to the counting measures
is $`e^{\eta} / (1 + e^{\eta})` with $`\eta = \alpha_i + \sum_{j \ne i} \beta_{ij} x_j`. -/
theorem fullConditional_autoLogistic (α : S → ℝ) {β : S → S → ℝ} (hβ : ∀ i j, β i j = β j i)
    (i : S) (x : S → Bool) :
    fullConditional (E := fun _ ↦ Bool) (fun _ ↦ Measure.count)
        (fun x ↦ (Real.exp (autoModel (E := fun _ ↦ Bool) α β
          (fun _ b ↦ if b then 1 else 0) (fun _ _ ↦ 0) x)).toNNReal) i x true =
      ENNReal.ofReal (Real.exp (α i + ∑ j ∈ univ.erase i, β i j * (if x j then 1 else 0)) /
        (1 + Real.exp (α i + ∑ j ∈ univ.erase i, β i j * (if x j then 1 else 0)))) := by
  rw [fullConditional_autoModel (E := fun _ ↦ Bool) _ α hβ, lintegral_count, tsum_fintype,
    Fintype.sum_bool, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add zero_le_one (Real.exp_nonneg _), add_comm (ENNReal.ofReal 1)]
  simp only [ite_true, mul_one, add_zero, Bool.false_eq_true, ite_false, mul_zero, Real.exp_zero]

end TauCeti
