/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.Basic
public import TauCeti.KnotTheory.Hecke.Homfly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperbolic specialization of the Hecke Markov braid invariant

Over $`\mathbb{C}`, {module}`TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.Basic` sets the Hecke
parameter to $`q = \exp (-\theta)`
({forward_lean (ns := TauCeti.MarkovBraid)}`hyperbolicHeckeParam θ`) and rescales the Hecke
generators to $`\gamma(i) = I \cdot \exp(-\alpha) \cdot T(i)`
({forward_lean (ns := TauCeti.MarkovBraid)}`InfiniteTypeAHeckeAlgebra.hyperbolicGen α θ i`), which
satisfy the operator skein identity

$`\exp(\alpha) \cdot \gamma(i) + \exp(-\alpha) \cdot \gamma(i)^{-1} + 2 I \sinh(\theta) = 0`.

For a Markov trace $`\tau` with projection parameter $`\eta` (so
$`z = \exp (-\theta) \cdot \eta - \exp \theta \cdot (1 - \eta)`), passing from $`\gamma i` to the
standard Hecke braid representation $`\sigma i \mapsto T i` absorbs the rescaling into the writhe
unit $`l = I \cdot \exp (-\alpha)`
({forward_lean (ns := TauCeti.MarkovBraid)}`hyperbolicWritheUnit α`). When
$`\operatorname{cosh}(\alpha) \ne 0`, $`\operatorname{cosh}(\theta) \ne 0`,
$`\operatorname{sinh}(\theta) \ne 0`, and
$`\eta = (1 - \operatorname{tanh}(\alpha) \cdot \operatorname{tanh}(\theta)) / 2`, the positive and
negative stabilization constants agree, and setting
$`C = I \cdot \operatorname{cosh}(\alpha) / \operatorname{sinh}(\theta)` solves both Markov
normalization equations for {name (full := TauCeti.MarkovBraid.heckeTrace)}`MarkovBraid.heckeTrace`.

Consequently:
* {name (full := TauCeti.MarkovBraid.heckeTrace)}`MarkovBraid.heckeTrace` satisfies the
  three-parameter skein relation with parameters
  $`(\exp \alpha, \exp(-\alpha), 2 \cdot I \cdot \operatorname{sinh}(\theta))` (with a *plus* sign
  on $`\exp (-\alpha)`),
* it agrees with the specialization of
  {name (full := TauCeti.MarkovBraid.reducedHomfly)}`MarkovBraid.reducedHomfly` at outer variable
  $`l^{-1} = -I \cdot \exp \alpha` and inner variable
  $`q - q^{-1} = -2 \cdot \operatorname{sinh}(\theta)`, and
* on the two-strand unlink $`\langle1, 1\rangle`, its value is
  $`I \cdot \operatorname{cosh}(\alpha) / \operatorname{sinh}(\theta) = -(\exp \alpha + \exp(-\alpha)) / (2 \cdot I \cdot \operatorname{sinh}(\theta))`,
  which is strictly unequal to the minus-sign expression
  $`-(\exp \alpha - \exp(-\alpha)) / (2 \cdot I \cdot \operatorname{sinh}(\theta))` whenever
  $`\operatorname{sinh}(\theta) \ne 0`.

## References

* P. Freyd, D. Yetter, J. Hoste, W. B. R. Lickorish, K. Millett and A. Ocneanu, *A new polynomial
  invariant of knots and links*, Bull. Amer. Math. Soc. 12 (1985), 239–246 (§4, pp. 244–246). Under
  the two-eigenvalue operator convention
  $`\exp \alpha \cdot \gamma + \exp(-\alpha) \cdot \gamma^{-1} + 2 \cdot I \cdot \operatorname{sinh}(\theta) = 0`
  and stabilization equations proved in
  {module}`TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.Basic`, the compatible skein parameters are
  $`(\exp \alpha, +\exp(-\alpha), 2 \cdot I \cdot \operatorname{sinh}(\theta))` with
  $`\eta = (1 - \operatorname{tanh}(\alpha) \cdot \operatorname{tanh}(\theta)) / 2`, whereas a minus
  sign $`-\exp (-\alpha)` on the second skein parameter gives a different two-strand unlink value
  ({forward (full := TauCeti.MarkovBraid.heckeTrace_hyperbolic_two_strand_unlink_ne_neg_param)}`heckeTrace_hyperbolic_two_strand_unlink_ne_neg_param`).
* V. F. R. Jones, _Hecke algebra representations of braid groups and link polynomials_, Ann. of
  Math. 126 (1987), 335–388, Section 6.

## Main results

* {forward}`TauCeti.isHeckeNormalization_hyperbolic`: the hyperbolic normalization constants satisfy
  {name}`TauCeti.IsHeckeNormalization`.
* {forward}`TauCeti.MarkovBraid.heckeTrace_hyperbolic_skein`: the three-parameter hyperbolic skein
  relation with $`+\exp (-\alpha)`.
* {forward}`TauCeti.MarkovBraid.heckeTrace_hyperbolic_eq_eval₂_reducedHomfly`: comparison with
  {name (full := TauCeti.MarkovBraid.reducedHomfly)}`MarkovBraid.reducedHomfly`.
* {forward}`TauCeti.MarkovBraid.heckeTrace_hyperbolic_two_strand_unlink` and
  {forward}`TauCeti.MarkovBraid.heckeTrace_hyperbolic_two_strand_unlink_ne_neg_param`: explicit
  two-strand unlink evaluation and disproof of the minus-sign second skein parameter.
-/

public noncomputable section

open Complex

namespace TauCeti

open InfiniteTypeAHeckeAlgebra (IsMarkovTrace)
open LaurentPolynomial (eval₂)

/-- At projection parameter {lean}`η = (1 - tanh α * tanh θ) / 2` (with {lean}`cosh α ≠ 0`,
{lean}`cosh θ ≠ 0`, and {lean}`sinh θ ≠ 0`), {forward_lean}`C = I * cosh α / sinh θ` and
{forward_lean}`l = hyperbolicWritheUnit α` satisfy {name}`IsHeckeNormalization` for
{forward_lean}`q = hyperbolicHeckeParam θ` and {lean}`z = exp (-θ) * η - exp θ * (1 - η)`. -/
theorem isHeckeNormalization_hyperbolic {α θ z η : ℂ}
    (hz : z = exp (-θ) * η - exp θ * (1 - η))
    (hα : cosh α ≠ 0) (hθ : cosh θ ≠ 0) (hθ' : sinh θ ≠ 0)
    (hη : η = (1 - tanh α * tanh θ) / 2) :
    IsHeckeNormalization (hyperbolicHeckeParam θ) z
      (I * cosh α / sinh θ) (hyperbolicWritheUnit α) :=
  ⟨by rw [mul_assoc, hyperbolicWritheUnit_mul_eq_hyperbolicStabilization hz]
      exact (hyperbolicStabilization_normalization hα hθ hθ'
        (hη.trans (hyperbolicProjParam_def α θ).symm)).1,
    by rw [mul_assoc, inv_hyperbolicWritheUnit_mul_sub_eq_hyperbolicStabilizationInv hz]
       exact (hyperbolicStabilization_normalization hα hθ hθ'
        (hη.trans (hyperbolicProjParam_def α θ).symm)).2⟩

namespace MarkovBraid

/-- *Three-parameter hyperbolic skein relation for {name}`MarkovBraid.heckeTrace`.* At Hecke
parameter $`q = \exp (-\theta)` and writhe unit $`l = I \cdot \exp (-\alpha)`, the normalized Hecke
trace satisfies
$`\exp \alpha \cdot F(L_+) + \exp(-\alpha) \cdot F(L_-) + (2 \cdot I \cdot \operatorname{sinh}(\theta)) \cdot F(L_0) = 0`,
with a plus sign on {lean}`exp (-α)`. -/
theorem heckeTrace_hyperbolic_skein {α θ C : ℂ}
    (τ : InfiniteTypeAHeckeAlgebra ℂ (hyperbolicHeckeParam θ) →ₗ[ℂ] ℂ)
    {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    exp α * heckeTrace ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩
          τ C (hyperbolicWritheUnit α) +
        exp (-α) * heckeTrace ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩
          τ C (hyperbolicWritheUnit α) +
        (2 * I * sinh θ) * heckeTrace ⟨n, b * c⟩ τ C (hyperbolicWritheUnit α) = 0 := by
  have hs := heckeTrace_skein (τ := τ) C (hyperbolicWritheUnit α) b c i
  have hsinh : exp (-θ) - exp θ = -2 * sinh θ := by
    rw [Complex.sinh]
    ring
  rw [val_inv_hyperbolicWritheUnit, val_hyperbolicWritheUnit, val_hyperbolicHeckeParam,
    val_inv_hyperbolicHeckeParam, hsinh] at hs
  have hI : I * I = -1 := I_mul_I
  linear_combination I * hs +
    (exp α * heckeTrace ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩
        τ C (hyperbolicWritheUnit α) +
      exp (-α) * heckeTrace ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩
        τ C (hyperbolicWritheUnit α)) * hI

/-- *Comparison between the hyperbolic Hecke braid invariant and {name}`reducedHomfly`.* Under the
compatibility relation {lean}`η = (1 - tanh α * tanh θ) / 2` with {lean}`cosh α ≠ 0`,
{lean}`cosh θ ≠ 0`, and {lean}`sinh θ ≠ 0`, the normalized Hecke trace equals the specialization of
{lean}`β.reducedHomfly K` at outer variable {lean}`(hyperbolicWritheUnit α)⁻¹ = -I * exp α` and
inner variable {lean}`-2 * sinh θ`. -/
theorem heckeTrace_hyperbolic_eq_eval₂_reducedHomfly {K : Type*} [Field K] (φ : K →+* ℂ)
    {α θ z η : ℂ} {τ : InfiniteTypeAHeckeAlgebra ℂ (hyperbolicHeckeParam θ) →ₗ[ℂ] ℂ}
    (hτ : IsMarkovTrace z τ)
    (hz : z = exp (-θ) * η - exp θ * (1 - η))
    (hα : cosh α ≠ 0) (hθ : cosh θ ≠ 0) (hθ' : sinh θ ≠ 0)
    (hη : η = (1 - tanh α * tanh θ) / 2) (β : MarkovBraid) :
    β.heckeTrace τ (I * cosh α / sinh θ) (hyperbolicWritheUnit α) =
      eval₂
        (eval₂ φ (Units.mk0 (-2 * sinh θ) (mul_ne_zero (by norm_num) hθ')))
        (hyperbolicWritheUnit α)⁻¹ (β.reducedHomfly K) := by
  have hnorm := isHeckeNormalization_hyperbolic hz hα hθ hθ' hη
  have hu : ((Units.mk0 (-2 * sinh θ) (mul_ne_zero (by norm_num) hθ') : ℂˣ) : ℂ) =
      (hyperbolicHeckeParam θ : ℂ) - ↑(hyperbolicHeckeParam θ)⁻¹ := by
    rw [Units.val_mk0, val_hyperbolicHeckeParam, val_inv_hyperbolicHeckeParam, Complex.sinh]
    ring
  exact (β.eval₂_reducedHomfly_eq_heckeTrace_of_isMarkovTrace K φ hτ
    hnorm.stabilize hnorm.stabilizeInv hu).symm

/-- On the two-strand unlink $`\langle1, 1\rangle`, the hyperbolic normalized Hecke trace equals
{lean}`-(exp α + exp (-α)) / (2 * I * sinh θ) = I * cosh α / sinh θ`, matching the plus-sign skein
parameters {lean}`(exp α, exp (-α), 2 * I * sinh θ)`. -/
theorem heckeTrace_hyperbolic_two_strand_unlink {α θ : ℂ}
    {τ : InfiniteTypeAHeckeAlgebra ℂ (hyperbolicHeckeParam θ) →ₗ[ℂ] ℂ}
    (h₁ : τ 1 = 1) :
    heckeTrace ⟨1, 1⟩ τ (I * cosh α / sinh θ) (hyperbolicWritheUnit α) =
      -(exp α + exp (-α)) / (2 * I * sinh θ) := by
  rw [heckeTrace_one h₁, pow_one, Complex.cosh, ← div_div]
  congr 1
  have hI : I ≠ 0 := I_ne_zero
  field_simp
  linear_combination (exp α + exp (-α)) * I_mul_I

/-- *Disproof of the minus-sign second skein parameter on the two-strand unlink.* Whenever
{lean}`sinh θ ≠ 0` and {lean}`τ 1 = 1`, the hyperbolic normalized Hecke trace of the two-strand
unlink is strictly unequal to the value {lean}`-(exp α - exp (-α)) / (2 * I * sinh θ)` predicted by
the minus-sign triple {lean}`(exp α, -exp (-α), 2 * I * sinh θ)`. -/
theorem heckeTrace_hyperbolic_two_strand_unlink_ne_neg_param {α θ : ℂ}
    {τ : InfiniteTypeAHeckeAlgebra ℂ (hyperbolicHeckeParam θ) →ₗ[ℂ] ℂ}
    (h₁ : τ 1 = 1) (hθ' : sinh θ ≠ 0) :
    heckeTrace ⟨1, 1⟩ τ (I * cosh α / sinh θ) (hyperbolicWritheUnit α) ≠
      -(exp α - exp (-α)) / (2 * I * sinh θ) := by
  rw [heckeTrace_hyperbolic_two_strand_unlink h₁]
  intro h
  have hden : (2 * I * sinh θ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hθ'
  have hnum : -(exp α + exp (-α)) = -(exp α - exp (-α)) :=
    (div_left_inj₀ hden).mp h
  have hexp : (2 : ℂ) * exp (-α) = 0 := by
    linear_combination -hnum
  exact mul_ne_zero two_ne_zero (exp_ne_zero (-α)) hexp

end MarkovBraid

end TauCeti
