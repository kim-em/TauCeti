/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\tanh^2` hypergeometric form of $`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))` with a
Pochhammer prefactor

For $`\tau \in \mathbb{C}`, real $`n`, $`m = n + k` with $`k \in \mathbb{N}`, and real $`t`, the
matrix element $`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))` of the boosts of
$`\operatorname{SU}(1,1)` ({name}`TauCeti.SU11.boostMatrixElement`) is
$`\frac{(\tau - m + 1)_k}{k!} \cosh^{2\tau}(t/2) \tanh^k(t/2) F(-\tau - n, -\tau + m; k + 1; \tanh^2(t/2))`
(Vilenkin–Klimyk, §6.5.3 (1)–(3)), where $`(x)_k` is the Pochhammer polynomial
$`(x)(x + 1) \cdots (x + k - 1)` ({name}`ascPochhammer`) and $`F` is the Gauss series
{name}`ordinaryHypergeometric`, evaluated inside its disc of convergence since $`\tanh^2(t/2) < 1`.
The Pochhammer factor $`(\tau - m + 1)_k = (\tau - m + 1) \cdots (\tau - n)` replaces the quotient
$`\Gamma(\tau - n + 1) / \Gamma(\tau - m + 1)` of the source, so the identity holds for every
$`\tau`, including the poles of that quotient.

## Main results

* {forward}`TauCeti.SU11.boostMatrixElement_eq_hypergeometric`: the $`\tanh^2` form with the
  Pochhammer prefactor.

## Implementation notes

The identity is a rearrangement of
{name}`TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`, whose prefactor is
$`\operatorname{multichoose}(-(\tau - n), k) \cdot (-\tanh(t/2))^k`: the rising factorial of
$`-(\tau - n)` is $`(-1)^k` times the falling factorial of $`\tau - n`, which is the rising
factorial of $`\tau - n - k + 1`, and the Gauss series is symmetric in its upper parameters.

The statement follows
[SFVK/SU11/MatrixElementSpecialFunctions.lean](https://github.com/bjbraams/lean-SFVK/blob/HEAD/SFVK/SU11/MatrixElementSpecialFunctions.lean)
of B. Braams, [lean-SFVK](https://github.com/bjbraams/lean-SFVK)
({url}`https://github.com/bjbraams/lean-SFVK`).

## References

* N. Ja. Vilenkin, A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §6.5.3 (1)–(3), p. 313.
-/

public section

noncomputable section

open Complex

namespace TauCeti.SU11

/-- *The $`\tanh^2` form* (Vilenkin–Klimyk, §6.5.3 (1)–(3)). For $`\tau \in \mathbb{C}`, real
{lean}`n`, $`m = n + k` with $`k \in \mathbb{N}`, and real {lean}`t`,
$`\mathfrak{P}^{\tau}_{mn}(\cosh(t)) = \frac{(\tau - m + 1)_k}{k!} \cosh^{2\tau}(t/2) \tanh^k(t/2) F(-\tau - n, -\tau + m; k + 1; \tanh^2(t/2))`,
with the Pochhammer polynomial $`(x)_k` and the Gauss series $`F`, which converges since
$`\tanh^2(t/2) < 1`. -/
theorem boostMatrixElement_eq_hypergeometric (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) / (k.factorial : ℂ) *
        (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * (Real.tanh (t / 2) : ℂ) ^ k *
        ordinaryHypergeometric (-τ - n) (-τ + (n + k : ℝ)) ((k : ℂ) + 1)
          ((Real.tanh (t / 2) : ℂ) ^ 2) := by
  -- the rising factorial of `-(τ - n)` is `(-1)^k` times that of `τ - n - k + 1`
  have hpoch : (ascPochhammer ℂ k).eval (-(τ - n)) =
      (-1) ^ k * (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer]
    congr 2
    push_cast
    ring
  have hF : ordinaryHypergeometric (-(τ - n) + k) (-(τ + n)) ((k : ℂ) + 1)
      ((Real.tanh (t / 2) : ℂ) ^ 2) = ordinaryHypergeometric (-τ - n) (-τ + (n + k : ℝ))
        ((k : ℂ) + 1) ((Real.tanh (t / 2) : ℂ) ^ 2) := by
    rw [ordinaryHypergeometric_symm]
    congr 1 <;> push_cast <;> ring
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, hpoch, hF, neg_pow]
  linear_combination (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * (k.factorial : ℂ)⁻¹ *
    (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) * (Real.tanh (t / 2) : ℂ) ^ k *
    ordinaryHypergeometric (-τ - n) (-τ + (n + k : ℝ)) ((k : ℂ) + 1)
      ((Real.tanh (t / 2) : ℂ) ^ 2) * hsign

end TauCeti.SU11
