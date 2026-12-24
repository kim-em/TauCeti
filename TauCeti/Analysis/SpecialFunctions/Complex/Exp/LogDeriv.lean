/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic derivative of a complex exponential

The logarithmic derivative of $`x \mapsto \exp(L(x))` is $`\operatorname{deriv}(L)`, and multiplying
a function $`g` by $`\exp \circ L` adds $`\operatorname{deriv}(L)` to its logarithmic derivative
wherever $`g` is nonzero. This is the shape in which an exponential factor $`\exp(a + b(z))` enters
a Weierstrass or Hadamard factorization. The variable ranges over any nontrivially normed field
$`\mathbb{k}` over which $`\mathbb{C}` is a normed algebra.

## Main results

* {forward}`TauCeti.logDeriv_cexp`:
  $`\operatorname{logDeriv}(x \mapsto \exp(L(x)))(x) = \operatorname{deriv}(L)(x)`.
* {forward}`TauCeti.logDeriv_mul_cexp`:
  $`\operatorname{logDeriv}(x \mapsto g(x) \exp(L(x)))(x) = \operatorname{logDeriv}(g)(x) + \operatorname{deriv}(L)(x)`.
* {forward}`TauCeti.logDeriv_cexp_mul`:
  $`\operatorname{logDeriv}(x \mapsto \exp(L(x)) g(x))(x) = \operatorname{deriv}(L)(x) + \operatorname{logDeriv}(g)(x)`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {g L : 𝕜 → ℂ} {x : 𝕜}

/-- The logarithmic derivative of $`\exp \circ L` is the derivative of {lean}`L`. -/
theorem logDeriv_cexp (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ Complex.exp (L y)) x = deriv L x := by
  rw [logDeriv_apply, deriv_cexp hL, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Multiplying by $`\exp \circ L` adds the derivative of {lean}`L` to the logarithmic derivative.
-/
theorem logDeriv_mul_cexp (hgx : g x ≠ 0) (hg : DifferentiableAt 𝕜 g x)
    (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ g y * Complex.exp (L y)) x = logDeriv g x + deriv L x := by
  rw [logDeriv_fun_mul x hgx (Complex.exp_ne_zero _) hg hL.cexp, logDeriv_cexp hL]

/-- Multiplying by $`\exp \circ L` on the left adds the derivative of {lean}`L` to the logarithmic
derivative. -/
theorem logDeriv_cexp_mul (hgx : g x ≠ 0) (hg : DifferentiableAt 𝕜 g x)
    (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ Complex.exp (L y) * g y) x = deriv L x + logDeriv g x := by
  rw [logDeriv_fun_mul x (Complex.exp_ne_zero _) hgx hL.cexp hg, logDeriv_cexp hL]

end TauCeti
