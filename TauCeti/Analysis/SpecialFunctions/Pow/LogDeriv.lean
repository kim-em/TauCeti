/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic derivative of a principal complex power

Raising a differentiable complex-valued function to a fixed complex exponent multiplies its
logarithmic derivative by that exponent, exactly as for an integer exponent
({name}`logDeriv_fun_zpow`). The variable ranges over any nontrivially normed field $`\mathbb{k}`
over which $`\mathbb{C}` is a normed algebra (for instance $`\mathbb{R}` or $`\mathbb{C}`). The
principal power $`f^c` is differentiable where $`f` avoids the branch cut, so the statement asks for
$`f(x)` to lie in {name}`Complex.slitPlane`; there the base is nonzero and the quotient
$`f x^{c - 1} / f x^c` collapses to $`(f x)^{-1}`.

This is the branch-free shape in which a power appears in a pre-Schwarzian computation: the
logarithmic derivative of $`f^c` remembers only the exponent and the logarithmic derivative of
the base, never the branch used to define the power.

## Main results

* {forward}`TauCeti.logDeriv_fun_cpow`
* {forward}`TauCeti.logDeriv_sub_cpow`: the logarithmic derivative of $`z \mapsto (z - c)^s` is
  $`s / (z - c)`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The logarithmic derivative of a principal power $`f^c` is {lean}`c` times that of {lean}`f`, at
every point where {lean}`f` is differentiable and misses the branch cut. The variable may range over
any nontrivially normed field {lean}`𝕜` over which $`\mathbb{C}` is a normed algebra, such as
$`\mathbb{R}` or $`\mathbb{C}`. -/
theorem logDeriv_fun_cpow {f : 𝕜 → ℂ} {x : 𝕜} (hf : DifferentiableAt 𝕜 f x)
    (hx : f x ∈ Complex.slitPlane) (c : ℂ) :
    logDeriv (fun z => f z ^ c) x = c * logDeriv f x := by
  have hne : f x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hpow : f x ^ c ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  have hderiv : HasDerivAt (fun z => f z ^ c) (c * f x ^ (c - 1) * deriv f x) x :=
    (Complex.hasStrictDerivAt_cpow_const hx).hasDerivAt.comp x hf.hasDerivAt
  rw [logDeriv_apply, hderiv.deriv, logDeriv_apply, Complex.cpow_sub _ _ hne, Complex.cpow_one]
  field_simp

/-- The logarithmic derivative of the principal power $`y \mapsto (y - c)^s` at a point {lean}`z`
with $`z - c` in the slit plane is $`s / (z - c)`. -/
theorem logDeriv_sub_cpow {c z : ℂ} (hz : z - c ∈ Complex.slitPlane) (s : ℂ) :
    logDeriv (fun y ↦ (y - c) ^ s) z = s / (z - c) := by
  rw [logDeriv_fun_cpow (f := fun y ↦ y - c) (differentiableAt_id.sub_const c) hz, logDeriv_apply,
    deriv_sub_const, deriv_id'']
  ring

end TauCeti

end
