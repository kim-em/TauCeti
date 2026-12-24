/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite q-Pochhammer products with real parameters in the complex numbers

The finite product $`(a; q)_n` with real parameters has the same value in $`\mathbb{R}` and in
$`\mathbb{C}`. So its norm in $`\mathbb{C}` is the absolute value of the real product.

## Main results

* {forward}`Complex.ofReal_qPochhammer`: the finite product commutes with the coercion from
  $`\mathbb{R}` to $`\mathbb{C}`.
* {forward}`Complex.norm_qPochhammer_ofReal`: the norm of the finite product with real parameters.
-/

public section

open TauCeti

namespace Complex

/-- The finite q-Pochhammer product commutes with the coercion from $`\mathbb{R}` to $`\mathbb{C}`.
-/
@[simp, norm_cast]
theorem ofReal_qPochhammer (a q : ℝ) (n : ℕ) :
    ((qPochhammer a q n : ℝ) : ℂ) = qPochhammer (a : ℂ) (q : ℂ) n :=
  map_qPochhammer ofRealHom a q n

/-- The norm of a finite q-Pochhammer product with real parameters is its absolute value. -/
theorem norm_qPochhammer_ofReal (a q : ℝ) (n : ℕ) :
    ‖qPochhammer (a : ℂ) (q : ℂ) n‖ = |qPochhammer a q n| := by
  rw [← ofReal_qPochhammer, norm_real, Real.norm_eq_abs]

end Complex
