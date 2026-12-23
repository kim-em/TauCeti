/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

set_option doc.verso true

/-!
# Real coordinates of complex vectors: dimensions

The real coordinate space $`\iota \oplus \iota \to \mathbb{R}` of the real and imaginary parts of
complex vectors $`\iota \to \mathbb{C}` (the target of
{name (scope := "TauCeti.Analysis.Complex.Euclidean.Space")}`TauCeti.complexToRealPi`) has real
dimension twice the complex dimension of $`\iota \to \mathbb{C}`. The {name}`Fact` instances record
this in the forms required by dimension conditions on a real manifold modelled on
$`\iota \oplus \iota \to \mathbb{R}` carrying a complex structure with model fibre
$`\iota \to \mathbb{C}`.
-/

public section

open Module

namespace TauCeti

variable {ι : Type*} [Finite ι]

/-- The real dimension of $`\iota \oplus \iota \to \mathbb{R}` is twice the complex dimension of
$`\iota \to \mathbb{C}`. -/
theorem finrank_sum_eq_two_mul_finrank_complex :
    finrank ℝ (ι ⊕ ι → ℝ) = 2 * finrank ℂ (ι → ℂ) := by
  cases nonempty_fintype ι
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum]
  ring

/-- The real dimension of $`\iota \oplus \iota \to \mathbb{R}` is twice the complex dimension of
$`\iota \to \mathbb{C}`, as a {name}`Fact`. -/
instance fact_finrank_sum_eq_two_mul_finrank_complex :
    Fact (finrank ℝ (ι ⊕ ι → ℝ) = 2 * finrank ℂ (ι → ℂ)) :=
  ⟨finrank_sum_eq_two_mul_finrank_complex⟩

/-- The real dimension of the standard coordinate space {lean}`Fin (finrank ℝ (ι ⊕ ι → ℝ)) → ℝ` is
twice the complex dimension of $`\iota \to \mathbb{C}`, as a {name}`Fact`. -/
instance fact_finrank_fin_finrank_sum_eq_two_mul_finrank_complex :
    Fact (finrank ℝ (Fin (finrank ℝ (ι ⊕ ι → ℝ)) → ℝ) = 2 * finrank ℂ (ι → ℂ)) :=
  ⟨by rw [finrank_fin_fun]; exact finrank_sum_eq_two_mul_finrank_complex⟩

end TauCeti
