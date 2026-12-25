/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.NumberTheory.Transcendental.Lindemann.ExpSum

import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.RingTheory.Algebraic.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity of the exponential evaluation over algebraic numbers

Let $`K` be a field algebraic over $`\mathbb{Q}` with an embedding into $`\mathbb{C}` (an
{name}`Algebra` structure from $`K` to $`\mathbb{C}`). A formal exponential sum
$`x = \sum \delta_\gamma [\gamma] \in K[K]`
evaluates to the complex number $`\operatorname{expEval}(K, x) = \sum \delta_\gamma \exp(\gamma)`.

* {forward (full := TauCeti.LindemannWeierstrass.linearIndependent_exp_algebraMap)}`linearIndependent_exp_algebraMap`:
  the exponentials of the elements of $`K` are linearly independent over $`K`. This is the special
  case of Mathlib's {name}`Complex.linearIndependent_exp` with exponents and coefficients in $`K`.
* {forward (full := TauCeti.LindemannWeierstrass.expEval_injective)}`expEval_injective`: the same
  statement as injectivity of $`\operatorname{expEval}(K)`, a $`K`-algebra homomorphism from $`K[K]`
  to $`\mathbb{C}`.
-/

public section

namespace TauCeti.LindemannWeierstrass

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Algebra K ℂ]

/-- *The Lindemann–Weierstrass theorem over a field of algebraic numbers*, linear independence form.
Let {lean}`K` be an algebraic extension of $`\mathbb{Q}` embedded in $`\mathbb{C}`. Then the
exponentials of the elements of {lean}`K` are linearly independent over {lean}`K`. This is the
special case of Mathlib's {name}`Complex.linearIndependent_exp` with exponents and coefficients in
{lean}`K`. -/
theorem linearIndependent_exp_algebraMap :
    LinearIndependent K fun γ : K ↦ Complex.exp (algebraMap K ℂ γ) := by
  have hint (c : K) : IsIntegral ℚ (algebraMap K ℂ c) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap.isIntegral
  have h := Complex.linearIndependent_exp (fun γ : K ↦ algebraMap K ℂ γ)
    (fun γ ↦ (hint γ).isAlgebraic) (algebraMap K ℂ).injective
  -- A `K`-linear relation is a relation over the algebraic numbers `integralClosure ℚ ℂ`.
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have := linearIndependent_iff'.1 h s (fun γ ↦ ⟨algebraMap K ℂ (g γ), hint (g γ)⟩)
    (by simpa [Algebra.smul_def] using hg) i hi
  simpa [Subtype.ext_iff] using this

/-- *The Lindemann–Weierstrass theorem over a field of algebraic numbers.* Let {lean}`K` be an
algebraic extension of $`\mathbb{Q}` embedded in $`\mathbb{C}`. Then the exponential evaluation
$`\sum \delta_\gamma [\gamma] \mapsto \sum \delta_\gamma \exp(\gamma)` of formal sums in $`K[K]` is
injective. -/
theorem expEval_injective : Function.Injective (expEval K) := by
  intro x y hxy
  refine AddMonoidAlgebra.coeff_injective (linearIndependent_exp_algebraMap (K := K) ?_)
  simpa [expEval_apply, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using hxy

end TauCeti.LindemannWeierstrass
