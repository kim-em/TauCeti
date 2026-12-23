/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated derivatives and conjugation

Mathlib's {name}`deriv_star_conj` computes the derivative of
$`\operatorname{star} \circ f \circ \operatorname{conj}`. Iterating it, the $`n`-th iterated
derivative of $`\operatorname{star} \circ f \circ \operatorname{conj}` is
$`\operatorname{star} \circ \operatorname{iteratedDeriv}(n, f) \circ \operatorname{conj}`. In
particular a function $`f : \mathbb{C} \to \mathbb{C}` with
$`f(\operatorname{conj}(z)) = \operatorname{conj}(f(z))` for all $`z` has the same symmetry for each
of its iterated derivatives, so its Taylor coefficients at a real point are real.

## Main results

* {forward}`TauCeti.iteratedDeriv_star_conj`:
  $`\operatorname{iteratedDeriv}(n, \operatorname{star} \circ f \circ \operatorname{conj}) = \operatorname{star} \circ \operatorname{iteratedDeriv}(n, f) \circ \operatorname{conj}`;
* {forward}`TauCeti.iteratedDeriv_conj_conj`: the same for
  $`\operatorname{conj} \circ f \circ \operatorname{conj}` with $`f : \mathbb{k} \to \mathbb{k}`.
-/

public section

open scoped ComplexConjugate

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [StarAddMonoid F] [StarModule 𝕜 F]
  [ContinuousStar F]

/-- The {lean}`n`-th iterated derivative of {lean}`star ∘ f ∘ conj` is
{lean}`star ∘ iteratedDeriv n f ∘ conj`. -/
@[simp]
theorem iteratedDeriv_star_conj (n : ℕ) (f : 𝕜 → F) :
    iteratedDeriv n (star ∘ f ∘ conj) = star ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_star_conj]

/-- The {lean}`n`-th iterated derivative of {lean}`conj ∘ f ∘ conj` is
{lean}`conj ∘ iteratedDeriv n f ∘ conj`. -/
@[simp]
theorem iteratedDeriv_conj_conj (n : ℕ) (f : 𝕜 → 𝕜) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj :=
  iteratedDeriv_star_conj n f

end TauCeti
