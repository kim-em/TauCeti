/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponents as real vectors

An exponent $`\alpha : \sigma \to_0 \mathbb{N}`, such as the exponent of a monomial of a
multivariate polynomial, is the point $`(\alpha_j)_j` of the real vector space
$`\sigma \to \mathbb{R}`. This file bundles that map as an additive monoid homomorphism and shows it
is injective.

## Main definitions

* {forward}`TauCeti.exponentVector`: an exponent $`\alpha : \sigma \to_0 \mathbb{N}` as the point
  $`(\alpha_j)_j` of $`\sigma \to \mathbb{R}`.

## Main results

* {forward}`TauCeti.exponentVector_injective` and {forward}`TauCeti.exponentVector_inj`: distinct
  exponents give distinct points.
-/

public section

namespace TauCeti

variable {σ : Type*}

/-- The point $`(\alpha_j)_j` of $`\sigma \to \mathbb{R}` given by an exponent $`\alpha` of type
{lean}`σ →₀ ℕ`. -/
noncomputable def exponentVector : (σ →₀ ℕ) →+ (σ → ℝ) :=
  (FunLike.coeAddMonoidHom (σ →₀ ℝ) σ (fun _ ↦ ℝ)).comp
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℝ))

@[simp]
theorem exponentVector_apply (α : σ →₀ ℕ) (j : σ) : exponentVector α j = α j := by
  simp [exponentVector]

theorem exponentVector_injective : Function.Injective (exponentVector (σ := σ)) :=
  fun α β h ↦ Finsupp.ext fun j ↦ by simpa using congr_fun h j

@[simp]
theorem exponentVector_inj {α β : σ →₀ ℕ} : exponentVector α = exponentVector β ↔ α = β :=
  exponentVector_injective.eq_iff

end TauCeti
