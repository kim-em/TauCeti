/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew derivations from triangular matrix representations

For an algebra endomorphism $`\sigma` of $`R`, a linear map $`\delta : R \to R` satisfies the skew
Leibniz rule $`\delta(ab) = \sigma(a)\delta(b) + \delta(a)b` exactly when
$`r \mapsto \begin{pmatrix} \sigma(r) & \delta(r) \\ 0 & r \end{pmatrix}` is multiplicative: the
upper-right entry of a product of two such matrices is $`\sigma a \delta b + \delta a b`.
Consequently the upper-right corner of any algebra map $`R \to \operatorname{Mat}_2(R)` whose
diagonal entries are $`\sigma r` and $`r` is a $`\sigma`-derivation.

This is the standard way to extend a skew derivation that is prescribed only on generators: the
matrix-valued algebra map is produced by a universal property, and checking its shape on
generators replaces checking the Leibniz rule on all of $`R`. Iterated Ore presentations, such as
the presentation of the quantized enveloping algebra of $`sl_2` by adjoining $`F` and then $`E` to
the Laurent polynomials in $`K`, construct their second skew derivation this way.

## Main definitions

* {forward}`TauCeti.SigmaDerivation.ofMatrix`: the $`\sigma`-derivation in the upper-right corner of
  an algebra map $`R \to \operatorname{Mat}_2(R)` over $`k` with diagonal entries $`\sigma r` and
  $`r`.
-/

public section

namespace TauCeti.SigmaDerivation

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- The upper-right corner of an algebra map $`\Phi : R \to \operatorname{Mat}_2(R)` whose diagonal
entries are $`\sigma r` and $`r` is a {lean}`σ`-derivation:
$`\Phi(r) = \begin{pmatrix} \sigma(r) & \delta(r) \\ * & r \end{pmatrix}` forces the skew Leibniz
rule $`\delta(ab) = \sigma(a)\delta(b) + \delta(a)b`. -/
def ofMatrix (Φ : R →ₐ[k] Matrix (Fin 2) (Fin 2) R) (h₀₀ : ∀ r, Φ r 0 0 = σ r)
    (h₁₁ : ∀ r, Φ r 1 1 = r) : SigmaDerivation σ where
  toLinearMap := Matrix.entryLinearMap k R 0 1 ∘ₗ Φ.toLinearMap
  leibniz' a b := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h₀₀, h₁₁]
  map_one' := by simp

/-- The value of {name}`ofMatrix` is the upper-right entry of the matrix. -/
@[simp]
theorem ofMatrix_apply (Φ : R →ₐ[k] Matrix (Fin 2) (Fin 2) R) (h₀₀ : ∀ r, Φ r 0 0 = σ r)
    (h₁₁ : ∀ r, Φ r 1 1 = r) (r : R) : ofMatrix Φ h₀₀ h₁₁ r = Φ r 0 1 := (rfl)

end TauCeti.SigmaDerivation
