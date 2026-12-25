/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Slashing by the main involution

The classical adjoint theory of the Hecke operators is written with the *main involution*
$`\alpha^{\iota} = (\det \alpha) \cdot \alpha^{-1}` rather than with $`\alpha^{-1}`, because
$`\alpha \mapsto \alpha^{\iota}` preserves the integral matrices and so acts on the Hecke cosets,
which $`\alpha \mapsto \alpha^{-1}` does not. This file records what the weight-$`k` slash does to
it. On $`\operatorname{GL}(2, R)` the main involution is {name}`Matrix.adjugate`, so
{name}`Matrix.GeneralLinearGroup.adjugate` is the map in question:

```
f ∣[k] α^ι = (det α) ^ (k - 2) • (f ∣[k] α⁻¹).
```

The proof reduces to the scalar case $`f \mid[k] (u \cdot I) = u^{k - 2} \cdot f`, which is
{name}`ModularForm.slash_scalar` from {module}`TauCeti.NumberTheory.ModularForms.Basic`. No
determinant sign condition is needed: the scalar $`(\det \alpha)^{k - 2}` is real, so the
conjugation $`\sigma` that the slash applies on the negative-determinant branch fixes it.

## Main results

* {forward}`ModularForm.slash_adjugate`: the slash by the main involution, in terms of the slash by
  the inverse.

The factorization $`\alpha^{\iota} = (\det \alpha \cdot I) \cdot \alpha^{-1}` it uses is
{name}`Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv`, in the file Adjugate.lean beside
{name}`Matrix.GeneralLinearGroup.adjugate`.
-/

public section

namespace ModularForm

open UpperHalfPlane Matrix

/-- *The slash by the main involution.*
$`f \mid[k] \alpha^{\iota} = (\det \alpha)^{k - 2} \cdot (f \mid[k] \alpha^{-1})`: the involution
and the inverse differ by the scalar $`\det \alpha`, which slashes by {name}`slash_scalar`.

This is the bridge between the two ways of writing the adjoint theory — the change-of-variables
form, which produces $`\alpha^{-1}` and a determinant factor, and the classical form, which uses
$`\alpha^{\iota}` and carries no factor because the involution has absorbed it.

Adapted from AINTLIB (github.com/CBirkbeck/AINTLIB @ [6d87d596a537][AINTLIB-6d87d59], Apache-2.0),
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean][AdjointTheory], whose
the source's Petersson adjoint declaration peterssonAdj (:322) is this involution.

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
[AdjointTheory]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean
-/
@[simp]
theorem slash_adjugate (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    f ∣[k] g.adjugate =
      (((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) ^ (k - 2) • (f ∣[k] g⁻¹) := by
  rw [Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv, SlashAction.slash_mul,
    slash_scalar,
    Matrix.GeneralLinearGroup.val_det_apply, ← Complex.ofReal_zpow, smul_slash, σ_ofReal,
    Complex.ofReal_zpow]

end ModularForm
