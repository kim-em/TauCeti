/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating matrix polynomials along a continuous family of row substitutions

Let $`z : C(X, \Phi \to \operatorname{Matrix}(\operatorname{Fin}(N), \operatorname{Fin}(N), k))` be
continuous and
$`y : \Phi \to \operatorname{Matrix}(\operatorname{Fin}(N), \operatorname{Fin}(n), k)` fixed.
Evaluating a polynomial in the variables $`x_{\tau,a,s}` at $`z(\gamma, \tau) \cdot y(\tau)` gives a
continuous function of $`\gamma`; this is a $`k`-algebra map from the polynomial ring to $`C(X, k)`.

## Main definitions

* {forward}`ContinuousMap.evalMulLeft`: the algebra map
  $`F \mapsto (\gamma \mapsto F(z(\gamma) \cdot y))`.

## Main results

* {forward}`ContinuousMap.evalMulLeft_X`: the value on a variable.
* {forward}`ContinuousMap.evalMulLeft_apply`: the value at $`\gamma` is that of the row substitution
  by $`z \gamma` ({name}`Matrix.prodMvPolynomialMulLeft`) at $`y`.

## References

Adapted from the evaluation map in the proof of the source's lemma that the Weyl
representation's coefficients lie in a uniform closure, in
[src/Lib/GaloisRep/WeightCongruence.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GaloisRep/WeightCongruence.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace ContinuousMap

variable {X k Φ : Type*} [TopologicalSpace X] {N n : ℕ}
  [CommSemiring k] [TopologicalSpace k] [IsTopologicalSemiring k]

/-- Evaluation at $`z(\gamma) \cdot y`: the {lean}`k`-algebra map sending a polynomial $`F` in the
variables $`x_{\tau,a,s}` to the continuous function $`\gamma \mapsto F(z(\gamma) \cdot y)`, where
the variable $`x_{\tau,a,s}` takes the value $`(z(\gamma, \tau) \cdot y(\tau))(a, s)`. -/
noncomputable def evalMulLeft (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) :
    MvPolynomial (Σ _ : Φ, Fin N × Fin n) k →ₐ[k] C(X, k) :=
  MvPolynomial.aeval fun p ↦ ⟨fun γ ↦ (z γ p.1 * y p.1) p.2.1 p.2.2,
    ((((continuous_apply p.1).comp z.continuous).matrix_mul continuous_const).matrix_elem _ _)⟩

/-- The value of {lean}`z.evalMulLeft y` on a variable. -/
@[simp]
theorem evalMulLeft_X (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (p : Σ _ : Φ, Fin N × Fin n) (γ : X) :
    z.evalMulLeft y (MvPolynomial.X p) γ = (z γ p.1 * y p.1) p.2.1 p.2.2 := by
  rw [evalMulLeft, MvPolynomial.aeval_X, coe_mk]

/-- The value of {lean}`z.evalMulLeft y F` at {lean}`γ` is the value at {lean}`y` of the row
substitution of {lean}`F` by the family of matrices {lean}`z γ`. -/
theorem evalMulLeft_apply (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (F : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k) (γ : X) :
    z.evalMulLeft y F γ =
      MvPolynomial.eval (fun p ↦ y p.1 p.2.1 p.2.2) (prodMvPolynomialMulLeft (z γ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [evalMulLeft]
  | add F G hF hG => simp [hF, hG]
  | mul_X F p hF => simp [hF, Matrix.mul_apply]

end ContinuousMap
