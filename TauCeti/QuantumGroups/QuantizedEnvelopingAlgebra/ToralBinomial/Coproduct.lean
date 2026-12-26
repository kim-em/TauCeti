/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The coproduct of toral binomials

For a parameter $`u` in a field $`K` with $`u^s \ne u^{-s}` for $`1 \le s \le m`, this file proves
the coproduct formula

$`\Delta\left(\left[{K_y; c \atop m}\right]_u\right) = \sum_{a+b=m} u^{cb} \left[{K_y; c \atop a}\right]_u K_y^b \otimes K_y^{-a} \left[{K_y; 0 \atop b}\right]_u`

in
$`\operatorname{QuantizedEnvelopingAlgebra}(D, q) \otimes_{K} \operatorname{QuantizedEnvelopingAlgebra}(D, q)`.
It is the $`q`-Vandermonde identity {name}`TauCeti.laurentEval_mul_toralBinomialPolynomial` of
{module}`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial.Polynomial`, transported to
$`U_q \otimes_{K} U_q` through $`K[T;T^{-1}] \otimes_{K} K[T;T^{-1}]`. When some $`u^s = u^{-s}`
with $`1 \le s \le m`, the binomial is zero and the formula need not hold.

For the generators of Lusztig's integral form, the full-lattice binomials ($`u = q = v`) and the
simple-coroot binomials ($`u = v_i`, $`y = d_ih_i`, $`c = 0`), the coefficients $`u^{cb}` are powers
of $`v` and both tensor factors of each summand are again generators times toral elements, which is
how {module -checked}`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Coproduct` uses
the formula.

## Main results

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_toralBinomial`: the coproduct of
  $`\left[{K_y; c \atop m}\right]_u`.

## References

* G. Lusztig, _Quantum groups at roots of 1_, Geom. Dedicata 35 (1990), 89--113, §§2.3, 3.1.
* G. Lusztig, _Introduction to Quantum Groups_, Progress in Math. 110, Birkhäuser, 1993, §1.3.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section Coproduct

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-- *Coproduct of toral binomials*: when $`u^s \ne u^{-s}` for $`1 \le s \le m`,
$`\Delta\left(\left[{K_y; c \atop m}\right]_u\right) = \sum_{a=0}^m u^{c(m-a)} \cdot \left(\left[{K_y; c \atop a}\right]_u K_y^{m-a} \otimes K_y^{-a} \left[{K_y; 0 \atop m-a}\right]_u\right)`.
-/
theorem comulAlgHom_toralBinomial {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (y : Y) (c : ℤ) :
    comulAlgHom D q (toralBinomial D q u y c m) =
      ∑ a ∈ range (m + 1), u ^ (c * (m - a : ℕ)) •
        ((toralBinomial D q u y c a * k D q ((m - a) • y)) ⊗ₜ[K]
          (k D q (-(a • y)) * toralBinomial D q u y 0 (m - a))) := by
  -- Evaluate in `K[T;T⁻¹] ⊗[K] K[T;T⁻¹]` at `T ⊗ T = (T ⊗ 1)(1 ⊗ T)`, then map `T` to `K_y`.
  let x : (K[T;T⁻¹] ⊗[K] K[T;T⁻¹])ˣ := laurentEvalEquiv.symm Algebra.TensorProduct.includeLeft
  let x' : (K[T;T⁻¹] ⊗[K] K[T;T⁻¹])ˣ := laurentEvalEquiv.symm Algebra.TensorProduct.includeRight
  let φ := Algebra.TensorProduct.map (laurentEval (R := K) (kUnitsHom D q (.ofAdd y)))
    (laurentEval (R := K) (kUnitsHom D q (.ofAdd y)))
  have hx (p : K[T;T⁻¹]) : laurentEval x p = p ⊗ₜ 1 := by
    rw [laurentEval_laurentEvalEquiv_symm, Algebra.TensorProduct.includeLeft_apply]
  have hx' (p : K[T;T⁻¹]) : laurentEval x' p = 1 ⊗ₜ p := by
    rw [laurentEval_laurentEvalEquiv_symm, Algebra.TensorProduct.includeRight_apply]
  have h₁ : φ x = k D q y ⊗ₜ 1 := by
    rw [laurentEvalEquiv_symm_apply, Algebra.TensorProduct.includeLeft_apply]
    simp [φ]
  have h₂ : φ ↑x'⁻¹ = 1 ⊗ₜ k D q (-y) := by
    rw [laurentEvalEquiv_symm_apply_inv, Algebra.TensorProduct.includeRight_apply]
    simp [φ]
  have hΔ : (comulAlgHom D q).comp (laurentEval (R := K) (kUnitsHom D q (.ofAdd y))) =
      φ.comp (laurentEval (x * x')) := by
    rw [comp_laurentEval, comp_laurentEval]
    congr 1
    ext
    simp [φ, x, x']
  rw [toralBinomial_def, ← AlgHom.comp_apply, hΔ, AlgHom.comp_apply,
    laurentEval_mul_toralBinomialPolynomial hm, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_smul, map_mul, map_pow, hx, hx', h₁, h₂]
  simp [φ, Algebra.TensorProduct.tmul_pow, toralBinomial_def]

end Coproduct

end QuantizedEnvelopingAlgebra

end TauCeti
