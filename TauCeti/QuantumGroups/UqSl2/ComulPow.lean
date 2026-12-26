/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.UqSl2.Hopf
import scripts.DocRoles

set_option doc.verso true

/-!
# Coproducts of powers of the root generators of $`U_q(sl_2)`

In $`\operatorname{UqSl2}(q) \otimes \operatorname{UqSl2}(q)`, the two summands of
$`\Delta E = E \otimes 1 + K \otimes E` satisfy
$`(K \otimes E) (E \otimes 1) = q^2 (E \otimes 1) (K \otimes E)`, and the two summands of
$`\Delta F = F \otimes K^{-1} + 1 \otimes F` satisfy
$`(F \otimes K^{-1}) (1 \otimes F) = q^2 (1 \otimes F) (F \otimes K^{-1})`. The $`q`-binomial
theorem therefore expands the coproducts of their powers, with the symmetric quantum binomial
coefficients $`\left[\begin{matrix} r \\ s \end{matrix}\right]_q`:

* $`\Delta(E^r) = \sum_{s=0}^{r} q^{s(r-s)} \left[\begin{matrix} r \\ s \end{matrix}\right]_q E^s K^{r-s} \otimes E^{r-s}`;
* $`\Delta(F^r) = \sum_{s=0}^{r} q^{s(r-s)} \left[\begin{matrix} r \\ s \end{matrix}\right]_q F^{r-s} \otimes F^s K^{-(r-s)}`.

These formulas give the action of $`E^r` and $`F^r` on tensor products of modules.

## Main results

* {forward}`TauCeti.UqSl2.comul_e_pow`: the coproduct of $`E^r`.
* {forward}`TauCeti.UqSl2.comul_f_pow`: the coproduct of $`F^r`.

## References

* C. Kassel, _Quantum Groups_, Graduate Texts in Mathematics 155, Section IV.2, for the
  $`q`-binomial formula.
* A. Virelizier, _Quantum groups_, Sections 2.3--2.4, for the coproduct conventions.
-/

public section

open scoped TensorProduct

open Algebra.TensorProduct

namespace TauCeti.UqSl2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The coproduct of a power of the raising generator:
$`\Delta(E^r) = \sum_{s=0}^{r} q^{s(r-s)} \left[\begin{matrix} r \\ s \end{matrix}\right]_q E^s K^{r-s} \otimes E^{r-s}`.
-/
theorem comul_e_pow (r : ℕ) :
    Coalgebra.comul (R := ℂ) (e q ^ r) = ∑ s ∈ Finset.range (r + 1),
      (q ^ (s * (r - s)) * quantumBinomial q r s) •
        ((e q ^ s * k q ^ (r - s)) ⊗ₜ[ℂ] (e q ^ (r - s))) := by
  rw [← comul_apply, map_pow, comul_apply, comul_e,
    add_pow_of_mul_eq_smul_mul (Fact.out : q ≠ 0)]
  · simp [tmul_pow, tmul_mul_tmul]
  · simp [tmul_mul_tmul, k_mul_e, TensorProduct.smul_tmul']

/-- The coproduct of a power of the lowering generator:
$`\Delta(F^r) = \sum_{s=0}^{r} q^{s(r-s)} \left[\begin{matrix} r \\ s \end{matrix}\right]_q F^{r-s} \otimes F^s K^{-(r-s)}`.
-/
theorem comul_f_pow (r : ℕ) :
    Coalgebra.comul (R := ℂ) (f q ^ r) = ∑ s ∈ Finset.range (r + 1),
      (q ^ (s * (r - s)) * quantumBinomial q r s) •
        ((f q ^ (r - s)) ⊗ₜ[ℂ] (f q ^ s * kInv q ^ (r - s))) := by
  rw [← comul_apply, map_pow, comul_apply, comul_f, add_comm,
    add_pow_of_mul_eq_smul_mul (Fact.out : q ≠ 0)]
  · simp [tmul_pow, tmul_mul_tmul]
  · simp [tmul_mul_tmul, kInv_mul_f, TensorProduct.tmul_smul]

end TauCeti.UqSl2
