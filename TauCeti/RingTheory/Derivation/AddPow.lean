/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The additivity defect of $`b \mapsto b^{p - 1} \cdot D b`

Let $`p` be a prime and $`D` a derivation out of a commutative ring $`S`. The map
$`b \mapsto b^{p - 1} \cdot D b` is not additive, but its failure to be additive is itself a
derivative:

$`(b + c)^{p - 1} \cdot D (b + c) - b^{p - 1} \cdot D b - c^{p - 1} \cdot D c = D q`

for some $`q` in $`S`. Informally, $`q` is the divided binomial expansion
$`\frac{(b + c)^p - b^p - c^p}{p} = \sum_{0 < i < p} \frac{\binom{p}{i}}{p} \cdot b^i c^{p - i}`, an
integral polynomial in $`b` and $`c`. The proof produces $`q` as $`Q(b, c)` for the integral
polynomial $`Q` with
$`p Q = (X_0 + X_1)^p - X_0^p - X_1^p`, whose partial derivatives are
$`(X_0 + X_1)^{p - 1} - X_0^{p - 1}` and $`(X_0 + X_1)^{p - 1} - X_1^{p - 1}` because
$`\mathbb{Z}[X_0, X_1]` is a domain.

In characteristic $`p` this is the identity that makes the inverse Cartier operator
$`D b \mapsto [b^{p - 1} D b]` additive on de Rham cohomology.

## Main results

* {forward}`Derivation.exists_apply_eq_add_pow_sub_one_smul_sub`: the additivity defect of
  $`b \mapsto b^{p - 1} \cdot D b` is the derivative of an element.

## References

* P. Cartier, _Une nouvelle opération sur les formes différentielles_, C. R. Acad. Sci. Paris
  *244* (1957), 426–428.
* N. Katz, _Nilpotent connections and the monodromy theorem_, Publ. Math. IHÉS *39* (1970),
  §7.2.
-/

public section

open MvPolynomial

namespace Derivation

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
  [Module R M]

/-- The integral polynomial $`Q` with $`p Q = (X_0 + X_1)^p - X_0^p - X_1^p` has partial
derivatives $`(X_0 + X_1)^{p - 1} - X_i^{p - 1}`. -/
private theorem exists_pderiv_eq (p : ℕ) [hp : Fact p.Prime] :
    ∃ Q : MvPolynomial (Fin 2) ℤ, ∀ i, pderiv i Q = (X 0 + X 1) ^ (p - 1) - X i ^ (p - 1) := by
  have hdvd : C (p : ℤ) ∣ ((X 0 + X 1) ^ p - X 0 ^ p - X 1 ^ p : MvPolynomial (Fin 2) ℤ) := by
    rw [C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) _
      fun _ ↦ ZMod.intCast_zmod_eq_zero_iff_dvd _ _]
    simp only [map_sub, map_pow, map_add, map_X, add_pow_char, add_sub_cancel_left, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hC : (C (p : ℤ) : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
    C_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨Q, fun i ↦ mul_left_cancel₀ hC ?_⟩
  have h := congrArg (pderiv i) hQ
  rw [pderiv_C_mul] at h
  rw [← h]
  fin_cases i <;> simp [mul_sub]

/-- *The additivity defect of $`b \mapsto b^{p - 1} \cdot D b` is exact.* For a prime {lean}`p`, a
derivation {lean}`D` and elements {lean}`b`, {lean}`c`, the difference
{lean}`(b + c) ^ (p - 1) • D (b + c) - b ^ (p - 1) • D b - c ^ (p - 1) • D c` is the derivative of
some element of {lean}`S`. Informally, that element is the divided binomial expansion
$`((b + c)^p - b^p - c^p) / p`, read as an integral polynomial in {lean}`b` and {lean}`c`; the
statement asserts only existence. -/
theorem exists_apply_eq_add_pow_sub_one_smul_sub (p : ℕ) [Fact p.Prime] (D : Derivation R S M)
    (b c : S) : ∃ q : S, D q =
      (b + c) ^ (p - 1) • D (b + c) - b ^ (p - 1) • D b - c ^ (p - 1) • D c := by
  obtain ⟨Q, hQ⟩ := exists_pderiv_eq p
  refine ⟨aeval ![b, c] Q, ?_⟩
  rw [D.map_aeval_eq_sum, Fin.sum_univ_two, hQ, hQ]
  simp only [map_sub, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_smul, smul_add]
  abel

end Derivation
