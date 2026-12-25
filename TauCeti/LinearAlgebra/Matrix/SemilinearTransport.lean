/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear transport of matrix factorizations

This module transports a scaled matrix factorization across a pair of intertwined ring endomorphisms
$`\operatorname{mA}` of $`A` and $`\operatorname{mB}` of $`B`
($`\operatorname{mB} \circ f = f \circ \operatorname{mA}`), such as a Frobenius or Galois twist
({forward}`Matrix.mul_smul_mul_map_eq_smul_map_of_mul_eq`).

Mathematically, if $`U` factors $`Q` up to $`E^h` via $`U Z = f(E)^h \cdot f(Q)` (with $`f` applied
entrywise), and the endomorphism action transforms $`U` by $`f(\rho) \, \operatorname{mB}(U) = U F`
(maps applied entrywise) while changing $`\operatorname{mA}(E)` to $`E \cdot r` via
$`w \cdot f(\operatorname{mA}(E)) = f(E \cdot r)`, then the twisted frame
$`w^h \cdot (F \, \operatorname{mB}(Z))` factors the twisted matrix
$`r^h \cdot (\rho \, \operatorname{mA}(Q))` up to $`E^h`. This is applied in period-matrix and
semilinear frame constructions to transport integrality and divisibility of a matrix factorization
under Frobenius and Galois actions.

## Provenance

Adapted from the grh-lean project (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean][PeriodMatrixFrame]
(the source's lemma transporting a scaled matrix factorization).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixFrame]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean
-/

public section

namespace Matrix

/-- Semilinear transport of a scaled matrix factorization along intertwined endomorphisms {lean}`mA`
and {lean}`mB` ({lean}`mB ∘ f = f ∘ mA`): if {lean}`U` factors {lean}`Q` up to $`E^h`
({lean}`U * Z = f E ^ h • Q.map f`), {lean}`U` intertwines {lean}`ρ` and {lean}`F`
({lean}`ρ.map f * U.map mB = U * F`), and {lean}`w * f (mA E) = f (E * r)`, then the twisted frame
{lean}`w ^ h • (F * Z.map mB)` factors {lean}`r ^ h • (ρ * Q.map mA)` up to $`E^h`. -/
theorem mul_smul_mul_map_eq_smul_map_of_mul_eq {d A B : Type*} [Fintype d]
    [Semiring A] [CommSemiring B] (f : A →+* B) (mA : A →+* A) (mB : B →+* B)
    (hm : ∀ a : A, mB (f a) = f (mA a)) {U Z F : Matrix d d B} {Q ρ : Matrix d d A}
    {E r : A} {w : B} {h : ℕ} (hUZ : U * Z = f E ^ h • Q.map f)
    (hU : ρ.map f * U.map mB = U * F) (hE : w * f (mA E) = f (E * r)) :
    U * (w ^ h • (F * Z.map mB)) = f E ^ h • (r ^ h • (ρ * Q.map mA)).map f := by
  have hUZm : U.map mB * Z.map mB = (f E ^ h • Q.map f).map mB := by
    rw [← Matrix.map_mul (f := mB), hUZ]
  rw [mul_smul_comm, ← Matrix.mul_assoc, ← hU, Matrix.mul_assoc, hUZm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum,
    map_sum, map_pow, map_mul, hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc w ^ h * (f (ρ i k) * (f (mA E) ^ h * f (mA (Q k j))))
      = (w * f (mA E)) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [mul_pow]; ring
    _ = f (E * r) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [hE]
    _ = f E ^ h * (f r ^ h * (f (ρ i k) * f (mA (Q k j)))) := by rw [map_mul, mul_pow]; ring

end Matrix
