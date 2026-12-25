/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of a symplectic similitude

Let $`\gamma \in \operatorname{GSp}(l \oplus l, R)` be a symplectic similitude with multiplier
$`c = c(\gamma)`, over a commutative ring $`R`, and write $`g = \operatorname{card} l` and
$`\chi(X) = \det (X - \gamma)`. Since $`c \gamma^{-1} = J \gamma^T J^{-1}`, the matrix
$`c \gamma^{-1}` has the same characteristic polynomial as $`\gamma`, so the eigenvalues of
$`\gamma` are stable under $`\lambda \mapsto c / \lambda`. Integrally, this is the
*$`c`-reciprocity*

```
c ^ g · X ^ (2 g) χ(1 / X) = χ(c X),
```

that is, $`c^g \cdot \det(1 - X \gamma) = \chi(c X)`, or coefficientwise
$`c^g \cdot \chi_{2 g - k} = c^k \cdot \chi_k`. It is the identity
{name}`Matrix.C_det_mul_charpolyRev_of_mul_eq_smul_one` for $`\gamma \cdot (c \gamma^{-1}) = c`,
with $`\det \gamma = c^g` ({name}`TauCeti.GSp.det_eq_multiplier_pow`). For $`c = 1` it is the
self-reciprocity of the characteristic polynomial of a symplectic matrix
({name (scope := "TauCeti.LinearAlgebra.Matrix.Charpoly.Symplectic")}`SymplecticGroup.reflect_charpolyRev`).

In genus two the reciprocity leaves two free coefficients: the characteristic polynomial of
$`\gamma \in \operatorname{GSp}_4(R)` is $`X^4 - t X^3 + b X^2 - c t X + c^2`, with $`t` the trace
of $`\gamma` and $`b` the coefficient of $`X^2`. This is the shape of the Frobenius polynomials
$`X^4 + a X^3 + b X^2 + p a X + p^2` of abelian surfaces over $`\mathbb{F}_p`, and over a finite
field it constrains the characteristic polynomials of the similitudes of a given multiplier.

## Main results

* {forward}`TauCeti.GSp.charpoly_multiplier_smul_inv`: $`\chi(c \gamma^{-1}) = \chi(\gamma)`.
* {forward}`TauCeti.GSp.C_multiplier_pow_mul_charpolyRev`:
  $`c^g \cdot \det(1 - X \gamma) = \chi(c X)`.
* {forward}`TauCeti.GSp.multiplier_pow_mul_coeff_charpoly`:
  $`c^g \cdot \chi_{2 g - k} = c^k \cdot \chi_k`.
* {forward}`TauCeti.GSp.charpoly_of_card_eq_two`: in genus two,
  $`\chi = X^4 - t X^3 + b X^2 - c t X + c^2`.
-/

public section

open Matrix Polynomial

namespace TauCeti

namespace GSp

variable {l R : Type*} [DecidableEq l] [Fintype l] [Nonempty l] [CommRing R]

/-- *The multiplier-scaled inverse of a similitude* has the same characteristic polynomial as the
similitude: $`\chi(c(\gamma) \gamma^{-1}) = \chi(\gamma)`, since
$`c(\gamma) \gamma^{-1} = J \gamma^T J^{-1}`. -/
theorem charpoly_multiplier_smul_inv (M : GSp l R) :
    ((multiplier l R M : R) •
        (((M⁻¹ : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)).charpoly =
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).charpoly := by
  set A := ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
  have h : (multiplier l R M : R) • (((M⁻¹ : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      (J l R * Aᵀ) * -J l R := by
    rw [coe_inv_eq_neg_smul_J_mul_transpose_mul_J]
    simp [smul_smul, A]
  rw [h, charpoly_mul_comm]
  simp [← Matrix.mul_assoc, J_squared, charpoly_transpose]

/-- *The $`c`-reciprocity of the characteristic polynomial of a similitude.* For a similitude
$`\gamma` of multiplier $`c` and genus $`g = \operatorname{card} l`,
$`c^g \cdot \det(1 - X \gamma) = \chi(c X)`; equivalently
$`c^g \cdot X^{2 g} \chi(1 / X) = \chi(c X)`. -/
theorem C_multiplier_pow_mul_charpolyRev (M : GSp l R) :
    C ((multiplier l R M : R) ^ Fintype.card l) *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).charpolyRev =
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).charpoly.comp
        (C (multiplier l R M : R) * X) := by
  have hmul : ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *
      ((multiplier l R M : R) • (((M⁻¹ : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)) =
        (multiplier l R M : R) • 1 := by
    rw [Matrix.mul_smul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
      Units.val_one]
  have h := C_det_mul_charpolyRev_of_mul_eq_smul_one hmul
  rw [det_eq_multiplier_pow, charpolyRev_eq_reflect, charpoly_multiplier_smul_inv,
    ← charpolyRev_eq_reflect] at h
  -- the sign `(-1) ^ (2 g)` is `1`
  simpa [Fintype.card_sum, ← two_mul, pow_mul] using h

/-- *The coefficients of the characteristic polynomial of a similitude* of multiplier $`c` and genus
$`g = \operatorname{card} l` satisfy $`c^g \cdot \chi_{2 g - k} = c^k \cdot \chi_k` for
$`k \le 2 g`. For $`k = 0` this says $`\chi(0) = c^g`, the determinant. -/
theorem multiplier_pow_mul_coeff_charpoly (M : GSp l R) {k : ℕ} (hk : k ≤ 2 * Fintype.card l) :
    (multiplier l R M : R) ^ Fintype.card l *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).charpoly.coeff (2 * Fintype.card l - k) =
      (multiplier l R M : R) ^ k *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).charpoly.coeff k := by
  have h := congrArg (fun p : R[X] ↦ p.coeff k) (C_multiplier_pow_mul_charpolyRev M)
  simp only [coeff_C_mul, comp_C_mul_X_coeff] at h
  rw [mul_comm (_ ^ k), ← h, charpolyRev_eq_reflect, coeff_reflect, Fintype.card_sum, ← two_mul,
    revAt_le hk]

/-- *The characteristic polynomial of a similitude in genus two.* If $`\operatorname{card} l = 2`, a
similitude $`\gamma` of multiplier $`c` and trace $`t` has characteristic polynomial
$`X^4 - t X^3 + b X^2 - c t X + c^2`, where $`b` is its coefficient of $`X^2`. -/
theorem charpoly_of_card_eq_two (hl : Fintype.card l = 2) (M : GSp l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).charpoly =
      X ^ 4 - C ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).trace * X ^ 3 +
        C (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).charpoly.coeff 2) * X ^ 2 -
        C ((multiplier l R M : R) * ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).trace) * X +
        C ((multiplier l R M : R) ^ 2) := by
  nontriviality R
  have h0 := multiplier_pow_mul_coeff_charpoly M (k := 0) (by omega)
  have h1 := multiplier_pow_mul_coeff_charpoly M (k := 1) (by omega)
  set A := ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
  set c := (multiplier l R M : R)
  have hcard : Fintype.card (l ⊕ l) = 4 := by rw [Fintype.card_sum, hl]
  have hdeg : A.charpoly.natDegree = 4 := by rw [charpoly_natDegree_eq_dim, hcard]
  have h4 : A.charpoly.coeff 4 = 1 := by
    simpa only [hdeg] using (charpoly_monic A).coeff_natDegree
  have h3 : A.charpoly.coeff 3 = -A.trace := by
    rw [trace_eq_neg_charpoly_coeff, hcard, neg_neg]
  rw [hl, h4, pow_zero, one_mul, mul_one] at h0
  -- `c ^ 2 χ₃ = c χ₁`, and `c` is a unit
  rw [hl, pow_one, sq, mul_assoc] at h1
  replace h1 := ((multiplier l R M).isUnit.mul_left_cancel h1).symm
  ext n
  rcases n with _ | _ | _ | _ | _ | n
  · simp [h0, -map_pow, coeff_C]
  · simp [h1, h3, -map_pow]
  · simp [-map_pow]
  · simp [h3, -map_pow]
  · simp [h4, -map_pow]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff_X_pow, -map_pow]

end GSp

end TauCeti
