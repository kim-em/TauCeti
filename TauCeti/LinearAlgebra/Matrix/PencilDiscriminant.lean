/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticDiscriminant
public import TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence
public import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant of a matrix pencil realised over almost every prime

Let $`q` and $`t` be integers. {name}`TauCeti.Matrix.eq_quadratic_form_of_det_det_one_sub` shows
that an integer realised, modulo all but finitely many primes $`\mathcal{l}`, as the determinant of
the pencil $`r \cdot M - s \cdot 1` of a $`2 \times 2` matrix $`M` with $`\det M = q` and
$`\det(1 - M) = q + 1 - t` is forced to equal $`q \cdot r^2 - t \cdot (r \cdot s) + s^2`. Fix a
non-unit $`p`. This file draws the conclusion that follows when such an integer, realised modulo all
but finitely many primes $`\mathcal{l}`, exists and is *non-negative* at every $`(r, s)` avoiding
$`p`:

$`t^2 \le 4 \cdot q`.

Equivalently {forward_lean}`discrim q (-t) 1 ≤ 0`, the binary quadratic form above having leading
coefficient $`q`, middle coefficient $`-t` and constant coefficient $`1`.

Nothing about elliptic curves appears here, and none is proved: the matrix data is a *hypothesis*
throughout. The intended instance is the $`q`-power Frobenius $`\pi` of a curve over a field of
characteristic $`p`, where the realising integer is the degree of the isogeny $`r \pi - s` —
manifestly non-negative — and $`M` is the matrix of $`\pi` on the $`\mathcal{l}`-torsion; the
conclusion is then the Hasse bound. Supplying that instance is the work of the Weil pairing and is
not done here. That work yields the matrix data at every prime $`\mathcal{l} \ne p`, and
{forward_lean}`Filter.eventually_cofinite_ne p` turns this into the cofinite hypothesis taken here.

Two forms of the hypothesis are given. The first asks for the three determinants directly. The
second asks instead for the *symplectic multipliers* $`A^T J A = d \cdot J` of the same three
matrices, which is what a pairing scaling by the degree supplies, and reads the determinants off
them with {name}`Matrix.transpose_mul_J_mul_eq_smul_iff`. Since {name}`Matrix.J` lives on
$`l \oplus l` for a singleton $`l` rather than on {lean}`Fin 2`, the second form quantifies over
matrices there and reindexes.

Neither statement constrains the sign of $`q`, and neither concludes anything about the value of the
form. A caller wanting the form itself to be non-negative — which needs $`0 < q`, and which is how
the source states its conclusion — composes with {name}`nonneg_of_discrim_le_zero`:

```
nonneg_of_discrim_le_zero hq (by simpa [discrim] using sq_le_four_mul_of_exists_nonneg_pencil_det …)
```

That is a one-line transport which would have to repeat the whole matrix-data interface to be
stated, so, as with the corresponding step in
{module}`TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence`, it is left to consumers rather than
exported as a corollary.

## Main results

* {forward}`TauCeti.Matrix.sq_le_four_mul_of_exists_nonneg_pencil_det`: from per-prime determinant
  data.
* {forward}`TauCeti.Matrix.sq_le_four_mul_of_exists_nonneg_symplectic_multiplier`: from per-prime
  symplectic multipliers.

## Provenance

Ported from the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, at
[dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838]), file
[HasseWeil/WeilPairing/Assembly.lean][Assembly], declarations the source's theorem deriving
non-negativity of the form from Frobenius determinant residuals, its two-sided variant (with
residuals indexed by both coordinates) and the source's theorem deriving non-negativity of the form
from pairing scaling, together with [frob_det_data_of_scaling][PairingDet-82] from
[HasseWeil/WeilPairing/PairingDet.lean][PairingDet].

Changes from the source. Its three theorems conclude $`0 \le q \cdot r^2 - t \cdot r \cdot s + s^2`
and so each assume $`0 < q`; the conclusion here is the discriminant bound $`t^2 \le 4 \cdot q` that
their proofs pass through, which needs no hypothesis on $`q` and from which the non-negativity of
the form is the displayed one-liner above. The first two differ only in their locus — the source's
residual hypothesis is indexed by $`p \nmid s` alone, the two-sided version by
$`p \nmid r \land p \nmid s` — and the first follows from the second by weakening a hypothesis,
$`(r, s, \_, h_s) \mapsto \operatorname{hres}(r, s, h_s)`, so only the second is carried;
{module}`TauCeti.Algebra.QuadraticDiscriminant` declined the same pair for the same reason. The
source threads a function $`\deg : \mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}` with
$`\forall r, s,\ 0 \le \deg(r, s)` through all three; the realising integer is quantified
existentially per $`(r, s)` here, since nothing needs the choices to cohere into a function. The
source's per-prime family excludes the single prime $`p`; here it is required only for all but
finitely many primes $`\mathcal{l}`, the finite exceptional set being allowed to depend on
$`(r, s)`, so $`p` enters only through the locus. Primality of $`p` is not assumed: the locus only
needs $`p` to be a non-unit, so $`p \ne 1` suffices. Finally, the source's auxiliary lemma producing
Frobenius determinant data from scaling is not reproduced: it is the conjunction of three
applications of {name}`Matrix.transpose_mul_J_mul_eq_smul_iff`, and is taken inline.

## References

* Silverman, _The Arithmetic of Elliptic Curves_, V.1.1 and V.1.2 — the Hasse bound, and the
  positivity of the degree form on a rank-two lattice that yields it.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[Assembly]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/Assembly.lean
[PairingDet]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/PairingDet.lean
[PairingDet-82]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/PairingDet.lean#L82
-/

public section

open Matrix

namespace TauCeti.Matrix

variable {p : ℕ} {q t : ℤ}

/-- *The discriminant bound from per-prime pencil determinants.* Suppose that at every $`(r, s)`
with $`p \nmid r` and $`p \nmid s` some non-negative integer is realised, modulo all but finitely
many primes $`\mathcal{l}`, as the determinant of the pencil $`r \cdot M - s \cdot 1` of a
$`2 \times 2` matrix $`M` over {forward_lean}`ZMod ℓ` with $`\det M = q` and
$`\det(1 - M) = q + 1 - t`. Then $`t^2 \le 4 \cdot q`.

No hypothesis on {lean}`q` is needed, and {lean}`p` need only be a non-unit. -/
theorem sq_le_four_mul_of_exists_nonneg_pencil_det (hp : p ≠ 1)
    (h : ∀ r s : ℤ, ¬ (p : ℤ) ∣ r → ¬ (p : ℤ) ∣ s → ∃ D : ℤ, 0 ≤ D ∧
      ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → ∃ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
        M.det = (q : ZMod ℓ) ∧ (1 - M).det = ((q + 1 - t : ℤ) : ZMod ℓ) ∧
        ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    t ^ 2 ≤ 4 * q := by
  have hu : ¬ IsUnit (p : ℤ) := by rw [Int.isUnit_iff]; omega
  have hd : discrim q (-t) 1 ≤ 0 := by
    refine Int.discrim_le_zero_of_nonneg_of_not_dvd_of_not_dvd hu fun r s hr hs => ?_
    obtain ⟨D, hD0, hD⟩ := h r s hr hs
    -- the realising integer *is* the form, so its non-negativity is the form's
    rw [eq_quadratic_form_of_det_det_one_sub hD] at hD0
    linarith
  simpa [discrim] using hd

variable {l : Type*} [DecidableEq l] [Fintype l] [Unique l]

/-- *The discriminant bound from per-prime symplectic multipliers.* The hypothesis of
{name}`sq_le_four_mul_of_exists_nonneg_pencil_det` with each determinant replaced by the symplectic
multiplier that forces it: $`A^T \cdot J \cdot A = d \cdot J` gives $`\det A = d` in rank two, by
{name}`Matrix.transpose_mul_J_mul_eq_smul_iff`.

This is the shape a pairing supplies. On the $`\mathcal{l}`-torsion of an elliptic curve the Weil
pairing $`e` satisfies $`e(A(S), A(T)) = e(S, T)^{\deg A}` for every isogeny $`A` separately — no
additivity in $`A`, which is what makes it available — and that scaling is exactly
$`A^T J A = (\deg A) \cdot J`. -/
theorem sq_le_four_mul_of_exists_nonneg_symplectic_multiplier (hp : p ≠ 1)
    (h : ∀ r s : ℤ, ¬ (p : ℤ) ∣ r → ¬ (p : ℤ) ∣ s → ∃ D : ℤ, 0 ≤ D ∧
      ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → ∃ M : Matrix (l ⊕ l) (l ⊕ l) (ZMod ℓ),
        Mᵀ * J l (ZMod ℓ) * M = (q : ZMod ℓ) • J l (ZMod ℓ) ∧
        (1 - M)ᵀ * J l (ZMod ℓ) * (1 - M) = ((q + 1 - t : ℤ) : ZMod ℓ) • J l (ZMod ℓ) ∧
        ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1)ᵀ * J l (ZMod ℓ)
            * ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1) = (D : ZMod ℓ) • J l (ZMod ℓ)) :
    t ^ 2 ≤ 4 * q := by
  -- `l ⊕ l` has two elements, so the data may be carried over to `Fin 2`; any equivalence serves.
  have e : Fin 2 ≃ l ⊕ l := (Fintype.equivFinOfCardEq (by simp)).symm
  refine sq_le_four_mul_of_exists_nonneg_pencil_det hp fun r s hr hs => ?_
  obtain ⟨D, hD0, hD⟩ := h r s hr hs
  refine ⟨D, hD0, hD.mono fun ℓ hM hℓ => ?_⟩
  obtain ⟨M, hdet, hone, hpencil⟩ := hM hℓ
  -- `Matrix.submatrix` commutes with `1`, `-` and `•`, so all three determinants survive.
  have hone' : (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) - M.submatrix e e = (1 - M).submatrix e e := by
    simp [submatrix_sub, Pi.sub_apply]
  have hpencil' : (r : ZMod ℓ) • M.submatrix e e - (s : ZMod ℓ) • (1 : Matrix (Fin 2) (Fin 2) _)
      = ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).submatrix e e := by
    simp [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply]
  refine ⟨M.submatrix e e, ?_, ?_, ?_⟩
  · rw [det_submatrix_equiv_self]
    exact transpose_mul_J_mul_eq_smul_iff.1 hdet
  · rw [hone', det_submatrix_equiv_self]
    exact transpose_mul_J_mul_eq_smul_iff.1 hone
  · rw [hpencil', det_submatrix_equiv_self]
    exact transpose_mul_J_mul_eq_smul_iff.1 hpencil

end TauCeti.Matrix
