/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Lagrange
import scripts.DocRoles

set_option doc.verso true

/-!
# Alternant quotients in the coefficients of a monic polynomial

For a commutative ring $`R_0` and an exponent tuple {forward_lean (ns := TauCeti)}`(l : Fin a → ℕ)`,
the *division-free alternant quotient in the coefficients of a monic polynomial*
$`\operatorname{monicAlternantQuotient}(R_0, l) \in \operatorname{MvPolynomial}(\operatorname{Fin}(a), R_0)`
is defined without division as the determinant of the $`a \times a` matrix whose $`(k, j)` entry is
the $`k`-th coefficient of $`X^{l(j)} \bmod_m \operatorname{freeMonic}(R_0, a)`.

For any commutative $`R_0`-algebra $`R` and any $`R_0`-algebra homomorphism $`\varphi` from
$`\operatorname{MvPolynomial}(\operatorname{Fin}(a), R_0)` to $`R` specializing
$`\operatorname{freeMonic}(R_0, a)` to $`\prod_i (X - C(r(i)))` (such as
$`\operatorname{mapEquivMonic}(R_0, R, a)^{-1}` applied to that monic polynomial), evaluating
$`\operatorname{monicAlternantQuotient}(R_0, l)` via $`\varphi` satisfies the division-free
bialternant formula ({forward}`TauCeti.map_monicAlternantQuotient_mul_det_vandermonde`):

$`\varphi(\operatorname{monicAlternantQuotient}(R_0, l)) \cdot \det(\operatorname{vandermonde}(r)) = \det(r(i)^{l(j)})`.

When $`l = \lambda + \delta` is strictly decreasing (with $`\delta` the staircase
$`(a - 1, \ldots, 0)`), $`\varphi(\operatorname{monicAlternantQuotient}(R_0, l))` is the Schur
polynomial $`s_\lambda(r)` up to the sign determined by Mathlib's {name}`Matrix.vandermonde`
ordering; for an arbitrary exponent tuple $`l`, it equals a Schur polynomial up to sign or vanishes
(when $`l` has a repeated entry).

Over a field $`K`, multiplying by Lagrange interpolation basis polynomials and summing over $`i`
yields the scaling identity
({forward}`TauCeti.sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient`): if $`\psi i`
specializes $`\operatorname{freeMonic}(R_0, a)` to the monic polynomial with $`r(i)` scaled by $`X`,
then

$`\sum_i \operatorname{aeval}(X \cdot C(r(i)), \operatorname{Lagrange.basis}(\operatorname{univ}, r, i)) \cdot \psi_i(\operatorname{monicAlternantQuotient}(R_0, l)) = C(\varphi(\operatorname{monicAlternantQuotient}(R_0, l))) \cdot \sum_j X^{l(j)}`.

## Main definitions and results

* {forward}`TauCeti.monicAlternantQuotient`, {forward}`TauCeti.monicAlternantQuotient_def`:
  division-free alternant quotient in the $`a` coefficients of $`\operatorname{freeMonic}(R_0, a)`,
  for an arbitrary exponent tuple {forward_lean (ns := TauCeti)}`(l : Fin a → ℕ)`.
* {forward}`TauCeti.map_monicAlternantQuotient_mul_det_vandermonde`: division-free bialternant
  formula over any commutative $`R_0`-algebra $`R`.
* {forward}`TauCeti.sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient`: Lagrange scaling
  identity in $`K[X]` for distinct roots {forward_lean (ns := TauCeti)}`(r : Fin a ↪ K)` over a
  field $`K`.

## Provenance

Adapted from the source's definition New.Variety.genericSchur, the source's lemma evaluating the
generic Schur quotient at root coefficients times the determinant, the source's lemma on sums of
evaluated Lagrange basis polynomials times powers of constants, and the source's lemma on
Lagrange-weighted sums of root-coefficient evaluations in
[src/Lib/General/Combinatorics.lean][Combinatorics] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Oxford University Press,
  1995, Chapter I, §3.

[Combinatorics]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Combinatorics.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Matrix Polynomial Finset Lagrange

namespace TauCeti

/-! ### Generic alternant quotients in monic coefficients and the bialternant formula -/

/-- For a commutative ring {lean}`R₀` and exponents {lean}`l : Fin a → ℕ`, the determinant of the
matrix of coefficients of the remainders $`X^{l(j)} \bmod_m \operatorname{freeMonic}(R_0, a)` in
degrees $`< a`.
-/
def monicAlternantQuotient (R₀ : Type*) [CommRing R₀] {a : ℕ} (l : Fin a → ℕ) :
    MvPolynomial (Fin a) R₀ :=
  (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val).det

/-- Definitional expansion of {lean}`monicAlternantQuotient R₀ l` as a determinant of remainder
coefficients. -/
theorem monicAlternantQuotient_def (R₀ : Type*) [CommRing R₀] {a : ℕ} (l : Fin a → ℕ) :
    monicAlternantQuotient R₀ l =
      (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val).det := (rfl)

/-- *Division-free bialternant formula in monic coefficients.* Over any commutative
{lean}`R₀`-algebra {lean}`R`, if {lean}`φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] R` maps
{lean}`Polynomial.freeMonic R₀ a` to {lean}`∏ i, (X - C (r i))`, then
{lean}`φ (monicAlternantQuotient R₀ l) * (vandermonde r).det` equals the generalized Vandermonde
determinant $`\det(r(i)^{l(j)})`. -/
theorem map_monicAlternantQuotient_mul_det_vandermonde {a : ℕ} {R₀ R : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R] (l : Fin a → ℕ) (r : Fin a → R)
    (φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] R)
    (hφ : (freeMonic R₀ a).map (φ : _ →+* R) = ∏ t : Fin a, (X - C (r t))) :
    φ (monicAlternantQuotient R₀ l) * (vandermonde r).det =
      (Matrix.of fun i j : Fin a ↦ r i ^ l j).det := by
  nontriviality R
  have : Nontrivial R₀ := (algebraMap R₀ R).domain_nontrivial
  have hrem (i j : Fin a) : (X ^ l j %ₘ freeMonic R₀ a).eval₂ (φ : _ →+* R) (r i) = r i ^ l j := by
    have hroot : (freeMonic R₀ a).eval₂ (φ : _ →+* R) (r i) = 0 := by
      rw [eval₂_eq_eval_map, hφ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval₂_modByMonic_eq_self_of_root hroot, eval₂_X_pow]
  have hmul : vandermonde r *
      φ.mapMatrix (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val) =
        Matrix.of fun i j : Fin a ↦ r i ^ l j := by
    ext i j
    rw [Matrix.of_apply, ← hrem i j, Matrix.mul_apply]
    have hdeg : (X ^ l j %ₘ freeMonic R₀ a).degree < a :=
      (degree_modByMonic_lt _ (monic_freeMonic R₀ a)).trans_eq (degree_freeMonic R₀ a)
    rw [eval₂_eq_sum, ← Polynomial.sum_fin (fun k c ↦ (φ : _ →+* R) c * r i ^ k) (by simp) hdeg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [vandermonde_apply, mul_comm]
  rw [monicAlternantQuotient_def, mul_comm, AlgHom.map_det, ← det_mul, hmul]

/-! ### Lagrange scaling identity -/

/-- *Lagrange scaling identity for alternant quotients.* For distinct elements {lean}`r : Fin a ↪ K`
of a field {lean}`K` (an {lean}`R₀`-algebra) and exponents {lean}`l : Fin a → ℕ`, if {lean}`φ`
specializes {lean}`Polynomial.freeMonic R₀ a` to {lean}`∏ i, (X - C (r i))` and each $`\psi i`
specializes it to the monic polynomial with $`r(i)` scaled by {name}`X` in $`K[X]`, then summing
$`\psi(i, \operatorname{monicAlternantQuotient}(R_0, l))` against the Lagrange basis polynomials
evaluated at $`X \cdot C(r(i))` multiplies {lean}`C (φ (monicAlternantQuotient R₀ l))` by
$`\sum_j X^{l(j)}`. -/
theorem sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient {a : ℕ} {R₀ K : Type*}
    [CommRing R₀] [Field K] [Algebra R₀ K] (l : Fin a → ℕ) (r : Fin a ↪ K)
    (φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] K)
    (hφ : (freeMonic R₀ a).map (φ : _ →+* K) = ∏ t : Fin a, (X - C (r t)))
    (ψ : Fin a → (MvPolynomial (Fin a) R₀ →ₐ[R₀] K[X]))
    (hψ : ∀ i : Fin a, (freeMonic R₀ a).map (ψ i : _ →+* K[X]) =
      ∏ k : Fin a, (X - C ((if k = i then X else 1) * C (r k)))) :
    ∑ i : Fin a, aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) *
        ψ i (monicAlternantQuotient R₀ l) =
      C (φ (monicAlternantQuotient R₀ l)) * ∑ j : Fin a, X ^ l j := by
  refine mul_right_cancel₀ (b := (vandermonde (C ∘ r)).det)
    (det_vandermonde_ne_zero_iff.2 (C_injective.comp r.injective)) ?_
  have hschur : C (φ (monicAlternantQuotient R₀ l)) * (vandermonde (C ∘ r)).det =
      (Matrix.of fun k j : Fin a ↦ C (r k) ^ l j).det := by
    let φC : MvPolynomial (Fin a) R₀ →ₐ[R₀] K[X] :=
      (Polynomial.CAlgHom (R := R₀) (A := K)).comp φ
    have hφC : (freeMonic R₀ a).map (φC : _ →+* K[X]) = ∏ t : Fin a, (X - C (C (r t))) := by
      have hcomp : (φC : MvPolynomial (Fin a) R₀ →+* K[X]) =
          Polynomial.C.comp (φ : MvPolynomial (Fin a) R₀ →+* K) :=
        RingHom.ext fun x ↦ by simp [φC, Polynomial.CAlgHom_apply]
      rw [hcomp, ← Polynomial.map_map, hφ, Polynomial.map_prod]
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact map_monicAlternantQuotient_mul_det_vandermonde l (C ∘ r) φC hφC
  have hreplace (i : Fin a) :
      aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) * (vandermonde (C ∘ r)).det =
        (vandermonde fun k ↦ (if k = i then X else 1) * C (r k)).det := by
    rw [← smul_eq_mul, ← det_updateRow_sum _ i fun k ↦
      aeval (X * C (r i)) (Lagrange.basis Finset.univ r k)]
    congr 1
    ext k j : 1
    by_cases hk : k = i
    · subst hk
      have hlag := Lagrange.sum_aeval_basis_mul_algebraMap_pow (A := K[X]) (s := Finset.univ)
        r.injective.injOn (C (r k) * X) (j := j) (by simp)
      simp only [Polynomial.algebraMap_eq] at hlag
      simpa [vandermonde_apply, Finset.sum_apply] using hlag
    · simp [hk, vandermonde_apply]
  have hleft (i : Fin a) : aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) *
      ψ i (monicAlternantQuotient R₀ l) * (vandermonde (C ∘ r)).det =
      (Matrix.of fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j).det := by
    rw [mul_right_comm, hreplace i, mul_comm,
      map_monicAlternantQuotient_mul_det_vandermonde l _ (ψ i) (hψ i)]
  rw [Finset.sum_mul, mul_right_comm, hschur, Finset.sum_congr rfl fun i _ ↦ hleft i]
  set A : Matrix (Fin a) (Fin a) K[X] := Matrix.of fun k j ↦ C (r k) ^ l j
  have hrow (i : Fin a) :
      Matrix.of (fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j) =
        A.updateRow i fun j ↦ X ^ l j * A i j := by
    ext k j : 1
    by_cases hk : k = i
    · subst hk; simp [A, mul_pow]; ring
    · simp [A, hk]
  simp_rw [hrow]
  rw [Matrix.sum_det_updateRow_mul_row, mul_comm]

end TauCeti

end
