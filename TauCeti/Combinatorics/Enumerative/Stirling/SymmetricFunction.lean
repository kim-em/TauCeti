/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import TauCeti.Combinatorics.Enumerative.Stirling.GeneratingFunction
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stirling numbers as symmetric functions of consecutive integers

The unsigned Stirling numbers of the first kind are the elementary symmetric polynomials of
$`0, 1, \ldots, n - 1`, and the Stirling numbers of the second kind are the complete homogeneous
symmetric polynomials of $`1, 2, \ldots, k`.

## Main results

* {forward}`TauCeti.stirlingFirst_eq_aeval_esymm`: $`[n, n - j] = e_j(0, 1, \ldots, n - 1)` for
  $`j \le n`.
* {forward}`Nat.stirlingSecond_add_eq_aeval_hsymm`: $`S(n + k, k) = h_n(1, 2, \ldots, k)`.

Both hold in every commutative semiring.

## Implementation notes

The first identity reads off the coefficients of the rising factorial
$`X (X + 1) \cdots (X + n - 1)` with Vieta's formula. The second compares two ordinary generating
functions: $`\sum_n S(n, k) X^n \cdot \prod_{j = 1}^k (1 - j X) = X^k`
({name}`Nat.mk_stirlingSecond_mul_prod`) and
$`\sum_n h_n(1, \ldots, k) X^n = \prod_{j = 1}^k \sum_n (j X)^n`
({name}`TauCeti.mk_aeval_hsymm_eq_prod_mk_pow`). This needs subtraction, so it is done in a
commutative ring first; the case of the integers gives the identity in $`\mathbb{N}`, and the
general case follows by casting.

## References

* R. P. Stanley, _Enumerative Combinatorics_, Volume 1, second edition, (1.29).
* L. Comtet, _Advanced Combinatorics_, Theorem 5.2D.
* Ch. A. Charalambides, _Enumerative Combinatorics_, Theorems 8.1 and 8.11.
-/

public section

namespace TauCeti

open Finset

/-- $`[n, n - j] = e_j(0, 1, \ldots, n - 1)` for $`j \le n` (Stanley, (1.29); Charalambides,
Theorem 8.1, (8.11)). -/
theorem stirlingFirst_eq_aeval_esymm {R : Type*} [CommSemiring R] {n j : ℕ} (hj : j ≤ n) :
    (Nat.stirlingFirst n (n - j) : R) =
      MvPolynomial.aeval (fun i : Fin n => ((i : ℕ) : R)) (MvPolynomial.esymm (Fin n) R j) := by
  have hcard : Multiset.card (univ : Finset (Fin n)).val = n := by simp
  have h := Multiset.prod_X_add_C_coeff' (univ : Finset (Fin n)).val
    (fun i : Fin n => ((i : ℕ) : R)) (k := n - j) (by rw [hcard]; exact Nat.sub_le n j)
  rw [hcard, Nat.sub_sub_self hj] at h
  have hasc : ascPochhammer R n = ∏ i ∈ range n, (Polynomial.X + Polynomial.C (i : R)) := by
    rw [ascPochhammer_eq_prod_range]
    simp
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← h, ← coeff_ascPochhammer (R := R),
    hasc, ← Fin.prod_univ_eq_prod_range, prod_eq_multiset_prod]

/-- $`S(n + k, k) = h_n(1, 2, \ldots, k)` in a commutative ring; see
{forward}`Nat.stirlingSecond_add_eq_aeval_hsymm` for commutative semirings. -/
private theorem stirlingSecond_add_eq_aeval_hsymm_of_commRing {S : Type*} [CommRing S] (n k : ℕ) :
    (Nat.stirlingSecond (n + k) k : S) =
      MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : S) + 1)
        (MvPolynomial.hsymm (Fin k) S n) := by
  have aux : ∀ G P H Y : PowerSeries S, G * P = Y → H * P = 1 → G = Y * H := by
    intro G P H Y h1 h2
    rw [← h1, mul_assoc, mul_comm P H, h2, mul_one]
  have hH : PowerSeries.mk (fun m => MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : S) + 1)
      (MvPolynomial.hsymm (Fin k) S m)) =
      ∏ i ∈ range k, PowerSeries.mk fun m => ((i : S) + 1) ^ m := by
    rw [mk_aeval_hsymm_eq_prod_mk_pow]
    exact Fin.prod_univ_eq_prod_range (fun i : ℕ => PowerSeries.mk fun m => ((i : S) + 1) ^ m) k
  -- Reindex `∏_{j = 1}^k (1 - j X)` over `range k`, to match the product of geometric series.
  have hP : ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries S) * PowerSeries.X) =
      ∏ i ∈ range k, (1 - PowerSeries.C ((i : S) + 1) * PowerSeries.X) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [add_comm]
  have h2 : PowerSeries.mk (fun m => MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : S) + 1)
      (MvPolynomial.hsymm (Fin k) S m)) *
      ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries S) * PowerSeries.X) = 1 := by
    rw [hH, hP]
    exact powerSeries_prod_mk_pow_mul_prod_one_sub_C_mul_X_eq_one (range k) fun i => (i : S) + 1
  have hc := congrArg (PowerSeries.coeff (n + k))
    (aux _ _ _ _ (Nat.mk_stirlingSecond_mul_prod (R := S) k) h2)
  rwa [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk] at hc

/-- Casting $`h_n(1, 2, \ldots, k)`, evaluated in $`\mathbb{N}`, into a commutative semiring
{lean}`T` gives $`h_n(1, 2, \ldots, k)` evaluated in {lean}`T`. -/
private theorem natCast_aeval_hsymm (T : Type*) [CommSemiring T] (n k : ℕ) :
    ((MvPolynomial.aeval (fun i : Fin k => (i : ℕ) + 1)
      (MvPolynomial.hsymm (Fin k) ℕ n) : ℕ) : T) =
      MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : T) + 1)
        (MvPolynomial.hsymm (Fin k) T n) := by
  simpa [MvPolynomial.map_hsymm] using
    MvPolynomial.map_aeval_eq_aeval_map (Nat.castRingHom T) (Nat.castRingHom T)
      (ext_nat _ _) (MvPolynomial.hsymm (Fin k) ℕ n) (fun i : Fin k => (i : ℕ) + 1)

/-- $`S(n + k, k) = h_n(1, 2, \ldots, k)` (Comtet, Theorem 5.2D, \[2e\]; Charalambides,
Theorem 8.11). -/
theorem _root_.Nat.stirlingSecond_add_eq_aeval_hsymm {R : Type*} [CommSemiring R] (n k : ℕ) :
    (Nat.stirlingSecond (n + k) k : R) =
      MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : R) + 1) (MvPolynomial.hsymm (Fin k) R n) := by
  have hN : Nat.stirlingSecond (n + k) k =
      MvPolynomial.aeval (fun i : Fin k => (i : ℕ) + 1) (MvPolynomial.hsymm (Fin k) ℕ n) := by
    have hZ := stirlingSecond_add_eq_aeval_hsymm_of_commRing (S := ℤ) n k
    rw [← natCast_aeval_hsymm ℤ n k] at hZ
    exact_mod_cast hZ
  rw [hN]
  exact natCast_aeval_hsymm R n k

end TauCeti
