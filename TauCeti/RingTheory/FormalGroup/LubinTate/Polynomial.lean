/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
public import TauCeti.RingTheory.FormalGroup.LubinTate.PrimitiveDivisionPolynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.RingTheory.Polynomial.Distinguished
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterates of Lubin–Tate polynomials

Let $`f` be a Lubin–Tate polynomial for $`\pi` and $`q` over a local ring $`O`
({name}`TauCeti.IsLubinTatePolynomial`): monic, with zero constant coefficient, linear coefficient
$`\pi` and reduction $`X^q`. Its $`m`-th iterate $`f^{\circ m}` is monic of degree $`q^m`, reduces
to $`X^{q^m}` and is distinguished at the maximal ideal. The roots of $`f^{\circ k}` are roots of
every higher iterate, and in particular every iterate vanishes at $`0`. The binomial $`X^q + \pi X`
is a Lubin–Tate polynomial when $`\pi` lies in the maximal ideal and $`q \ge 2`, and
$`(X + 1)^{p^k} - 1` is one for $`p^k` when the prime $`p` lies in the maximal ideal.

## Main results

* {forward}`TauCeti.isLubinTatePolynomial_uniformizerPolynomial`: $`X^q + \pi X` is a Lubin–Tate
  polynomial.
* {forward}`TauCeti.isLubinTatePolynomial_X_add_one_pow_sub_one`: $`(X + 1)^{p^k} - 1` is a
  Lubin–Tate polynomial for $`p^k` when the residue field has characteristic $`p`.
* {forward}`TauCeti.IsLubinTatePolynomial.isMonicOfDegree_iterate`: $`f^{\circ m}` is monic of
  degree $`q^m`.
* {forward}`TauCeti.IsLubinTatePolynomial.map_residue_iterate`: $`f^{\circ m}` reduces to
  $`X^{q^m}`.
* {forward}`TauCeti.IsLubinTatePolynomial.aeval_iterate_eq_zero_of_le`: a root of $`f^{\circ k}` is
  a root of $`f^{\circ n}` for $`k \le n`.
* {forward}`TauCeti.IsLubinTatePolynomial.isDistinguishedAt_iterate`: $`f^{\circ m}` is
  distinguished at the maximal ideal.

## References

* J. Lubin and J. Tate, _Formal complex multiplication in local fields_, Ann. of Math. 81
  (1965), 380–387, §1.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti

/-- The binomial $`X^q + \pi X` is a Lubin–Tate polynomial for {lean}`π` when {lean}`π` lies in the
maximal ideal and $`q \ge 2`. -/
theorem isLubinTatePolynomial_uniformizerPolynomial {O : Type*} [CommRing O] [IsLocalRing O]
    {π : O} (hπ : π ∈ maximalIdeal O) {q : ℕ} (hq : 2 ≤ q) :
    IsLubinTatePolynomial π q (LubinTate.uniformizerPolynomial π q) where
  monic := by
    simpa using (LubinTate.isMonicOfDegree_iterate_comp_uniformizerPolynomial π q 1 hq).monic
  isLubinTateSeries := by
    rw [LubinTate.coe_uniformizerPolynomial]
    exact isLubinTateSeries_C_mul_X_add_X_pow hπ hq

/-- For a prime {lean}`p` lying in the maximal ideal and every {lean}`k`, the polynomial
$`(X + 1)^{p^k} - 1` is a Lubin–Tate polynomial for $`p^k` and $`p^k`: its linear coefficient is
$`p^k`, and it reduces to $`X^{p^k}` because the residue field has characteristic {lean}`p`. For
$`k = 1` and $`O = \mathbb{Z}_p` this is $`(1 + X)^p - 1`, the multiplication-by-{lean}`p` series of
the multiplicative formal group. -/
theorem isLubinTatePolynomial_X_add_one_pow_sub_one {O : Type*} [CommRing O] [IsLocalRing O]
    {p : ℕ} (hp : p.Prime) (hpO : (p : O) ∈ maximalIdeal O) (k : ℕ) :
    IsLubinTatePolynomial ((p : O) ^ k) (p ^ k) ((X + 1) ^ p ^ k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rw [← map_natCast (residue O), (residue_eq_zero_iff _).2 hpO]
  have hX : (X + 1 : O[X]).Monic := by simpa using monic_X_add_C (1 : O)
  refine .of_coeff ((hX.pow _).sub_of_left ?_) ?_ ?_ ?_
  · rw [degree_one, ← natDegree_pos_iff_degree_pos, hX.natDegree_pow, ← C_1, natDegree_X_add_C]
    simpa using pow_pos hp.pos k
  · simp [coeff_X_add_one_pow]
  · simp [coeff_X_add_one_pow, Polynomial.coeff_one]
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X, Polynomial.map_one,
      add_pow_char_pow, one_pow, add_sub_cancel_right]

namespace IsLubinTatePolynomial

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {q : ℕ} {f : O[X]}
  {B : Type*} [CommRing B] [Algebra O B]

/-- The {lean}`m`-th iterate of a Lubin–Tate polynomial of degree {lean}`q` is monic of degree
$`q^m`. -/
theorem isMonicOfDegree_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).IsMonicOfDegree (q ^ m) :=
  IsMonicOfDegree.iterate_comp ⟨hf.natDegree_eq, hf.monic⟩ m

/-- The {lean}`m`-th iterate of a Lubin–Tate polynomial reduces to $`X^{q^m}`. -/
theorem map_residue_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).map (residue O) = X ^ q ^ m := by
  rw [map_iterate_comp, hf.map_residue, map_X, iterate_comp_X_pow]

/-- A root of an iterate of a Lubin–Tate polynomial is a root of every higher iterate. -/
theorem aeval_iterate_eq_zero_of_le (hf : IsLubinTatePolynomial π q f) {k n : ℕ} (hkn : k ≤ n)
    {t : B} (ht : aeval t (f.comp^[k] X) = 0) : aeval t (f.comp^[n] X) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [Function.iterate_add_apply, aeval_def, iterate_comp_eval₂, ← aeval_def, ht]
  exact Function.iterate_fixed (by simp [eval₂_at_zero, hf.coeff_zero]) j

/-- The iterates of a Lubin–Tate polynomial vanish at $`0`. -/
theorem aeval_zero_iterate (hf : IsLubinTatePolynomial π q f) (n : ℕ) :
    aeval (0 : B) (f.comp^[n] X) = 0 :=
  hf.aeval_iterate_eq_zero_of_le n.zero_le (aeval_X 0)

/-- A Lubin–Tate polynomial for a nonunit has degree at least $`2`. -/
theorem two_le (hπ : ¬IsUnit π) (hf : IsLubinTatePolynomial π q f) : 2 ≤ q := by
  have hq := hf.isLubinTateSeries.exponent_ne_zero
  by_contra h
  obtain rfl : q = 1 := by omega
  apply hπ
  rw [← hf.coeff_one, ← hf.natDegree_eq, coeff_natDegree, hf.monic.leadingCoeff]
  exact isUnit_one

/-- The iterates of a Lubin–Tate polynomial are distinguished at the maximal ideal. -/
theorem isDistinguishedAt_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    Polynomial.IsDistinguishedAt (f.comp^[m] X) (maximalIdeal O) :=
  ker_residue (R := O) ▸ isDistinguishedAt_ker_iff_monic_and_map_eq_X_pow.2
    ⟨(hf.isMonicOfDegree_iterate m).monic,
      by rw [hf.map_residue_iterate, (hf.isMonicOfDegree_iterate m).natDegree_eq]⟩

end IsLubinTatePolynomial

end TauCeti
