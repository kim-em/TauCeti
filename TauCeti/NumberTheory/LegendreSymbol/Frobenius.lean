/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Frobenius
import TauCeti.RingTheory.Ideal.LiesOver
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius acts on square roots by the Legendre symbol

Let $`S` be a commutative ring without zero divisors, $`Q` an ideal of $`S` lying over the rational
prime $`p \ne 2`, and $`\varphi` an arithmetic Frobenius at $`Q` ({name}`AlgHom.IsArithFrobAt`, so
$`\varphi(y) \equiv y^p \pmod{Q}` for all $`y`). If $`x \in S` is a square root of an integer $`d`
with $`p \nmid d`, then

$`\varphi(x) = \operatorname{legendreSym}(p, d) \cdot x`.

Indeed
$`\varphi(x) \equiv x^p = (x^2)^{(p-1)/2} \cdot x = d^{(p-1)/2} \cdot x \equiv (d/p) \cdot x \pmod{Q}`
by Euler's criterion, while $`(\varphi x)^2 = x^2` forces $`\varphi x = \pm x` on the nose; the two
signs are separated modulo $`Q` because $`2x \in Q` would force $`p \mid 2d`. This is the local
input for the Frobenius form of the multiquadratic splitting law: the Frobenius of
$`\mathbb{Q}(\sqrt{d}_1, \ldots, \sqrt{d}_n)` at $`p` acts on each generator by the sign $`(d_i/p)`.
{module -checked}`TauCeti.NumberTheory.NumberField.Frobenius` transports this computation to the
Galois group of a number field, and {module -checked}`TauCeti.NumberTheory.Multiquadratic.Frobenius`
applies it to the multiquadratic generators.

## Main results

* {forward}`AlgHom.IsArithFrobAt.apply_sqrt`:
  $`\varphi(x) = \operatorname{legendreSym}(p, d) \cdot x` for an arithmetic Frobenius
  $`\varphi`, a $`\mathbb{Z}`-algebra endomorphism of $`S`, at $`Q` and $`x^2 = d`.
* {forward}`IsArithFrobAt.smul_sqrt`: the same for a Frobenius element $`\sigma` of a monoid acting
  on $`S`.
-/

public section

open Ideal

namespace TauCeti

variable {S : Type*} [CommRing S] {p : ℕ} [Fact p.Prime] {d : ℤ}

variable {Q : Ideal S} {x : S}

/-- The *Frobenius congruence for a square root, refined by Euler's criterion*: for an arithmetic
Frobenius {lean}`φ : S →ₐ[ℤ] S` at {lean}`Q` lying over the odd rational prime {lean}`p`, if
$`x^2 = d` then
$`\varphi(x) \equiv \operatorname{legendreSym}(p, d) \cdot x(\operatorname{mod}(Q))`. Internal step
of {forward (full := AlgHom.IsArithFrobAt.apply_sqrt)}`apply_sqrt`. -/
private theorem _root_.AlgHom.IsArithFrobAt.sub_legendreSym_smul_mem {φ : S →ₐ[ℤ] S}
    (H : φ.IsArithFrobAt Q) [Q.LiesOver (span {(p : ℤ)})] (hodd : p ≠ 2)
    (hx : x ^ 2 = algebraMap ℤ S d) : φ x - legendreSym p d • x ∈ Q := by
  -- `p` is odd, so `p = 2·(p/2) + 1`; hence `x ^ p = (x²)^(p/2) · x = d^(p/2) · x`.
  have hp : p = 2 * (p / 2) + 1 := by
    have := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hodd); omega
  have hxp : x ^ p = algebraMap ℤ S (d ^ (p / 2)) * x := by
    conv_lhs => rw [hp]
    rw [pow_succ, pow_mul, hx, ← map_pow]
  -- Euler's criterion: `p ∣ d ^ (p / 2) - legendreSym p d`.
  have heuler : (p : ℤ) ∣ d ^ (p / 2) - legendreSym p d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (legendreSym.eq_pow p d).symm
  -- Scaling Euler by `x`: `d^(p/2) · x ≡ legendreSym p d • x (mod Q)`.
  have hstep : algebraMap ℤ S (d ^ (p / 2)) * x - legendreSym p d • x ∈ Q := by
    have hfactor : algebraMap ℤ S (d ^ (p / 2)) * x - legendreSym p d • x =
        algebraMap ℤ S (d ^ (p / 2) - legendreSym p d) * x := by
      simp only [map_sub, sub_mul, zsmul_eq_mul, eq_intCast]
    rw [hfactor]
    exact Q.mul_mem_right x ((algebraMap_mem_iff_dvd_of_liesOver Q _).mpr heuler)
  -- Combine with the base congruence `φ x ≡ x ^ p (mod Q)`.
  have hpow : φ x - x ^ p ∈ Q := by
    simpa only [Ideal.natCard_quotient_under_of_liesOver (n := p) Q] using H x
  have hsum := Q.add_mem hpow hstep
  rw [hxp] at hsum
  rwa [sub_add_sub_cancel] at hsum

/-- The two square roots of {lean}`d` are *distinct modulo {lean}`Q`*: if $`x^2 = d`, the prime
{lean}`p` is odd and $`p \nmid d`, and {lean}`Q` lies over $`(p)`, then $`x + x \notin Q`.
(Otherwise $`(x + x) \cdot x = 2d \in Q` would give $`p \mid 2d`, forcing $`p = 2` or $`p \mid d`.)
Internal step of {forward (full := AlgHom.IsArithFrobAt.apply_sqrt)}`apply_sqrt`. -/
private theorem add_self_notMem (hodd : p ≠ 2) (hd : ¬ (p : ℤ) ∣ d)
    [Q.LiesOver (span {(p : ℤ)})] (hx : x ^ 2 = algebraMap ℤ S d) : x + x ∉ Q := by
  intro hmem
  -- Multiplying by `x` gives `2d ∈ Q`, hence `p ∣ 2d` since `Q ∩ ℤ = (p)`.
  have h2d : algebraMap ℤ S (2 * d) ∈ Q := by
    simpa only [add_mul, ← sq, hx, map_mul, map_ofNat, two_mul, map_add] using
      Q.mul_mem_right x hmem
  rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_mul.mp
      ((algebraMap_mem_iff_dvd_of_liesOver Q _).mp h2d) with h2 | hdd
  · -- `p ∣ 2` forces `p = 2`, excluded.
    exact hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      (by exact_mod_cast h2))
  · exact hd hdd

/-- *An arithmetic Frobenius acts on square roots by the Legendre symbol.* Let {lean}`S` be a
commutative ring without zero divisors, {lean}`Q` an ideal of {lean}`S` over the odd rational prime
{lean}`p`, and {lean}`φ : S →ₐ[ℤ] S` an arithmetic Frobenius at {lean}`Q`. If $`x^2 = d` for an
integer {lean}`d` not divisible by {lean}`p`, then {lean}`φ x = legendreSym p d • x`: the Frobenius
fixes $`\sqrt{d}` when {lean}`d` is a quadratic residue mod {lean}`p` and negates it otherwise.
Primality of {lean}`Q` is not needed. -/
theorem _root_.AlgHom.IsArithFrobAt.apply_sqrt [NoZeroDivisors S] {φ : S →ₐ[ℤ] S}
    (H : φ.IsArithFrobAt Q)
    [Q.LiesOver (span {(p : ℤ)})] (hodd : p ≠ 2) (hd : ¬ (p : ℤ) ∣ d)
    (hx : x ^ 2 = algebraMap ℤ S d) :
    φ x = legendreSym p d • x := by
  -- `φ x ≡ legendreSym p d • x (mod Q)` by the Frobenius congruence refined via Euler.
  have hkey : φ x - legendreSym p d • x ∈ Q :=
    AlgHom.IsArithFrobAt.sub_legendreSym_smul_mem H hodd hx
  -- `(φ x)² = x²`, so as `S` has no zero divisors the value `φ x` is `x` or `-x` on the nose.
  have hpm : φ x = x ∨ φ x = -x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hx, AlgHom.commutes])
  -- The target `legendreSym p d • x` is likewise `x` or `-x`, since the symbol is `±1`.
  have hgoal : legendreSym p d • x = x ∨ legendreSym p d • x = -x :=
    (legendreSym.eq_one_or_neg_one p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])).imp
      (fun h ↦ by rw [h, one_smul]) (fun h ↦ by rw [h, neg_smul, one_smul])
  -- When both signs agree the goal is immediate; when they disagree `x + x ∈ Q`, excluded.
  have hsep : x + x ∉ Q := add_self_notMem hodd hd hx
  rcases hpm with hx' | hx' <;> rcases hgoal with hg | hg <;>
    simp_all [sub_eq_add_neg, ← neg_add, -neg_add_rev]

/-- *A Frobenius element acts on square roots by the Legendre symbol*, action form: if $`\sigma : M`
is an arithmetic Frobenius at an ideal {lean}`Q` over the odd prime {lean}`p` and $`x^2 = d` with
$`p \nmid d`, then {lean}`σ • x = legendreSym p d • x`. Only a monoid action is needed. -/
theorem _root_.IsArithFrobAt.smul_sqrt [NoZeroDivisors S] {M : Type*} [Monoid M]
    [MulSemiringAction M S] {σ : M} (H : _root_.IsArithFrobAt ℤ σ Q)
    [Q.LiesOver (span {(p : ℤ)})] (hodd : p ≠ 2) (hd : ¬ (p : ℤ) ∣ d)
    (hx : x ^ 2 = algebraMap ℤ S d) :
    σ • x = legendreSym p d • x := by
  simpa only [MulSemiringAction.toAlgHom_apply] using
    AlgHom.IsArithFrobAt.apply_sqrt H hodd hd hx

end TauCeti
