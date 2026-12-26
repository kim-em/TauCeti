/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius images of distinguished Witt vectors

Let $`S` be a commutative ring of prime characteristic $`p` and $`\xi \in W(S)` a distinguished Witt
vector. Along any ring homomorphism $`f \colon W(S) \to R` into a ring $`R` with $`p` in
{name}`Ring.jacobson` $`R` and $`(p : R) \mid f \xi` (for example $`A_{\inf} \to A_{\max}`, where
$`p`-adic completeness puts $`p` in the Jacobson radical), the Frobenius image $`f(\varphi(\xi))` is
$`p` times a unit of $`R`.

Writing $`\xi = [\xi_0] + V y` with $`y` equal to {name}`WittVector.shift` applied to $`\xi` and
$`1` (a unit of $`W(S)` since $`y_0 = \xi_1` is a unit), we have $`\varphi \xi = [\xi_0]^p + p y`
and $`V(y)^p = p^{p - 1} V(y^p)`. From $`p \mid f \xi` we get
$`f([\xi_0])^p \equiv (-f(V y))^p \pmod{p^2}` by {name}`dvd_sub_pow_of_dvd_sub`. For $`p \ge 3` this
gives $`p^2 \mid f [\xi_0]^p`, while for $`p = 2` it yields $`2 (2 c + f (V(y^2) + y))` with
$`V(y^2) + y` still a unit; in either case $`f(\varphi(\xi)) = p (p c + v)` for a unit $`v`, and
$`p c` in {name}`Ring.jacobson` $`R` makes $`p c + v` a unit.

## Main results

* {forward}`WittVector.IsDistinguished.associated_natCast_map_frobenius`: $`f(\varphi(\xi))` is $`p`
  times a unit of any ring $`R` with $`(p : R)` in {name}`Ring.jacobson` $`R` and
  $`(p : R) \mid f \xi`.
* {forward}`WittVector.IsDistinguished.isUnit_map_frobenius`: $`g(f(\varphi(\xi)))` is a unit
  whenever $`p` is a unit in the target ring.

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), 485–571.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings]
  (the source's lemma that the Frobenius image of $`\xi` is associated to $`p`).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]

/-- *Frobenius of a distinguished element is {lean}`p` times a unit.* If $`\xi \in W(S)` is
distinguished and $`f` (a ring homomorphism from $`W(S)` to $`R`) maps into a ring {lean}`R` with
{lean}`(p : R) ∈ Ring.jacobson R` and {lean}`(p : R) ∣ f ξ`, then $`f(\varphi(\xi))` is associated
to $`(p : R)`. -/
theorem IsDistinguished.associated_natCast_map_frobenius {R : Type*} [CommRing R]
    (f : WittVector p S →+* R) (hpJ : (p : R) ∈ Ring.jacobson R)
    {ξ : WittVector p S} (hξ : ξ.IsDistinguished) (hdvd : (p : R) ∣ f ξ) :
    Associated (p : R) (f (frobenius ξ)) := by
  have hp : p.Prime := Fact.out
  set y : WittVector p S := ξ.shift 1
  have hξ_eq : ξ = teichmuller p (ξ.coeff 0) + verschiebung y :=
    eq_teichmuller_add_verschiebung_shift ξ
  have hφ : f (frobenius ξ) = f (teichmuller p (ξ.coeff 0)) ^ p + (p : R) * f y := by
    conv_lhs => rw [hξ_eq]
    simp only [map_add, map_mul, map_natCast, map_pow, frobenius_teichmuller,
      frobenius_verschiebung]; ring
  have hsub : (p : R) ∣ f (teichmuller p (ξ.coeff 0)) - -f (verschiebung y) := by
    simpa only [sub_neg_eq_add, ← map_add, ← hξ_eq] using hdvd
  obtain ⟨c, hc⟩ : (p : R) ^ 2 ∣ f (teichmuller p (ξ.coeff 0)) ^ p - (-f (verschiebung y)) ^ p := by
    simpa only [pow_one] using dvd_sub_pow_of_dvd_sub hsub 1
  have hVp : f (verschiebung y) ^ p = (p : R) ^ (p - 1) * f (verschiebung (y ^ p)) := by
    simpa only [Nat.sub_add_cancel hp.one_le, map_pow, map_mul, map_natCast] using
      congrArg f (verschiebung_pow_succ y (p - 1))
  suffices ∃ (r v : R), IsUnit v ∧ f (frobenius ξ) = (p : R) * ((p : R) * r + v) by
    obtain ⟨r, v, hv, heq⟩ := this
    have huv : IsUnit ((p : R) * r + v) := by
      rw [add_comm]
      exact (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right r _ hpJ)).mpr hv
    exact ⟨huv.unit, by rw [IsUnit.unit_spec, heq]⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hvy : IsUnit (verschiebung (y ^ 2) + y) := by
      rw [isUnit_iff_isUnit_coeff_zero, add_coeff_zero, verschiebung_coeff_zero, zero_add]
      exact isUnit_iff_isUnit_coeff_zero.mp hξ.isUnit_shift_one
    refine ⟨c, f (verschiebung (y ^ 2) + y), hvy.map f, ?_⟩
    rw [hφ, sub_eq_iff_eq_add.mp hc, neg_sq, hVp, map_add]
    ring
  · obtain ⟨d, hd⟩ : (p : R) ^ 2 ∣ (-f (verschiebung y)) ^ p := by
      rw [neg_pow, hVp]
      exact Dvd.dvd.mul_left
        (dvd_mul_of_dvd_left (pow_dvd_pow (p : R) (by have := hp.two_le; omega)) _) _
    refine ⟨c + d, f y, hξ.isUnit_shift_one.map f, ?_⟩
    rw [hφ, sub_eq_iff_eq_add.mp hc, hd]
    ring

/-- If $`\xi \in W(S)` is distinguished, $`f` (a ring homomorphism from $`W(S)` to $`R`) maps into a
ring with {lean}`(p : R) ∈ Ring.jacobson R` and {lean}`(p : R) ∣ f ξ`, and {lean}`g : R →+* B` sends
{lean}`p` to a unit, then $`g(f(\varphi(\xi)))` is a unit of {lean}`B`. -/
theorem IsDistinguished.isUnit_map_frobenius {R B : Type*} [CommRing R] [CommRing B]
    (f : WittVector p S →+* R) (g : R →+* B) (hpJ : (p : R) ∈ Ring.jacobson R)
    {ξ : WittVector p S} (hξ : ξ.IsDistinguished) (hdvd : (p : R) ∣ f ξ)
    (hp : IsUnit (p : B)) : IsUnit (g (f (frobenius ξ))) := by
  have hassoc := (hξ.associated_natCast_map_frobenius f hpJ hdvd).map g
  rw [map_natCast] at hassoc
  exact hassoc.isUnit_iff.mp hp

end WittVector
