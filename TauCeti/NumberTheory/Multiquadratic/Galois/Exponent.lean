/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois group of a multiquadratic field has exponent two

Over a field $`K` in which $`2 \ne 0`, a multiquadratic field $`M = K(\mathrm{root}_i : i)` (with
$`\mathrm{root}_i^2 = d_i \in K`) is Galois, and every automorphism sends each generator to
$`\pm \mathrm{root}_i`; applying such an automorphism twice restores every generator, so it is an
involution (the multiquadratic Galois module,
{name (full := TauCeti.Multiquadratic.aut_mul_self_eq_one)}`aut_mul_self_eq_one`). Together with the
commutativity of the group ({name (full := TauCeti.Multiquadratic.aut_commute)}`aut_commute`) this
says $`\operatorname{Gal}(M/K)` is an *elementary abelian $`2`-group*. This file records that
structural fact through the group *exponent*: the exponent of $`\operatorname{Gal}(M/K)` divides
$`2` unconditionally, and equals $`2` exactly when the extension is nontrivial — the case
square-class independence over a nonempty index type guarantees.

This is the easy "exponent-$`2`" half of the Galois structure. The full
$`\operatorname{Gal}(M/K) \simeq (\mathbb{Z}/2)^n` isomorphism is
{module}`TauCeti.NumberTheory.Multiquadratic.Galois.Group`; the exponent reading here is the coarse
invariant it refines — an exponent-$`2` abelian group is exactly an $`\mathbb{F}_2`-vector space.

## Main results

* {forward}`TauCeti.Multiquadratic.aut_exponent_dvd_two`: {name}`Monoid.exponent` of
  $`\operatorname{Gal}(M/K)` divides $`2`, no hypothesis beyond the radicand equations.
* {forward}`TauCeti.Multiquadratic.aut_exponent_eq_two_of_nontrivial`: a nontrivial
  $`\operatorname{Gal}(M/K)` has exponent exactly two.
* {forward}`TauCeti.Multiquadratic.aut_exponent_eq_two`: under those hypotheses,
  {name}`Monoid.exponent` of $`\operatorname{Gal}(M/K)` equals $`2`.

## Provenance

The involution and commutativity facts this packages are migrated from
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), the formalization of
L. Alpöge's disproof of the uniform-constant Erdős unit-distance conjecture, where the sign-change
automorphisms of one concrete multiquadratic field were analysed; here the exponent is read off for
an arbitrary such tower.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
  {d : ι → K} {root : ι → L}

/-- *The Galois group of a multiquadratic field has exponent dividing two.* -/
theorem aut_exponent_dvd_two (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i)) :
    Monoid.exponent (adjoin K (Set.range root) ≃ₐ[K] adjoin K (Set.range root)) ∣ 2 := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  exact fun σ => by simpa [pow_two] using aut_mul_self_eq_one hroot σ

/-- *A nontrivial multiquadratic Galois group has exponent exactly two.* -/
theorem aut_exponent_eq_two_of_nontrivial
    [Nontrivial (adjoin K (Set.range root) ≃ₐ[K] adjoin K (Set.range root))]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i)) :
    Monoid.exponent (adjoin K (Set.range root) ≃ₐ[K] adjoin K (Set.range root)) = 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (aut_exponent_dvd_two hroot) with h | h
  · rw [Monoid.exp_eq_one_iff] at h
    exact absurd h (not_subsingleton _)
  · exact h

/-- *The Galois group of a nonempty family of independent radicands has exponent exactly two.* -/
theorem aut_exponent_eq_two [Finite ι] [NeZero (2 : K)] [Nonempty ι]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    Monoid.exponent (adjoin K (Set.range root) ≃ₐ[K] adjoin K (Set.range root)) = 2 := by
  let := aut_nontrivial hroot hindep
  exact aut_exponent_eq_two_of_nontrivial hroot

end TauCeti.Multiquadratic
