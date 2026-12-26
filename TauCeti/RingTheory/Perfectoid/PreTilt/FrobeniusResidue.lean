/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Perfectoid.PreTilt.Residue

import Mathlib.RingTheory.WittVector.Identities
import scripts.DocRoles

set_option doc.verso true

/-!
# Triviality of $`\varphi^n \circ f` on the Witt residue specialization

Let $`A` be a local ring in which the prime $`p` is not a unit, and let $`f`, a ring homomorphism
from $`A` to $`A`, be a ring endomorphism satisfying
$`a - f(a)^{p^n} \in \operatorname{maximalIdeal}(A)` for all $`a : A`. Then $`\varphi^n \circ f`
acts trivially on the ring homomorphism {name}`PreTilt.residue` (for $`A` and $`p`) from
$`\operatorname{PreTilt}(A, p)` to $`\operatorname{ResidueField}(A)`, and
$`\varphi^n \circ W(f^\flat)` acts trivially on the ring homomorphism from
$`W(\operatorname{PreTilt}(A, p))` to $`W(\operatorname{ResidueField}(A))`.

## Main results

* {forward}`PreTilt.residue_map_pow_prime_pow`, {forward}`PreTilt.residue_iterate_frobenius_map`:
  $`\varphi^n \circ f` acts trivially on {name}`PreTilt.residue` (for $`A` and $`p`).
* {forward}`WittVector.map_residue_iterate_frobenius_map`: $`\varphi^n \circ W(f^\flat)` acts
  trivially on $`W(A^\flat) \to W(\operatorname{ResidueField}(A))`.

## Provenance

Generalizes the local-ring step behind the source's Witt-residue lemma for Frobenius-compatible
endomorphisms in the source file src/Lib/PadicHodge/PeriodRings/Ainf.lean in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), working directly on zeroth coordinates of {name}`PreTilt` $`A` $`p`.

## References

* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994), §2.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal IsLocalRing

namespace PreTilt

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- If $`a - f(a)^{p^n} \in \operatorname{maximalIdeal}(A)` for all $`a : A`, then
{lean}`PreTilt.residue A p (PreTilt.map p f x) ^ p ^ n = PreTilt.residue A p x`. -/
theorem residue_map_pow_prime_pow {f : A →+* A} {n : ℕ}
    (hf : ∀ a : A, a - f a ^ p ^ n ∈ maximalIdeal A) (x : PreTilt A p) :
    PreTilt.residue A p (PreTilt.map p f x) ^ p ^ n = PreTilt.residue A p x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 x)
  have hga : Ideal.Quotient.mk (span {(p : A)}) (f a) =
      PreTilt.coeff 0 (PreTilt.map p f x) := by
    rw [PreTilt.coeff_map, ← ha, ModP.map_mk]
  rw [PreTilt.residue_eq_of_mk_eq_coeff_zero hga, PreTilt.residue_eq_of_mk_eq_coeff_zero ha]
  have hsub := (IsLocalRing.residue_eq_zero_iff _).mpr (hf a)
  rw [map_sub, map_pow, sub_eq_zero] at hsub
  exact hsub.symm

/-- If $`a - f(a)^{p^n} \in \operatorname{maximalIdeal}(A)` for all $`a : A`, then
$`\varphi^n \circ f` acts trivially on {lean}`PreTilt.residue A p`. -/
theorem residue_iterate_frobenius_map {f : A →+* A} {n : ℕ}
    (hf : ∀ a : A, a - f a ^ p ^ n ∈ maximalIdeal A) (x : PreTilt A p) :
    PreTilt.residue A p ((frobenius (PreTilt A p) p)^[n] (PreTilt.map p f x)) =
      PreTilt.residue A p x := by
  rw [iterate_frobenius, map_pow]
  exact residue_map_pow_prime_pow hf x

end PreTilt

namespace WittVector

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- If $`a - f(a)^{p^n} \in \operatorname{maximalIdeal}(A)` for all $`a : A`, then
$`\varphi^n \circ W(f^\flat)` acts trivially on the Witt residue specialization
$`W(A^\flat) \to W(\operatorname{ResidueField}(A))`. -/
theorem map_residue_iterate_frobenius_map {f : A →+* A} {n : ℕ}
    (hf : ∀ a : A, a - f a ^ p ^ n ∈ maximalIdeal A) (w : WittVector p (PreTilt A p)) :
    map (PreTilt.residue A p)
        ((WittVector.frobenius (p := p))^[n] (map (PreTilt.map p f) w)) =
      map (PreTilt.residue A p) w := by
  ext i
  simp only [map_coeff, WittVector.iterate_frobenius_coeff, map_pow]
  exact PreTilt.residue_map_pow_prime_pow hf (w.coeff i)

end WittVector
