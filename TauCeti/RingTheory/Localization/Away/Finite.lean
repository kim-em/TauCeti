/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# When a localization away from an element is a finite module

Inverting a non-zero-divisor $`r` of a commutative ring $`R` gives a finite $`R`-module exactly when
$`r` is already a unit. In particular $`R[X] / (r X - 1)`, which is a finitely presented
$`R`-algebra, is not a finite $`R`-module as soon as $`r` is a non-zero-divisor that is not a unit:
for example $`\mathbb{Z}[1/2]` is not a finite $`\mathbb{Z}`-module.

## Main results

* {forward}`IsLocalization.Away.moduleFinite_iff_isUnit`: for a non-zero-divisor $`r`, a
  localization of $`R` away from $`r` is a finite $`R`-module if and only if $`r` is a unit.
* {forward}`AdjoinRoot.moduleFinite_C_mul_X_sub_one_iff`: the same for {name}`AdjoinRoot` of the
  polynomial $`C(r) \cdot X - 1`.

## References

* C. Xue, _Cohomology with integral coefficients of stacks of shtukas_, arXiv:2001.05805v2,
  Section 8.2 (quotients $`A / m^n` of a finitely generated $`O_E`-algebra $`A`; the quotient
  $`O_E[t] / (\lambda t - 1)` is the case $`r = \lambda` of the statements below).
-/

public section

open Polynomial

namespace IsLocalization.Away

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- *A localization away from a non-zero-divisor is finite only for a unit.* If {lean}`r` is a
non-zero-divisor of {lean}`R`, then a localization {lean}`S` of {lean}`R` away from {lean}`r` is a
finite {lean}`R`-module if and only if {lean}`r` is a unit of {lean}`R`. The direction
{lean}`IsUnit r → Module.Finite R S` does not use that {lean}`r` is a non-zero-divisor, and for
$`r = 0` in a nontrivial ring the other direction fails. -/
theorem moduleFinite_iff_isUnit (r : R) (hr : r ∈ nonZeroDivisors R) [IsLocalization.Away r S] :
    Module.Finite R S ↔ IsUnit r := by
  refine ⟨fun _ ↦ ?_, fun hu ↦ Module.Finite.equiv (IsLocalization.atUnit R S r hu).toLinearEquiv⟩
  -- The injective integral map `R → S` reflects units, and `r` is a unit in `S`.
  have := (algebraMap_isIntegral_iff.2 (inferInstance : Algebra.IsIntegral R S)).isLocalHom
    (IsLocalization.injective S (Submonoid.powers_le.2 hr))
  exact isUnit_of_map_unit (algebraMap R S) r (algebraMap_isUnit r)

end IsLocalization.Away

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- *Adjoining an inverse of a non-zero-divisor {lean}`r` gives a finite {lean}`R`-module only if
{lean}`r` is a unit.* The {lean}`R`-algebra {lean}`AdjoinRoot (C r * X - 1)` is finitely presented
in any case. -/
theorem moduleFinite_C_mul_X_sub_one_iff (r : R) (hr : r ∈ nonZeroDivisors R) :
    Module.Finite R (AdjoinRoot (C r * X - 1)) ↔ IsUnit r := by
  have := IsLocalization.adjoin_inv r
  exact IsLocalization.Away.moduleFinite_iff_isUnit r hr

end AdjoinRoot
