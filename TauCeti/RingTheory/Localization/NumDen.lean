/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.NumDen
import scripts.DocRoles

set_option doc.verso true

/-!
# What the reduced denominator of a fraction measures

Over a unique factorization domain $`R` with fraction field $`K`, Mathlib's
{name}`IsFractionRing.num` and {name}`IsFractionRing.den` write $`x : K` as a fraction in lowest
terms. This file records what {forward_lean (ns := IsFractionRing)}`den` measures: it is exactly the
obstruction to $`x` being integral, in the sense that scaling $`x` by $`d : R` lands in the image of
$`R` *precisely* when $`\operatorname{den}(x)` divides $`d`.

## Main results

* {forward}`IsFractionRing.den_dvd_iff_isInteger_mul`:
  $`\operatorname{den}(x) \mid d \iff \operatorname{IsInteger}(R, d * x)`, with
  {name}`IsLocalization.IsInteger`.

The forward direction holds for any denominator; the converse is where being in _lowest terms_
matters, and it is the reason this is an {name}`Iff` rather than a one-way bound.

Mathlib's {name (full := IsFractionRing.isUnit_den_iff)}`isUnit_den_iff` is the case $`d = 1`:
$`\operatorname{den}(x)` is a unit exactly when $`x` itself is integral.

The statement is in the $`*`-form $`\operatorname{algebraMap}(R, K, d) * x` rather than the
$`\bullet`-form $`d \cdot x` that Mathlib's
{name (full := IsLocalization.isInteger_smul)}`isInteger_smul` uses. The two are equal
({name}`Algebra.smul_def`), and the choice follows the consumers: a denominator bound is applied
with $`d` a numeral, where $`\operatorname{IsInteger}(R, 4 * x)` needs no rewriting and the
$`\bullet`-form would need {name}`algebraMap_smul` at every call site.
-/

public section

namespace IsFractionRing

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- *The reduced denominator is exactly the obstruction to integrality*: $`d \cdot x` lies in the
image of {lean}`R` if and only if $`\operatorname{den}(x)` divides {lean}`d`. -/
theorem den_dvd_iff_isInteger_mul {x : K} {d : R} :
    (den R x : R) ∣ d ↔ IsLocalization.IsInteger R (algebraMap R K d * x) := by
  have hx : x * algebraMap R K (den R x) = algebraMap R K (num R x) :=
    num_mul_den_eq_num_iff_eq.2 rfl
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e * num R x, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · rw [he, map_mul, map_mul, ← hx]
    ring
  -- `d * x = s` clears to `d * num x = den x * s`; coprimality of `num x` and `den x` finishes.
  refine (num_den_reduced R x).symm.dvd_of_dvd_mul_right ⟨s, IsFractionRing.injective R K ?_⟩
  rw [map_mul, map_mul, ← hx, hs]
  ring

end IsFractionRing
