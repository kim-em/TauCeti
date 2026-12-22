/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Star.RootQuotient
import TauCeti.Algebra.Polynomial.Star
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic-polynomial divisibility for matrix root quotients

For a square matrix $`\gamma` over a commutative star ring $`R` satisfying $`\gamma \gamma^{H} = 1`
and admitting a polynomial left inverse $`\operatorname{aeval}(\gamma, v) \gamma = 1`, if $`\gamma`
is a root quotient of $`N` at $`\gamma`, then the polynomial
$`X \cdot \operatorname{comp}(\operatorname{map}(\operatorname{starRingEnd}(R), N), v) - N` vanishes
at $`\gamma`, so $`\operatorname{charpoly}(\gamma)` divides its {name}`Fintype.card` of $`n`-th
power.

## Main results

* {forward}`Polynomial.IsRootQuotient.charpoly_dvd_pow`: if a square matrix $`\gamma` satisfies
  $`\gamma \gamma^{H} = 1`, $`\operatorname{aeval}(\gamma, v) \gamma = 1`, and
  $`\operatorname{IsRootQuotient}(N, \gamma, \gamma)`, then $`\operatorname{charpoly}(\gamma)`
  divides
  $`(X \cdot \operatorname{comp}(\operatorname{map}(\operatorname{starRingEnd}(R), N), v) - N)^{\operatorname{card}(n)}`.

## Provenance

Adapted from the source's version of {forward}`Polynomial.IsRootQuotient.charpoly_dvd_pow` in
src/Lib/GaloisRep/BaseChange/GlobalRoot.lean of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`,
commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache 2.0, Copyright 2026 Anthropic, PBC), with
the unitary hypothesis $`\gamma \in U 1` weakened to $`\gamma \gamma^{H} = 1`.
-/

public section

open Matrix Polynomial

namespace Polynomial.IsRootQuotient

/-- If a matrix {lean}`γ` satisfies {lean}`γ * γᴴ = 1`, {lean}`aeval γ v * γ = 1`, and
{lean}`IsRootQuotient N γ γ`, then {lean}`γ.charpoly` divides
{lean}`(X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n`. -/
theorem charpoly_dvd_pow {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {γ : Matrix n n R} {v N : R[X]}
    (hγ : γ * γᴴ = 1) (hv : aeval γ v * γ = 1) (hN : IsRootQuotient N γ γ) :
    γ.charpoly ∣ (X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n := by
  let D : R[X] := X * (N.map (starRingEnd R)).comp v - N
  have h_vanish : aeval γ D = 0 := by
    rw [map_sub, map_mul, aeval_X, ← star_aeval_eq_aeval_comp hγ hv,
      isRootQuotient_iff.mp hN, sub_self]
  have h_dvd : γ.charpoly ∣ (aeval γ D).charpoly.comp D := γ.charpoly_dvd_charpoly_aeval_comp D
  rwa [h_vanish, Matrix.charpoly_zero, X_pow_comp] at h_dvd

end Polynomial.IsRootQuotient
