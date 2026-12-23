/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Polynomial.Norm
import Mathlib.RingTheory.Polynomial.GaussNorm
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Ultrametric multiplicativity and monic-factor monotonicity for {name}`Polynomial.supNorm`

Over an ultrametric normed ring $`K` with multiplicative norm ({name}`NormedRing`,
{name}`NormMulClass` and {name}`IsUltrametricDist` instances on $`K`), Mathlib's
{name}`Polynomial.gaussNorm_mul` makes {name}`Polynomial.supNorm` multiplicative
({forward}`Polynomial.supNorm_mul`). Consequently, multiplying by a polynomial of sup norm at least
$`1` ({forward}`Polynomial.supNorm_le_supNorm_mul_of_one_le_supNorm`) — in particular, any monic
polynomial ({forward}`Polynomial.supNorm_le_supNorm_mul_of_monic`) — never decreases
{name}`Polynomial.supNorm`.

## Main results

* {forward}`Polynomial.supNorm_mul`: Gauss's lemma for {name}`Polynomial.supNorm` over ultrametric
  normed rings with multiplicative norm.
* {forward}`Polynomial.supNorm_le_supNorm_mul_of_one_le_supNorm`,
  {forward}`Polynomial.supNorm_le_supNorm_mul_of_monic`: multiplying by a polynomial of sup norm at
  least $`1` or a monic polynomial does not decrease {name}`Polynomial.supNorm`.

## Attribution

Adapted from the source's lemma bounding the coefficients of a product with a monic polynomial in
[src/Lib/GaloisRep/Main/AttachedRepresentations.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/GaloisRep/Main/AttachedRepresentations.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
[cf8d57980d503952316f62ee86a46790e7d60e8c](https://github.com/lsernau/grh-lean/commit/cf8d57980d503952316f62ee86a46790e7d60e8c), Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Polynomial

variable {K : Type*} [NormedRing K] [NormMulClass K] [IsUltrametricDist K]

/-- Gauss's lemma: {name}`Polynomial.supNorm` is multiplicative over an ultrametric normed ring with
multiplicative norm. -/
@[simp]
theorem supNorm_mul (p q : K[X]) : (p * q).supNorm = p.supNorm * q.supNorm := by
  let v : AbsoluteValue K ℝ := NormMulClass.isAbsoluteValue_norm.toAbsoluteValue
  simp only [supNorm_eq_gaussNorm v fun _ ↦ by simp [v]]
  exact Polynomial.gaussNorm_mul (v := v) IsUltrametricDist.isNonarchimedean_norm one_pos p q

/-- Multiplying by a polynomial of sup norm at least $`1` does not decrease
{name}`Polynomial.supNorm` over an ultrametric normed ring with multiplicative norm. -/
theorem supNorm_le_supNorm_mul_of_one_le_supNorm {p q : K[X]} (hq : 1 ≤ q.supNorm) :
    p.supNorm ≤ (p * q).supNorm := by
  rw [supNorm_mul]
  exact le_mul_of_one_le_right p.supNorm_nonneg hq

/-- Multiplying by a monic polynomial does not decrease {name}`Polynomial.supNorm` over an
ultrametric normed ring with multiplicative norm. -/
theorem supNorm_le_supNorm_mul_of_monic {p q : K[X]} (hq : q.Monic) :
    p.supNorm ≤ (p * q).supNorm := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact le_of_eq (congrArg Polynomial.supNorm (Subsingleton.elim p (p * q)))
  · have := NormMulClass.toNormOneClass (α := K)
    exact supNorm_le_supNorm_mul_of_one_le_supNorm hq.one_le_supNorm

end Polynomial
