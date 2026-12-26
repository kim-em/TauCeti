/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rescaling power series over a normed ring

Over a commutative normed ring with multiplicative norm, the powers of $`c` with $`c \ne 0` and
$`\|c\| \ne 1` are distinct. A series $`f` with $`f(c X) = c^k f(X)` is therefore a multiple of
$`X^k`.

These corollaries of {name}`PowerSeries.rescale_eq_pow_smul_iff_eq_C_mul_X_pow` are kept apart from
{module}`TauCeti.RingTheory.PowerSeries.Rescale`, so that the algebraic file does not import the
normed ring hierarchy.

## Main results

* {forward}`PowerSeries.rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one`: for $`c \ne 0` and
  $`\|c\| \ne 1`, $`f(c X) = c^k \cdot f(X)` if and only if $`f = \operatorname{coeff}(k, f) X^k`.
  The case $`k = 1` is {forward}`PowerSeries.rescale_eq_smul_iff_eq_C_mul_X_of_norm_ne_one`.
-/

public section

namespace PowerSeries

/-- Over a commutative normed ring with multiplicative norm, for $`c \ne 0` with $`\|c\| \ne 1`,
rescaling the variable of {lean}`f` by {lean}`c` equals multiplying {lean}`f` by $`c^k` if and only
if {lean}`f` is a multiple $`a X^k` of $`X^k`, namely with $`a` the coefficient of $`X^k`. -/
theorem rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one {K : Type*} [NormedCommRing K]
    [NormMulClass K] (f : K⟦X⟧) {c : K} (h0 : c ≠ 0) (h1 : ‖c‖ ≠ 1) (k : ℕ) :
    rescale c f = c ^ k • f ↔ f = C (coeff k f) * X ^ k :=
  rescale_eq_pow_smul_iff_eq_C_mul_X_pow f fun _ ↦
    (TauCeti.pow_right_inj_of_norm_ne_one (norm_pos_iff.2 h0) h1).1

/-- Over a commutative normed ring with multiplicative norm, for $`c \ne 0` with $`\|c\| \ne 1`,
rescaling the variable of {lean}`f` by {lean}`c` equals multiplying {lean}`f` by {lean}`c` if and
only if {lean}`f` is a multiple $`a X` of {name}`X`, namely with $`a` the coefficient of {name}`X`.
-/
theorem rescale_eq_smul_iff_eq_C_mul_X_of_norm_ne_one {K : Type*} [NormedCommRing K]
    [NormMulClass K] (f : K⟦X⟧) {c : K} (h0 : c ≠ 0) (h1 : ‖c‖ ≠ 1) :
    rescale c f = c • f ↔ f = C (coeff 1 f) * X := by
  simpa only [pow_one] using rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one f h0 h1 1

end PowerSeries
