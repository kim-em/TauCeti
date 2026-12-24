/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.Dynamics.PeriodicPts.ArtinMazurZeta
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo.UnitCircle
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo.DetOneSubPow
import scripts.DocRoles

set_option doc.verso true

/-!
# The zeta function of a hyperbolic automorphism of the two-torus

Let $`A` be a $`2 \times 2` integer matrix with determinant $`\delta = \pm 1` and trace $`\tau`, and
let $`\sigma` be the sign of $`\tau`. The $`n`-th iterate of the toral endomorphism $`f_A` of
$`\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2` has $`|\det (1 - A^n)|` fixed points
({name}`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism`). When $`\tau \ne 0` and
$`1 + \delta \le |\tau|`, in particular when $`A` is hyperbolic, the sign of $`\det (1 - A^n)` is
$`-\sigma^n` (or it vanishes), so the counts are

$`N_n = \#\operatorname{Fix}(f_A^n) = \sigma^n (\operatorname{tr}(A^n) - 1 - \delta^n)`

({forward}`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism_fin_two`). The numbers
$`\sigma^n tr (A^n)` are the traces of the powers of $`\sigma A`, a matrix of trace $`|\tau|` and
determinant $`\delta`, so
$`\sum_n \sigma^n \operatorname{tr}(A^n) t^n / n = -\log (1 - |\tau| t + \delta t^2)`, while
$`\sum_n (\sigma^n + (\sigma \delta)^n) t^n / n` is $`-\log ((1 - \sigma t) (1 - \sigma \delta t))`.
Exponentiating, the Artin–Mazur zeta function of $`f_A` is the rational function

$`\zeta_{f_A}(t) = (1 - \sigma t) (1 - \sigma \delta t) / (1 - |\tau| t + \delta t^2)`

({forward}`TauCeti.artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace`, stated without inverses).
A $`2 \times 2` matrix of determinant $`\pm 1` is hyperbolic, that is, none of its complex
eigenvalues has modulus one, exactly when $`1 + \delta < |\tau|`
({name}`Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two`), which gives the formula for every
hyperbolic automorphism of the two-torus ({forward}`TauCeti.artinMazurZeta_toralEndomorphism_mul`).
For Arnold's cat map {lean}`!![2, 1; 1, 1]` it reads $`\zeta(t) = (1 - t)^2 / (1 - 3 t + t^2)`; for
the golden map {lean}`!![0, 1; 1, 1]` it reads $`\zeta(t) = (1 - t^2) / (1 - t - t^2)`.

The formula also covers the non-hyperbolic case $`\delta = 1`, $`|\tau| = 2`, where $`\pm1` is a
double eigenvalue: for the identity every $`N_n` is $`0` (the fixed points are infinite) and
$`\zeta = 1`. It needs $`\delta = \pm 1`: for {forward_lean}`A = !![2, 0; 0, 3]` the zeta function
is $`(1 - 2 t) (1 - 3 t) / ((1 - t) (1 - 6 t))`.

## Main results

* {forward}`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism_fin_two`:
  $`\#\operatorname{Fix}(f_A^n) = \sigma^n (\operatorname{tr}(A^n) - 1 - \delta^n)`.
* {forward}`TauCeti.artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace`: for $`\delta = \pm 1`,
  $`\tau \ne 0` and $`1 + \delta \le |\tau|`,
  $`\zeta_{f_A}(t) (1 - |\tau| t + \delta t^2) = (1 - \sigma t) (1 - \sigma \delta t)`.
* {forward}`TauCeti.artinMazurZeta_toralEndomorphism_mul`: the same identity for every hyperbolic
  $`A \in \operatorname{GL}(2, \mathbb{Z})`.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, Proposition 1.
-/

public section

open Function PowerSeries

namespace TauCeti

/-- *The fixed-point counts of an automorphism of the two-torus.* Let {lean}`A` be a $`2 \times 2`
integer matrix with $`\det A = \pm 1`, {tactic}`trace A ≠ 0` and
{lean}`1 + Matrix.det A ≤ |Matrix.trace A|`, and let $`\sigma` be the sign of {tactic}`trace A`. The
{lean}`n`-th iterate of the toral endomorphism of {lean}`A` has
$`\sigma^n (tr (A^n) - 1 - (\det A)^n)` fixed points, in the {name}`Nat.card` sense.
-/
theorem natCard_fixedPoints_iterate_toralEndomorphism_fin_two {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit A.det) (htr : A.trace ≠ 0) (h : 1 + A.det ≤ |A.trace|) (n : ℕ) :
    (Nat.card (fixedPoints (⇑(toralEndomorphism A))^[n]) : ℤ) =
      A.trace.sign ^ n * ((A ^ n).trace - 1 - A.det ^ n) := by
  rw [natCard_fixedPoints_iterate_toralEndomorphism, Int.natCast_natAbs,
    Matrix.abs_det_one_sub_pow_fin_two (Int.isUnit_iff_abs_eq.1 hdet) htr h, Int.sign_eq_sign]

/-- *The zeta function of an automorphism of the two-torus.* Let {lean}`A` be a $`2 \times 2`
integer matrix with determinant $`\delta = \pm 1` and trace $`\tau \ne 0` such that
$`1 + \delta \le |\tau|`, and let $`\sigma` be the sign of $`\tau`. The Artin–Mazur zeta function of
the toral endomorphism of {lean}`A` is
$`(1 - \sigma t) (1 - \sigma \delta t) / (1 - |\tau| t + \delta t^2)`, stated without inverses. The
condition on $`\tau` holds for every hyperbolic {lean}`A`
({forward}`TauCeti.artinMazurZeta_toralEndomorphism_mul`), and also for $`|\tau| = 2` when
$`\delta = 1`. -/
theorem artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit A.det) (htr : A.trace ≠ 0) (h : 1 + A.det ≤ |A.trace|) :
    artinMazurZeta (toralEndomorphism A) *
        (1 - C ((|A.trace| : ℤ) : ℚ) * X + C ((A.det : ℤ) : ℚ) * X ^ 2) =
      (1 - C ((A.trace.sign : ℤ) : ℚ) * X) * (1 - C ((A.trace.sign * A.det : ℤ) : ℚ) * X) := by
  -- The traces `σⁿ tr (A ^ n)` of the powers of `σ A`, a matrix of trace `|τ|` and determinant
  -- `δ`, give the logarithm of `1 - |τ| t + δ t² = det (1 - t σ A)`.
  have hB (n : ℕ) : (((SignType.sign A.trace : ℤ) • A) ^ n).trace =
      A.trace.sign ^ n * (A ^ n).trace := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, Int.sign_eq_sign]
  have hlog := logOf_one_sub_C_mul_X_add_C_mul_X_sq ((|A.trace| : ℤ) : ℚ) ((A.det : ℤ) : ℚ)
    (t := fun n ↦ ((A.trace.sign ^ n * (A ^ n).trace : ℤ) : ℚ)) (by simp [Matrix.trace_one])
    (by simp) fun n ↦ by
      have h := Matrix.trace_pow_add_two_fin_two ((SignType.sign A.trace : ℤ) • A) n
      rw [hB, hB, hB, Matrix.trace_sign_trace_smul, Matrix.det_sign_smul_fin_two htr] at h
      exact_mod_cast h
  rw [← logOf_inj (by simp) (by simp), logOf_mul (by simp) (by simp),
    logOf_mul (by simp) (by simp), logOf_artinMazurZeta, hlog, logOf_one_sub_C_mul_X,
    logOf_one_sub_C_mul_X]
  ext n
  simp only [map_add, coeff_mk, ← smul_add]
  congr 1
  rw [← Int.cast_natCast, natCard_fixedPoints_iterate_toralEndomorphism_fin_two hdet htr h]
  push_cast
  ring

/-- *The zeta function of a hyperbolic automorphism of the two-torus.* Let {lean}`A` be a
$`2 \times 2` integer matrix with determinant $`\delta = \pm 1` and trace $`\tau`, none of whose
complex eigenvalues has modulus one, and let $`\sigma` be the sign of $`\tau`. The Artin–Mazur zeta
function $`\exp (\sum_n \#\operatorname{Fix}(f_A^n) t^n / n)` of the toral endomorphism $`f_A` of
{lean}`A` is $`(1 - \sigma t) (1 - \sigma \delta t) / (1 - |\tau| t + \delta t^2)`, stated without
inverses. -/
theorem artinMazurZeta_toralEndomorphism_mul {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit A.det) (hA : ∀ z ∈ A.charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    artinMazurZeta (toralEndomorphism A) *
        (1 - C ((|A.trace| : ℤ) : ℚ) * X + C ((A.det : ℤ) : ℚ) * X ^ 2) =
      (1 - C ((A.trace.sign : ℤ) : ℚ) * X) * (1 - C ((A.trace.sign * A.det : ℤ) : ℚ) * X) := by
  -- Pass to the real matrix of `A`, whose eigenvalues are those of `A`.
  have hd : (A.map (Int.castRingHom ℝ)).det = A.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
  have ht : (A.map (Int.castRingHom ℝ)).trace = A.trace := by
    rw [← AddMonoidHom.map_trace, eq_intCast]
  have hlt := (Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two (A := A.map (Int.castRingHom ℝ))
    (by rw [hd]; exact_mod_cast Int.isUnit_iff_abs_eq.1 hdet)).1 (by
      rwa [Matrix.charpoly_map, ← algebraMap_int_eq, Polynomial.aroots_map])
  rw [hd, ht] at hlt
  have hlt' : 1 + A.det < |A.trace| := by exact_mod_cast hlt
  -- `det A ≥ -1`, so `|trace A| > 0`.
  have htr : A.trace ≠ 0 := by
    rw [← abs_pos]
    linarith [neg_abs_le A.det, Int.isUnit_iff_abs_eq.1 hdet]
  exact artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace hdet htr hlt'.le

end TauCeti
