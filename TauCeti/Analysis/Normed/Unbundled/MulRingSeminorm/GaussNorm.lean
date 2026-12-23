/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.GaussNorm
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Ker

import TauCeti.RingTheory.Polynomial.Gauss.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gauss seminorm of a nonarchimedean multiplicative seminorm

Let $`p` be a nonarchimedean multiplicative seminorm on a commutative ring $`R` and $`r > 0`. The
Gauss norm of radius $`r`, $`\sum_i a_i X^i \mapsto \max_i p(a_i) r^i` (Mathlib's
{name}`Polynomial.gaussNorm`), is a multiplicative seminorm {forward}`MulRingSeminorm.gaussNorm`
applied to $`p`, the nonarchimedean hypothesis hp, $`r` and hr on $`R[X]` extending $`p`. Its kernel
consists of the polynomials whose coefficients all lie in the kernel of $`p`.

Mathlib proves multiplicativity (Gauss's lemma, {name}`Polynomial.gaussNorm_mul`) for a
nonarchimedean absolute value. A seminorm $`p` with nonzero kernel is reduced to that case through
the absolute value {name}`MulRingSeminorm.kerLift` of $`p` that $`p` induces on $`R / \ker p`: the
Gauss norm of a polynomial for $`p` is that of its reduction modulo {name}`MulRingSeminorm.ker` of
$`p` for {name}`MulRingSeminorm.kerLift` of $`p`.

For a nonarchimedean point of the Berkovich spectrum of $`R`, this seminorm is the Gauss point of
radius $`r` of the analytic affine line over that point.

## Main definitions and results

* {forward}`MulRingSeminorm.gaussNorm_map_mk_kerLift`: the Gauss norm of a polynomial for $`p` is
  that of its reduction modulo {name}`MulRingSeminorm.ker` of $`p` for
  {name}`MulRingSeminorm.kerLift` of $`p`.
* {forward}`MulRingSeminorm.gaussNorm`: the Gauss seminorm of radius $`r`.
* {forward}`MulRingSeminorm.gaussNorm_C`, {forward}`MulRingSeminorm.gaussNorm_X`: it extends $`p`
  and gives $`X` the value $`r`.
* {forward}`MulRingSeminorm.gaussNorm_eq_zero_iff`: its kernel.

## References

* S. Bosch, U. Güntzer and R. Remmert, _Non-Archimedean Analysis_, §5.1.2.
* V. G. Berkovich, _Spectral theory and analytic geometry over non-Archimedean fields_,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.5.
-/

public section

open Polynomial

namespace MulRingSeminorm

variable {R : Type*} [CommRing R] (p : MulRingSeminorm R)

/-- The Gauss norm of a polynomial for {lean}`p` is that of its reduction modulo {lean}`p.ker` for
the absolute value {lean}`p.kerLift`. -/
theorem gaussNorm_map_mk_kerLift {c : ℝ} (hc : 0 ≤ c) (f : R[X]) :
    (f.map (Ideal.Quotient.mk p.ker)).gaussNorm p.kerLift c = f.gaussNorm p c := by
  rw [← Polynomial.gaussNorm_coe_powerSeries _ _ hc, ← Polynomial.gaussNorm_coe_powerSeries _ _ hc,
    PowerSeries.gaussNorm_eq, PowerSeries.gaussNorm_eq]
  simp [kerLift_mk]

/-- The Gauss seminorm of radius $`r > 0` of a nonarchimedean multiplicative seminorm {lean}`p` on
{lean}`R`: the multiplicative seminorm $`\sum_i a_i X^i \mapsto \max_i p(a_i) r^i` on $`R[X]`. -/
noncomputable def gaussNorm (hp : IsNonarchimedean p) (r : ℝ) (hr : 0 < r) :
    MulRingSeminorm R[X] where
  toFun f := f.gaussNorm p r
  map_zero' := Polynomial.gaussNorm_zero _ _
  add_le' f g := (Polynomial.isNonarchimedean_gaussNorm p hp hr.le f g).trans <|
    max_le_add_of_nonneg (f.gaussNorm_nonneg p hr.le) (g.gaussNorm_nonneg p hr.le)
  neg' f := by
    simp [← Polynomial.gaussNorm_coe_powerSeries _ _ hr.le, PowerSeries.gaussNorm_eq]
  map_one' := by simpa using Polynomial.gaussNorm_C p r 1
  map_mul' f g := by
    simp only [← gaussNorm_map_mk_kerLift p hr.le, Polynomial.map_mul]
    exact Polynomial.gaussNorm_mul (isNonarchimedean_kerLift p hp) hr _ _

variable {p}

theorem gaussNorm_apply (hp : IsNonarchimedean p) {r : ℝ} (hr : 0 < r) (f : R[X]) :
    p.gaussNorm hp r hr f = f.gaussNorm p r :=
  (rfl)

/-- The Gauss seminorm extends {lean}`p`. -/
@[simp]
theorem gaussNorm_C (hp : IsNonarchimedean p) {r : ℝ} (hr : 0 < r) (a : R) :
    p.gaussNorm hp r hr (C a) = p a :=
  Polynomial.gaussNorm_C p r a

/-- The Gauss seminorm of radius {lean}`r` gives the variable the value {lean}`r`. -/
@[simp]
theorem gaussNorm_X (hp : IsNonarchimedean p) {r : ℝ} (hr : 0 < r) :
    p.gaussNorm hp r hr X = r := by
  simp [gaussNorm_apply]

/-- A polynomial has Gauss seminorm zero exactly when all its coefficients lie in the kernel
of {lean}`p`. -/
theorem gaussNorm_eq_zero_iff (hp : IsNonarchimedean p) {r : ℝ} (hr : 0 < r) {f : R[X]} :
    p.gaussNorm hp r hr f = 0 ↔ ∀ i, p (f.coeff i) = 0 := by
  rw [gaussNorm_apply]
  refine ⟨fun h i => le_antisymm ?_ (apply_nonneg p _), fun h => ?_⟩
  · have := h ▸ f.le_gaussNorm p hr.le i
    exact nonpos_of_mul_nonpos_left this (pow_pos hr i)
  · obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm p r
    rw [hi, h i, zero_mul]

end MulRingSeminorm
