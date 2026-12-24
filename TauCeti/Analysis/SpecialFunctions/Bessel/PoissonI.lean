/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import scripts.DocRoles

set_option doc.verso true

/-!
# Poisson's integral for the modified Bessel function $`I_{\nu}`

For $`\operatorname{Re} \nu > -1/2` and every complex $`z`, with the principal power $`(z/2)^{\nu}`,

$`I_{\nu}(z) = \frac{2(z/2)^{\nu}}{\sqrt{\pi}\,\Gamma(\nu + \tfrac{1}{2})} \int_0^1 (1 - t^2)^{\nu-1/2} \cosh(zt)\, dt`

(DLMF 10.32.2, with the integral over $`[-1, 1]` folded onto $`[0, 1]`). It follows from the power
series of {forward_lean (ns := Complex)}`cosh` by term-by-term integration against the weight
$`(1 - t^2)^{\nu-1/2}`, whose even moments are Beta integrals, compared with the power series of
$`I_{\nu}`.

## Main results

* {forward}`Complex.besselI_eq_integral`: Poisson's integral of $`I_{\nu}` over $`[0, 1]`.

The result corresponds to the source's Poisson-integral lemma for $`I_{\nu}` in the Bessel
elementary-functions file of B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`),
stated there over $`[-1, 1]` with $`e^{zt}` on the slit plane; the proof here is written for the Tau
Ceti API, as for Poisson's integrals of the Struve functions, with AI assistance (Claude).

## References

* _NIST Digital Library of Mathematical Functions_, §10.32, {url}`https://dlmf.nist.gov/10.32`.
* G. E. Andrews, R. Askey, R. Roy, _Special Functions_, Cambridge University Press, 1999,
  (4.7.5)–(4.7.6), p. 204.
-/

public section

noncomputable section

open MeasureTheory
open scoped Nat Real

namespace Complex

/-- *Poisson's integral for $`I_{\nu}`* (DLMF 10.32.2): for $`\operatorname{Re} \nu > -1/2` and
every {lean}`z`, with the principal power,
$`I_{\nu}(z) = \frac{2(z/2)^{\nu}}{\sqrt{\pi}\,\Gamma(\nu + \tfrac{1}{2})} \int_0^1 (1 - t^2)^{\nu-1/2} \cosh(zt)\, dt`.
-/
theorem besselI_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselI ν z = 2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (z * t) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hS := hasSum_integral_one_sub_sq_cpow_mul hs (c := fun k => z ^ (2 * k) / (2 * k)!)
    (fun k => 2 * k) fun t _ => (hasSum_cosh (z * t)).congr_fun fun k => by rw [mul_pow]; ring
  simp_rw [integral_one_sub_sq_cpow_mul_pow hs] at hS
  refine (hasSum_besselI ν z).unique ((hS.mul_left _).congr_fun fun k => ?_)
  have : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Gamma (ν + 1 / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, div_ofNat_re, one_re]; linarith)
  have hG2 : Gamma (ν + 1 + k) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by
      simp only [add_re, one_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)])
  have : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have : (((2 * k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (2 * k).factorial_ne_zero
  -- `Γ(k + ½) = (2k)! √π / (4ᵏ k!)`
  rw [show (((2 * k : ℕ) : ℂ) + 1) / 2 = k + 1 / 2 by push_cast; ring,
    show (k : ℂ) + 1 / 2 + (ν - 1 / 2 + 1) = ν + 1 + k by ring,
    show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, Gamma_natCast_add_half_eq_factorial,
    show (4 : ℂ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  -- Hide the Gamma values and the power from `field_simp`, which would rewrite their arguments.
  generalize Gamma (ν + 1 / 2) = G at hG ⊢
  generalize Gamma (ν + 1 + k) = G2 at hG2 ⊢
  generalize (z / 2) ^ ν = P
  simp only [div_pow, ← pow_mul]
  field_simp

end Complex
