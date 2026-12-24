/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.Coulomb.BoundState
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Laguerre.Orthogonality
import TauCeti.Analysis.SpecialFunctions.PolynomialExp
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormality of the hydrogenic radial functions

For fixed angular momentum $`\mathcal{l}`, the hydrogenic radial functions
$`\varphi_{n,\mathcal{l}}` with $`n > \mathcal{l}` are orthonormal on $`(0, \infty)` (DLMF
33.14.15):

$`\int_0^\infty \varphi_{m,\mathcal{l}}(r) \varphi_{n,\mathcal{l}}(r)\, dr = \delta_{mn}`.

For $`m \ne n` this is the Lagrange identity: $`\varphi_{m,\mathcal{l}}` and
$`\varphi_{n,\mathcal{l}}` solve the radial equation
$`w'' + (\varepsilon + 2/r - \mathcal{l}(\mathcal{l} + 1)/r^2) w = 0`
({name}`TauCeti.hydrogenRadial_equation`) at the different energies $`\varepsilon = -1/m^2` and
$`\varepsilon = -1/n^2`, so their Wronskian
$`\mathcal{W} = \varphi_{m,\mathcal{l}} \varphi_{n,\mathcal{l}}' - \varphi_{m,\mathcal{l}}' \varphi_{n,\mathcal{l}}`
has derivative $`(1/n^2 - 1/m^2) \varphi_{m,\mathcal{l}} \varphi_{n,\mathcal{l}}` on $`(0, \infty)`.
Both functions are a polynomial times a decaying exponential and vanish at $`0`, so $`\mathcal{W}`
vanishes at $`0` and at infinity. For $`m = n` the substitution $`x = 2r/n` turns the integral into
the first moment
$`\int_0^\infty x L_k^{(\alpha)}(x)^2 x^\alpha e^{-x}\, dx = (2k + \alpha + 1) \Gamma(k + \alpha + 1)/k!`
of the Laguerre polynomials at $`\alpha = 2\mathcal{l} + 1`, $`k = n - \mathcal{l} - 1`.

The proofs are adapted from
[DLMF/Coulomb/Energy/Properties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Coulomb/Energy/Properties.lean)
(the source's orthonormality theorem, {forward}`TauCeti.integral_hydrogenRadial_mul_of_ne`, the
source's normalisation lemma) of the project [lean-DLMF](https://github.com/bjbraams/lean-DLMF).

## Main statements

* {forward}`TauCeti.integral_hydrogenRadial_mul`: the orthonormality relation (DLMF 33.14.15).

## References

* _NIST Digital Library of Mathematical Functions_, [33.14.15](https://dlmf.nist.gov/33.14#E15).
-/

public section

noncomputable section

open MeasureTheory Polynomial Real Set Filter
open scoped Nat Topology

namespace TauCeti

/-- $`\varphi_{n,\mathcal{l}}` and its derivative are polynomials times $`e^{-r/n}`. -/
private theorem exists_hydrogenRadial_eq_eval_mul_exp (n ℓ : ℕ) :
    ∃ Q D : ℝ[X], ∀ r, hydrogenRadial n ℓ r = Q.eval r * exp (-(n : ℝ)⁻¹ * r) ∧
      HasDerivAt (hydrogenRadial n ℓ) (D.eval r * exp (-(n : ℝ)⁻¹ * r)) r := by
  set Q : ℝ[X] := C ((-1) ^ (ℓ + 1 + n) / (n : ℝ) ^ (ℓ + 2) *
      √(((n - ℓ - 1)! : ℝ) / ((n + ℓ)! : ℝ))) * (C 2 * X) ^ (ℓ + 1) *
    (laguerre (2 * (ℓ : ℝ) + 1) (n - ℓ - 1)).comp (C (2 / (n : ℝ)) * X)
  have hQ (r : ℝ) : hydrogenRadial n ℓ r = Q.eval r * exp (-(n : ℝ)⁻¹ * r) := by
    -- bring the arguments of the exponential and of the Laguerre polynomial to the forms in `Q`
    have he : -r / (n : ℝ) = -(n : ℝ)⁻¹ * r := by ring
    have hl : 2 * r / (n : ℝ) = 2 / n * r := by ring
    simp only [hydrogenRadial_def, Q, eval_mul, eval_C, eval_pow, eval_X, eval_comp, he, hl]
    ring
  refine ⟨Q, derivative Q - C (n : ℝ)⁻¹ * Q, fun r => ⟨hQ r, ?_⟩⟩
  rw [funext hQ]
  convert (Q.hasDerivAt r).mul ((hasDerivAt_id' r).const_mul (-(n : ℝ)⁻¹)).exp using 1
  simp only [eval_sub, eval_mul, eval_C]
  ring

/-- $`\varphi_{n,\mathcal{l}}'` is differentiable, with derivative $`\varphi_{n,\mathcal{l}}''`. -/
private theorem hasDerivAt_deriv_hydrogenRadial (n ℓ : ℕ) (x : ℝ) :
    HasDerivAt (deriv (hydrogenRadial n ℓ)) (deriv (deriv (hydrogenRadial n ℓ)) x) x := by
  obtain ⟨Q, D, hQ⟩ := exists_hydrogenRadial_eq_eval_mul_exp n ℓ
  rw [hasDerivAt_deriv_iff, funext fun r => (hQ r).2.deriv]
  fun_prop

/-- *The Lagrange identity*: for $`\mathcal{l} < m` and $`\mathcal{l} < n`, the Wronskian
$`\varphi_{m,\mathcal{l}} \varphi_{n,\mathcal{l}}' - \varphi_{m,\mathcal{l}}' \varphi_{n,\mathcal{l}}`
has derivative $`(1/n^2 - 1/m^2) \varphi_{m,\mathcal{l}} \varphi_{n,\mathcal{l}}`. -/
private theorem hasDerivAt_wronskian_hydrogenRadial {ℓ m n : ℕ} (hm : ℓ < m) (hn : ℓ < n)
    (x : ℝ) :
    HasDerivAt (fun r => hydrogenRadial m ℓ r * deriv (hydrogenRadial n ℓ) r -
        deriv (hydrogenRadial m ℓ) r * hydrogenRadial n ℓ r)
      ((-1 / (m : ℝ) ^ 2 - -1 / (n : ℝ) ^ 2) * (hydrogenRadial m ℓ x * hydrogenRadial n ℓ x))
      x := by
  obtain ⟨Qm, Dm, hQm⟩ := exists_hydrogenRadial_eq_eval_mul_exp m ℓ
  obtain ⟨Qn, Dn, hQn⟩ := exists_hydrogenRadial_eq_eval_mul_exp n ℓ
  convert ((hQm x).2.differentiableAt.hasDerivAt.mul (hasDerivAt_deriv_hydrogenRadial n ℓ x)).sub
    ((hasDerivAt_deriv_hydrogenRadial m ℓ x).mul (hQn x).2.differentiableAt.hasDerivAt) using 1
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [hydrogenRadial_equation hm hx, hydrogenRadial_equation hn hx]
  ring

/-- *Orthogonality* of $`\varphi_{m,\mathcal{l}}` and $`\varphi_{n,\mathcal{l}}` for $`m \ne n`,
from the Lagrange identity. -/
private theorem integral_hydrogenRadial_mul_of_ne {ℓ m n : ℕ} (hm : ℓ < m) (hn : ℓ < n)
    (hmn : m ≠ n) :
    ∫ r in Ioi (0 : ℝ), hydrogenRadial m ℓ r * hydrogenRadial n ℓ r = 0 := by
  obtain ⟨Qm, Dm, hQm⟩ := exists_hydrogenRadial_eq_eval_mul_exp m ℓ
  obtain ⟨Qn, Dn, hQn⟩ := exists_hydrogenRadial_eq_eval_mul_exp n ℓ
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  set c : ℝ := (m : ℝ)⁻¹ + (n : ℝ)⁻¹
  have hc : 0 < c := by positivity
  have hexp (r : ℝ) : exp (-(m : ℝ)⁻¹ * r) * exp (-(n : ℝ)⁻¹ * r) = exp (-c * r) := by
    rw [← exp_add]
    congr 1
    simp only [c]
    ring
  -- the Wronskian `𝒲 = φ_m φ_n' - φ_m' φ_n`, a polynomial times `e^{-cr}`
  set W : ℝ → ℝ := fun r => hydrogenRadial m ℓ r * deriv (hydrogenRadial n ℓ) r -
    deriv (hydrogenRadial m ℓ) r * hydrogenRadial n ℓ r
  have hW : W = fun r => (Qm * Dn - Dm * Qn).eval r * exp (-c * r) := by
    ext r
    simp only [W, (hQm r).2.deriv, (hQn r).2.deriv, (hQm r).1, (hQn r).1, eval_sub, eval_mul,
      ← hexp]
    ring
  set e : ℝ := -1 / (m : ℝ) ^ 2 - -1 / (n : ℝ) ^ 2
  have hderiv (x : ℝ) (_ : x ∈ Ioi 0) :
      HasDerivAt W (e * (hydrogenRadial m ℓ x * hydrogenRadial n ℓ x)) x :=
    hasDerivAt_wronskian_hydrogenRadial hm hn x
  have hint : IntegrableOn (fun x => e * (hydrogenRadial m ℓ x * hydrogenRadial n ℓ x))
      (Ioi 0) := by
    refine (integrableOn_eval_mul_exp_neg_mul_Ioi (C e * Qm * Qn) 0 hc).congr_fun
      (fun x _ => ?_) measurableSet_Ioi
    simp only [(hQm x).1, (hQn x).1, eval_mul, eval_C, ← hexp]
    ring
  have hlim : Tendsto W atTop (𝓝 0) := by
    rw [hW]
    exact tendsto_eval_mul_exp_neg_mul_atTop _ hc
  have hcont : ContinuousWithinAt W (Ici 0) 0 := by
    rw [hW]
    exact ((Qm * Dn - Dm * Qn).continuous.mul (by fun_prop)).continuousWithinAt
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  simp only [W, hydrogenRadial_zero, zero_mul, mul_zero, sub_zero, integral_const_mul]
    at hFTC
  refine (mul_eq_zero.1 hFTC).resolve_left fun he => hmn ?_
  have hsq : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    simp only [e] at he
    field_simp at he
    linarith
  exact_mod_cast (pow_left_inj₀ hm0.le hn0.le two_ne_zero).1 hsq

/-- The scaling identity behind the normalisation: with $`n = N + \mathcal{l} + 1`, the square of
$`\varphi_{n,\mathcal{l}}` at $`n x / 2` is $`N! / ((N + 2\mathcal{l} + 1)! n^2)` times
$`x^{2\mathcal{l}+2} e^{-x} (L_N^{(2\mathcal{l}+1)}(x))^2`. -/
private theorem hydrogenRadial_mul_self_mul_div_two (N ℓ : ℕ) (x : ℝ) :
    hydrogenRadial (N + ℓ + 1) ℓ ((N + ℓ + 1 : ℕ) * x / 2) *
        hydrogenRadial (N + ℓ + 1) ℓ ((N + ℓ + 1 : ℕ) * x / 2) =
      (N ! : ℝ) / (N + 2 * ℓ + 1)! / ((N + ℓ + 1 : ℕ) : ℝ) ^ 2 *
        (x ^ (2 * ℓ + 2) * exp (-x) *
          ((laguerre (2 * (ℓ : ℝ) + 1) N).eval x * (laguerre (2 * (ℓ : ℝ) + 1) N).eval x)) := by
  have hN : N + ℓ + 1 - ℓ - 1 = N ∧ N + ℓ + 1 + ℓ = N + 2 * ℓ + 1 := by omega
  simp only [hydrogenRadial_def, hN.1, hN.2]
  set n : ℝ := ((N + ℓ + 1 : ℕ) : ℝ)
  set F : ℝ := ((N + 2 * ℓ + 1)! : ℝ)
  set L : ℝ[X] := laguerre (2 * (ℓ : ℝ) + 1) N
  have hn0 : n ≠ 0 := by positivity
  have hF : F ≠ 0 := by positivity
  -- the argument of the Laguerre polynomial is `x`, and the exponential factor squares to `e^{-x}`
  have harg : 2 * (n * x / 2) / n = x := by field_simp
  have hexp : exp (-(n * x / 2) / n) ^ 2 = exp (-x) := by
    rw [← exp_natCast_mul]
    congr 1
    field_simp
    ring
  have hs : √((N ! : ℝ) / F) ^ 2 * F = N ! := by
    rw [sq_sqrt (by positivity)]
    field_simp
  have hsg : ((-1 : ℝ) ^ (ℓ + 1 + (N + ℓ + 1))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [harg]
  generalize exp (-(n * x / 2) / n) = E at hexp ⊢
  field_simp
  linear_combination (√((N ! : ℝ) / F) ^ 2 * F * n ^ 2 * (n * x) ^ (2 * ℓ + 2) * E ^ 2 *
      L.eval x ^ 2) * hsg +
    (n ^ 2 * (n * x) ^ (2 * ℓ + 2) * L.eval x ^ 2) * (E ^ 2 * hs + N ! * hexp)

/-- *Normalisation*: $`\int_0^\infty \varphi_{n,\mathcal{l}}^2\, dr = 1` for $`\mathcal{l} < n`, by
the substitution $`x = 2r/n` and the first moment of $`(L_k^{(2\mathcal{l}+1)})^2`. -/
private theorem integral_hydrogenRadial_mul_self {ℓ n : ℕ} (hn : ℓ < n) :
    ∫ r in Ioi (0 : ℝ), hydrogenRadial n ℓ r * hydrogenRadial n ℓ r = 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + ℓ + 1 := ⟨n - ℓ - 1, by omega⟩
  set n' : ℝ := ((N + ℓ + 1 : ℕ) : ℝ) with hn'
  have hn0 : 0 < n' := by positivity
  set g : ℝ → ℝ := fun x => x ^ (2 * ℓ + 2) * exp (-x) *
    ((laguerre (2 * (ℓ : ℝ) + 1) N).eval x * (laguerre (2 * (ℓ : ℝ) + 1) N).eval x)
  set q : ℝ := (N ! : ℝ) / (N + 2 * ℓ + 1)! with hq
  have hpt (r : ℝ) : hydrogenRadial (N + ℓ + 1) ℓ r * hydrogenRadial (N + ℓ + 1) ℓ r =
      q / n' ^ 2 * g (2 / n' * r) := by
    obtain ⟨x, rfl⟩ : ∃ x, r = n' * x / 2 := ⟨2 / n' * r, by field_simp⟩
    have hx : 2 / n' * (n' * x / 2) = x := by field_simp
    rw [hx]
    exact hydrogenRadial_mul_self_mul_div_two N ℓ x
  have hg : ∫ x in Ioi (0 : ℝ), g x = 2 * n' * (N + 2 * ℓ + 1)! / N ! := by
    have h := Polynomial.integral_id_mul_laguerre_mul_laguerre_laguerreMeasure
      (α := 2 * ℓ + 1) (by linarith [ℓ.cast_nonneg (α := ℝ)]) N
    rw [Polynomial.integral_laguerreMeasure] at h
    have hΓ : (N : ℝ) + (2 * ℓ + 1) + 1 = ((N + 2 * ℓ + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [← setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_, h, hΓ, Gamma_nat_eq_factorial,
      hn']
    · push_cast
      ring
    have hx : x ^ (2 * (ℓ : ℝ) + 1) = x ^ (2 * ℓ + 1) := by
      exact_mod_cast rpow_natCast x (2 * ℓ + 1)
    rw [smul_eq_mul, hx]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 (by positivity), mul_zero, hg,
    smul_eq_mul, hq]
  field_simp

/-- *Orthonormality of the hydrogenic radial functions* (DLMF 33.14.15): for fixed {lean}`ℓ` and
$`m, n > \mathcal{l}`,
$`\int_0^\infty \varphi_{m,\mathcal{l}}(r) \varphi_{n,\mathcal{l}}(r)\, dr = \delta_{mn}`. Functions
with different {lean}`ℓ` need not be orthogonal. -/
theorem integral_hydrogenRadial_mul (ℓ : ℕ) {m n : ℕ} (hm : ℓ < m) (hn : ℓ < n) :
    ∫ r in Ioi (0 : ℝ), hydrogenRadial m ℓ r * hydrogenRadial n ℓ r = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    exact integral_hydrogenRadial_mul_self hm
  · exact integral_hydrogenRadial_mul_of_ne hm hn h

end TauCeti
