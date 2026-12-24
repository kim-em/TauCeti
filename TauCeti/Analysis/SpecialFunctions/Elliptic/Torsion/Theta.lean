/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Analysis.SpecialFunctions.MultiplicativeTheta
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta functions of the torsion points of $`E_z`

Let $`q \ne 0` in a normed field and let $`\theta(w) = \Theta_q(-w)` be the theta function of the
Tate curve with parameter $`q` ({name}`TauCeti.multTheta_eq_tateTheta_neg`), so that
$`\theta(q w) = -w^{-1} \theta(w)`. For $`N : \mathbb{N}`, $`m : \mathbb{Z}` and $`a \ne 0`, the
*theta quotient* $`g(t) = t^{-m} \theta(t^N / a) / \theta(t^N)` ({forward}`TauCeti.thetaQuotient`)
satisfies the shift law $`g(b t) = a^n b^{-m} g(t)` whenever $`b^N = q^n`
({forward}`TauCeti.thetaQuotient_mul_left`). At $`b = q` the factor is $`a^N q^{-m}`, so when
$`a^N = q^m`, that is when $`a` is an $`N`-torsion point of the Tate curve $`K^x / q^{\mathbb{Z}}`,
the function $`g` lives on $`K^x / q^{\mathbb{Z}}`. Over $`\mathbb{C}` it is meromorphic on
$`\mathbb{C}^x` ({forward}`TauCeti.meromorphicOn_thetaQuotient`), and for $`\|q\| < 1` and
$`N \ne 0` its order at $`t \ne 0` is $`1` if $`t^N \in a q^{\mathbb{Z}}`, minus $`1` if
$`t^N \in q^{\mathbb{Z}}` ({forward}`TauCeti.meromorphicOrderAt_thetaQuotient`). So for
$`0 < \|q\| < 1` its divisor on $`\mathbb{C}^x / q^{\mathbb{Z}}` is $`[N]^*(a) - [N]^*(1)`.

For $`z \in \mathbb{H}` put $`q = e^{2\pi i z}` and $`\zeta_N = e^{2\pi i / N}`. The map
$`u \mapsto t = e^{2\pi i u}` identifies $`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})` with
$`\mathbb{C}^x / q^{\mathbb{Z}}`, and the $`N`-torsion point $`T = (r + s z) / N` of $`E_z` with
$`a = e^{2\pi i T}`, where $`a^N = q^s`. The function $`G_T(u) = g(e^{2\pi i u})` of $`m = s` and
this $`a` ({forward}`UpperHalfPlane.torsionTheta`) is an elliptic function for
$`\mathbb{Z} z + \mathbb{Z}` ({forward}`UpperHalfPlane.isEllipticFunction_torsionTheta`). For
$`N \ne 0` and $`T \notin \mathbb{Z} z + \mathbb{Z}` it has simple zeros on $`[N]^{-1}(T)` and
simple poles on $`E_z[N]`, so its divisor on $`E_z` is $`[N]^*(T) - [N]^*(O)`
({forward}`UpperHalfPlane.meromorphicOrderAt_torsionTheta`). Translation by $`S = (r' + s' z) / N`
multiplies it by $`\zeta_N^{r s' - r' s}` ({forward}`UpperHalfPlane.torsionTheta_add`).

## The pairing convention

This file computes the translation ratios of $`G_T`; it proves nothing about the Weil pairing.
Identifying $`G_T` with an element $`g_T` of the function field of the Weierstrass curve of $`E_z`
with divisor $`[N]^*(T) - [N]^*(O)` is not done here. Once it is, the ratio
$`G_T(u + S) / G_T(u) = \zeta_N^{r s' - r' s}` is $`e_N(S, T)` in the convention
$`e_N(S, T) = \tau_S^* g_T / g_T` of Silverman III.8, where $`\tau_S^* g_T = g_T(\cdot + S)`, which
is the convention of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic")}`TauCeti.Isogeny.weilPairing`
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic")}`TauCeti.Isogeny.algebraMap_weilPairing`).
In the frame $`(z / N, 1 / N)`, which $`u \mapsto e^{2\pi i u}` carries to $`(q^{1/N}, \zeta_N)`,
translating $`G_{1/N}` by $`z / N` multiplies it by $`\zeta_N`
({forward}`UpperHalfPlane.torsionTheta_one_zero_add_div`). So that identification gives
$`e_N(z / N, 1 / N) = e_N(q^{1/N}, \zeta_N) = \zeta_N`, and this ratio fixes the convention. The
exchanged ratio, translating $`G_{z / N}` by $`1 / N`, is $`\zeta_N^{-1}`
({forward}`UpperHalfPlane.torsionTheta_add` at $`r = 0`, $`s = 1`, $`r' = 1`, $`s' = 0`): it is the
value that the opposite convention $`e_N(S, T) = \tau_T^* g_S / g_S` would give to
$`(q^{1/N}, \zeta_N)`.

## Main definitions

* {forward}`TauCeti.thetaQuotient`: the theta quotient
  $`g(t) = t^{-m} \theta(t^N / a) / \theta(t^N)`.
* {forward}`UpperHalfPlane.torsionTheta`: the function $`G_T(u) = g(e^{2\pi i u})` of
  $`T = (r + s z) / N`.

## Main results

* {forward}`TauCeti.thetaQuotient_mul_left`: the shift law $`g(b t) = a^n b^{-m} g(t)` for
  $`b^N = q^n`.
* {forward}`TauCeti.meromorphicOn_thetaQuotient`,
  {forward}`TauCeti.meromorphicOrderAt_thetaQuotient`: $`g` is meromorphic on $`\mathbb{C}^x`, with
  divisor $`[N]^*(a) - [N]^*(1)` on $`\mathbb{C}^x / q^{\mathbb{Z}}`.
* {forward}`UpperHalfPlane.torsionTheta_add`: $`G_T(u + S) = \zeta_N^{r s' - r' s} G_T(u)`.
* {forward}`UpperHalfPlane.isEllipticFunction_torsionTheta`,
  {forward}`UpperHalfPlane.meromorphicOrderAt_torsionTheta`: $`G_T` is elliptic for
  $`\mathbb{Z} z + \mathbb{Z}`, with divisor $`[N]^*(T) - [N]^*(O)` on $`E_z`.
* {forward}`UpperHalfPlane.torsionTheta_one_zero_add_div`: the translation ratio
  $`G_{1/N}(u + z / N) = \zeta_N G_{1/N}(u)`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.8.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, Springer,
  1994, V.1.
-/

public noncomputable section

open Complex
open scoped Real

namespace TauCeti

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The *theta quotient* $`g(t) = t^{-m} \theta(t^N / a) / \theta(t^N)`, where
$`\theta(w) = \Theta_q(-w)` is the theta function of the Tate curve with parameter {lean}`q`
({name}`TauCeti.multTheta_eq_tateTheta_neg`). When $`a^N = q^m` it is invariant under
$`t \mapsto q t` ({forward}`TauCeti.thetaQuotient_mul_left` at $`b = q`), and over $`\mathbb{C}`,
for $`0 < \|q\| < 1` and $`N \ne 0`, its divisor on $`\mathbb{C}^x / q^{\mathbb{Z}}` is
$`[N]^*(a) - [N]^*(1)` ({forward}`TauCeti.meromorphicOrderAt_thetaQuotient`). -/
def thetaQuotient (q : 𝕜) (N : ℕ) (m : ℤ) (a t : 𝕜) : 𝕜 :=
  t ^ (-m) * (multTheta q (a⁻¹ * -t ^ N) / multTheta q (-t ^ N))

/-- The defining formula of the theta quotient. -/
theorem thetaQuotient_def (q : 𝕜) (N : ℕ) (m : ℤ) (a t : 𝕜) :
    thetaQuotient q N m a t = t ^ (-m) * (multTheta q (a⁻¹ * -t ^ N) / multTheta q (-t ^ N)) :=
  (rfl)

/-- The theta quotient as a function of $`t`:
$`g = t^{-m} \cdot \Theta_q(a^{-1} (-t^N)) / \Theta_q(-t^N)`. -/
theorem thetaQuotient_eq_mul_div (q : 𝕜) (N : ℕ) (m : ℤ) (a : 𝕜) :
    thetaQuotient q N m a = (fun t ↦ t ^ (-m)) *
      ((fun t ↦ multTheta q (a⁻¹ * -t ^ N)) / fun t ↦ multTheta q (-t ^ N)) :=
  (rfl)

/-- The theta quotient through the {lean}`q`-character: $`g(t) = t^{-m} / e_{a^{-1}}(-t^N)`, where
$`e_c(w) = \Theta_q(w) / \Theta_q(c w)` ({name}`TauCeti.qChar`). -/
theorem thetaQuotient_eq_zpow_mul_inv_qChar (q : 𝕜) (N : ℕ) (m : ℤ) (a t : 𝕜) :
    thetaQuotient q N m a t = t ^ (-m) * (qChar q a⁻¹ (-t ^ N))⁻¹ := by
  rw [thetaQuotient_def, qChar_def, inv_div]

/-- *The shift law of the theta quotient*: if $`b^N = q^n`, then $`g(b t) = a^n b^{-m} g(t)`. At
$`b = q` and $`n = N` the factor is $`a^N q^{-m}`, which is $`1` when $`a^N = q^m`. For
{lean}`N`-torsion points $`a^N = q^m` and $`b^N = q^n` of $`K^x / q^{\mathbb{Z}}`, the factor
$`a^n b^{-m}` is the ratio $`\tau_b^* g / g`. Once $`g` is identified with a function on the
Weierstrass curve, which is not done here, this ratio is $`e_N(b, a)` in the convention
$`e_N(S, T) = \tau_S^* g_T / g_T` of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic")}`TauCeti.Isogeny.weilPairing`.
-/
theorem thetaQuotient_mul_left {q a b t : 𝕜} {N : ℕ} {m n : ℤ} (hq : q ≠ 0) (ha : a ≠ 0)
    (ht : t ≠ 0) (hb : b ^ N = q ^ n) :
    thetaQuotient q N m a (b * t) = a ^ n * b ^ (-m) * thetaQuotient q N m a t := by
  rw [thetaQuotient_eq_zpow_mul_inv_qChar, thetaQuotient_eq_zpow_mul_inv_qChar, mul_pow, hb,
    ← mul_neg, qChar_zpow_mul hq (inv_ne_zero ha) (neg_ne_zero.mpr (pow_ne_zero N ht))]
  simp only [zpow_neg, mul_zpow, mul_inv_rev, inv_zpow', inv_inv]
  ring

end NormedField

section Complex

/-- For $`t \ne 0`, $`w \mapsto \Theta_q(c (-w^N))` is analytic at {lean}`t`. For $`1 \le \|q\|` it
vanishes near {lean}`t` ({name}`TauCeti.multTheta_eq_zero_of_one_le_norm`), and at $`c = 0` it is
constant. -/
private theorem analyticAt_multTheta_mul_neg_pow (q : ℂ) {t : ℂ} (ht : t ≠ 0) (c : ℂ) (N : ℕ) :
    AnalyticAt ℂ (fun w : ℂ ↦ multTheta q (c * -w ^ N)) t := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul]
    exact analyticAt_const
  have hw {w : ℂ} (hw : w ≠ 0) : c * -w ^ N ≠ 0 :=
    mul_ne_zero hc (neg_ne_zero.mpr (pow_ne_zero N hw))
  rcases lt_or_ge ‖q‖ 1 with hq | hq
  · exact (analyticOnNhd_multTheta hq _ (hw ht)).comp (f := fun w : ℂ ↦ c * -w ^ N) (x := t)
      (by fun_prop)
  refine (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (0 : ℂ)) t).congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds ht] with w (hw' : w ≠ 0)
  exact (multTheta_eq_zero_of_one_le_norm hq (hw hw')).symm

/-- The denominator $`w \mapsto \Theta_q(-w^N)` of the theta quotient is analytic at every
$`t \ne 0`. -/
private theorem analyticAt_multTheta_neg_pow (q : ℂ) {t : ℂ} (ht : t ≠ 0) (N : ℕ) :
    AnalyticAt ℂ (fun w : ℂ ↦ multTheta q (-w ^ N)) t := by
  simpa only [one_mul] using analyticAt_multTheta_mul_neg_pow q ht 1 N

/-- *The theta quotient is meromorphic on $`\mathbb{C}^x`*. (For $`1 \le \|q\|` it vanishes there.)
-/
theorem meromorphicOn_thetaQuotient (q : ℂ) (N : ℕ) (m : ℤ) (a : ℂ) :
    MeromorphicOn (thetaQuotient q N m a) {0}ᶜ := by
  intro t (ht : t ≠ 0)
  rw [thetaQuotient_eq_mul_div]
  exact (analyticAt_id.zpow ht).meromorphicAt.mul
    ((analyticAt_multTheta_mul_neg_pow q ht a⁻¹ N).meromorphicAt.div
      (analyticAt_multTheta_neg_pow q ht N).meromorphicAt)

open Classical in
/-- For $`\|q\| < 1`, $`N \ne 0` and $`t \ne 0`, the order of $`w \mapsto \Theta_q(a^{-1} (-w^N))`
at {lean}`t` is $`1` if $`t^N \in a q^{\mathbb{Z}}` and $`0` otherwise. At $`a = 0` the function is
the constant $`\Theta_q(0) = 1`. -/
private theorem meromorphicOrderAt_multTheta_inv_mul_neg_pow {q a t : ℂ} (hq : ‖q‖ < 1)
    (ht : t ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    meromorphicOrderAt (fun w : ℂ ↦ multTheta q (a⁻¹ * -w ^ N)) t =
      if ∃ k : ℤ, t ^ N = a * q ^ k then (1 : ℤ) else 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [ht, meromorphicOrderAt_const]
  have hw : a⁻¹ * -t ^ N ≠ 0 := mul_ne_zero (inv_ne_zero ha) (neg_ne_zero.mpr (pow_ne_zero N ht))
  have hd : HasDerivAt (fun w : ℂ ↦ a⁻¹ * -w ^ N) (a⁻¹ * -(N * t ^ (N - 1))) t :=
    (hasDerivAt_pow N t).neg.const_mul _
  have hk : (∃ k : ℤ, t ^ N = a * q ^ k) ↔ ∃ k : ℤ, a⁻¹ * -t ^ N = -q ^ k :=
    exists_congr fun k ↦ by rw [mul_neg, neg_inj, inv_mul_eq_iff_eq_mul₀ ha]
  have hord : meromorphicOrderAt (fun w : ℂ ↦ multTheta q (a⁻¹ * -w ^ N)) t =
      meromorphicOrderAt (multTheta q) (a⁻¹ * -t ^ N) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := multTheta q) (g := fun w ↦ a⁻¹ * -w ^ N)
      (by fun_prop) (by
        rw [hd.deriv]
        exact mul_ne_zero (inv_ne_zero ha)
          (neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hN) (pow_ne_zero _ ht))))
  rw [hord, meromorphicOrderAt_multTheta hq hw]
  simp only [hk]

open Classical in
/-- For $`\|q\| < 1`, $`N \ne 0` and $`t \ne 0`, the order of the denominator
$`w \mapsto \Theta_q(-w^N)` of the theta quotient at {lean}`t` is $`1` if $`t^N \in q^{\mathbb{Z}}`
and $`0` otherwise. -/
private theorem meromorphicOrderAt_multTheta_neg_pow {q t : ℂ} (hq : ‖q‖ < 1) (ht : t ≠ 0)
    {N : ℕ} (hN : N ≠ 0) :
    meromorphicOrderAt (fun w : ℂ ↦ multTheta q (-w ^ N)) t =
      if ∃ k : ℤ, t ^ N = q ^ k then (1 : ℤ) else 0 := by
  simpa only [inv_one, one_mul] using meromorphicOrderAt_multTheta_inv_mul_neg_pow (a := 1) hq ht hN

open Classical in
/-- *The divisor of the theta quotient*: for $`\|q\| < 1` and $`N \ne 0`, the order of $`g` at
$`t \ne 0` is $`1` if $`t^N \in a q^{\mathbb{Z}}`, minus $`1` if $`t^N \in q^{\mathbb{Z}}`. -/
theorem meromorphicOrderAt_thetaQuotient {q a t : ℂ} (hq : ‖q‖ < 1) (ht : t ≠ 0) {N : ℕ}
    (hN : N ≠ 0) (m : ℤ) :
    meromorphicOrderAt (thetaQuotient q N m a) t =
      (((if ∃ k : ℤ, t ^ N = a * q ^ k then 1 else 0) -
        (if ∃ k : ℤ, t ^ N = q ^ k then 1 else 0) : ℤ) : WithTop ℤ) := by
  rw [thetaQuotient_eq_mul_div, meromorphicOrderAt_mul_of_ne_zero (g := fun t : ℂ ↦ t ^ (-m))
      (analyticAt_id.zpow ht) (zpow_ne_zero _ ht),
    meromorphicOrderAt_div (analyticAt_multTheta_mul_neg_pow q ht a⁻¹ N).meromorphicAt
      (analyticAt_multTheta_neg_pow q ht N).meromorphicAt,
    meromorphicOrderAt_multTheta_inv_mul_neg_pow hq ht hN,
    meromorphicOrderAt_multTheta_neg_pow hq ht hN]
  split_ifs <;> simp

end Complex

end TauCeti

namespace UpperHalfPlane

open TauCeti

/-- The theta function $`G_T` of the {lean}`N`-torsion point $`T = (r + s z) / N` of
$`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})`, in the variable {lean}`u` of $`\mathbb{C}`. With
$`q = e^{2\pi i z}` and $`a = e^{2\pi i T}`, so that $`a^N = q^s`, it is $`G_T(u) = g(e^{2\pi i u})`
for the theta quotient $`g(t) = t^{-s} \theta(t^N / a) / \theta(t^N)`
({name}`TauCeti.thetaQuotient`). -/
def torsionTheta (z : ℍ) (N : ℕ) (r s : ℤ) (u : ℂ) : ℂ :=
  thetaQuotient (cexp (2 * π * I * z)) N s (cexp (2 * π * I * ((r + s * z) / N)))
    (cexp (2 * π * I * u))

/-- The defining formula of $`G_T`. -/
theorem torsionTheta_def (z : ℍ) (N : ℕ) (r s : ℤ) (u : ℂ) :
    torsionTheta z N r s u = thetaQuotient (cexp (2 * π * I * z)) N s
      (cexp (2 * π * I * ((r + s * z) / N))) (cexp (2 * π * I * u)) :=
  (rfl)

/-- *Translating $`G_T` by an {lean}`N`-torsion point*: for $`S = (r' + s' z) / N`,
$`G_T(u + S) = \zeta_N^{r s' - r' s} G_T(u)` with $`\zeta_N = e^{2\pi i / N}`. Once $`G_T` is
identified with a function $`g_T` on the Weierstrass curve of $`E_z` with divisor
$`[N]^*(T) - [N]^*(O)`, which is not done here, this factor is $`e_N(S, T)` in the convention
$`e_N(S, T) = \tau_S^* g_T / g_T` of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic")}`TauCeti.Isogeny.weilPairing`;
the opposite convention would give $`\zeta_N^{r' s - r s'}`. -/
theorem torsionTheta_add (z : ℍ) (N : ℕ) (r s r' s' : ℤ) (u : ℂ) :
    torsionTheta z N r s (u + (r' + s' * z) / N) =
      cexp (2 * π * I / N) ^ (r * s' - r' * s) * torsionTheta z N r s u := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [torsionTheta_def, thetaQuotient_def]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hb : cexp (2 * π * I * ((r' + s' * z) / N)) ^ N = cexp (2 * π * I * z) ^ s' := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_intCast_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨r', by field_simp; ring⟩
  rw [torsionTheta_def, torsionTheta_def, mul_add, Complex.exp_add,
    mul_comm (cexp (2 * π * I * u)),
    thetaQuotient_mul_left (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _) hb]
  simp only [← Complex.exp_intCast_mul, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- *$`G_T` is an elliptic function for $`\mathbb{Z} z + \mathbb{Z}`*: it is meromorphic on
$`\mathbb{C}`, as the theta quotient is meromorphic on $`\mathbb{C}^x`, and translation by
$`m z + n = (N n + N m z) / N` multiplies it by $`\zeta_N^{N (r m - n s)} = 1`
({name}`UpperHalfPlane.torsionTheta_add`). -/
theorem isEllipticFunction_torsionTheta (z : ℍ) (N : ℕ) (r s : ℤ) :
    z.periodPair.IsEllipticFunction (torsionTheta z N r s) where
  meromorphic u :=
    (meromorphicOn_thetaQuotient _ N s _ _ (exp_ne_zero (2 * π * I * u))).comp_analyticAt
      (g := fun u : ℂ ↦ cexp (2 * π * I * u)) (by fun_prop)
  periodic l hl u := by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
    rcases eq_or_ne N 0 with rfl | hN
    · simp [torsionTheta_def, thetaQuotient_def]
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hζ : cexp (2 * π * I / N) ^ (r * (N * m) - N * n * s) = 1 := by
      rw [← Complex.exp_intCast_mul]
      convert Complex.exp_int_mul_two_pi_mul_I (r * m - n * s) using 2
      push_cast
      field_simp
    have e : (m : ℂ) * z.periodPair.ω₁ + n * z.periodPair.ω₂ =
        (((N * n : ℤ) : ℂ) + ((N * m : ℤ) : ℂ) * z) / N := by
      rw [periodPair_ω₁, periodPair_ω₂]
      push_cast
      field_simp
      ring
    rw [e, torsionTheta_add, hζ, one_mul]

open Classical in
/-- *The divisor of $`G_T`*: for $`N \ne 0`, the order of $`G_T` at {lean}`u` is $`1` if
$`N u - T \in \mathbb{Z} z + \mathbb{Z}`, minus $`1` if $`N u \in \mathbb{Z} z + \mathbb{Z}`. So for
$`T \notin \mathbb{Z} z + \mathbb{Z}` the function $`G_T` has simple zeros on $`[N]^{-1}(T)` and
simple poles on $`E_z[N]`: its divisor on $`E_z` is $`[N]^*(T) - [N]^*(O)`. -/
theorem meromorphicOrderAt_torsionTheta (z : ℍ) {N : ℕ} (hN : N ≠ 0) (r s : ℤ) (u : ℂ) :
    meromorphicOrderAt (torsionTheta z N r s) u =
      (((if N * u - (r + s * z) / N ∈ z.periodPair.lattice then 1 else 0) -
        (if (N * u : ℂ) ∈ z.periodPair.lattice then 1 else 0) : ℤ) : WithTop ℤ) := by
  have hfun : torsionTheta z N r s = thetaQuotient (cexp (2 * π * I * z)) N s
      (cexp (2 * π * I * ((r + s * z) / N))) ∘ fun u : ℂ ↦ cexp (2 * π * I * u) :=
    funext fun v ↦ torsionTheta_def z N r s v
  have hd : HasDerivAt (fun u : ℂ ↦ cexp (2 * π * I * u)) (cexp (2 * π * I * u) * (2 * π * I)) u :=
    by simpa using ((hasDerivAt_id u).const_mul (2 * π * I)).cexp
  have hpow : cexp (2 * π * I * u) ^ N = cexp (2 * π * I * (N * u)) := by
    rw [← Complex.exp_natCast_mul]
    ring_nf
  have h₁ : (∃ k : ℤ, cexp (2 * π * I * (N * u)) =
        cexp (2 * π * I * ((r + s * z) / N)) * cexp (2 * π * I * z) ^ k) ↔
      N * u - (r + s * z) / N ∈ z.periodPair.lattice := by
    rw [← exists_cexp_eq_zpow_iff_mem_lattice_periodPair]
    refine exists_congr fun k ↦ ?_
    rw [mul_sub, Complex.exp_sub, div_eq_iff (exp_ne_zero _), mul_comm (cexp (2 * π * I * z) ^ k)]
  rw [hfun, meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop)
      (by rw [hd.deriv]; exact mul_ne_zero (exp_ne_zero _) two_pi_I_ne_zero),
    meromorphicOrderAt_thetaQuotient (norm_exp_two_pi_I_lt_one z) (exp_ne_zero _) hN s]
  simp only [hpow, h₁, exists_cexp_eq_zpow_iff_mem_lattice_periodPair]

/-- *The translation ratio $`G_{1/N}(u + z / N) = \zeta_N G_{1/N}(u)`*: for $`T = 1 / N`,
translation by $`z / N` multiplies $`G_T` by $`\zeta_N = e^{2\pi i / N}`. Under $`t = e^{2\pi i u}`
the points $`1 / N` and $`z / N` are $`\zeta_N` and $`q^{1/N} = e^{2\pi i z / N}`, and
$`G_T(u) = g_T(t)` with $`g_T(t) = \theta(t^N / \zeta_N) / \theta(t^N)`, so this is
$`g_T(q^{1/N} t) = \zeta_N g_T(t)`. Once $`G_T` is identified with a function on the Weierstrass
curve of $`E_z` with divisor $`[N]^*(T) - [N]^*(O)`, which is not done here, this ratio is
$`e_N(z / N, 1 / N) = e_N(q^{1/N}, \zeta_N) = \zeta_N` in the convention
$`e_N(S, T) = \tau_S^* g_T / g_T` of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic")}`TauCeti.Isogeny.weilPairing`,
and it is the ratio that fixes that convention. The exchanged ratio, translating $`G_{z / N}` by
$`1 / N`, is $`\zeta_N^{-1}` ({name}`UpperHalfPlane.torsionTheta_add` at $`r = 0`, $`s = 1`,
$`r' = 1`, $`s' = 0`). -/
theorem torsionTheta_one_zero_add_div (z : ℍ) (N : ℕ) (u : ℂ) :
    torsionTheta z N 1 0 (u + z / N) = cexp (2 * π * I / N) * torsionTheta z N 1 0 u := by
  simpa using torsionTheta_add z N 1 0 0 1 u

end UpperHalfPlane
