/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Pointed
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex Tate curve

For $`z` in the upper half-plane let $`q = e^{2\pi i z}`, and for $`x \in \mathbb{C}` let
$`t = e^{2\pi i x}`. The map $`x \mapsto t` carries the lattice $`\mathbb{Z} z + \mathbb{Z}` onto
$`q^{\mathbb{Z}}`, and this file shows that in the parameter $`t` the Weierstrass coordinates of the
lattice $`\mathbb{Z} z + \mathbb{Z}` become the Tate coordinates
$`X(t) = \sum_{n \in \mathbb{Z}} q^nt / (1 - q^nt)^2 - 2 s_1(q)` and
$`Y(t) = \sum_{n \in \mathbb{Z}} (q^nt)^2 / (1 - q^nt)^3 + s_1(q)`
({name}`TauCeti.tateUniformizationX`, {name}`TauCeti.tateUniformizationY`): for
$`x \notin \mathbb{Z} z + \mathbb{Z}`,

$`X(t) = (2\pi i)^{-2} \wp(x; \mathbb{Z} z + \mathbb{Z}) - 1 / 12` and
$`2 Y(t) + X(t) = (2\pi i)^{-3} \wp'(x; \mathbb{Z} z + \mathbb{Z})`.

The second identity says that the invariant differential $`dX / (2Y + X)` of the Tate curve is
$`dt / t = 2\pi i dx`. This is the bridge between the analytic theory of modular forms, whose
$`q`-expansions are taken in $`q = e^{2\pi i z}` against $`dx`, and the Tate curve
$`y^2 + x y = x^3 + a_4(q) x + a_6(q)` over $`\mathbb{Z}[[q]]`, whose expansions are taken against
$`dt / t`.

Both identities are proved by summing the lattice series of {forward_lean}`℘` and {forward_lean}`℘'`
along the rows $`m z + \mathbb{Z}`. A row is $`\sum_n (w + n)^{-2}` or $`\sum_n (w + n)^{-3}` at
$`w = x - m z`, whose exponential form in $`e^{2\pi i w} = q^{-m} t`
({name}`TauCeti.UpperHalfPlane.rowSum_eq_cexp`,
{name}`TauCeti.UpperHalfPlane.tsum_one_div_add_intCast_pow_three_eq_cexp`) is one term of the Tate
series. The rows of {forward_lean}`℘` through the multiples $`m z` are those of the series of
$`G_2`, which sum to $`2 \zeta(2) - 8 \pi^2 s_1(q)` (Mathlib's
{name}`EisensteinSeries.hasSum_e2Summand_symmetricIcc`), and
$`2 \zeta(2) = \pi^2 / 3 = -(2\pi i)^2 / 12` produces the constant $`-1 / 12`.

With $`g_2 = (2\pi i)^4 E_4 / 12`, $`g_3 = -(2\pi i)^6 E_6 / 216`, $`E_4 = 1 + 240 s_3(q)` and
$`E_6 = 1 - 504 s_5(q)`, the Weierstrass equation
$`\mathcal{P}'^2 = 4 \mathcal{P}^3 - g_2 \mathcal{P} - g_3` becomes the Tate equation
$`Y^2 + X Y = X^3 - 5 s_3(q) X - (5 s_3(q) + 7 s_5(q)) / 12`. Every unit $`q` of $`\mathbb{C}` with
$`\|q\| < 1` is $`e^{2\pi i z}` for some $`z \in \mathbb{H}`
({name}`TauCeti.UpperHalfPlane.exists_qParam_eq_iff` at width $`1`), and every unit
$`t \notin q^{\mathbb{Z}}` is $`e^{2\pi i x}` for some $`x \notin \mathbb{Z} z + \mathbb{Z}`
({name}`UpperHalfPlane.mem_zpowers_iff_mem_lattice_periodPair`), so the Tate coordinates satisfy the
Tate equation over $`\mathbb{C}` at every $`t \notin q^{\mathbb{Z}}`: the archimedean counterpart of
the non-archimedean equation
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Equation")}`TauCeti.equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers`.

The same identities, read as a change of variables, identify the curves themselves. The complex Tate
curve $`E_q : y^2 + x y = x^3 - 5 s_3(q) x - (5 s_3(q) + 7 s_5(q)) / 12`
({forward}`TauCeti.complexTateCurve`), whose coefficients for $`\|q\| < 1` are the sums at $`q` of
those of the Tate curve over $`\mathbb{Z}[[q]]`, is obtained from the Weierstrass model
$`y^2 = x^3 - (g_2 / 4) x - g_3 / 4` of $`\mathbb{C} / (\mathbb{Z} z + \mathbb{Z})` by the change of
variables $`(u, r, s, t) = (2\pi i, (2\pi i)^2 / 12, \pi i, 0)`
({forward}`TauCeti.complexTateVariableChange`); its discriminant is the modular discriminant
$`\Delta(z)`. Composing the exponential isomorphism
$`\mathbb{C} / (\mathbb{Z} z + \mathbb{Z}) \simeq \mathbb{C}^x / q^{\mathbb{Z}}`
({name}`UpperHalfPlane.latticeQuotientEquivZPowers`), the {forward_lean}`℘`-uniformisation
$`\mathbb{C} / (\mathbb{Z} z + \mathbb{Z}) \simeq E_z(\mathbb{C})`
({name}`PeriodPair.weierstrassPointEquiv`) and this change of variables gives the complex Tate
uniformisation $`\mathbb{C}^x / q^{\mathbb{Z}} \simeq E_q(\mathbb{C})`, a group isomorphism which
sends the class of every $`t \notin q^{\mathbb{Z}}` to the point $`(X(t), Y(t))`. Under it the root
of unity $`e^{2\pi i / N}` corresponds to the point $`1 / N` of $`E_z`, so the canonical
$`\mu_N \subset \mathbb{C}^x` of the Tate curve corresponds to the level structure of
{name}`UpperHalfPlane.pointedWeierstrassCurve`.

## Main definitions

* {forward}`TauCeti.complexTateCurve`: the Tate curve $`y^2 + x y = x^3 + a_4(q) x + a_6(q)` at
  $`q \in \mathbb{C}`.
* {forward}`TauCeti.complexTateVariableChange`: the change of variables from $`E_z` to the Tate
  curve.
* {forward}`UpperHalfPlane.complexTateUniformization`: the complex Tate uniformisation
  $`\mathbb{C}^x / q^{\mathbb{Z}} \simeq E_q(\mathbb{C})`.

## Main results

* {forward}`UpperHalfPlane.tateUniformizationX_eq_weierstrassP`:
  $`X(t) = (2\pi i)^{-2} \wp(x; \mathbb{Z} z + \mathbb{Z}) - 1 / 12`.
* {forward}`UpperHalfPlane.two_mul_tateUniformizationY_add_tateUniformizationX_eq_derivWeierstrassP`:
  $`2 Y(t) + X(t) = (2\pi i)^{-3} \wp'(x; \mathbb{Z} z + \mathbb{Z})`.
* {forward}`UpperHalfPlane.tateUniformizationY_eq_derivWeierstrassP_sub_weierstrassP`: the same
  identity solved for $`Y(t)`.
* {forward}`TauCeti.tateUniformizationY_sq_add_mul_eq_of_notMem_zpowers`: over $`\mathbb{C}`, the
  Tate coordinates satisfy the Tate equation at every $`t \notin q^{\mathbb{Z}}`.
* {forward}`TauCeti.hasSum_coeff_tateCurve_a₄`, {forward}`TauCeti.hasSum_coeff_tateCurve_a₆`: the
  coefficients of the complex Tate curve are the sums at $`q` of those of the Tate curve over
  $`\mathbb{Z}[[q]]`.
* {forward}`UpperHalfPlane.complexTateVariableChange_smul_weierstrassCurve`: the complex Tate curve
  at $`q = e^{2\pi i z}` is a change of variables of the Weierstrass curve of
  $`\mathbb{Z} z + \mathbb{Z}`.
* {forward}`UpperHalfPlane.complexTateCurve_Δ`: its discriminant is $`\Delta(z)`.
* {forward}`UpperHalfPlane.complexTateUniformization_mk_of_notMem_zpowers`: the complex Tate
  uniformisation sends the class of $`t \notin q^{\mathbb{Z}}` to $`(X(t), Y(t))`.
* {forward}`UpperHalfPlane.complexTateVariableChange_smul_pointedWeierstrassCurve`: the change of
  variables carries $`E_z` with the point $`1 / N` to the Tate curve with the image of
  $`e^{2\pi i / N}`.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Graduate Texts in
  Mathematics 151, Springer, 1994, Theorem V.1.1.
-/

public section

noncomputable section

open Complex PeriodPair
open scoped Real ArithmeticFunction.sigma

namespace UpperHalfPlane

open TauCeti TauCeti.UpperHalfPlane

/-- $`(2\pi i)^2 = -4\pi^2`. -/
private lemma two_pi_I_sq : (2 * π * Complex.I) ^ 2 = -(4 * π ^ 2) := by
  rw [mul_pow, Complex.I_sq]
  ring

/-- With $`q = e^{2\pi i z}` and $`t = e^{2\pi i x}`, the parameter of $`x - m z` is $`q^{-m} t`. -/
private lemma cexp_sub_intCast_mul (z : ℍ) {x : ℂ} {q t : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) (ht : (t : ℂ) = cexp (2 * π * Complex.I * x))
    (m : ℤ) : cexp (2 * π * Complex.I * (x - m * z)) = (q : ℂ) ^ (-m) * t := by
  rw [hq, ht]
  simpa [sub_eq_neg_add] using (Complex.exp_two_pi_mul_I_mul_zpow_mul_exp (-m) 0 x z).symm

/-- *The complex Tate uniformisation, first coordinate.* For $`z \in \mathbb{H}`,
$`q = e^{2\pi i z}`, a point $`x \notin \mathbb{Z} z + \mathbb{Z}` and its multiplicative parameter
$`t = e^{2\pi i x}`, the first Tate coordinate is
$`X(t) = (2\pi i)^{-2} \wp(x; \mathbb{Z} z + \mathbb{Z}) - 1 / 12`. -/
theorem tateUniformizationX_eq_weierstrassP (z : ℍ) {x : ℂ}
    (hx : x ∉ z.periodPair.lattice) {q t : ℂˣ} (hq : (q : ℂ) = cexp (2 * π * Complex.I * z))
    (ht : (t : ℂ) = cexp (2 * π * Complex.I * x)) :
    tateUniformizationX q t = ℘[z.periodPair] x / (2 * π * Complex.I) ^ 2 - 1 / 12 := by
  have hq₁ : ‖(q : ℂ)‖ < 1 := hq ▸ norm_exp_two_pi_I_lt_one z
  set S := ∑' n : ℤ, (q : ℂ) ^ n * t / (1 - (q : ℂ) ^ n * t) ^ 2
  -- the rows through `x` sum to `(2π i)² S`
  have hS : HasSum (fun m : ℤ ↦ rowSum (x - m * z)) ((2 * π * Complex.I) ^ 2 * S) := by
    have h := (summable_tateUniformizationX q hq₁ t).hasSum.mul_left ((2 * π * Complex.I) ^ 2)
    rw [← (Equiv.neg ℤ).hasSum_iff] at h
    refine h.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply]
    rw [rowSum_eq_cexp (sub_intCast_mul_mem_integerComplement z hx m),
      cexp_sub_intCast_mul z hq ht]
  -- the rows through the multiples of `z` are those of the series of `G₂`, which Mathlib sums
  -- symmetrically to `2 ζ(2) - 8 π² s₁(q)`
  have hG : HasSum (fun m : ℤ ↦ rowSum (m * z)) ((2 * π * Complex.I) ^ 2 * S - ℘[z.periodPair] x)
      (SummationFilter.symmetricIcc ℤ) :=
    ((hS.sub (hasSum_weierstrassP_periodPair_rows z x)).congr_fun fun m ↦
      (sub_sub_cancel _ _).symm).mono_left SummationFilter.le_atTop
  have h℘ := hG.unique ((EisensteinSeries.hasSum_e2Summand_symmetricIcc z).congr_fun fun m ↦ by
    simp [rowSum_def, EisensteinSeries.e2Summand, EisensteinSeries.eisSummand])
  rw [← hq, ← divisorSumAt_eq_tsum_pnat] at h℘
  -- `2 ζ(2) = π² / 3 = -(2π i)² / 12`
  rw [riemannZeta_two, two_pi_I_sq] at h℘
  have hπ : (4 * π ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero))
  rw [tateUniformizationX_def, two_pi_I_sq, show ℘[z.periodPair] x =
    -(4 * π ^ 2) * (S - 2 * divisorSumAt 1 (q : ℂ) + 1 / 12) by linear_combination -h℘,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr hπ)]
  ring

/-- *The complex Tate uniformisation, second coordinate.* For $`z \in \mathbb{H}`,
$`q = e^{2\pi i z}`, a point $`x \notin \mathbb{Z} z + \mathbb{Z}` and its multiplicative parameter
$`t = e^{2\pi i x}`, the Tate coordinates satisfy
$`2 Y(t) + X(t) = (2\pi i)^{-3} \wp'(x; \mathbb{Z} z + \mathbb{Z})`. Together with
{name}`UpperHalfPlane.tateUniformizationX_eq_weierstrassP` this says that the invariant differential
$`dX / (2Y + X)` of the Tate curve corresponds to $`dt / t = 2\pi i dx`. -/
theorem two_mul_tateUniformizationY_add_tateUniformizationX_eq_derivWeierstrassP (z : ℍ) {x : ℂ}
    (hx : x ∉ z.periodPair.lattice) {q t : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) (ht : (t : ℂ) = cexp (2 * π * Complex.I * x)) :
    2 * tateUniformizationY q t + tateUniformizationX q t =
      ℘'[z.periodPair] x / (2 * π * Complex.I) ^ 3 := by
  have hq₁ : ‖(q : ℂ)‖ < 1 := hq ▸ norm_exp_two_pi_I_lt_one z
  set Sx := ∑' n : ℤ, (q : ℂ) ^ n * t / (1 - (q : ℂ) ^ n * t) ^ 2
  set Sy := ∑' n : ℤ, ((q : ℂ) ^ n * t) ^ 2 / (1 - (q : ℂ) ^ n * t) ^ 3
  -- the rows of `℘'` sum to `(2π i)³ (2 Sy + Sx)`
  have hrows : HasSum (fun m : ℤ ↦ -2 * ∑' n : ℤ, 1 / (x - m * z + n) ^ 3)
      ((2 * π * Complex.I) ^ 3 * (2 * Sy + Sx)) := by
    have h := (((summable_tateUniformizationY q hq₁ t).hasSum.mul_left 2).add
      (summable_tateUniformizationX q hq₁ t).hasSum).mul_left ((2 * π * Complex.I) ^ 3)
    rw [← (Equiv.neg ℤ).hasSum_iff] at h
    refine h.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply]
    rw [tsum_one_div_add_intCast_pow_three_eq_cexp
      (sub_intCast_mul_mem_integerComplement z hx m), cexp_sub_intCast_mul z hq ht]
    -- `e (1 + e) / (1 - e)³ = 2 e² / (1 - e)³ + e / (1 - e)²`
    set e := (q : ℂ) ^ (-m) * t
    rcases eq_or_ne e 1 with he | he
    · simp [he]
    · have h₁ : 1 - e ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
      field_simp
      ring
  have h℘ := hrows.unique (hasSum_derivWeierstrassP_periodPair_rows z x)
  rw [tateUniformizationY_def, tateUniformizationX_def, ← h℘,
    mul_div_cancel_left₀ _ (pow_ne_zero 3 two_pi_I_ne_zero)]
  ring

/-- *The complex Tate uniformisation, second coordinate solved for $`Y`.* For $`z \in \mathbb{H}`,
$`q = e^{2\pi i z}`, a point $`x \notin \mathbb{Z} z + \mathbb{Z}` and its multiplicative parameter
$`t = e^{2\pi i x}`,
$`Y(t) = ((2\pi i)^{-3} \wp'(x; \mathbb{Z} z + \mathbb{Z}) - (2\pi i)^{-2} \wp(x; \mathbb{Z} z + \mathbb{Z}) + 1 / 12) / 2`.
-/
theorem tateUniformizationY_eq_derivWeierstrassP_sub_weierstrassP (z : ℍ) {x : ℂ}
    (hx : x ∉ z.periodPair.lattice) {q t : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) (ht : (t : ℂ) = cexp (2 * π * Complex.I * x)) :
    tateUniformizationY q t = (℘'[z.periodPair] x / (2 * π * Complex.I) ^ 3 -
      ℘[z.periodPair] x / (2 * π * Complex.I) ^ 2 + 1 / 12) / 2 := by
  rw [← two_mul_tateUniformizationY_add_tateUniformizationX_eq_derivWeierstrassP z hx hq ht,
    tateUniformizationX_eq_weierstrassP z hx hq ht]
  ring

end UpperHalfPlane

namespace TauCeti

open _root_.UpperHalfPlane

/-- *The Tate equation over $`\mathbb{C}`.* For units {lean}`q` and {lean}`t` of $`\mathbb{C}` with
$`\|q\| < 1` and $`t \notin q^{\mathbb{Z}}`, the Tate coordinates satisfy
$`Y^2 + X Y = X^3 - 5 s_3(q) X - (5 s_3(q) + 7 s_5(q)) / 12`. Its coefficients are those of the Tate
curve over $`\mathbb{Z}[[q]]`, $`a_4 = -5 s_3` and $`12 a_6 = -(5 s_3 + 7 s_5)`
({name}`TauCeti.tateCurve_a₄`, {name}`TauCeti.twelve_mul_tateCurve_a₆`), summed at {lean}`q`. -/
theorem tateUniformizationY_sq_add_mul_eq_of_notMem_zpowers (q t : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (ht : t ∉ Subgroup.zpowers q) :
    tateUniformizationY q t ^ 2 + tateUniformizationX q t * tateUniformizationY q t =
      tateUniformizationX q t ^ 3 - 5 * divisorSumAt 3 (q : ℂ) * tateUniformizationX q t -
        (5 * divisorSumAt 3 (q : ℂ) + 7 * divisorSumAt 5 (q : ℂ)) / 12 := by
  obtain ⟨z, hqz⟩ := (TauCeti.UpperHalfPlane.exists_qParam_eq_iff one_pos).mpr ⟨q.ne_zero, hq⟩
  rw [eq_comm, Function.Periodic.qParam, Complex.ofReal_one, div_one] at hqz
  set x := Function.Periodic.invQParam 1 t
  have htx : (t : ℂ) = cexp (2 * π * Complex.I * x) := by
    simpa [Function.Periodic.qParam] using
      (Function.Periodic.qParam_right_inv one_ne_zero t.ne_zero).symm
  have hx : x ∉ z.periodPair.lattice :=
    (mem_zpowers_iff_mem_lattice_periodPair z hqz htx).not.mp ht
  have hX := tateUniformizationX_eq_weierstrassP z hx hqz htx
  have hY := two_mul_tateUniformizationY_add_tateUniformizationX_eq_derivWeierstrassP z hx hqz htx
  have hE₄ := ModularForm.E₄_apply_eq_divisorSumAt z
  have hE₆ := ModularForm.E₆_apply_eq_divisorSumAt z
  rw [← hqz] at hE₄ hE₆
  have h := z.periodPair.derivWeierstrassP_sq x hx
  rw [g₂_periodPair, g₃_periodPair, hE₄, hE₆] at h
  set X := tateUniformizationX q t
  set Y := tateUniformizationY q t
  -- substitute `℘ = (2π i)² (X + 1 / 12)` and `℘' = (2π i)³ (2Y + X)`, with `(2π i)² = -4π²`
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h℘ : ℘[z.periodPair] x = -(4 * π ^ 2) * (X + 1 / 12) := by
    rw [hX, ← two_pi_I_sq]
    field_simp
    ring
  have h℘' : ℘'[z.periodPair] x ^ 2 = -(64 * π ^ 6) * (2 * Y + X) ^ 2 := by
    have h6 : (2 * π * Complex.I) ^ (3 * 2) = -(64 * π ^ 6) := by
      rw [mul_comm 3 2, pow_mul, two_pi_I_sq]
      ring
    rw [hY, div_pow, ← pow_mul, h6]
    field_simp
  rw [h℘, h℘'] at h
  have key : (256 * π ^ 6 : ℂ) * (Y ^ 2 + X * Y - (X ^ 3 - 5 * divisorSumAt 3 (q : ℂ) * X -
      (5 * divisorSumAt 3 (q : ℂ) + 7 * divisorSumAt 5 (q : ℂ)) / 12)) = 0 := by
    linear_combination (-1 : ℂ) * h
  rw [← sub_eq_zero]
  exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))

end TauCeti

/-! ### The complex Tate curve as a Weierstrass curve -/

namespace TauCeti

/-- The *complex Tate curve* $`y^2 + x y = x^3 - 5 s_3(q) x - (5 s_3(q) + 7 s_5(q)) / 12` at a
parameter $`q \in \mathbb{C}`, where $`s_k(q) = \sum_{n \ge 1} \sigma_k(n) q^n`
({name}`TauCeti.divisorSumAt`). For $`\|q\| < 1` its coefficients are the sums at {lean}`q` of those
of the Tate curve over $`\mathbb{Z}[[q]]` ({forward}`TauCeti.hasSum_coeff_tateCurve_a₄`,
{forward}`TauCeti.hasSum_coeff_tateCurve_a₆`). -/
def complexTateCurve (q : ℂ) : WeierstrassCurve ℂ where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -5 * divisorSumAt 3 q
  a₆ := -(5 * divisorSumAt 3 q + 7 * divisorSumAt 5 q) / 12

@[simp] lemma complexTateCurve_a₁ (q : ℂ) : (complexTateCurve q).a₁ = 1 := (rfl)
@[simp] lemma complexTateCurve_a₂ (q : ℂ) : (complexTateCurve q).a₂ = 0 := (rfl)
@[simp] lemma complexTateCurve_a₃ (q : ℂ) : (complexTateCurve q).a₃ = 0 := (rfl)

@[simp] lemma complexTateCurve_a₄ (q : ℂ) :
    (complexTateCurve q).a₄ = -5 * divisorSumAt 3 q := (rfl)

@[simp] lemma complexTateCurve_a₆ (q : ℂ) :
    (complexTateCurve q).a₆ = -(5 * divisorSumAt 3 q + 7 * divisorSumAt 5 q) / 12 := (rfl)

/-- For $`\|q\| < 1`, the coefficient $`a_4` of the complex Tate curve is the sum at {lean}`q` of
the coefficient $`a_4 \in \mathbb{Z}[[q]]` of the Tate curve. -/
theorem hasSum_coeff_tateCurve_a₄ {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n tateCurve.a₄ : ℤ) : ℂ) * q ^ n)
      (complexTateCurve q).a₄ := by
  rw [complexTateCurve_a₄, divisorSumAt_def]
  refine ((summable_divisorSumSeries 3 hq).hasSum.mul_left (-5)).congr_fun fun n ↦ ?_
  simp only [coeff_tateCurve_a₄, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
  ring

/-- For $`\|q\| < 1`, the coefficient $`a_6` of the complex Tate curve is the sum at {lean}`q` of
the coefficient $`a_6 \in \mathbb{Z}[[q]]` of the Tate curve, whose coefficients are the integers
$`-(5 \sigma_3(n) + 7 \sigma_5(n)) / 12`. -/
theorem hasSum_coeff_tateCurve_a₆ {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n tateCurve.a₆ : ℤ) : ℂ) * q ^ n)
      (complexTateCurve q).a₆ := by
  rw [complexTateCurve_a₆, divisorSumAt_def, divisorSumAt_def]
  refine ((((summable_divisorSumSeries 3 hq).hasSum.mul_left 5).add
    ((summable_divisorSumSeries 5 hq).hasSum.mul_left 7)).neg.div_const 12).congr_fun fun n ↦ ?_
  have h : (12 : ℂ) * ((PowerSeries.coeff n tateCurve.a₆ : ℤ) : ℂ) = -(5 * σ 3 n + 7 * σ 5 n) := by
    exact_mod_cast twelve_mul_coeff_tateCurve_a₆ n
  simp only [Int.cast_natCast]
  linear_combination (q ^ n / 12) * h

/-- The change of variables $`(u, r, s, t) = (2\pi i, (2\pi i)^2 / 12, \pi i, 0)`, which carries the
Weierstrass model $`y^2 = x^3 - (g_2 / 4) x - g_3 / 4` of
$`\mathbb{C} / (\mathbb{Z} z + \mathbb{Z})` to the complex Tate curve at $`q = e^{2\pi i z}`
({forward}`UpperHalfPlane.complexTateVariableChange_smul_weierstrassCurve`): in Tate coordinates
$`(X, Y)`, the Weierstrass coordinates are $`x = (2\pi i)^2 (X + 1 / 12)` and
$`y = (2\pi i)^3 (2 Y + X) / 2`. -/
def complexTateVariableChange : WeierstrassCurve.VariableChange ℂ where
  u := Units.mk0 (2 * π * Complex.I) two_pi_I_ne_zero
  r := (2 * π * Complex.I) ^ 2 / 12
  s := π * Complex.I
  t := 0

@[simp] lemma coe_complexTateVariableChange_u :
    (complexTateVariableChange.u : ℂ) = 2 * π * Complex.I := (rfl)

@[simp] lemma complexTateVariableChange_r :
    complexTateVariableChange.r = (2 * π * Complex.I) ^ 2 / 12 := (rfl)

@[simp] lemma complexTateVariableChange_s : complexTateVariableChange.s = π * Complex.I := (rfl)

@[simp] lemma complexTateVariableChange_t : complexTateVariableChange.t = 0 := (rfl)

end TauCeti

namespace UpperHalfPlane

open TauCeti WeierstrassCurve

/-- *The complex Tate curve is the Weierstrass curve of $`\mathbb{Z} z + \mathbb{Z}`.* For
$`z \in \mathbb{H}` and $`q = e^{2\pi i z}`, the change of variables
{name}`TauCeti.complexTateVariableChange` carries the curve $`y^2 = x^3 - (g_2 / 4) x - g_3 / 4` of
the lattice $`\mathbb{Z} z + \mathbb{Z}` to the Tate curve
$`y^2 + x y = x^3 - 5 s_3(q) x - (5 s_3(q) + 7 s_5(q)) / 12`. -/
theorem complexTateVariableChange_smul_weierstrassCurve (z : ℍ) {q : ℂ}
    (hq : q = cexp (2 * π * Complex.I * z)) :
    complexTateVariableChange • z.periodPair.weierstrassCurve = complexTateCurve q := by
  have hE₄ := ModularForm.E₄_apply_eq_divisorSumAt z
  have hE₆ := ModularForm.E₆_apply_eq_divisorSumAt z
  rw [← hq] at hE₄ hE₆
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI₆ : Complex.I ^ 6 = -1 := by norm_num [pow_succ]
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val, coe_complexTateVariableChange_u,
    complexTateVariableChange_r, complexTateVariableChange_s, complexTateVariableChange_t,
    PeriodPair.weierstrassCurve_a₁,
    PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₃,
    PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₆, g₂_periodPair, g₃_periodPair,
    complexTateCurve_a₁, complexTateCurve_a₂, complexTateCurve_a₃, complexTateCurve_a₄,
    complexTateCurve_a₆, hE₄, hE₆]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [I_sq, I_pow_four, hI₆]
  all_goals ring

/-- The discriminant of the complex Tate curve at $`q = e^{2\pi i z}` is the modular discriminant
$`\Delta(z) = q \prod (1 - q^n)^{24}`. -/
theorem complexTateCurve_Δ (z : ℍ) {q : ℂ} (hq : q = cexp (2 * π * Complex.I * z)) :
    (complexTateCurve q).Δ = ModularForm.discriminant z := by
  rw [← complexTateVariableChange_smul_weierstrassCurve z hq, variableChange_Δ,
    weierstrassCurve_Δ_periodPair]
  rw [Units.val_inv_eq_inv_val, coe_complexTateVariableChange_u]
  have hI : Complex.I ^ 12 = 1 := by norm_num [pow_succ]
  have hπ : (2 * π : ℂ) ^ 12 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero
    (by exact_mod_cast Real.pi_ne_zero))
  rw [inv_pow, mul_pow (2 * (π : ℂ)), hI, mul_one, inv_mul_cancel_left₀ hπ]

/-- *The complex Tate uniformisation* $`\mathbb{C}^x / q^{\mathbb{Z}} \simeq E_q(\mathbb{C})` onto
the points of the complex Tate curve at $`q = e^{2\pi i z}`, written additively on the source. It is
the exponential uniformisation
$`\mathbb{C} / (\mathbb{Z} z + \mathbb{Z}) \simeq \mathbb{C}^x / q^{\mathbb{Z}}` followed by
{forward_lean}`℘`-uniformisation $`\mathbb{C} / (\mathbb{Z} z + \mathbb{Z}) \simeq E_z(\mathbb{C})`
and the change of variables {name}`TauCeti.complexTateVariableChange`. Away from $`q^{\mathbb{Z}}`
it is given by the Tate coordinates
({forward}`UpperHalfPlane.complexTateUniformization_mk_of_notMem_zpowers`). -/
def complexTateUniformization (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) :
    Additive (ℂˣ ⧸ Subgroup.zpowers q) ≃+ (complexTateCurve q).toAffine.Point :=
  (latticeQuotientEquivZPowers z hq).symm.trans <| z.periodPair.weierstrassPointEquiv.trans <|
    (Affine.Point.addEquivVariableChange _ complexTateVariableChange).symm.trans <|
      AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
        (complexTateVariableChange_smul_weierstrassCurve z hq)

/-- *The complex Tate uniformisation on pointed curves.* The change of variables
{name}`TauCeti.complexTateVariableChange` carries $`E_z` with the point of {lean}`x` to the complex
Tate curve with the image of $`e^{2\pi i x}` under {name}`UpperHalfPlane.complexTateUniformization`.
-/
theorem complexTateVariableChange_smul_mk_weierstrassPoint (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) (x : ℂ) :
    complexTateVariableChange •
        (⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint x⟩ :
          PointedWeierstrassCurve ℂ) =
      ⟨complexTateCurve q, complexTateUniformization z hq
        (.ofMul ↑(Units.mk0 (cexp (2 * π * Complex.I * x)) (Complex.exp_ne_zero _)))⟩ := by
  refine PointedWeierstrassCurve.ext_cast
    (complexTateVariableChange_smul_weierstrassCurve z hq) ?_
  rw [PointedWeierstrassCurve.smul_point, complexTateUniformization]
  simp only [AddEquiv.trans_apply, latticeQuotientEquivZPowers_symm_ofMul,
    PeriodPair.weierstrassPointEquiv_mk,
    Affine.Point.coe_addEquivVariableChange_symm, AddEquiv.cast_apply]

/-- *The canonical $`\mu_N` of the Tate curve is the level structure $`1 / N` of $`E_z`.* The change
of variables {name}`TauCeti.complexTateVariableChange` carries $`E_z` with the point of $`1 / N` to
the complex Tate curve with the image of the root of unity $`e^{2\pi i / N}`. -/
theorem complexTateVariableChange_smul_pointedWeierstrassCurve (N : ℕ) (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) :
    complexTateVariableChange • z.pointedWeierstrassCurve N =
      ⟨complexTateCurve q, complexTateUniformization z hq
        (.ofMul ↑(Units.mk0 (cexp (2 * π * Complex.I / N)) (Complex.exp_ne_zero _)))⟩ := by
  rw [pointedWeierstrassCurve_def, complexTateVariableChange_smul_mk_weierstrassPoint z hq]
  simp only [mul_one_div]

end UpperHalfPlane

namespace TauCeti

open WeierstrassCurve

/-- For $`0 < \|q\| < 1` the complex Tate curve is an elliptic curve: it is a change of variables of
the Weierstrass curve of a lattice. -/
theorem isElliptic_complexTateCurve {q : ℂ} (hq₀ : q ≠ 0) (hq : ‖q‖ < 1) :
    (complexTateCurve q).IsElliptic := by
  obtain ⟨z, hz⟩ := (UpperHalfPlane.exists_qParam_eq_iff one_pos).mpr ⟨hq₀, hq⟩
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one] at hz
  rw [← _root_.UpperHalfPlane.complexTateVariableChange_smul_weierstrassCurve z hz.symm]
  infer_instance

/-- For units {lean}`q` and {lean}`t` of $`\mathbb{C}` with $`\|q\| < 1` and
$`t \notin q^{\mathbb{Z}}`, the Tate coordinates $`(X(t), Y(t))` are a nonsingular point of the
complex Tate curve. -/
theorem nonsingular_complexTateCurve (q t : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (ht : t ∉ Subgroup.zpowers q) :
    (complexTateCurve q).toAffine.Nonsingular (tateUniformizationX q t)
      (tateUniformizationY q t) := by
  have := isElliptic_complexTateCurve q.ne_zero hq
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  simp only [complexTateCurve_a₁, complexTateCurve_a₂, complexTateCurve_a₃, complexTateCurve_a₄,
    complexTateCurve_a₆]
  linear_combination tateUniformizationY_sq_add_mul_eq_of_notMem_zpowers q t hq ht

end TauCeti

namespace UpperHalfPlane

open TauCeti WeierstrassCurve

/-- *The complex Tate uniformisation in Tate coordinates.* For $`z \in \mathbb{H}`,
$`q = e^{2\pi i z}` and a unit $`t \notin q^{\mathbb{Z}}`,
{name}`UpperHalfPlane.complexTateUniformization` sends the class of {lean}`t` to the point
$`(X(t), Y(t))` of the complex Tate curve given by the Tate coordinate series. -/
theorem complexTateUniformization_mk_of_notMem_zpowers (z : ℍ) {q : ℂˣ}
    (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) {t : ℂˣ} (ht : t ∉ Subgroup.zpowers q)
    (h : (complexTateCurve q).toAffine.Nonsingular (tateUniformizationX q t)
      (tateUniformizationY q t)) :
    complexTateUniformization z hq (.ofMul ↑t) = .some _ _ h := by
  set x := Function.Periodic.invQParam 1 (t : ℂ)
  have htx : (t : ℂ) = cexp (2 * π * Complex.I * x) := by
    simpa [Function.Periodic.qParam] using
      (Function.Periodic.qParam_right_inv one_ne_zero t.ne_zero).symm
  have hx : x ∉ z.periodPair.lattice :=
    (mem_zpowers_iff_mem_lattice_periodPair z hq htx).not.mp ht
  have hpt := complexTateVariableChange_smul_mk_weierstrassPoint z hq x
  have hxt : Units.mk0 (cexp (2 * π * Complex.I * x)) (Complex.exp_ne_zero _) = t :=
    Units.ext htx.symm
  rw [hxt, z.periodPair.weierstrassPoint_of_notMem hx] at hpt
  -- in Tate coordinates, `℘ = (2π i)² (X + 1 / 12)` and `℘' / 2 = (2π i)³ (2 Y + X) / 2`
  have hcoord := (PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff
    complexTateVariableChange (z.periodPair.nonsingular_weierstrassP hx) h).mpr
    ⟨complexTateVariableChange_smul_weierstrassCurve z hq, ?_, ?_⟩
  · exact PointedWeierstrassCurve.mk_inj.mp (hpt.symm.trans hcoord)
  · rw [coe_complexTateVariableChange_u, complexTateVariableChange_r,
      tateUniformizationX_eq_weierstrassP z hx hq htx]
    field_simp
    ring
  · rw [coe_complexTateVariableChange_u, complexTateVariableChange_s, complexTateVariableChange_t]
    have hY := two_mul_tateUniformizationY_add_tateUniformizationX_eq_derivWeierstrassP z hx hq htx
    rw [eq_div_iff (pow_ne_zero 3 two_pi_I_ne_zero)] at hY
    linear_combination hY / 2

end UpperHalfPlane
