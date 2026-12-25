/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AddCharacter.LiftTrace
public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.LSeries.MonicPolynomial
public import TauCeti.NumberTheory.MulChar.LiftNorm
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
import TauCeti.FieldTheory.Minpoly.Inv
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.Norm.Minpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L`-polynomial of a Kloosterman sum and the lifting relation

Let $`F` be a finite field with $`q` elements, $`\chi` a multiplicative and $`\psi` a nontrivial
additive character of $`F` with values in an integral domain, and $`a, b \in F`. For a monic
polynomial $`g` of degree $`d` with roots $`\alpha_1, \ldots, \alpha_d` (in a splitting field), the
Kloosterman weight is

$`\kappa(g) = \chi(\alpha_1 \cdots \alpha_d) \cdot \psi(a \sum \alpha_i + b \sum \alpha_i^{-1})`,

read off from the coefficients of $`g = X^d + \cdots + c_1 X + c_0` as
$`\chi((-1)^d c_0) \cdot \psi(-a \cdot \operatorname{nextCoeff}(g) - b \cdot c_1 / c_0)`
({forward}`MulChar.kloostermanWeight`). It vanishes when $`c_0 = 0`, because $`\chi(0) = 0`. It is
multiplicative on monic polynomials, its value at $`X - c` is $`\chi(c) \psi(a c + b c^{-1})`, and
its $`L`-series is the quadratic polynomial

$`L(\kappa, T) = 1 + K(\chi, \psi; a, b) T + \chi(-b / a) q T^2`

whenever $`(a, b) \ne (0, 0)` ({forward}`TauCeti.lSeries_kloostermanWeight_eq`): the coefficient of
$`T` is the Kloosterman sum, the coefficient of $`T^2` comes from the single $`c_0 = -b / a` for
which the sum over $`c_1` does not cancel, and in degree at least three a coefficient that enters
$`\kappa` only through an additive character with nonzero frequency is free. For $`a = 0` the
coefficient of $`T^2` is $`\chi(0) q = 0`, through Lean's convention $`-b / 0 = 0`.

Over a finite extension $`E / F` of degree $`n`, the lifted sum of $`\kappa` is the Kloosterman sum
of the lifted characters $`\chi \circ N_{E/F}` and $`\psi \circ \operatorname{Tr}_{E/F}`
({forward}`TauCeti.extensionSum_kloostermanWeight`), because $`\operatorname{Tr}_{E/F}(\alpha^{-1})`
is read off from the reversed minimal polynomial of $`\alpha`. The root-power identity then gives
the *lifting relation* ({forward}`TauCeti.kloostermanSum_lift`): if
$`\omega_1 + \omega_2 = -K(\chi, \psi; a, b)` and $`\omega_1 \omega_2 = \chi(-b / a) q`, so that
$`L(\kappa, T) = (1 - \omega_1 T)(1 - \omega_2 T)`, then

$`K(\chi \circ N_{E/F}, \psi \circ \operatorname{Tr}_{E/F}; a, b) = -(\omega_1^n + \omega_2^n)`.

Combined with a uniform point-count bound, this is the route to Weil's bound
$`|K(\chi, \psi; a, b)| \le 2 \sqrt{q}`.

## Main definitions

* {forward}`MulChar.kloostermanWeight`: the weight
  $`g \mapsto \chi((-1)^{\deg g} \cdot g(0)) \cdot \psi(-a \cdot \operatorname{nextCoeff}(g) - b \cdot g'(0) / g(0))`
  on $`F[X]`.

## Main results

* {forward}`MulChar.kloostermanWeight_X_sub_C`: $`\kappa(X - c) = \chi(c) \psi(a c + b c^{-1})`.
* {forward}`MulChar.isMonicMultiplicative_kloostermanWeight`: $`\kappa` is multiplicative on monic
  polynomials.
* {forward}`MulChar.coeff_one_lSeries_kloostermanWeight`: the coefficient of $`T` is
  $`K(\chi, \psi; a, b)`.
* {forward}`MulChar.coeff_two_lSeries_kloostermanWeight`: the coefficient of $`T^2` is
  $`\chi(-b / a) q`.
* {forward}`MulChar.coeff_lSeries_kloostermanWeight_eq_zero`: the coefficients of $`T^d`,
  $`d \ge 3`, vanish.
* {forward}`TauCeti.lSeries_kloostermanWeight_eq`:
  $`L(\kappa, T) = 1 + K(\chi, \psi; a, b) T + \chi(-b / a) q T^2`.
* {forward}`TauCeti.extensionSum_kloostermanWeight`: the lifted sum of $`\kappa` over $`E` is
  $`K(\chi \circ N_{E/F}, \psi \circ \operatorname{Tr}_{E/F}; a, b)`.
* {forward}`TauCeti.kloostermanSum_lift`: the lifting relation
  $`K(\chi \circ N_{E/F}, \psi \circ \operatorname{Tr}_{E/F}; a, b) = -(\omega_1^{[E : F]} + \omega_2^{[E : F]})`.

## References

* R. Lidl and H. Niederreiter, _Finite Fields_, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Chapter 5, §5.5.
* H. Iwaniec and E. Kowalski, _Analytic Number Theory_, AMS Colloquium Publications 53, 2004,
  §11.7.
-/

public section

open Finset Polynomial

namespace MulChar

section Weight

variable {F R : Type*} [Field F] [CommMonoidWithZero R]

/-- The *Kloosterman weight*
$`\kappa(g) = \chi((-1)^{\deg g} \cdot g(0)) \cdot \psi(-a \cdot \operatorname{nextCoeff}(g) - b \cdot g'(0) / g(0))`
on $`F[X]`, where $`g'(0)` is the coefficient of {name}`X` in {lean}`g`. For a monic {lean}`g` with
roots $`\alpha_i`, $`(-1)^{\deg g} \cdot g(0) = \prod \alpha_i`,
$`-\operatorname{nextCoeff}(g) = \sum \alpha_i` and, when $`g(0) \ne 0`,
$`-g'(0) / g(0) = \sum \alpha_i^{-1}`, so
$`\kappa(g) = \chi(\prod \alpha_i) \psi(a \sum \alpha_i + b \sum \alpha_i^{-1})`. Its $`L`-series is
the $`L`-polynomial of the Kloosterman sum $`K(\chi, \psi; a, b)`. -/
noncomputable def kloostermanWeight (χ : MulChar F R) (ψ : AddChar F R) (a b : F) (g : F[X]) :
    R :=
  χ ((-1) ^ g.natDegree * g.coeff 0) * ψ (-(a * g.nextCoeff) - b * (g.coeff 1 / g.coeff 0))

variable (χ : MulChar F R) (ψ : AddChar F R) (a b : F)

/-- Evaluation formula for {name}`MulChar.kloostermanWeight`. -/
theorem kloostermanWeight_apply (g : F[X]) :
    χ.kloostermanWeight ψ a b g =
      χ ((-1) ^ g.natDegree * g.coeff 0) * ψ (-(a * g.nextCoeff) - b * (g.coeff 1 / g.coeff 0)) :=
  (rfl)

/-- {name}`MulChar.kloostermanWeight` sends $`1` to $`1`. -/
@[simp]
theorem kloostermanWeight_one : χ.kloostermanWeight ψ a b 1 = 1 := by
  rw [kloostermanWeight_apply, ← C_1, nextCoeff_C_eq_zero, coeff_C_zero,
    coeff_C_of_ne_zero one_ne_zero]
  simp

/-- On {lean}`X - C c`, {name}`MulChar.kloostermanWeight` evaluates to the Kloosterman summand
{lean}`χ c * ψ (a * c + b * c⁻¹)`. -/
@[simp]
theorem kloostermanWeight_X_sub_C (c : F) :
    χ.kloostermanWeight ψ a b (X - C c) = χ c * ψ (a * c + b * c⁻¹) := by
  rw [kloostermanWeight_apply, natDegree_X_sub_C, nextCoeff_X_sub_C]
  simp only [pow_one, coeff_sub, coeff_X_zero, zero_sub, neg_one_mul, neg_neg,
    coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte, sub_zero]
  congr 2
  rw [div_neg, one_div]
  ring

/-- {name}`MulChar.kloostermanWeight` is multiplicative on monic polynomials. -/
theorem isMonicMultiplicative_kloostermanWeight :
    TauCeti.Polynomial.IsMonicMultiplicative (χ.kloostermanWeight ψ a b) := by
  refine TauCeti.Polynomial.isMonicMultiplicative_iff.2
    ⟨χ.kloostermanWeight_one ψ a b, fun g h hg hh ↦ ?_⟩
  have hsign : (-1 : F) ^ (g * h).natDegree * (g * h).coeff 0 =
      ((-1) ^ g.natDegree * g.coeff 0) * ((-1) ^ h.natDegree * h.coeff 0) := by
    rw [hg.natDegree_mul hh, pow_add, mul_coeff_zero]
    ring
  -- If `g(0) = 0` or `h(0) = 0`, both sides vanish because `χ(0) = 0`.
  rcases eq_or_ne (g.coeff 0) 0 with hg0 | hg0
  · simp [kloostermanWeight_apply, hg0]
  rcases eq_or_ne (h.coeff 0) 0 with hh0 | hh0
  · simp [kloostermanWeight_apply, hh0]
  have hratio : (g * h).coeff 1 / (g * h).coeff 0 =
      g.coeff 1 / g.coeff 0 + h.coeff 1 / h.coeff 0 := by
    rw [mul_coeff_one, mul_coeff_zero]
    field_simp
    ring
  rw [kloostermanWeight_apply, kloostermanWeight_apply, kloostermanWeight_apply, hsign, map_mul,
    hg.nextCoeff_mul hh, hratio, mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- The value of {name}`MulChar.kloostermanWeight` on the monic polynomial of degree $`k + 2` with
lower coefficients {lean}`c`. -/
private theorem kloostermanWeight_monicOfCoeff {k : ℕ} (c : Fin (k + 2) → F) :
    χ.kloostermanWeight ψ a b (TauCeti.Polynomial.monicOfCoeff c) =
      χ ((-1) ^ (k + 2) * c 0) * ψ (-(a * c (Fin.last (k + 1))) - b * (c 1 / c 0)) := by
  have hdeg := TauCeti.Polynomial.natDegree_monicOfCoeff c
  have h0 : (TauCeti.Polynomial.monicOfCoeff c).coeff 0 = c 0 := by
    simpa using TauCeti.Polynomial.coeff_monicOfCoeff c 0
  have h1 : (TauCeti.Polynomial.monicOfCoeff c).coeff 1 = c 1 := by
    simpa using TauCeti.Polynomial.coeff_monicOfCoeff c 1
  have hnext : (TauCeti.Polynomial.monicOfCoeff c).nextCoeff = c (Fin.last (k + 1)) := by
    rw [nextCoeff_of_natDegree_pos (by omega), hdeg]
    simpa using TauCeti.Polynomial.coeff_monicOfCoeff c (Fin.last (k + 1))
  rw [kloostermanWeight_apply, hdeg, h0, h1, hnext]

end Weight

section LSeries

variable {F R : Type*} [Field F] [Finite F]

/-- The coefficient of $`T` in the $`L`-series $`L(\kappa, T)` of $`\kappa` =
{lean}`χ.kloostermanWeight ψ a b` is the Kloosterman sum $`K(\chi, \psi; a, b)`. -/
theorem coeff_one_lSeries_kloostermanWeight [CommSemiring R] (χ : MulChar F R)
    (ψ : AddChar F R) (a b : F) :
    PowerSeries.coeff 1 (TauCeti.Polynomial.lSeries (χ.kloostermanWeight ψ a b)) =
      TauCeti.kloostermanSum χ ψ a b := by
  classical
  have := Fintype.ofFinite F
  rw [TauCeti.Polynomial.coeff_one_lSeries, TauCeti.kloostermanSum_def]
  simp_rw [kloostermanWeight_X_sub_C]
  rw [χ.sum_mul_eq_sum_units fun x ↦ ψ (a * x + b * x⁻¹)]
  simp

variable [CommRing R] [IsDomain R]

/-- For a nontrivial additive character {lean}`ψ` and $`(a, b) \ne (0, 0)`, the coefficient of
$`T^2` in the $`L`-series $`L(\kappa, T)` of $`\kappa` = {lean}`χ.kloostermanWeight ψ a b` is
$`\chi(-b / a) q`. Only $`g = X^2 + c_1 X + c_0` with $`c_0 = -b / a` survive the sum over $`c_1`.
For $`a = 0` it is $`\chi(0) q = 0`. -/
theorem coeff_two_lSeries_kloostermanWeight (χ : MulChar F R) {ψ : AddChar F R} (hψ : ψ ≠ 1)
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    PowerSeries.coeff 2 (TauCeti.Polynomial.lSeries (χ.kloostermanWeight ψ a b)) =
      χ (-b / a) * Nat.card F := by
  classical
  have := Fintype.ofFinite F
  rw [TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff,
    ← (Fin.consEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Equiv.funUnique (Fin 1) F).symm.sum_comp, Fin.consEquiv_apply,
    kloostermanWeight_monicOfCoeff (k := 0)]
  -- For fixed `c₀`, the sum over `c₁` is `χ(c₀)` times the sum of `ψ(-(a + b / c₀) c₁)`.
  have hinner (c₀ : F) : ∑ c₁ : F, χ c₀ * ψ (-(a * c₁) - b * (c₁ / c₀)) =
      if c₀ = -b / a then χ (-b / a) * Nat.card F else 0 := by
    have hsum := AddChar.sum_mulShift (-(a + b / c₀)) (AddChar.IsPrimitive.of_ne_one hψ)
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun c₁ _ ↦ by rw [show -(a * c₁) - b * (c₁ / c₀) =
        c₁ * -(a + b / c₀) by ring], hsum, Nat.card_eq_fintype_card]
    rcases eq_or_ne c₀ 0 with rfl | hc₀
    · rw [χ.map_zero, zero_mul]
      split_ifs with h
      · rw [← h, χ.map_zero, zero_mul]
      · rfl
    have hiff : -(a + b / c₀) = 0 ↔ c₀ = -b / a := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp [hc₀, hab.resolve_left (not_not.2 rfl)]
      · rw [neg_eq_zero, eq_div_iff ha]
        field_simp
        constructor <;> intro h <;> linear_combination h
    split_ifs with h₁ h₂ h₂
    · rw [h₂]
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · simp
  have hc (x y : F) :
      (Fin.cons x ((Equiv.funUnique (Fin 1) F).symm y) : Fin 2 → F) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  simp only [hc, zero_add, Fin.last]
  simp [hinner]

/-- For a nontrivial additive character {lean}`ψ` and $`(a, b) \ne (0, 0)`, the coefficient of
$`T^d` in the $`L`-series $`L(\kappa, T)` of $`\kappa` = {lean}`χ.kloostermanWeight ψ a b` vanishes
for every $`d \ge 3`. For $`a \ne 0` the coefficient of $`X^{d - 1}` enters the weight only through
$`\psi(-a \cdot c_{d-1})`, and for $`a = 0` the coefficient of {name}`X` enters it only through
$`\psi(-b \cdot c_1 / c_0)`; summing over that free coefficient gives zero. -/
theorem coeff_lSeries_kloostermanWeight_eq_zero (χ : MulChar F R) {ψ : AddChar F R} (hψ : ψ ≠ 1)
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) {d : ℕ} (hd : 3 ≤ d) :
    PowerSeries.coeff d (TauCeti.Polynomial.lSeries (χ.kloostermanWeight ψ a b)) = 0 := by
  classical
  have := Fintype.ofFinite F
  have hprim := AddChar.IsPrimitive.of_ne_one hψ
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 + 2 := ⟨d - 3, by omega⟩
  rw [TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff]
  simp_rw [kloostermanWeight_monicOfCoeff]
  rw [← (Fin.consEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c₀ _ ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha
  · -- For `a = 0`, sum over the coefficient `c₁` of `X`.
    have hb := hab.resolve_left (not_not.2 rfl)
    rw [← (Fin.consEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_one, zero_mul, neg_zero, zero_sub]
    rw [← Finset.mul_sum]
    rcases eq_or_ne c₀ 0 with rfl | hc₀
    · simp
    rw [Finset.sum_congr rfl fun c₁ _ ↦ by rw [show -(b * (c₁ / c₀)) = c₁ * -(b / c₀) by ring],
      AddChar.sum_mulShift _ hprim, ite_eq_right (neg_ne_zero.2 (div_ne_zero hb hc₀)),
      Nat.cast_zero, mul_zero]
  · -- For `a ≠ 0`, sum over the coefficient `t` of `X ^ (d - 1)`.
    rw [← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hlast (t : F) :
        (Fin.cons c₀ (Fin.snoc r t) : Fin (k + 1 + 2) → F) (Fin.last (k + 1 + 1)) = t := by
      rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    have hone (t : F) : (Fin.cons c₀ (Fin.snoc r t) : Fin (k + 1 + 2) → F) 1 = r 0 := by
      rw [Fin.cons_one, ← Fin.castSucc_zero, Fin.snoc_castSucc]
    simp only [Fin.consEquiv_apply, Fin.snocEquiv_apply, Fin.cons_zero, hlast, hone]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun t _ ↦ by
      rw [show -(a * t) - b * (r 0 / c₀) = t * -a + -(b * (r 0 / c₀)) by ring,
        AddChar.map_add_eq_mul], ← Finset.sum_mul, AddChar.sum_mulShift _ hprim,
      ite_eq_right (neg_ne_zero.2 ha), Nat.cast_zero, zero_mul, mul_zero]

end LSeries

end MulChar

namespace TauCeti

/-- *The Kloosterman $`L`-polynomial.* For a nontrivial additive character {lean}`ψ` with values in
an integral domain and $`(a, b) \ne (0, 0)`,
$`L(\kappa, T) = 1 + K(\chi, \psi; a, b) T + \chi(-b / a) q T^2`, where $`\kappa` is
{lean}`χ.kloostermanWeight ψ a b`. -/
theorem lSeries_kloostermanWeight_eq {F R : Type*} [Field F] [Finite F] [CommRing R] [IsDomain R]
    (χ : MulChar F R) {ψ : AddChar F R} (hψ : ψ ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    Polynomial.lSeries (χ.kloostermanWeight ψ a b) =
      1 + PowerSeries.C (kloostermanSum χ ψ a b) * PowerSeries.X +
        PowerSeries.C (χ (-b / a) * Nat.card F) * PowerSeries.X ^ 2 := by
  ext d
  rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_C_mul_X_pow]
  rcases d with _ | _ | _ | k
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.constantCoeff_lSeries_of_isMonicMultiplicative
        (χ.isMonicMultiplicative_kloostermanWeight ψ a b)]
    simp
  · simp [χ.coeff_one_lSeries_kloostermanWeight ψ a b]
  · simp [χ.coeff_two_lSeries_kloostermanWeight hψ hab]
  · simp [χ.coeff_lSeries_kloostermanWeight_eq_zero hψ hab (by omega : 3 ≤ k + 3)]

section Lift

/-- The lifted sum {lean}`TauCeti.Polynomial.extensionSum E (χ.kloostermanWeight ψ a b)` over a
finite extension $`E / F` is the Kloosterman sum
$`K(\chi \circ N_{E/F}, \psi \circ \operatorname{Tr}_{E/F}; a, b)` of the lifted characters. -/
theorem extensionSum_kloostermanWeight {F : Type*} [Field F] (E : Type*) [Field E] [Finite E]
    [Algebra F E] {R : Type*} [CommSemiring R] (χ : MulChar F R) (ψ : AddChar F R) (a b : F) :
    Polynomial.extensionSum E (χ.kloostermanWeight ψ a b) =
      kloostermanSum (χ.liftNorm E) (ψ.liftTrace E) (algebraMap F E a) (algebraMap F E b) := by
  classical
  have := Fintype.ofFinite E
  have : Module.Finite F E := .of_finite
  simp_rw [Polynomial.extensionSum_def, kloostermanSum_def, Units.val_inv_eq_inv_val]
  rw [← (χ.liftNorm E).sum_mul_eq_sum_units fun x ↦
      ψ.liftTrace E (algebraMap F E a * x + algebraMap F E b * x⁻¹)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let P := minpoly F α
  -- `Tr(α⁻¹)` is read off from `minpoly F α⁻¹`, whose second coefficient is `P'(0) / P(0)`.
  have htrace : Algebra.trace F E (algebraMap F E a * α + algebraMap F E b * α⁻¹) =
      (Module.finrank F E / P.natDegree) •
        (-(a * P.nextCoeff) - b * (P.coeff 1 / P.coeff 0)) := by
    rw [map_add, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
      trace_eq_finrank_mul_minpoly_nextCoeff F α, trace_eq_finrank_mul_minpoly_nextCoeff F α⁻¹,
      TauCeti.IntermediateField.adjoin_simple_inv, TauCeti.minpoly.nextCoeff_inv,
      ← IntermediateField.finrank_div_natDegree_minpoly,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    ring
  rw [MulChar.kloostermanWeight_apply, mul_pow, ← map_pow, ← AddChar.map_nsmul_eq_pow,
    ← Algebra.norm_eq_coeff_zero_minpoly_pow, ← htrace, MulChar.liftNorm_apply,
    AddChar.liftTrace_apply]

/-- *The lifting relation for Kloosterman sums.* Let {lean}`ψ` be a nontrivial additive character
with values in an integral domain, $`(a, b) \ne (0, 0)`, and let $`\omega_1, \omega_2` be the
reciprocal roots of the Kloosterman $`L`-polynomial: $`\omega_1 + \omega_2 = -K(\chi, \psi; a, b)`
and $`\omega_1 \omega_2 = \chi(-b / a) q`. Then over every finite extension $`E / F`,
$`K(\chi \circ N_{E/F}, \psi \circ \operatorname{Tr}_{E/F}; a, b) = -(\omega_1^{[E : F]} + \omega_2^{[E : F]})`.
-/
theorem kloostermanSum_lift {F : Type*} [Field F] [Finite F] (E : Type*) [Field E] [Finite E]
    [Algebra F E] {R : Type*} [CommRing R] [IsDomain R] (χ : MulChar F R) {ψ : AddChar F R}
    (hψ : ψ ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) {ω₁ ω₂ : R}
    (hadd : ω₁ + ω₂ = -kloostermanSum χ ψ a b) (hmul : ω₁ * ω₂ = χ (-b / a) * Nat.card F) :
    kloostermanSum (χ.liftNorm E) (ψ.liftTrace E) (algebraMap F E a) (algebraMap F E b) =
      -(ω₁ ^ Module.finrank F E + ω₂ ^ Module.finrank F E) := by
  have hL : Polynomial.lSeries (χ.kloostermanWeight ψ a b) =
      ∏ i : Fin 2, (1 - PowerSeries.C (![ω₁, ω₂] i) * PowerSeries.X) := by
    rw [lSeries_kloostermanWeight_eq χ hψ hab, Fin.prod_univ_two, ← hmul,
      show kloostermanSum χ ψ a b = -(ω₁ + ω₂) by rw [hadd, neg_neg]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_add, map_mul]
    ring
  rw [← extensionSum_kloostermanWeight,
    Polynomial.extensionSum_eq_neg_sum_pow E
      (χ.isMonicMultiplicative_kloostermanWeight ψ a b) _ hL]
  simp [Fin.sum_univ_two]

end Lift

end TauCeti
