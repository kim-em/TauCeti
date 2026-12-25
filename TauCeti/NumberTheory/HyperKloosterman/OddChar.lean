/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.HyperKloosterman.OrthogonalSum
public import TauCeti.NumberTheory.HyperKloosterman.QuadraticHypergeometric
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The odd-characteristic orthogonal identity

Let $`F` be a finite field of odd characteristic with $`q` elements, $`\rho` its quadratic
character, $`\psi` an additive character of $`F` with values in a domain $`K`, and
$`g = \sum_y \rho(y) \psi (-y)` the quadratic Gauss sum of $`\psi^{-1}`. For a unit $`a` of $`F`,
the square of the classical Kloosterman sum
$`\operatorname{Kl}_2(\psi, a) = \sum_{x \in F^\times} \psi (x + a x^{-1})` is related to the
quadratic hypergeometric sum
$`H_3(\psi, b) = \sum_{x_1 x_2 x_3 = b y} \psi (x_1 + x_2 + x_3 - y) \rho(y)`
({name}`TauCeti.quadraticHypergeometricSum`) by Katz's identity

  $`g (\operatorname{Kl}_2(\psi, a)^2 - q) = H_3(\psi, 4a)`.

Together with the convolution identity for the even orthogonal sums
({name}`TauCeti.orthogonalSum_sub_card_eq_sum`) and for the quadratic hypergeometric sums
({name}`TauCeti.quadraticHypergeometricSum_add`) it gives, for every $`n \ge 1`,

  $`g (U_n(\psi, a) - q) = H_{2n+1}(\psi, 4a)`,

where
$`U_n(\psi, a) = \sum_{x_1, \ldots, x_{2n} \in F^\times} \psi (x_1 + \cdots + x_{2n} + a (x_1 + x_2) / (x_1 \cdots x_{2n}))`.
This is the trace identity of the comparison, found by Xu and Zhu, between the standard
representation of the odd orthogonal Bessel F-isocrystal and a hypergeometric F-isocrystal in odd
characteristic. For the trivial character both sides vanish.

The proof of Katz's identity given here is not Katz's argument but an elementary computation with
character sums. Writing the pairs $`(x, y)` of
$`\operatorname{Kl}_2(\psi, a)^2 = \sum_{x, y} \psi (x + y + a (x + y) / (x y))` as
$`(s z, s (1 - z))` ({name}`TauCeti.sq_hyperKloosterman_two_sub_card_eq_one_add_sum`) gives
$`\operatorname{Kl}_2(\psi, a)^2 - q = 1 + \sum_{s \in F^x} \sum_{z \in F} \psi (s + a / (s z (1 - z)))`,
with $`0^{-1} = 0`. Since $`4 z (1 - z) = 1 - w^2` for $`w = 2 z - 1`, and $`v = w^2` has
$`1 + \rho(v)` square roots $`w`, the inner sum is $`\sum_v \rho(v) \psi (s + 4a / (s (1 - v)))`;
the weight $`1` contributes nothing, as $`\psi` sums to zero. Multiplying by $`g` and expanding
$`g \rho(v) = \sum_y \rho(y) \psi (-y v)`, the substitution $`v = 1 - t` turns the sum into
$`\sum_y \rho(y) \psi (-y) \sum_{s \in F^x} \sum_{t \in F} \psi (y t + s + 4a / (s t))`. For a unit
$`y` the double sum is $`\operatorname{Kl}_3(\psi, 4a y) - 1`
({name}`TauCeti.sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one`), so the whole is
$`H_3(\psi, 4a) - g`, and adding $`g` gives the identity.

## Main statements

* {forward}`TauCeti.gaussSum_mul_sq_hyperKloosterman_two_sub_card_eq_quadraticHypergeometricSum`:
  Katz's identity $`g (\operatorname{Kl}_2(\psi, a)^2 - q) = H_3(\psi, 4a)`.
* {forward}`TauCeti.gaussSum_mul_orthogonalSum_sub_card_eq_quadraticHypergeometricSum`:
  $`g (U_n(\psi, a) - q) = H_{2n+1}(\psi, 4a)` for $`n \ge 1`.

## References

* N. Katz, *From Clausen to Carlitz: low-dimensional spin groups and identities among character
  sums*, Mosc. Math. J. 9 (2009).
* D. Xu and X. Zhu, _Bessel F-isocrystals for reductive groups_, Invent. Math. 227 (2022),
  997–1092, §1.2.9 and Corollary 5.3.11.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K : Type*} [CommRing K] [IsDomain K]
  {ψ : AddChar F K}

/-- For a unit $`b = 4a`, substituting $`z = (1 + w) / 2`, so that $`z (1 - z) = (1 - w^2) / 4`, and
grouping $`w` by $`v = w^2`, which has $`1 + \rho(v)` square roots, gives
$`\sum_z \psi (s + a / (s z (1 - z))) = \sum_v \rho(v) \psi (s + b / (s (1 - v)))`; the weight $`1`
contributes $`\psi s \sum_v \psi (b / (s (1 - v))) = 0`. -/
private theorem sum_addChar_add_mul_mul_one_sub_inv (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1)
    {a b : Fˣ} (hb : (b : F) = 4 * a) (s : Fˣ) :
    ∑ z : F, ψ (s + a * (s * (z * (1 - z)))⁻¹) =
      ∑ v : F, (quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 := four_ne_zero_of_ringChar_ne_two hF
  have h₁ : ∑ z : F, ψ (s + a * (s * (z * (1 - z)))⁻¹) =
      ∑ w : F, ψ (s + b * (s * (1 - 1 * w ^ 2))⁻¹) := by
    refine (Fintype.sum_equiv ((Equiv.addLeft 1).trans (Equiv.divRight₀ 2 h2))
      (fun w ↦ ψ (s + b * (s * (1 - 1 * w ^ 2))⁻¹)) (fun z ↦ ψ (s + a * (s * (z * (1 - z)))⁻¹))
      fun w ↦ congrArg ψ ?_).symm
    rw [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.divRight₀_apply,
      show (1 + w) / 2 * (1 - (1 + w) / 2) = (1 - 1 * w ^ 2) * 4⁻¹ by field_simp; ring,
      ← mul_assoc, mul_inv (s * (1 - 1 * w ^ 2) : F), inv_inv, hb]
    ring
  have h₀ : ∑ v : F, ψ (s + b * (s * (1 - v))⁻¹) = 0 := by
    simp_rw [AddChar.map_add_eq_mul, ← mul_sum]
    refine mul_eq_zero_of_right _ ?_
    rw [← AddChar.sum_eq_zero_of_ne_one hψ]
    refine Fintype.sum_equiv ((Equiv.subLeft 1).trans ((Equiv.inv F).trans
      (Units.mulLeft (b * s⁻¹)))) _ _ fun v ↦ congrArg ψ ?_
    simp only [Equiv.trans_apply, Equiv.subLeft_apply, Equiv.inv_apply, Units.mulLeft_apply,
      Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
    ring
  rw [h₁, sum_comp_mul_sq hF one_ne_zero fun v ↦ ψ (s + b * (s * (1 - v))⁻¹)]
  simp only [one_mul, zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, sum_add_distrib, h₀,
    zero_add]

/-- For units {lean}`b` and {lean}`y`, substituting $`w = y t` gives
$`\sum_{s \in F^x} \sum_{t \in F} \psi (y t + s + b / (s t)) = \operatorname{Kl}_3(\psi, b y) - 1`.
-/
private theorem sum_units_sum_mul_add_add_mul_inv (hψ : ψ ≠ 1) (b y : Fˣ) :
    ∑ s : Fˣ, ∑ t : F, ψ (y * t + s + b * (s * t)⁻¹) = hyperKloosterman F 3 ψ (b * y) - 1 := by
  rw [← sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one hψ]
  refine sum_congr rfl fun s _ ↦ Fintype.sum_equiv (Units.mulLeft y) _ _ fun t ↦ congrArg ψ ?_
  simp only [Units.mulLeft_apply, Units.val_mul, mul_inv]
  linear_combination (-(b * (s : F)⁻¹ * t⁻¹)) * mul_inv_cancel₀ y.ne_zero

/-- Multiplying the double sum $`\sum_{s \in F^x} \sum_v \rho(v) \psi (s + b / (s (1 - v)))` by the
Gauss sum $`g = \sum_y \rho(y) \psi (-y)` gives $`H_3(\psi, b) - g`, written as
$`\sum_{y \in F^x} \rho(y) \psi (-y) \operatorname{Kl}_3(\psi, b y) - g`. -/
private theorem gaussSum_mul_sum_sum_eq_sub (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1) (b : Fˣ) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ *
        ∑ s : Fˣ, ∑ v : F, (quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹) =
      ∑ y : Fˣ, quadraticChar F y * ψ (-y) * hyperKloosterman F 3 ψ (b * y) -
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ := by
  have hg : gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ =
      ∑ y : Fˣ, (quadraticChar F y : K) * ψ (-y) := by
    simp [MulChar.gaussSum_eq_sum_units, AddChar.inv_apply]
  have hgρ (v : F) : gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ *
      quadraticChar F v = ∑ y : F, (quadraticChar F y : K) * ψ (-(y * v)) := by
    have hψ' : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
    rw [← quadraticExpSum_one_eq_gaussSum hF hψ', mul_comm,
      ← sum_quadraticChar_mul_addChar_mul hF hψ']
    simp only [AddChar.inv_apply]
  set g := gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹
  -- expand `g ρ(v) = ∑_y ρ(y) ψ (-(y v))` and substitute `v = 1 - t`
  have h₁ (s : Fˣ) : g * ∑ v : F, (quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹) =
      ∑ y : F, quadraticChar F y * ψ (-y) * ∑ t : F, ψ (y * t + s + b * (s * t)⁻¹) := by
    rw [mul_sum, ← Fintype.sum_equiv (Equiv.subLeft 1)
      (fun t ↦ g * ((quadraticChar F (1 - t) : K) * ψ (s + b * (s * t)⁻¹)))
      (fun v ↦ g * ((quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹)))
      fun t ↦ by rw [Equiv.subLeft_apply, sub_sub_cancel]]
    simp_rw [← mul_assoc, hgρ, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  -- the term `y = 0` vanishes, and for a unit `y` the double sum is `Kl₃(ψ, b y) - 1`
  rw [mul_sum, sum_congr rfl fun s _ ↦ h₁ s, sum_comm]
  simp_rw [← mul_sum]
  rw [Fintype.sum_eq_add_sum_units, quadraticChar_zero, Int.cast_zero, zero_mul, zero_mul,
    zero_add]
  simp_rw [sum_units_sum_mul_add_add_mul_inv hψ b, mul_sub, mul_one, sum_sub_distrib, ← hg]

/-- *Katz's identity, the orthogonal identity for $`n = 1`.* Over a finite field {lean}`F` of odd
characteristic with $`q` elements, with quadratic character $`\rho`, for every additive character
{lean}`ψ` with values in a domain and every unit {lean}`a`, the quadratic Gauss sum
$`g = \sum_y \rho(y) \psi (-y)` satisfies $`g (\operatorname{Kl}_2(\psi, a)^2 - q) = H_3(\psi, 4a)`.
-/
theorem gaussSum_mul_sq_hyperKloosterman_two_sub_card_eq_quadraticHypergeometricSum
    (hF : ringChar F ≠ 2) (ψ : AddChar F K) (a : Fˣ) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ *
        (hyperKloosterman F 2 ψ a ^ 2 - Nat.card F) =
      quadraticHypergeometricSum F 3 ψ (4 * a) := by
  rcases eq_or_ne ψ 1 with rfl | hψ
  · rw [inv_one, gaussSum_quadraticChar_one_right hF, zero_mul,
      quadraticHypergeometricSum_one_addChar_succ hF]
  have h4 := four_ne_zero_of_ringChar_ne_two hF
  have hb : ((Units.mk0 4 h4 * a : Fˣ) : F) = 4 * a := by rw [Units.val_mul, Units.val_mk0]
  rw [← hb, quadraticHypergeometricSum_eq_sum_mul_hyperKloosterman,
    sq_hyperKloosterman_two_sub_card_eq_one_add_sum hψ,
    sum_congr rfl fun s _ ↦ sum_addChar_add_mul_mul_one_sub_inv hF hψ hb s, mul_add, mul_one,
    gaussSum_mul_sum_sum_eq_sub hF hψ]
  ring

/-- *The odd-characteristic orthogonal identity.* Over a finite field {lean}`F` of odd
characteristic with $`q` elements, with quadratic character $`\rho`, for every additive character
{lean}`ψ` with values in a domain, every $`n \ge 1` and every unit {lean}`a`, the quadratic Gauss
sum $`g = \sum_y \rho(y) \psi (-y)` satisfies $`g (U_n(\psi, a) - q) = H_{2n+1}(\psi, 4a)`. At
$`n = 1` this is Katz's identity. -/
theorem gaussSum_mul_orthogonalSum_sub_card_eq_quadraticHypergeometricSum (hF : ringChar F ≠ 2)
    (ψ : AddChar F K) {n : ℕ} (hn : 1 ≤ n) (a : Fˣ) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ *
        (orthogonalSum F n ψ a - Nat.card F) =
      quadraticHypergeometricSum F (2 * n + 1) ψ (4 * a) := by
  rcases eq_or_ne ψ 1 with rfl | hψ
  · rw [inv_one, gaussSum_quadraticChar_one_right hF, zero_mul,
      quadraticHypergeometricSum_one_addChar_succ hF]
  have h4 := four_ne_zero_of_ringChar_ne_two hF
  -- both sides are convolutions with the hyper-Kloosterman sums of rank `2n - 2`; substitute
  -- `u ↦ 4 u` in the convolution for `H_{2n+1}`
  have hb (u : Fˣ) : ((Units.mk0 4 h4 * u : Fˣ) : F) = 4 * u := by
    rw [Units.val_mul, Units.val_mk0]
  rw [orthogonalSum_sub_card_eq_sum hψ, mul_sum, show 2 * n + 1 = 3 + (2 * n - 2) by omega,
    ← hb, quadraticHypergeometricSum_add]
  refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 4 h4)) _ _ fun u ↦ ?_
  rw [← mul_assoc, gaussSum_mul_sq_hyperKloosterman_two_sub_card_eq_quadraticHypergeometricSum hF,
    Equiv.coe_mulLeft, hb, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end TauCeti
